#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)
#ifdef _MSC_VER
#include <intrin.h>
#endif

#include "HelixAllocProfile.h"
#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixFootprint.h"
#include "HelixHeapInternal.h"
#include "HelixHeapDump.h"
#include "HelixMutator.h"
#include "HelixAllocationFastPath.h"
#include "HelixObject.h"
#include "HelixSynchronizer.h"
#include "HelixTrace.h"
#include "HelixVerify.h"
#include "shared/GCConfig.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/MemoryPools.h"
#include "shared/Parsing.h"
#include "shared/ScalaNativeGC.h"
#include "shared/Settings.h"
#include "shared/jmx.h"
#include "stackOverflowGuards.h"
#include <assert.h>
#include <errno.h>
#include <stdlib.h>

static atomic_bool helixShutdownInProgress = false;

static size_t helixSettingsMinHeapSize(void) {
    return Parse_Env_Or_Default(
        "GC_INITIAL_HEAP_SIZE",
        GC_CONFIG_INITIAL_HEAP_SIZE_OR(HELIX_DEFAULT_MIN_HEAP_SIZE));
}

static size_t helixSettingsMaxHeapSize(void) {
    const char *env = getenv("GC_MAXIMUM_HEAP_SIZE");
    if (env != NULL && env[0] != '\0') {
        size_t parsed = Parse_Size_Or_Default(env, 0U);
        if (parsed > 0U) {
            return parsed;
        }
    }
#ifdef SCALANATIVE_GC_CONFIG_MAX_HEAP_SIZE
    return (size_t)SCALANATIVE_GC_CONFIG_MAX_HEAP_SIZE;
#else
    // Defer auto-sizing (backing-store / No-MMU budget, container cgroup
    // limit, and the 32-bit 512 MiB default cap) to `HelixHeap_Init`.
    return 0U;
#endif
}

NOINLINE void scalanative_GC_init(void) {
    atomic_store_explicit(&helixShutdownInProgress, false,
                          memory_order_release);
    GC_Log_Init();
    SharedSettings_Init();
    HelixHeap_Init(&helixHeap, helixSettingsMinHeapSize(),
                   helixSettingsMaxHeapSize());
    HelixSynchronizer_Init();
    HelixMutatorThreads_Init();

    ThreadInfo threadStack;
    if (!scalanative_detectExternalThreadStack(&threadStack)) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
        uintptr_t pageSize = 4096U;
#else
        uintptr_t pageSize = getPageSize();
#endif
#ifdef _MSC_VER
        uintptr_t sp = (uintptr_t)_AddressOfReturnAddress();
#else
        uintptr_t sp = (uintptr_t)__builtin_frame_address(0);
#endif
        threadStack.stackBottom =
            (void *)((sp + pageSize - 1) & ~(pageSize - 1));
    }
    if (!HelixMutatorThread_Init((word_t **)threadStack.stackBottom)) {
        abort();
    }
    // Note: Like CommixGC, do NOT join background GC daemon threads in atexit.
    // Signal Dispatcher (PR #5809) or Runtime.exit may invoke stdlib.exit()
    // while daemon mutator threads and background GC cycles are active; joining
    // GC threads in atexit from a Managed thread would deadlock safepoints.
}

NOINLINE void scalanative_GC_shutdown(void) {
    if (atomic_exchange_explicit(&helixShutdownInProgress, true,
                                 memory_order_acq_rel)) {
        return;
    }
    if (!helixHeap.initialized) {
        HelixTrace_Shutdown();
        return;
    }
    // Transition caller to Unmanaged so any in-flight background GC cycle
    // finishes its final STW before worker/coordinator threads are joined.
    MutatorThread *self = currentMutatorThread;
    if (self != NULL &&
        atomic_load_explicit(&self->state, memory_order_acquire) !=
            GC_MutatorThreadState_Unmanaged) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
    HelixHeap_Shutdown(&helixHeap);
    HelixTrace_Shutdown();
}

#ifdef SN_THREAD_LOCALS_OUT_OF_LINE
#define HELIX_ALLOC_MAYBE_NOINLINE NOINLINE
// Under `SN_THREAD_LOCALS_OUT_OF_LINE`, every allocation entrypoint in this TU
// is strictly `NOINLINE` and its fast path contains zero continuation suspend
// points, so reading `helixCurrentTlab_storage` directly avoids a redundant
// nested `noinline` TLS accessor call per allocation while still preventing
// LLVM from hoisting TLS addresses into suspending Scala frames.
#define HELIX_FAST_CURRENT_TLAB() SN_THREAD_LOCAL_DIRECT(helixCurrentTlab)
#define HELIX_FAST_CURRENT_MUTATOR()                                           \
    SN_THREAD_LOCAL_DIRECT(currentMutatorThread)
#else
#define HELIX_ALLOC_MAYBE_NOINLINE
#define HELIX_FAST_CURRENT_TLAB() helixCurrentTlab
#define HELIX_FAST_CURRENT_MUTATOR() currentMutatorThread
#endif

// The specialized entries below take fewer arguments than the slow paths of the
// heap, and a function can only be tail-called by one with the same parameters.
// Each entry therefore gets a slow path of its own, which it tail-calls and
// which records the managed frame, see HELIX_TAIL_CALL. Without tail calls the
// entry records the frame. The heap functions that they call must not record it
// again, as a nested record gives up the floor of the outer one.
#if HELIX_HAS_MUSTTAIL
#define HELIX_ALLOC_SPECIALIZED_ENTRY() ((void)0)
#define HELIX_ALLOC_SPECIALIZED_SLOW(NAME, PARAMS, ALLOC)                      \
    static HELIX_ALLOC_SLOW_PATH NOINLINE void *NAME PARAMS {                  \
        HELIX_MANAGED_ENTRY(currentMutatorThread);                             \
        HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());            \
        return ALLOC;                                                          \
    }
#else
#define HELIX_ALLOC_SPECIALIZED_ENTRY()                                        \
    HELIX_MANAGED_ENTRY_NO_REFS_TAIL(currentMutatorThread)
#define HELIX_ALLOC_SPECIALIZED_SLOW(NAME, PARAMS, ALLOC)                      \
    static inline void *NAME PARAMS { return ALLOC; }
#endif

static inline void *helixTryFastLeafTlabAlloc(size_t size) {
    MutatorThread *self = HELIX_FAST_CURRENT_MUTATOR();
    if (LIKELY(self != NULL)) {
        HelixAllocBuffer *leaf = &self->leafTlab;
        uintptr_t cur = leaf->cursor;
        uintptr_t limit = leaf->limit;
        if (LIKELY(size <= limit - cur)) {
            __atomic_store_n(&leaf->cursor, cur + size, __ATOMIC_RELAXED);
            __builtin_prefetch((void *)(cur + 288), 0, 3);
            return (void *)cur;
        }
    }
    return NULL;
}

// Go 1.27-inspired 80-byte size-specialized fast paths: 1-argument entrypoints
// for 8..80B objects eliminate call-site `size` immediate materialization,
// dynamic alignment rounding, and `self != NULL` branching (unattached threads
// point `helixCurrentTlab` at `helixEmptyTlabSentinel` where `limit - cur ==
// 0`), while capping forced LTO `always_inline` at 80B to protect L1i cache.
#define DEFINE_HELIX_ALLOC_SMALL_SIZE(SZ)                                      \
    HELIX_ALLOC_SPECIALIZED_SLOW(                                              \
        helix_allocSmallSlow_##SZ, (void *info),                               \
        HelixHeap_AllocSmall(                                                  \
            &helixHeap, (Rtti *)info,                                          \
            Helix_AlignUp((size_t)(SZ), HELIX_ALLOC_ALIGNMENT)))               \
    HELIX_GC_ALLOC_INLINE void *scalanative_GC_helix_alloc_small_##SZ(         \
        void *info) {                                                          \
        const size_t rawSz = (size_t)(SZ) < sizeof(ObjectHeader)               \
                                 ? sizeof(ObjectHeader)                        \
                                 : (size_t)(SZ);                               \
        const size_t alignedSz = Helix_AlignUp(rawSz, HELIX_ALLOC_ALIGNMENT);  \
        HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();                    \
        uintptr_t cur = tlab->cursor;                                          \
        uintptr_t limit = tlab->limit;                                         \
        if (LIKELY(alignedSz <= limit - cur)) {                                \
            __atomic_store_n(&tlab->cursor, cur + alignedSz,                   \
                             __ATOMIC_RELAXED);                                \
            __builtin_prefetch((void *)(cur + 288), 0, 3);                     \
            Object *obj = (Object *)cur;                                       \
            Object_SetRtti(obj, (Rtti *)info);                                 \
            return (void *)obj;                                                \
        }                                                                      \
        HELIX_ALLOC_SPECIALIZED_ENTRY();                                       \
        HELIX_TAIL_CALL                                                        \
        return helix_allocSmallSlow_##SZ(info);                                \
    }

DEFINE_HELIX_ALLOC_SMALL_SIZE(8)
DEFINE_HELIX_ALLOC_SMALL_SIZE(16)
DEFINE_HELIX_ALLOC_SMALL_SIZE(24)
DEFINE_HELIX_ALLOC_SMALL_SIZE(32)
DEFINE_HELIX_ALLOC_SMALL_SIZE(40)
DEFINE_HELIX_ALLOC_SMALL_SIZE(48)
DEFINE_HELIX_ALLOC_SMALL_SIZE(56)
DEFINE_HELIX_ALLOC_SMALL_SIZE(64)
DEFINE_HELIX_ALLOC_SMALL_SIZE(72)
DEFINE_HELIX_ALLOC_SMALL_SIZE(80)

#undef DEFINE_HELIX_ALLOC_SMALL_SIZE

// Compile-time verified small non-BlobArray fast path (`alignedSize <= 80`,
// `length >= 0`): under LTO (`HELIX_GC_ALLOC_INLINE`), `alignedSize`, `length`,
// and `stride` constant-fold at the call site into an inline TLAB bump plus one
// 64-bit `ArrayHeader_SetDimensions` store, while non-TLAB slow-path refills
// publish `length` and `stride` via `HelixHeap_AllocSmallArraySlow` BEFORE
// `recordAllocationPublish` sets `allocBitmap`.
HELIX_GC_ALLOC_INLINE void *
scalanative_GC_helix_alloc_small_array(void *info, size_t alignedSize,
                                       int32_t length, int32_t stride) {
    assert(alignedSize >= sizeof(ArrayHeader));
    alignedSize = Helix_AlignUp(alignedSize, HELIX_ALLOC_ALIGNMENT);
    HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();
    uintptr_t cur = tlab->cursor;
    uintptr_t limit = tlab->limit;
    if (LIKELY(alignedSize <= limit - cur)) {
        __atomic_store_n(&tlab->cursor, cur + alignedSize, __ATOMIC_RELAXED);
        __builtin_prefetch((void *)(cur + 288), 0, 3);
        ArrayHeader *arr = (ArrayHeader *)cur;
        ArrayHeader_SetDimensions(arr, length, stride);
        Object_SetRtti((Object *)arr, (Rtti *)info);
        return (void *)arr;
    }
    return HelixHeap_AllocSmallArraySlow((Rtti *)info, alignedSize,
                                         (size_t)(uint32_t)length,
                                         (size_t)(uint32_t)stride);
}

HELIX_ALLOC_MAYBE_NOINLINE void *scalanative_GC_alloc_small(Rtti *info,
                                                            size_t size) {
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();
    uintptr_t cur = tlab->cursor;
    uintptr_t limit = tlab->limit;
    if (LIKELY(size >= HELIX_ALLOC_ALIGNMENT && size <= limit - cur)) {
        __atomic_store_n(&tlab->cursor, cur + size, __ATOMIC_RELAXED);
        __builtin_prefetch((void *)(cur + 288), 0, 3);
        Object *obj = (Object *)cur;
        Object_SetRtti(obj, info);
        return (void *)obj;
    }
    HELIX_MANAGED_ENTRY_NO_REFS_TAIL(currentMutatorThread);
    HELIX_TAIL_CALL
    return HelixHeap_AllocSmallSlow(info, size);
}

HELIX_ALLOC_MAYBE_NOINLINE void *scalanative_GC_alloc(Rtti *info, size_t size) {
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();
    uintptr_t cur = tlab->cursor;
    uintptr_t limit = tlab->limit;
    if (LIKELY(size >= HELIX_ALLOC_ALIGNMENT && size <= limit - cur &&
               !HelixObject_IsSpecialTracked(info))) {
        __atomic_store_n(&tlab->cursor, cur + size, __ATOMIC_RELAXED);
        __builtin_prefetch((void *)(cur + 288), 0, 3);
        Object *obj = (Object *)cur;
        Object_SetRtti(obj, info);
        return (void *)obj;
    }
    HELIX_MANAGED_ENTRY_NO_REFS_TAIL(currentMutatorThread);
    HELIX_TAIL_CALL
    return HelixHeap_AllocSlow(info, size);
}

HELIX_ALLOC_MAYBE_NOINLINE void *scalanative_GC_alloc_large(Rtti *info,
                                                            size_t size) {
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    return HelixHeap_AllocLarge(&helixHeap, info, size);
}

HELIX_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_helix_alloc_immortal(void *info, size_t size) {
    if (UNLIKELY(size > SIZE_MAX - (HELIX_ALLOC_ALIGNMENT - 1U))) {
        HelixHeap_ThrowOutOfMemory(&helixHeap);
    }
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    if (UNLIKELY(size < HELIX_ALLOC_ALIGNMENT)) {
        size = HELIX_ALLOC_ALIGNMENT;
    }
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    return HelixHeap_AllocImmortal(&helixHeap, (Rtti *)info, size);
}

HELIX_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_helix_alloc_pinned(void *info, size_t size) {
    if (UNLIKELY(size > SIZE_MAX - (HELIX_ALLOC_ALIGNMENT - 1U))) {
        HelixHeap_ThrowOutOfMemory(&helixHeap);
    }
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    if (UNLIKELY(size < HELIX_ALLOC_ALIGNMENT)) {
        size = HELIX_ALLOC_ALIGNMENT;
    }
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    return HelixHeap_AllocPinned(&helixHeap, (Rtti *)info, size);
}

HELIX_ALLOC_SPECIALIZED_SLOW(helix_allocRawPtrBoxSlow,
                             (void *info, size_t size),
                             HelixHeap_AllocRawPtrBox(&helixHeap, (Rtti *)info,
                                                      size))

HELIX_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_helix_alloc_raw_ptr_box(void *info, size_t size) {
    if (LIKELY(size <= HELIX_RAW_PTR_LAB_MAX_OBJ_BYTES)) {
        size_t alignedSz = Helix_AlignUp(
            size < HELIX_ALLOC_ALIGNMENT ? HELIX_ALLOC_ALIGNMENT : size,
            HELIX_ALLOC_ALIGNMENT);
        MutatorThread *self = HELIX_FAST_CURRENT_MUTATOR();
        if (LIKELY(self != NULL && !UNLIKELY(atomic_load_explicit(
                                       &helixHeap.weakRefsCollectedPending,
                                       memory_order_relaxed)))) {
            HelixAllocBuffer *lab = &self->rawPtrLab;
            uintptr_t cur = lab->cursor;
            uintptr_t limit = lab->limit;
            if (LIKELY(alignedSz <= limit - cur)) {
                __atomic_store_n(&lab->cursor, cur + alignedSz,
                                 __ATOMIC_RELAXED);
                Object *obj = (Object *)cur;
                Object_SetRtti(obj, (Rtti *)info);
                size_t granule = HelixHeap_GranuleIndex(&helixHeap, cur);
                HelixBitmap_SetExclusiveRelease(&helixHeap.allocBitmap,
                                                granule);
                return (void *)obj;
            }
        }
        HELIX_ALLOC_SPECIALIZED_ENTRY();
        HELIX_TAIL_CALL
        return helix_allocRawPtrBoxSlow(info, alignedSz);
    }
    if (UNLIKELY(size > SIZE_MAX - (HELIX_ALLOC_ALIGNMENT - 1U))) {
        HelixHeap_ThrowOutOfMemory(&helixHeap);
    }
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    if (UNLIKELY(size < HELIX_ALLOC_ALIGNMENT)) {
        size = HELIX_ALLOC_ALIGNMENT;
    }
    HELIX_ALLOC_SPECIALIZED_ENTRY();
    HELIX_TAIL_CALL
    return helix_allocRawPtrBoxSlow(info, size);
}

#define DEFINE_HELIX_ALLOC_ARRAY_STRIDE(STRIDE, SHIFT)                         \
    HELIX_ALLOC_SPECIALIZED_SLOW(                                              \
        helix_allocArraySlow_##STRIDE, (Rtti * info, size_t length),           \
        HelixHeap_AllocArrayRecorded(info, length, (size_t)(STRIDE)))          \
    HELIX_ALLOC_MAYBE_NOINLINE void *                                          \
    scalanative_GC_helix_alloc_array_##STRIDE(Rtti *info, size_t length) {     \
        if (LIKELY(length <= 8192U)) {                                         \
            size_t size =                                                      \
                Helix_AlignUp(sizeof(ArrayHeader) + (length << (SHIFT)),       \
                              HELIX_ALLOC_ALIGNMENT);                          \
            if (size >= HELIX_YOUNG_LEAF_MIN_BYTES &&                          \
                HelixObject_IsPointerFreeArray(info) &&                        \
                UNLIKELY(atomic_load_explicit(                                 \
                    &helixHeap.youngLeafSegregationActive,                     \
                    memory_order_relaxed))) {                                  \
                void *leafMem = helixTryFastLeafTlabAlloc(size);               \
                if (LIKELY(leafMem != NULL)) {                                 \
                    ArrayHeader *arr = (ArrayHeader *)leafMem;                 \
                    ArrayHeader_SetDimensions(arr, (int32_t)length,            \
                                              (int32_t)(STRIDE));              \
                    Object_SetRtti((Object *)arr, info);                       \
                    HelixBitmap_SetExclusiveRelease(                           \
                        &helixHeap.allocBitmap,                                \
                        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)arr));   \
                    return (void *)arr;                                        \
                }                                                              \
                goto slow;                                                     \
            }                                                                  \
            HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();                \
            uintptr_t cur = tlab->cursor;                                      \
            uintptr_t limit = tlab->limit;                                     \
            if (LIKELY(size <= limit - cur)) {                                 \
                __atomic_store_n(&tlab->cursor, cur + size, __ATOMIC_RELAXED); \
                __builtin_prefetch((void *)(cur + 288), 0, 3);                 \
                ArrayHeader *arr = (ArrayHeader *)cur;                         \
                ArrayHeader_SetDimensions(arr, (int32_t)length,                \
                                          (int32_t)(STRIDE));                  \
                Object_SetRtti((Object *)arr, info);                           \
                return (void *)arr;                                            \
            }                                                                  \
        }                                                                      \
    slow:;                                                                     \
        HELIX_ALLOC_SPECIALIZED_ENTRY();                                       \
        HELIX_TAIL_CALL                                                        \
        return helix_allocArraySlow_##STRIDE(info, length);                    \
    }

DEFINE_HELIX_ALLOC_ARRAY_STRIDE(1, 0U)
DEFINE_HELIX_ALLOC_ARRAY_STRIDE(2, 1U)
DEFINE_HELIX_ALLOC_ARRAY_STRIDE(4, 2U)
DEFINE_HELIX_ALLOC_ARRAY_STRIDE(8, 3U)

#undef DEFINE_HELIX_ALLOC_ARRAY_STRIDE

HELIX_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_helix_alloc_blob_array(Rtti *info, size_t length) {
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    return HelixHeap_AllocArrayRecorded(info, length, 1U);
}

HELIX_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_alloc_array(Rtti *info, size_t length, size_t stride) {
    // Only arrays within HELIX_TLAB_MAX_REFILL (64KB) can fit in a TLAB.
    // Guarding length <= 8192 && stride <= 8 avoids 128-bit mul/add overflow
    // checks on the fast path while guaranteeing size <= 65560.
    // Intrinsically pinned BlobArrays (stride == 1 && conservative scan)
    // bypass the ephemeral Young TLAB and pack densely into dedicated pinned
    // Old regions so they never permanently pin ephemeral Young regions.
    if (LIKELY(length <= 8192 && stride <= 8 &&
               !(stride == 1 && HelixObject_IsIntrinsicPinned(info)))) {
        size_t size = Helix_AlignUp(sizeof(ArrayHeader) + length * stride,
                                    HELIX_ALLOC_ALIGNMENT);
        if (size >= HELIX_YOUNG_LEAF_MIN_BYTES &&
            HelixObject_IsPointerFreeArray(info) &&
            UNLIKELY(atomic_load_explicit(&helixHeap.youngLeafSegregationActive,
                                          memory_order_relaxed))) {
            void *leafMem = helixTryFastLeafTlabAlloc(size);
            if (LIKELY(leafMem != NULL)) {
                ArrayHeader *arr = (ArrayHeader *)leafMem;
                ArrayHeader_SetDimensions(arr, (int32_t)length,
                                          (int32_t)stride);
                Object_SetRtti((Object *)arr, info);
                HelixBitmap_SetExclusiveRelease(
                    &helixHeap.allocBitmap,
                    HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)arr));
                return (void *)arr;
            }
            goto slow;
        }
        HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();
        uintptr_t cur = tlab->cursor;
        uintptr_t limit = tlab->limit;
        if (LIKELY(size <= limit - cur)) {
            __atomic_store_n(&tlab->cursor, cur + size, __ATOMIC_RELAXED);
            __builtin_prefetch((void *)(cur + 288), 0, 3);
            ArrayHeader *arr = (ArrayHeader *)cur;
            ArrayHeader_SetDimensions(arr, (int32_t)length, (int32_t)stride);
            Object_SetRtti((Object *)arr, info);
            return (void *)arr;
        }
    }
slow:;
    HELIX_MANAGED_ENTRY_NO_REFS_TAIL(currentMutatorThread);
    HELIX_TAIL_CALL
    return HelixHeap_AllocArraySlow(info, length, stride);
}

HELIX_GC_ALLOC_INLINE void *
scalanative_GC_helix_copy_of_refs(Rtti *arrcls, void *srcObj, size_t srcPos,
                                  size_t copyLen, size_t newLen) {
    // Fused fast path for Arrays.copyOf / copyOfRange on ObjectArray:
    // newLen <= 1024 guarantees size <= 8216B (<< 64KB TLAB, strictly Young,
    // never humongous, never BlobArray, zeroed >= TAMS).
    if (LIKELY(newLen <= 1024U && copyLen <= newLen)) {
        size_t size =
            Helix_AlignUp(sizeof(ArrayHeader) + newLen * sizeof(HelixRef_t),
                          HELIX_ALLOC_ALIGNMENT);
        HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();
        uintptr_t cur = tlab->cursor;
        uintptr_t limit = tlab->limit;
        if (LIKELY(size <= limit - cur)) {
            __atomic_store_n(&tlab->cursor, cur + size, __ATOMIC_RELAXED);
            __builtin_prefetch((void *)(cur + 288), 0, 3);
            ArrayHeader *arr = (ArrayHeader *)cur;
            ArrayHeader_SetDimensions(arr, (int32_t)newLen,
                                      (int32_t)sizeof(HelixRef_t));
            Object_SetRtti((Object *)arr, arrcls);
            if (LIKELY(copyLen > 0)) {
                const HelixBarrierState *st = &scalanative_GC_helix_state;
                uint8_t evacActive = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&st->evacActive, memory_order_relaxed);
                HelixRef_t *dstSlots = (HelixRef_t *)(arr + 1);
                const HelixRef_t *srcSlots =
                    (const HelixRef_t *)((const ArrayHeader *)srcObj + 1) +
                    srcPos;
                if (LIKELY(evacActive == 0)) {
                    if (copyLen <= 8) {
                        size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll(disable) vectorize(disable)
#endif
                        do {
                            dstSlots[i] = srcSlots[i];
                            i++;
                        } while (i < copyLen);
                    } else {
                        memcpy(dstSlots, srcSlots,
                               copyLen * sizeof(HelixRef_t));
                    }
                } else {
                    HelixBarrier_CopyRefsFreshSlow(dstSlots, (void *)srcSlots,
                                                   copyLen, evacActive);
                }
            }
            return (void *)arr;
        }
    }
    HELIX_MANAGED_ENTRY_TAIL(currentMutatorThread);
    HELIX_TAIL_CALL
    return HelixHeap_CopyOfRefsSlow(arrcls, srcObj, srcPos, copyLen, newLen);
}

HELIX_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_helix_copy_of_prim(Rtti *arrcls, void *srcObj, size_t srcPos,
                                  size_t copyLen, size_t newLen,
                                  size_t stride) {
    // Small copies (< 2 KiB) bump directly from the pre-zeroed thread TLAB;
    // medium/large copies (>= 2 KiB) bypass the TLAB into
    // `HelixHeap_CopyOfPrimSlow`, keeping small-object TLAB residency intact
    // while skipping redundant prefix `memset` on `[0 .. copyLen * stride)`.
    if (LIKELY(newLen <= 2048U && copyLen <= newLen && stride <= 8U)) {
        size_t newBytes = newLen * stride;
        size_t size = Helix_AlignUp(sizeof(ArrayHeader) + newBytes,
                                    HELIX_ALLOC_ALIGNMENT);
        if (size < 2048U) {
            void *mem = NULL;
            bool usedLeafTlab = false;
            if (size >= HELIX_YOUNG_LEAF_MIN_BYTES &&
                HelixObject_IsPointerFreeArray(arrcls) &&
                UNLIKELY(
                    atomic_load_explicit(&helixHeap.youngLeafSegregationActive,
                                         memory_order_relaxed))) {
                mem = helixTryFastLeafTlabAlloc(size);
                usedLeafTlab = (mem != NULL);
            } else {
                HelixAllocBuffer *tlab = HELIX_FAST_CURRENT_TLAB();
                uintptr_t cur = tlab->cursor;
                uintptr_t limit = tlab->limit;
                if (LIKELY(size <= limit - cur)) {
                    __atomic_store_n(&tlab->cursor, cur + size,
                                     __ATOMIC_RELAXED);
                    __builtin_prefetch((void *)(cur + 288), 0, 3);
                    mem = (void *)cur;
                }
            }
            if (LIKELY(mem != NULL)) {
                ArrayHeader *arr = (ArrayHeader *)mem;
                ArrayHeader_SetDimensions(arr, (int32_t)newLen,
                                          (int32_t)stride);
                Object_SetRtti((Object *)arr, arrcls);
                if (usedLeafTlab) {
                    HelixBitmap_SetExclusiveRelease(
                        &helixHeap.allocBitmap,
                        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)arr));
                }
                size_t copyBytes = copyLen * stride;
                if (LIKELY(copyBytes > 0U)) {
                    const Object *resolvedSrc = (const Object *)srcObj;
                    if (UNLIKELY(
                            atomic_load_explicit(
                                (_Atomic(uint8_t) *)&scalanative_GC_helix_state
                                    .evacActive,
                                memory_order_relaxed) != 0U)) {
                        resolvedSrc =
                            HelixObject_ResolveForwarded((Object *)srcObj);
                    }
                    const uint8_t *srcBytes =
                        (const uint8_t *)((const ArrayHeader *)resolvedSrc +
                                          1) +
                        srcPos * stride;
                    memcpy((void *)(arr + 1), (const void *)srcBytes,
                           copyBytes);
                }
                return (void *)arr;
            }
        }
    }
    HELIX_MANAGED_ENTRY_TAIL(currentMutatorThread);
    HELIX_TAIL_CALL
    return HelixHeap_CopyOfPrimSlow(arrcls, srcObj, srcPos, copyLen, newLen,
                                    stride);
}

void scalanative_GC_collect(void) {
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    HelixCollector_CollectExplicit(&helixHeap);
}

void scalanative_GC_frame_hint(uint64_t budgetUs) {
    SpillCalleeSavedRegisters();
    HelixFramePacing_OnFrameHint(&helixHeap, budgetUs);
}

void scalanative_GC_set_weak_references_collected_callback(
    WeakReferencesCollectedCallback callback) {
    atomic_store_explicit(&helixHeap.weakRefCallback, callback,
                          memory_order_release);
}

uint64_t scalanative_GC_wait_weak_refs_collected(uint64_t lastEpoch) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) ||                            \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)lastEpoch;
    return 0ULL;
#else
    // Automatically exempt the system ReferenceRegistry cleaner daemon thread
    // from allocation-stall timeouts while draining queued references.
    HelixMutator_SetAllocStallExempt(true);
    HelixHeap *heap = &helixHeap;
    if (!HelixHeap_AcquireWeakWakeUser(heap)) {
        return 0ULL;
    }
    uint64_t effectiveLast = (lastEpoch == 0ULL) ? 1ULL : lastEpoch;
    uint64_t cur =
        atomic_load_explicit(&heap->weakRefWakeEpoch, memory_order_acquire);
    if (cur != effectiveLast) {
        atomic_store_explicit(&heap->weakRefsCollectedPending, false,
                              memory_order_release);
        HelixHeap_ReleaseWeakWakeUser(heap);
        return cur;
    }
    if (lastEpoch == 0ULL &&
        atomic_exchange_explicit(&heap->weakRefsCollectedPending, false,
                                 memory_order_acq_rel)) {
        HelixHeap_ReleaseWeakWakeUser(heap);
        return cur;
    }

    helix_mutex_lock(&heap->weakRefWakeLock);
    if (atomic_load_explicit(&heap->weakRefWakeShutdown,
                             memory_order_acquire)) {
        helix_mutex_unlock(&heap->weakRefWakeLock);
        HelixHeap_ReleaseWeakWakeUser(heap);
        return 0ULL;
    }
    atomic_fetch_add_explicit(&heap->weakRefWaiters, 1U, memory_order_seq_cst);
    uint64_t result = 0ULL;
    for (;;) {
        cur =
            atomic_load_explicit(&heap->weakRefWakeEpoch, memory_order_seq_cst);
        if (atomic_load_explicit(&heap->weakRefWakeShutdown,
                                 memory_order_acquire)) {
            result = 0ULL;
            break;
        }
        if (cur != effectiveLast) {
            result = cur;
            break;
        }
        helix_cond_wait(&heap->weakRefWakeCond, &heap->weakRefWakeLock);
    }
    helix_mutex_unlock(&heap->weakRefWakeLock);
    atomic_fetch_sub_explicit(&heap->weakRefWaiters, 1U, memory_order_release);
    HelixHeap_ReleaseWeakWakeUser(heap);
    if (result != 0ULL) {
        atomic_store_explicit(&heap->weakRefsCollectedPending, false,
                              memory_order_release);
    }
    return result;
#endif
}

void scalanative_GC_notify_weak_refs_collected(void) {
    HelixCollector_SignalWeakRefsCollected(&helixHeap);
}

size_t scalanative_GC_get_pause_info_count(void) {
    return HelixSynchronizer_GetPauseInfoCount();
}

bool scalanative_GC_get_pause_info(size_t recentIndex, uint64_t *outFields,
                                   size_t fieldCount) {
    return HelixSynchronizer_GetPauseInfo(recentIndex, outFields, fieldCount);
}

bool scalanative_GC_get_explicit_pinned_regions(uint64_t *outPermanentRegions,
                                                uint64_t *outTransientRegions) {
    uint64_t permCount = 0ULL;
    uint64_t transCount = 0ULL;
    if (helixHeap.regions == NULL) {
        if (outPermanentRegions != NULL) {
            *outPermanentRegions = 0ULL;
        }
        if (outTransientRegions != NULL) {
            *outTransientRegions = 0ULL;
        }
        return false;
    }
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t i = 0U; i < committed; i++) {
        const HelixRegion *r = &helixHeap.regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_acquire);
        if (HelixRegion_IsInactiveState(st)) {
            continue;
        }
        if (atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
            0U) {
            permCount++;
        }
        if (atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
            0U) {
            transCount++;
        }
    }
    if (outPermanentRegions != NULL) {
        *outPermanentRegions = permCount;
    }
    if (outTransientRegions != NULL) {
        *outTransientRegions = transCount;
    }
    return true;
}

bool scalanative_GC_get_alloc_stall_summary(uint64_t *outFields,
                                            size_t fieldCount) {
    if (outFields == NULL || fieldCount == 0U) {
        return false;
    }
    if (!helixHeap.initialized) {
        for (size_t i = 0U; i < fieldCount; i++) {
            outFields[i] = 0ULL;
        }
        return false;
    }
    uint64_t snap[GC_ALLOC_STALL_SUMMARY_FIELD_COUNT];
    snap[0] =
        atomic_load_explicit(&helixHeap.allocStallCount, memory_order_acquire);
    snap[1] = atomic_load_explicit(&helixHeap.allocStallTotalNs,
                                   memory_order_acquire);
    snap[2] =
        atomic_load_explicit(&helixHeap.allocStallMaxNs, memory_order_acquire);
    snap[3] = atomic_load_explicit(&helixHeap.allocStallTotalCpuNs,
                                   memory_order_acquire);
    snap[4] = atomic_load_explicit(&helixHeap.allocStallYoungWaitNs,
                                   memory_order_acquire);
    snap[5] = atomic_load_explicit(&helixHeap.allocStallOldWaitNs,
                                   memory_order_acquire);
    snap[6] = atomic_load_explicit(&helixHeap.allocStallAssistNs,
                                   memory_order_acquire);
    snap[7] = atomic_load_explicit(&helixHeap.allocStallTimeoutCount,
                                   memory_order_acquire);
    size_t n = fieldCount < GC_ALLOC_STALL_SUMMARY_FIELD_COUNT
                   ? fieldCount
                   : GC_ALLOC_STALL_SUMMARY_FIELD_COUNT;
    for (size_t i = 0U; i < n; i++) {
        outFields[i] = snap[i];
    }
    for (size_t i = n; i < fieldCount; i++) {
        outFields[i] = 0ULL;
    }
    return true;
}

bool scalanative_GC_dump_heap_hprof(const char *path, uint32_t flags) {
    SpillCalleeSavedRegisters();
    return HelixHeapDump_WriteHprof(&helixHeap, path, flags);
}

bool scalanative_GC_set_perfetto_trace_enabled(bool enabled) {
    return HelixTrace_SetPerfettoEnabled(enabled);
}

bool scalanative_GC_is_perfetto_trace_enabled(void) {
    return HelixTrace_IsPerfettoEnabled();
}

bool scalanative_GC_dump_perfetto_trace(const char *path) {
    return HelixTrace_DumpPerfetto(path);
}

bool scalanative_GC_set_alloc_sample_rate(size_t meanBytes) {
    return HelixAllocProfile_SetSampleRate(meanBytes);
}

size_t scalanative_GC_get_alloc_sample_rate(void) {
    return HelixAllocProfile_GetSampleRate();
}

bool scalanative_GC_dump_alloc_profile(const char *path) {
    return HelixAllocProfile_Dump(path);
}

size_t scalanative_GC_explain_retention(const void *targetAddr,
                                        size_t targetSize, char *outBuf,
                                        size_t outBufSize) {
    SpillCalleeSavedRegisters();
    return HelixVerify_ExplainRetention(&helixHeap, targetAddr, targetSize,
                                        outBuf, outBufSize);
}

size_t scalanative_GC_explain_region_retention(uint32_t regionId, char *outBuf,
                                               size_t outBufSize) {
    SpillCalleeSavedRegisters();
    return HelixVerify_ExplainRegionRetention(&helixHeap, regionId, outBuf,
                                              outBufSize);
}

bool scalanative_GC_get_native_memory_summary(int64_t *outFields,
                                              size_t fieldCount) {
    return HelixFootprint_GetSummary(outFields, fieldCount, true);
}

size_t scalanative_GC_format_native_memory_summary(char *outBuf,
                                                   size_t outBufLen) {
    return HelixFootprint_FormatSummary(outBuf, outBufLen, true);
}

bool scalanative_GC_weak_slots_register(void **slots, size_t count) {
    return HelixHeap_RegisterWeakSlots(&helixHeap, slots, count);
}

void scalanative_GC_weak_slots_unregister(void **slots) {
    HelixHeap_UnregisterWeakSlots(&helixHeap, slots);
}

void scalanative_GC_set_alloc_deadline_ns(uint64_t deadlineMonoNs) {
    HelixMutator_SetAllocDeadlineNs(deadlineMonoNs);
}

uint64_t scalanative_GC_get_alloc_deadline_ns(void) {
    return HelixMutator_GetAllocDeadlineNs();
}

uint64_t scalanative_GC_set_alloc_timeout_ns(uint64_t timeoutNs) {
    if (timeoutNs == 0ULL) {
        HelixMutator_SetAllocDeadlineNs(0ULL);
        return 0ULL;
    }
    uint64_t nowNs = helixMonotonicNowNs();
    if (UNLIKELY(nowNs == 0ULL)) {
        HelixMutator_SetAllocDeadlineNs(0ULL);
        return 0ULL;
    }
    uint64_t deadlineNs = (HELIX_ALLOC_CTX_DEADLINE_MASK - nowNs < timeoutNs)
                              ? HELIX_ALLOC_CTX_DEADLINE_MASK
                              : (nowNs + timeoutNs);
    HelixMutator_SetAllocDeadlineNs(deadlineNs);
    return deadlineNs;
}

void scalanative_GC_set_alloc_stall_exempt(bool exempt) {
    HelixMutator_SetAllocStallExempt(exempt);
}

bool scalanative_GC_is_alloc_stall_exempt(void) {
    return HelixMutator_IsAllocStallExempt();
}

uint64_t scalanative_GC_swap_alloc_deadline_context(uint64_t packedCtx) {
    return HelixMutator_SwapAllocDeadlineContext(packedCtx);
}

void scalanative_GC_set_module_init_active(bool active) {
    HelixMutator_SetModuleInitActive(active);
}

uint32_t scalanative_GC_get_memory_pressure_permille(void) {
    if (!helixHeap.initialized || helixHeap.maxRegions == 0U) {
        return 0U;
    }
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t softCeil = HelixMemoryControl_SoftMaxCeiling(&helixHeap.memCtrl);
    uint32_t maxEff = (softCeil > 0U && softCeil < helixHeap.maxRegions)
                          ? softCeil
                          : helixHeap.maxRegions;
    uint32_t freeR =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_relaxed);
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(&helixHeap);
    return HelixPolicy_ComputeMemoryPressurePermille(comm, maxEff, freeR,
                                                     reserveR);
}

void scalanative_GC_add_memory_pressure(int64_t deltaBytes) {
    if (deltaBytes == 0 || !helixHeap.initialized) {
        return;
    }
    uint64_t cur = atomic_load_explicit(&helixHeap.externalMemoryBytes,
                                        memory_order_relaxed);
    uint64_t next;
    for (;;) {
        next = HelixPolicy_UpdateExternalMemoryBytes(cur, deltaBytes);
        if (atomic_compare_exchange_weak_explicit(
                &helixHeap.externalMemoryBytes, &cur, next,
                memory_order_acq_rel, memory_order_relaxed)) {
            break;
        }
    }
    if (deltaBytes < 0) {
        // Dekker `seq_cst` release handshake pairing with
        // `HelixHeap_CompleteExternalMemoryGcCycle`: bump epoch, reset
        // zero-release backoff, and ratchet baseline down to `next`.
        atomic_fetch_add_explicit(&helixHeap.externalMemoryReleaseEpoch, 1ULL,
                                  memory_order_seq_cst);
        atomic_store_explicit(&helixHeap.consecutiveZeroExtOldGcs, 0U,
                              memory_order_seq_cst);
        HelixHeap_RatchetExternalBaselineDown(&helixHeap, next);
        return;
    }
    if (UNLIKELY(HelixMemoryControl_IsEpsilon(&helixHeap.memCtrl))) {
        return;
    }
    // Zero-lock fast filter: steady-state pooled direct buffers stay at or
    // below `externalMemoryBaselineBytes` (or within 4 MiB floor).
    uint64_t baseFast = atomic_load_explicit(
        &helixHeap.externalMemoryBaselineBytes, memory_order_relaxed);
    if (next <= baseFast ||
        (next - baseFast) < HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES) {
        return;
    }
    if (atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire)) {
        return;
    }
    // Acquire-load `oldGcActive == false` BEFORE acquire-loading baseline,
    // backoff, and `oldTriggerMinRegions` (release-acquire chaining from Old
    // GC completion).
    uint64_t curBase = atomic_load_explicit(
        &helixHeap.externalMemoryBaselineBytes, memory_order_acquire);
    uint32_t curZeroExt = atomic_load_explicit(
        &helixHeap.consecutiveZeroExtOldGcs, memory_order_acquire);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint64_t committedBytes =
        (uint64_t)committed * (uint64_t)helixHeap.regionSize;
    uint32_t oldMinR = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                            memory_order_acquire);
    if (!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
            next, curBase, committedBytes, (uint64_t)helixHeap.maxHeapSize,
            committed, helixHeap.maxRegions, oldMinR, curZeroExt, false)) {
        return;
    }
    if (HelixHeap_EnsureBgCoordinator(&helixHeap)) {
        HelixHeap_RequestAsyncGC(&helixHeap, false, true);
    } else {
        // Single-threaded build: run synchronously only when safely inside a
        // top-level Managed mutator frame (never inside weak-ref callbacks or
        // nested GC frames).
        MutatorThread *self = currentMutatorThread;
        if (self != NULL &&
            atomic_load_explicit(&self->state, memory_order_relaxed) ==
                GC_MutatorThreadState_Managed &&
            atomic_load_explicit(&self->gcEntryStackTop,
                                 memory_order_relaxed) == 0 &&
            !HelixCollector_IsInWeakRefCallback() &&
            !HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap)) {
            uint64_t seenFull = atomic_load_explicit(&helixHeap.fullGcCount,
                                                     memory_order_acquire);
            HelixCollector_CollectOldIfNoFull(&helixHeap, true, seenFull);
        }
    }
}

uint64_t scalanative_GC_get_external_memory_bytes(void) {
    if (!helixHeap.initialized) {
        return 0ULL;
    }
    return atomic_load_explicit(&helixHeap.externalMemoryBytes,
                                memory_order_acquire);
}

size_t scalanative_GC_get_init_heapsize(void) { return helixHeap.minHeapSize; }

size_t scalanative_GC_get_max_heapsize(void) { return helixHeap.maxHeapSize; }

size_t scalanative_GC_get_used_heapsize(void) {
    uint64_t usedRegions =
        atomic_load_explicit(&helixHeap.youngRegionCount,
                             memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.humongousRegionCount,
                             memory_order_relaxed);
    return (size_t)(usedRegions * helixHeap.regionSize);
}

size_t scalanative_GC_get_total_heapsize(void) {
    return atomic_load_explicit(&helixHeap.heapCommittedBytes,
                                memory_order_acquire);
}

size_t scalanative_GC_get_free_heapsize(void) {
    uint64_t freeRegions =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_relaxed);
    size_t total = atomic_load_explicit(&helixHeap.heapCommittedBytes,
                                        memory_order_acquire);
    uint64_t freeBytes64 = freeRegions * (uint64_t)helixHeap.regionSize;
    return freeBytes64 < (uint64_t)total ? (size_t)freeBytes64 : total;
}

void scalanative_GC_get_heap_usage(size_t *total, size_t *free) {
    HelixHeap_GetUsage(&helixHeap, total, free);
}

size_t scalanative_GC_get_heap_limit(void) { return helixHeap.heapMaxBytes; }

size_t scalanative_GC_stats_collection_total(void) {
    return jmx_stats_get_collection_total();
}

size_t scalanative_GC_stats_collection_duration_total(void) {
    return jmx_stats_get_collection_duration_total();
}

NOINLINE void *scalanative_GC_get_current_thread_handle(void) {
    return GC_METRICS_ENABLED ? currentMutatorThread : NULL;
}

NOINLINE uint64_t scalanative_GC_get_current_thread_allocated_bytes(void) {
    MutatorThread *self = currentMutatorThread;
    if (!GC_METRICS_ENABLED || self == NULL)
        return 0;
    return HelixMutatorThread_AllocatedBytesExact(self);
}

int64_t scalanative_GC_get_thread_allocated_bytes(void *handle) {
    int64_t result = -1;
    if (handle == NULL)
        return result;
    MutatorThread *self = currentMutatorThread;
    HelixMutatorThreads_LockRead();
    HelixMutatorThreads_ForEach(node) {
        if (node == (MutatorThread *)handle) {
            result =
                (int64_t)(node == self
                              ? HelixMutatorThread_AllocatedBytesExact(node)
                              : HelixMutatorThread_AllocatedBytesRacy(node));
            break;
        }
    }
    HelixMutatorThreads_UnlockRead();
    return result;
}

uint64_t scalanative_GC_get_total_allocated_bytes(void) {
    if (!GC_METRICS_ENABLED)
        return 0;
    HelixMutatorThreads_LockRead();
    uint64_t total = HelixMutatorThreads_TotalAllocatedBytes();
    HelixMutatorThreads_UnlockRead();
    return total;
}

void scalanative_GC_add_roots(void *addr_low, void *addr_high) {
    if (!HelixHeap_AddCustomRoots(&helixHeap, addr_low, addr_high))
        abort();
}

void scalanative_GC_add_zone_roots(void *addr_low, void *addr_high) {
    if (!HelixHeap_AddCustomRootsWithFlags(&helixHeap, addr_low, addr_high,
                                           HELIX_ROOT_FLAG_ZONE_ARENA))
        abort();
}

void scalanative_GC_remove_roots(void *addr_low, void *addr_high) {
    HelixHeap_RemoveCustomRoots(&helixHeap, addr_low, addr_high);
}

// =============================================================================
// Thread Creation Proxies
// =============================================================================
typedef struct HelixWrappedThreadArgs {
    ThreadStartRoutine fn;
    RoutineArgs args;
    void *argsStableRef;
    size_t argsInteriorOff;
} HelixWrappedThreadArgs;

#if defined(_WIN32) || !defined(SCALANATIVE_GC_HELIX_NO_MMU) ||                \
    defined(SCALANATIVE_MULTITHREADING_ENABLED)
// The argument of a new thread may be an object. It is not pinned: without a
// handle it could move before the thread takes it over, so a failure to get one
// fails the creation. So does a caller that is not Managed: nothing kept the
// object in place for it.
static bool helixHoldThreadArgs(RoutineArgs args, bool isManaged,
                                void **stableRef, size_t *interiorOff) {
    if (args == NULL || !helixHeap.initialized ||
        !HelixHeap_ContainsPtr(&helixHeap, args))
        return true;
    if (!isManaged)
        return false;
    Object *baseObj =
        HelixHeap_FindObjectContaining(&helixHeap, (uintptr_t)args);
    if (baseObj == NULL)
        return false;
    *interiorOff = (size_t)((uintptr_t)args - (uintptr_t)baseObj);
    *stableRef = scalanative_GC_stable_ref_create(baseObj);
    return *stableRef != NULL;
}
#endif

extern void scalanative_StackOverflowGuards_close(void);

#ifdef _WIN32
static INIT_ONCE helixProxyThreadKeyOnce = INIT_ONCE_STATIC_INIT;
static DWORD helixProxyThreadKey = FLS_OUT_OF_INDEXES;
typedef BOOLEAN(NTAPI *HelixShutdownInProgressFn)(void);
static HelixShutdownInProgressFn helixDllShutdownInProgress;

static void CALLBACK helixProxyThreadCleanup(void *mutator) {
    if (mutator == NULL ||
        (helixDllShutdownInProgress != NULL && helixDllShutdownInProgress()))
        return;
    HelixMutator_SetCurrent((MutatorThread *)mutator);
    HelixMutatorThread_Delete(currentMutatorThread);
}

static BOOL CALLBACK helixProxyThreadKeyInit(PINIT_ONCE once, PVOID arg,
                                             PVOID *context) {
    (void)once;
    (void)arg;
    (void)context;
    HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
    FARPROC probe =
        ntdll ? GetProcAddress(ntdll, "RtlDllShutdownInProgress") : NULL;
    helixDllShutdownInProgress = (HelixShutdownInProgressFn)(uintptr_t)probe;
    helixProxyThreadKey = FlsAlloc(helixProxyThreadCleanup);
    return helixProxyThreadKey != FLS_OUT_OF_INDEXES;
}

static ThreadRoutineReturnType WINAPI helixProxyThreadStart(void *args) {
#ifdef _MSC_VER
    word_t stackBottom = (word_t)_AddressOfReturnAddress();
#else
    word_t stackBottom = (word_t)__builtin_frame_address(0);
#endif
    HelixWrappedThreadArgs *wrapped = (HelixWrappedThreadArgs *)args;
    ThreadStartRoutine fn = wrapped->fn;
    RoutineArgs origArgs = wrapped->args;
    void *argsStableRef = wrapped->argsStableRef;
    size_t argsInteriorOff = wrapped->argsInteriorOff;
    HelixFootprint_Free(HELIX_FOOTPRINT_MUTATOR_NODES, args,
                        sizeof(HelixWrappedThreadArgs));
    if (!HelixMutatorThread_Init((word_t **)stackBottom))
        abort();
    if (argsStableRef != NULL) {
        uint8_t *base = (uint8_t *)scalanative_GC_stable_ref_get(argsStableRef);
        origArgs = base != NULL ? (RoutineArgs)(base + argsInteriorOff) : NULL;
        scalanative_GC_stable_ref_dispose(argsStableRef);
    }
    if (!InitOnceExecuteOnce(&helixProxyThreadKeyOnce, helixProxyThreadKeyInit,
                             NULL, NULL) ||
        !FlsSetValue(helixProxyThreadKey, currentMutatorThread))
        abort();
    fn(origArgs);
    FlsSetValue(helixProxyThreadKey, NULL);
    scalanative_StackOverflowGuards_close();
    HelixMutatorThread_Delete(currentMutatorThread);
    return (ThreadRoutineReturnType)0;
}

HANDLE scalanative_GC_CreateThread(LPSECURITY_ATTRIBUTES threadAttributes,
                                   SIZE_T stackSize, ThreadStartRoutine routine,
                                   RoutineArgs args, DWORD creationFlags,
                                   DWORD *threadId) {
    volatile RoutineArgs rawArg = args;
    MutatorThread *self = currentMutatorThread;
    bool wasManaged =
        (self != NULL &&
         atomic_load_explicit(&self->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed);
    void *argsStableRef = NULL;
    size_t argsInteriorOff = 0U;
    bool argsHeld =
        helixHoldThreadArgs(args, wasManaged, &argsStableRef, &argsInteriorOff);
    if (argsStableRef != NULL)
        rawArg = NULL;
    if (wasManaged) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
    HelixWrappedThreadArgs *proxyArgs =
        !argsHeld ? NULL
                  : (HelixWrappedThreadArgs *)HelixFootprint_Malloc(
                        HELIX_FOOTPRINT_MUTATOR_NODES,
                        sizeof(HelixWrappedThreadArgs));
    HANDLE h = NULL;
    DWORD error = ERROR_NOT_ENOUGH_MEMORY;
    if (proxyArgs != NULL) {
        proxyArgs->fn = routine;
        proxyArgs->args = argsStableRef != NULL ? NULL : (RoutineArgs)rawArg;
        proxyArgs->argsStableRef = argsStableRef;
        proxyArgs->argsInteriorOff = argsInteriorOff;
        h = CreateThread(threadAttributes, stackSize, &helixProxyThreadStart,
                         (RoutineArgs)proxyArgs, creationFlags, threadId);
        if (h == NULL) {
            error = GetLastError();
            HelixFootprint_Free(HELIX_FOOTPRINT_MUTATOR_NODES, proxyArgs,
                                sizeof(HelixWrappedThreadArgs));
        }
    }
    if (wasManaged) {
        HelixMutatorThread_Admit(self);
    }
    if (h == NULL && argsStableRef != NULL) {
        scalanative_GC_stable_ref_dispose(argsStableRef);
    }
    if (h == NULL)
        SetLastError(error);
    return h;
}
#elif defined(SCALANATIVE_GC_HELIX_NO_MMU) &&                                  \
    !defined(SCALANATIVE_MULTITHREADING_ENABLED)
int scalanative_GC_pthread_create(pthread_t *thread, pthread_attr_t *attr,
                                  ThreadStartRoutine routine,
                                  RoutineArgs args) {
    (void)thread;
    (void)attr;
    (void)routine;
    (void)args;
    return ENOSYS;
}
#else
static void helixProxyThreadCleanup(void *unused) {
    (void)unused;
    scalanative_StackOverflowGuards_close();
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_Delete(currentMutatorThread);
    }
}

#ifdef __GLIBC__
// glibc's pthread_cleanup_push requires __gcc_personality_v0 with -fexceptions.
static pthread_once_t helixProxyThreadKeyOnce = PTHREAD_ONCE_INIT;
static pthread_key_t helixProxyThreadKey;
static void helixProxyThreadKeyInit(void) {
    if (pthread_key_create(&helixProxyThreadKey, helixProxyThreadCleanup) != 0)
        abort();
}
#endif

static ThreadRoutineReturnType helixProxyThreadStart(void *args) {
#ifdef _MSC_VER
    word_t stackBottom = (word_t)_AddressOfReturnAddress();
#else
    word_t stackBottom = (word_t)__builtin_frame_address(0);
#endif
    HelixWrappedThreadArgs *wrapped = (HelixWrappedThreadArgs *)args;
    ThreadStartRoutine fn = wrapped->fn;
    RoutineArgs origArgs = wrapped->args;
    void *argsStableRef = wrapped->argsStableRef;
    size_t argsInteriorOff = wrapped->argsInteriorOff;
    HelixFootprint_Free(HELIX_FOOTPRINT_MUTATOR_NODES, args,
                        sizeof(HelixWrappedThreadArgs));
#ifdef __GLIBC__
    // Initialize the thread-exit TLS key BEFORE attaching as a Managed mutator
    // so glibc pthread_once / pthread_setspecific never run inside a Managed
    // TTSP window.
    pthread_once(&helixProxyThreadKeyOnce, helixProxyThreadKeyInit);
    if (pthread_setspecific(helixProxyThreadKey, &helixProxyThreadKey) != 0)
        abort();
#endif
    if (!HelixMutatorThread_Init((word_t **)stackBottom))
        abort();
    if (argsStableRef != NULL) {
        uint8_t *base = (uint8_t *)scalanative_GC_stable_ref_get(argsStableRef);
        origArgs = base != NULL ? (RoutineArgs)(base + argsInteriorOff) : NULL;
        scalanative_GC_stable_ref_dispose(argsStableRef);
    }
#ifdef __GLIBC__
    fn(origArgs);
    pthread_setspecific(helixProxyThreadKey, NULL);
    helixProxyThreadCleanup(NULL);
#else
    pthread_cleanup_push(helixProxyThreadCleanup, NULL);
    fn(origArgs);
    pthread_cleanup_pop(1);
#endif
    return (ThreadRoutineReturnType)0;
}

int scalanative_GC_pthread_create(pthread_t *thread, pthread_attr_t *attr,
                                  ThreadStartRoutine routine,
                                  RoutineArgs args) {
    // Keep managed thread-routine arguments (e.g. NativeThread) moving-GC safe
    // via a lock-free StableRef handle across the parent->child spawn handoff,
    // and transition a Managed caller to Unmanaged around `pthread_create` so
    // kernel stack `mmap`/`mprotect`/`clone` never stalls STW TTSP or contends
    // on process-wide VM locks while Managed.
    volatile RoutineArgs rawArg = args;
    MutatorThread *self = currentMutatorThread;
    bool wasManaged =
        (self != NULL &&
         atomic_load_explicit(&self->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed);
    void *argsStableRef = NULL;
    size_t argsInteriorOff = 0U;
    bool argsHeld =
        helixHoldThreadArgs(args, wasManaged, &argsStableRef, &argsInteriorOff);
    if (argsStableRef != NULL)
        rawArg = NULL;
    if (wasManaged) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
    HelixWrappedThreadArgs *proxyArgs =
        !argsHeld ? NULL
                  : (HelixWrappedThreadArgs *)HelixFootprint_Malloc(
                        HELIX_FOOTPRINT_MUTATOR_NODES,
                        sizeof(HelixWrappedThreadArgs));
    int rc = ENOMEM;
    if (proxyArgs != NULL) {
        proxyArgs->fn = routine;
        proxyArgs->args = argsStableRef != NULL ? NULL : (RoutineArgs)rawArg;
        proxyArgs->argsStableRef = argsStableRef;
        proxyArgs->argsInteriorOff = argsInteriorOff;
        rc = pthread_create(thread, attr, &helixProxyThreadStart,
                            (RoutineArgs)proxyArgs);
        if (rc != 0) {
            HelixFootprint_Free(HELIX_FOOTPRINT_MUTATOR_NODES, proxyArgs,
                                sizeof(HelixWrappedThreadArgs));
        }
    }
    if (wasManaged) {
        HelixMutatorThread_Admit(self);
    }
    if (rc != 0 && argsStableRef != NULL) {
        scalanative_GC_stable_ref_dispose(argsStableRef);
    }
    return rc;
}
#endif

NOINLINE void
scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState state) {
    if (state == GC_MutatorThreadState_Managed) {
        MutatorThread *cur = currentMutatorThread;
        HelixMutatorThread_Admit(cur);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
        // Managed again: the frame that asked for Unmanaged runs on, so its
        // slot no longer marks a parked frame.
        if (cur != NULL)
            atomic_store_explicit(&cur->unmanagedEntrySlot, 0,
                                  memory_order_release);
#endif
        return;
    }
    if (UNLIKELY(HelixMutatorThread_Current() == NULL))
        return;
    // Capture the caller's callee-saved registers before keeping any local
    // variable live across `RegistersCapture` (prevents `CAPTURE_SETJMP`
    // targets from clobbering a callee-saved register in this frame).
    RegistersCapture(HelixMutatorThread_Current()->registersBuffer);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    // Managed code calls this right before a blocking extern call. The call
    // that follows reuses this function's return-address slot, so the slot
    // stays the boundary of the managed frame for as long as the thread is
    // Unmanaged. It is published before the state change below.
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
    // The slot is in this function's own frame, so note the caller's registers.
    MutatorThread *const cur = HelixMutatorThread_Current();
    cur->unmanagedEntryRet = *(uintptr_t *)HELIX_MANAGED_RET_SLOT();
    cur->unmanagedEntrySp = HELIX_MANAGED_CALLER_SP();
    cur->unmanagedEntryFp = *(uintptr_t *)__builtin_frame_address(0);
#endif
    atomic_store_explicit(&HelixMutatorThread_Current()->unmanagedEntrySlot,
                          HELIX_MANAGED_RET_SLOT(), memory_order_release);
#endif
    HelixMutatorThread_EnterUnmanaged(HelixMutatorThread_Current());
}

static NOINLINE void helixYieldSlow(MutatorThread *self,
                                    MutatorThread *entryOwner,
                                    uintptr_t callerSite) {
    HELIX_MANAGED_ENTRY_SET_FLOOR(entryOwner);
    // Revalidate authoritative state inside the cold slow path rather than
    // acting on the stale fast-path snapshot from `scalanative_GC_yield`.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    bool stopping = atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                         memory_order_acquire);
    if (UNLIKELY(!stopping &&
                 (atomic_load_explicit(&HelixSynchronizer_safepointAction,
                                       memory_order_acquire) &
                  HELIX_SP_ACTION_STOP) != 0U)) {
        // Handle the narrow window between `SetActionBit(STOP)` and
        // `stopThreads = true` in `publishStopFlags()` so an inline branch-poll
        // mutator parks immediately instead of waiting for the next poll.
        Helix_CpuPause();
        stopping = atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                        memory_order_acquire);
    }
    if (stopping) {
        Synchronizer_yield();
    }
#endif
    uint32_t actionsNow = atomic_load_explicit(
        &HelixSynchronizer_safepointAction, memory_order_acquire);
    if ((actionsNow & HELIX_SP_ACTION_SATB) != 0U) {
        HelixBarrier_PollSatbHandshake(&helixHeap, self);
    }
    if (UNLIKELY((actionsNow & HELIX_SP_ACTION_STRESS) != 0U)) {
        HELIX_STRESS_SAFEPOINT(&helixHeap, callerSite);
    }
}

void HelixMutator_PollWithoutRefs(void) {
    MutatorThread *self = currentMutatorThread;
    if (atomic_load_explicit(&HelixSynchronizer_safepointAction,
                             memory_order_relaxed) == 0U ||
        self == NULL ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed) {
        return;
    }
    helixYieldSlow(self, NULL, (uintptr_t)&HelixMutator_PollWithoutRefs);
}

// Cold PreserveMost entrypoint invoked by Helix inline branch-poll safepoints
// when `scalanative_GC_helix_safepoint_action != 0`. Calling `helixYieldSlow`
// (standard C ABI, NOINLINE) forces Clang to spill every `preserve_most` GP
// register onto this frame above `self->stackTop`, while `Synchronizer_yield`
// captures standard callee-saved registers before parking.
HELIX_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_helix_yield_slow(void) {
#if defined(_MSC_VER)
    uintptr_t callerSite = (uintptr_t)_ReturnAddress();
#elif defined(__GNUC__) || defined(__clang__)
    uintptr_t callerSite = (uintptr_t)__builtin_return_address(0);
#else
    uintptr_t callerSite = (uintptr_t)&scalanative_GC_helix_yield_slow;
#endif
    // Code with precise stack roots calls `scalanative_GC_yield` instead: that
    // one records the managed frame, this one leaves its caller to the
    // conservative scan.
    MutatorThread *self = currentMutatorThread;
    if (self == NULL ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed) {
        return;
    }
    helixYieldSlow(self, NULL, callerSite);
}

void scalanative_GC_yield(void) {
    // Wave K4: Single-load unified safepoint action word (1 relaxed 32-bit load
    // on steady-state loop back-edges across No-MMU, 32-bit, Playdate, and
    // non-trap builds; cold slow path revalidates and multiplexes STW stop,
    // FUGC SATB soft handshake, and `unique_stack` stress mode).
    if (LIKELY(atomic_load_explicit(&HelixSynchronizer_safepointAction,
                                    memory_order_relaxed) == 0U)) {
        return;
    }
    // Never enter `Synchronizer_yield`, SATB self-flush, or stress hooks from
    // an unattached or `Unmanaged` thread: a thread already at a safepoint
    // must preserve its `Unmanaged` state and `stackTop` without racing STW
    // stack scanning `[self->stackTop, stackBottom)`.
    MutatorThread *self = currentMutatorThread;
    if (self == NULL ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed) {
        return;
    }
    // Managed code called this function, not the slow path below, so the
    // boundary of the managed frame has to be recorded here.
    HELIX_MANAGED_ENTRY(self);
#if defined(_MSC_VER)
    uintptr_t callerSite = (uintptr_t)_ReturnAddress();
#elif defined(__GNUC__) || defined(__clang__)
    uintptr_t callerSite = (uintptr_t)__builtin_return_address(0);
#else
    uintptr_t callerSite = (uintptr_t)&scalanative_GC_yield;
#endif
    helixYieldSlow(self, HELIX_MANAGED_ENTRY_OWNER(), callerSite);
}

#endif // SCALANATIVE_GC_HELIX

#if defined(SCALANATIVE_GC_JADE)

#include "JadeBarrier.h"
#include "JadeCollector.h"
#include "JadeHeap.h"
#include "JadeMutator.h"
#include "JadeObject.h"
#include "JadeSynchronizer.h"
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
#include <stdlib.h>

static size_t jadeSettingsMinHeapSize(void) {
    return Parse_Env_Or_Default(
        "GC_INITIAL_HEAP_SIZE",
        GC_CONFIG_INITIAL_HEAP_SIZE_OR(JADE_DEFAULT_MIN_HEAP_SIZE));
}

static size_t jadeSettingsMaxHeapSize(void) {
    return Parse_Env_Or_Default("GC_MAXIMUM_HEAP_SIZE",
                                GC_CONFIG_MAX_HEAP_SIZE_OR(getMemorySize()));
}

NOINLINE void scalanative_GC_init(void) {
    GC_Log_Init();
    SharedSettings_Init();
    JadeHeap_Init(&jadeHeap, jadeSettingsMinHeapSize(),
                  jadeSettingsMaxHeapSize());
    JadeSynchronizer_Init();
    JadeMutatorThreads_Init();

    ThreadInfo threadStack;
    if (!scalanative_detectExternalThreadStack(&threadStack)) {
        uintptr_t pageSize = getPageSize();
        uintptr_t sp = (uintptr_t)&threadStack;
        threadStack.stackBottom =
            (void *)((sp + pageSize - 1) & ~(pageSize - 1));
    }
    if (!JadeMutatorThread_Init((word_t **)threadStack.stackBottom)) {
        abort();
    }
    // Note: Like CommixGC, do NOT join background GC daemon threads in atexit.
    // Signal Dispatcher (PR #5809) or Runtime.exit may invoke stdlib.exit()
    // while daemon mutator threads and background GC cycles are active; joining
    // GC threads in atexit from a Managed thread would deadlock safepoints.
}

#ifdef SN_THREAD_LOCALS_OUT_OF_LINE
#define JADE_ALLOC_MAYBE_NOINLINE NOINLINE
#else
#define JADE_ALLOC_MAYBE_NOINLINE
#endif

static JADE_BARRIER_SLOW_PATH NOINLINE void jadePublishSpecialSlow(Object *obj,
                                                                   Rtti *info) {
    if (JadeObject_IsIntrinsicPinned(info)) {
        uint32_t rIdx = JadeHeap_RegionIndex(&jadeHeap, (uintptr_t)obj);
        if (JadeBitmap_SetAtomic(
                &jadeHeap.pinBitmap,
                JadeHeap_GranuleIndex(&jadeHeap, (uintptr_t)obj))) {
            JadeRegion_AddPermanentPin(&jadeHeap.regions[rIdx]);
        }
    }
    JadeHeap_RegisterSpecialObject(&jadeHeap, obj);
}

static INLINE void jadeFastPublish(Object *obj, Rtti *info) {
    Object_SetRtti(obj, info);
    if (UNLIKELY(JadeObject_IsIntrinsicPinned(info))) {
        jadePublishSpecialSlow(obj, info);
    }
}

GC_ALLOC_INLINE void *scalanative_GC_alloc_small(Rtti *info, size_t size) {
    size = Jade_AlignUp(size, JADE_ALLOC_ALIGNMENT);
    MutatorThread *self = currentMutatorThread;
    if (LIKELY(self != NULL)) {
        uintptr_t cur = self->tlab.cursor;
        uintptr_t limit = self->tlab.limit;
        if (LIKELY(size >= JADE_ALLOC_ALIGNMENT && size <= limit - cur)) {
            __atomic_store_n(&self->tlab.cursor, cur + size, __ATOMIC_RELAXED);
            __builtin_prefetch((void *)(cur + 288), 0, 3);
            Object *obj = (Object *)cur;
            Object_SetRtti(obj, info);
            return (void *)obj;
        }
    }
    return JadeHeap_AllocSmallSlow(info, size);
}

JADE_ALLOC_MAYBE_NOINLINE void *scalanative_GC_alloc(Rtti *info, size_t size) {
    size = Jade_AlignUp(size, JADE_ALLOC_ALIGNMENT);
    MutatorThread *self = currentMutatorThread;
    if (LIKELY(self != NULL)) {
        uintptr_t cur = self->tlab.cursor;
        uintptr_t limit = self->tlab.limit;
        if (LIKELY(size >= JADE_ALLOC_ALIGNMENT && size <= limit - cur)) {
            __atomic_store_n(&self->tlab.cursor, cur + size, __ATOMIC_RELAXED);
            __builtin_prefetch((void *)(cur + 288), 0, 3);
            Object *obj = (Object *)cur;
            jadeFastPublish(obj, info);
            return (void *)obj;
        }
    }
    return JadeHeap_AllocSlow(info, size);
}

JADE_ALLOC_MAYBE_NOINLINE void *scalanative_GC_alloc_large(Rtti *info,
                                                           size_t size) {
    size = Jade_AlignUp(size, JADE_ALLOC_ALIGNMENT);
    return JadeHeap_AllocLarge(&jadeHeap, info, size);
}

JADE_ALLOC_MAYBE_NOINLINE void *
scalanative_GC_alloc_array(Rtti *info, size_t length, size_t stride) {
    // Only arrays within JADE_TLAB_MAX_REFILL (64KB) can fit in a TLAB.
    // Guarding length <= 8192 && stride <= 8 avoids 128-bit mul/add overflow
    // checks on the fast path while guaranteeing size <= 65560.
    if (LIKELY(length <= 8192 && stride <= 8)) {
        size_t size = Jade_AlignUp(sizeof(ArrayHeader) + length * stride,
                                   JADE_ALLOC_ALIGNMENT);
        MutatorThread *self = currentMutatorThread;
        if (LIKELY(self != NULL)) {
            uintptr_t cur = self->tlab.cursor;
            uintptr_t limit = self->tlab.limit;
            if (LIKELY(size <= limit - cur)) {
                __atomic_store_n(&self->tlab.cursor, cur + size,
                                 __ATOMIC_RELAXED);
                __builtin_prefetch((void *)(cur + 288), 0, 3);
                ArrayHeader *arr = (ArrayHeader *)cur;
                arr->length = (int32_t)length;
                arr->stride = (int32_t)stride;
                Object_SetRtti((Object *)arr, info);
                // BlobArray (the only intrinsically pinned array type) extends
                // Array[Byte] (stride == 1). Checking stride == 1 first lets
                // LTO constant-fold away the flags check for non-Byte arrays.
                if (UNLIKELY(stride == 1 &&
                             JadeObject_IsIntrinsicPinned(info))) {
                    jadePublishSpecialSlow((Object *)arr, info);
                }
                return (void *)arr;
            }
        }
    }
    return JadeHeap_AllocArraySlow(info, length, stride);
}

GC_ALLOC_INLINE void *
scalanative_GC_jade_copy_of_refs(Rtti *arrcls, void *srcObj, size_t srcPos,
                                 size_t copyLen, size_t newLen) {
    // Fused fast path for Arrays.copyOf / copyOfRange on ObjectArray:
    // newLen <= 1024 guarantees size <= 8216B (<< 64KB TLAB, strictly Young,
    // never humongous, never BlobArray, zeroed >= TAMS).
    if (LIKELY(newLen <= 1024)) {
        size_t size =
            Jade_AlignUp(sizeof(ArrayHeader) + newLen * sizeof(uintptr_t),
                         JADE_ALLOC_ALIGNMENT);
        MutatorThread *self = currentMutatorThread;
        if (LIKELY(self != NULL)) {
            uintptr_t cur = self->tlab.cursor;
            uintptr_t limit = self->tlab.limit;
            if (LIKELY(size <= limit - cur)) {
                __atomic_store_n(&self->tlab.cursor, cur + size,
                                 __ATOMIC_RELAXED);
                __builtin_prefetch((void *)(cur + 288), 0, 3);
                ArrayHeader *arr = (ArrayHeader *)cur;
                arr->length = (int32_t)newLen;
                arr->stride = (int32_t)sizeof(uintptr_t);
                Object_SetRtti((Object *)arr, arrcls);
                if (LIKELY(copyLen > 0)) {
                    const JadeBarrierState *st = &scalanative_GC_jade_state;
                    uint8_t evacActive = atomic_load_explicit(
                        (_Atomic(uint8_t) *)&st->evacActive,
                        memory_order_relaxed);
                    uintptr_t *dstSlots = (uintptr_t *)(arr + 1);
                    const uintptr_t *srcSlots =
                        (const uintptr_t *)((const ArrayHeader *)srcObj + 1) +
                        srcPos;
                    if (LIKELY(evacActive == 0 && copyLen <= 8)) {
                        size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll(disable) vectorize(disable)
#endif
                        do {
                            dstSlots[i] = srcSlots[i];
                            i++;
                        } while (i < copyLen);
                    } else {
                        JadeBarrier_CopyRefsFreshSlow(
                            dstSlots, (void *)srcSlots, copyLen, evacActive);
                    }
                }
                return (void *)arr;
            }
        }
    }
    return JadeHeap_CopyOfRefsSlow(arrcls, srcObj, srcPos, copyLen, newLen);
}

void scalanative_GC_collect(void) {
    SpillCalleeSavedRegisters();
    JadeCollector_CollectExplicit(&jadeHeap);
}

void scalanative_GC_set_weak_references_collected_callback(
    WeakReferencesCollectedCallback callback) {
    atomic_store_explicit(&jadeHeap.weakRefCallback, callback,
                          memory_order_release);
}

bool scalanative_GC_weak_slots_register(void **slots, size_t count) {
    return JadeHeap_RegisterWeakSlots(&jadeHeap, slots, count);
}

void scalanative_GC_weak_slots_unregister(void **slots) {
    JadeHeap_UnregisterWeakSlots(&jadeHeap, slots);
}

size_t scalanative_GC_get_init_heapsize(void) { return jadeHeap.minHeapSize; }

size_t scalanative_GC_get_max_heapsize(void) { return jadeHeap.maxHeapSize; }

size_t scalanative_GC_get_used_heapsize(void) {
    uint64_t usedRegions =
        atomic_load_explicit(&jadeHeap.youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&jadeHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&jadeHeap.humongousRegionCount,
                             memory_order_relaxed);
    return (size_t)(usedRegions * jadeHeap.regionSize);
}

size_t scalanative_GC_get_total_heapsize(void) {
    return atomic_load_explicit(&jadeHeap.heapCommittedBytes,
                                memory_order_acquire);
}

size_t scalanative_GC_get_free_heapsize(void) {
    uint64_t freeRegions =
        atomic_load_explicit(&jadeHeap.freeRegionCount, memory_order_relaxed);
    return (size_t)(freeRegions * jadeHeap.regionSize);
}

size_t scalanative_GC_get_heap_limit(void) { return jadeHeap.heapMaxBytes; }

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
    return JadeMutatorThread_AllocatedBytesExact(self);
}

int64_t scalanative_GC_get_thread_allocated_bytes(void *handle) {
    int64_t result = -1;
    if (handle == NULL)
        return result;
    MutatorThread *self = currentMutatorThread;
    JadeMutatorThreads_LockRead();
    JadeMutatorThreads_ForEach(node) {
        if (node == (MutatorThread *)handle) {
            result =
                (int64_t)(node == self
                              ? JadeMutatorThread_AllocatedBytesExact(node)
                              : JadeMutatorThread_AllocatedBytesRacy(node));
            break;
        }
    }
    JadeMutatorThreads_UnlockRead();
    return result;
}

uint64_t scalanative_GC_get_total_allocated_bytes(void) {
    if (!GC_METRICS_ENABLED)
        return 0;
    JadeMutatorThreads_LockRead();
    uint64_t total = JadeMutatorThreads_TotalAllocatedBytes();
    JadeMutatorThreads_UnlockRead();
    return total;
}

void scalanative_GC_add_roots(void *addr_low, void *addr_high) {
    if (!JadeHeap_AddCustomRoots(&jadeHeap, addr_low, addr_high))
        abort();
}

void scalanative_GC_remove_roots(void *addr_low, void *addr_high) {
    JadeHeap_RemoveCustomRoots(&jadeHeap, addr_low, addr_high);
}

// =============================================================================
// Thread Creation Proxies
// =============================================================================
typedef struct JadeWrappedThreadArgs {
    ThreadStartRoutine fn;
    RoutineArgs args;
} JadeWrappedThreadArgs;

extern void scalanative_StackOverflowGuards_close(void);

#ifdef _WIN32
static INIT_ONCE jadeProxyThreadKeyOnce = INIT_ONCE_STATIC_INIT;
static DWORD jadeProxyThreadKey = FLS_OUT_OF_INDEXES;
typedef BOOLEAN(NTAPI *JadeShutdownInProgressFn)(void);
static JadeShutdownInProgressFn jadeShutdownInProgress;

static void CALLBACK jadeProxyThreadCleanup(void *mutator) {
    if (mutator == NULL ||
        (jadeShutdownInProgress != NULL && jadeShutdownInProgress()))
        return;
    currentMutatorThread = (MutatorThread *)mutator;
    JadeMutatorThread_Delete(currentMutatorThread);
}

static BOOL CALLBACK jadeProxyThreadKeyInit(PINIT_ONCE once, PVOID arg,
                                            PVOID *context) {
    (void)once;
    (void)arg;
    (void)context;
    HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
    FARPROC probe =
        ntdll ? GetProcAddress(ntdll, "RtlDllShutdownInProgress") : NULL;
    jadeShutdownInProgress = (JadeShutdownInProgressFn)(uintptr_t)probe;
    jadeProxyThreadKey = FlsAlloc(jadeProxyThreadCleanup);
    return jadeProxyThreadKey != FLS_OUT_OF_INDEXES;
}

static ThreadRoutineReturnType WINAPI jadeProxyThreadStart(void *args) {
    volatile word_t stackBottom = 0;
    stackBottom = (word_t)&stackBottom;
    JadeWrappedThreadArgs *wrapped = (JadeWrappedThreadArgs *)args;
    ThreadStartRoutine fn = wrapped->fn;
    RoutineArgs origArgs = wrapped->args;
    free(args);
    if (!JadeMutatorThread_Init((word_t **)stackBottom))
        abort();
    if (!InitOnceExecuteOnce(&jadeProxyThreadKeyOnce, jadeProxyThreadKeyInit,
                             NULL, NULL) ||
        !FlsSetValue(jadeProxyThreadKey, currentMutatorThread))
        abort();
    fn(origArgs);
    FlsSetValue(jadeProxyThreadKey, NULL);
    scalanative_StackOverflowGuards_close();
    JadeMutatorThread_Delete(currentMutatorThread);
    return (ThreadRoutineReturnType)0;
}

HANDLE scalanative_GC_CreateThread(LPSECURITY_ATTRIBUTES threadAttributes,
                                   SIZE_T stackSize, ThreadStartRoutine routine,
                                   RoutineArgs args, DWORD creationFlags,
                                   DWORD *threadId) {
    JadeWrappedThreadArgs *proxyArgs =
        (JadeWrappedThreadArgs *)malloc(sizeof(JadeWrappedThreadArgs));
    proxyArgs->fn = routine;
    proxyArgs->args = args;
    return CreateThread(threadAttributes, stackSize, &jadeProxyThreadStart,
                        (RoutineArgs)proxyArgs, creationFlags, threadId);
}
#else
static void jadeProxyThreadCleanup(void *unused) {
    (void)unused;
    scalanative_StackOverflowGuards_close();
    if (currentMutatorThread != NULL) {
        JadeMutatorThread_Delete(currentMutatorThread);
    }
}

#ifdef __GLIBC__
// glibc's pthread_cleanup_push requires __gcc_personality_v0 with -fexceptions.
static pthread_once_t jadeProxyThreadKeyOnce = PTHREAD_ONCE_INIT;
static pthread_key_t jadeProxyThreadKey;
static void jadeProxyThreadKeyInit(void) {
    if (pthread_key_create(&jadeProxyThreadKey, jadeProxyThreadCleanup) != 0)
        abort();
}
#endif

static ThreadRoutineReturnType jadeProxyThreadStart(void *args) {
    volatile word_t stackBottom = 0;
    stackBottom = (word_t)&stackBottom;
    JadeWrappedThreadArgs *wrapped = (JadeWrappedThreadArgs *)args;
    ThreadStartRoutine fn = wrapped->fn;
    RoutineArgs origArgs = wrapped->args;
    free(args);
    if (!JadeMutatorThread_Init((word_t **)stackBottom))
        abort();
#ifdef __GLIBC__
    pthread_once(&jadeProxyThreadKeyOnce, jadeProxyThreadKeyInit);
    if (pthread_setspecific(jadeProxyThreadKey, &jadeProxyThreadKey) != 0)
        abort();
    fn(origArgs);
    pthread_setspecific(jadeProxyThreadKey, NULL);
    jadeProxyThreadCleanup(NULL);
#else
    pthread_cleanup_push(jadeProxyThreadCleanup, NULL);
    fn(origArgs);
    pthread_cleanup_pop(1);
#endif
    return (ThreadRoutineReturnType)0;
}

int scalanative_GC_pthread_create(pthread_t *thread, pthread_attr_t *attr,
                                  ThreadStartRoutine routine,
                                  RoutineArgs args) {
    JadeWrappedThreadArgs *proxyArgs =
        (JadeWrappedThreadArgs *)malloc(sizeof(JadeWrappedThreadArgs));
    proxyArgs->fn = routine;
    proxyArgs->args = args;
    return pthread_create(thread, attr, &jadeProxyThreadStart,
                          (RoutineArgs)proxyArgs);
}
#endif

NOINLINE void
scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState state) {
    if (state == GC_MutatorThreadState_Managed) {
        JadeMutatorThread_Admit(currentMutatorThread);
        return;
    }
    MutatorThread *self = JadeMutatorThread_Current();
    if (self == NULL)
        return;
    RegistersCapture(self->registersBuffer);
    JadeMutatorThread_EnterUnmanaged(self);
}

void scalanative_GC_yield(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (atomic_load_explicit(&JadeSynchronizer_stopThreads,
                             memory_order_relaxed)) {
        Synchronizer_yield();
    }
#endif
}

#endif // SCALANATIVE_GC_JADE

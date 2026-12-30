#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
extern void scalanative_helix_on_stack_switch(void);
#endif
#if !defined(SCALANATIVE_USING_CPP_EXCEPTIONS) && !defined(_WIN32)

#include <stdlib.h>
#include <stdio.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>
#include "string_constants.h"
#include "unwind.h"
#include "lsda.h"
#include "externalThreads.h"
#include "externalThreadGC.h"
#include "gc/shared/GCHooks.h"
#include "gc/shared/ScalaNativeGC.h"
#define SCALANATIVE_EXCEPTIONS_EXPORT
#include "exceptions.h"
#include <stddef.h>
#include <stdatomic.h>
#include <pthread.h>
#include <sched.h>
#ifdef _MSC_VER
#include <intrin.h>
#endif

#if defined(SCALANATIVE_GC_HELIX)
extern void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp);
#endif

#if defined(_MSC_VER) && !defined(__clang__)
#define SN_EH_NOINLINE __declspec(noinline)
#else
#define SN_EH_NOINLINE __attribute__((noinline))
#endif

#if defined(__aarch64__) && defined(__has_builtin)
#if __has_builtin(__builtin_sponentry)
#define SN_HELIX_CALLER_SP() ((uintptr_t)__builtin_sponentry())
#endif
#endif
#ifndef SN_HELIX_CALLER_SP
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_IX86)
#define SN_HELIX_CALLER_SP()                                                   \
    ((uintptr_t)_AddressOfReturnAddress() + sizeof(void *))
#else
#define SN_HELIX_CALLER_SP() ((uintptr_t)0U)
#endif
#else
#define SN_HELIX_CALLER_SP() ((uintptr_t)__builtin_dwarf_cfa())
#endif
#endif

// Link the whole _Unwind_* API from a static library: a host linked with
// libgcc_s would otherwise mix both unwinders and terminate (#3893).
__attribute__((used)) static void *const scalanative_unwind_api =
    (void *)&_Unwind_GetIPInfo;

/* Land in the first handler without _Unwind_RaiseException's cleanup phase
 * (throwToFirstHandler). Not on ARM EHABI, whose personality steps frames
 * itself, nor with shadow stacks, which the cleanup phase pops frame by frame
 * (_LIBUNWIND_USE_CET/GCS), nor on NetBSD, where it was not tested.
 */
#if (defined(__unix__) || defined(__APPLE__)) && !defined(__arm__) &&          \
    !defined(__NetBSD__) && !(defined(__CET__) && defined(__SHSTK__)) &&       \
    !defined(__ARM_FEATURE_GCS_DEFAULT)
#define SCALANATIVE_THROW_TO_FIRST_HANDLER
#include "platform/posix/libunwind/libunwind.h"
// Exported by libunwind, declared in its private libunwind_ext.h
extern int unw_resume_with_frames_walked(unw_cursor_t *, unsigned);
#if defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#ifndef HWCAP2_MTE
#define HWCAP2_MTE (1 << 18)
#endif
#endif
#endif

#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
#include "delimcc_multishot.h"
#include <setjmp.h>
#endif

typedef void *Exception;
typedef void (*OnCatchHandler)(Exception);

/*
 * Continuation exception escape: when _Unwind_RaiseException returns
 * _URC_END_OF_STACK (no handler found in the resumed stack), we longjmp to
 * the resumer (in delimcc.c) instead of aborting. delimcc.c sets
 * scalanative_continuation_exception_handler before resume and clears it after
 * longjmp or normal return. Local try/catch inside the continuation body still
 * runs (unwinding finds them first); we only escape when no handler was found.
 */
typedef struct ExceptionWrapper {
    _Atomic(Exception) obj;
    // Not embedded in the Throwable: pooled, fallback overflow, or
    // HostException
    bool nativeAllocated;
    // Allocated as a HostException
    bool hostException;
    // In a block of acquirePooledWrapper
    bool pooled;
    atomic_bool inFlight;
    // Frame of the cleanup landing pad that may resume this raise
    _Atomic(void *) cleanupFrame;
    _Unwind_Exception unwindException;
} ExceptionWrapper;

// Recover the containing wrapper without assumptions about struct padding.
static inline ExceptionWrapper *
GetExceptionWrapper(_Unwind_Exception *unwindException) {
    char *base = (char *)unwindException;
    return (ExceptionWrapper *)(base -
                                offsetof(ExceptionWrapper, unwindException));
}

// Static GC-rooted fallback wrapper pool (zero malloc under OOM, zero UAF on
// thread exit, 64-byte cache-line isolated per slot). Registered once via
// GCHooks (`scalanative_GC_add_root_provider`, static zero-malloc table) so
// heap-allocated OOM/SOE Throwables remain rooted even if unwinding traverses
// an Unmanaged frame and enters a GC safepoint in enterLandingPad before
// catching. Pool membership is determined statically by address range (no
// mutable flag needed; `nativeAllocated` stays constant `false` in `.bss`).
#define FALLBACK_EXCEPTION_POOL_SIZE 64
typedef struct FallbackExceptionSlot {
    _Alignas(64) ExceptionWrapper wrapper;
} FallbackExceptionSlot;

static FallbackExceptionSlot
    fallbackExceptionPool[FALLBACK_EXCEPTION_POOL_SIZE];
// 0 = uninit, 1 = registering, 2 = registered
static atomic_int fallbackRootsState = 0;
static _Thread_local ExceptionWrapper *threadFallbackWrapper = NULL;

// Exact GC root slots for in-flight Scala exceptions across C unwinding
// (`_Unwind_RaiseException` / `throwToFirstHandler` / `_Unwind_Resume`) and
// across `scalanative_GC_set_mutator_thread_state(Managed)` in
// `enterLandingPad`. Under precise stack scanning (LLVM Statepoint StackMap),
// C `libunwind` frames carry no stack map, so neither the `Throwable` nor its
// embedded `BlobArray` `ExceptionWrapper` would otherwise be rooted during
// unwinding or landing-pad admission. Scanned by the same single static
// GCHooks root provider (zero extra provider slots, zero locks/allocs on the
// fast path, zero leaked slots on abandoned `finally` cleanups or thread exit).
#define INFLIGHT_STATIC_SLOTS 64
typedef struct InFlightExceptionSlot {
    _Alignas(64) _Atomic(void *) roots[2]; // [0]=Throwable, [1]=wrapper
    struct InFlightExceptionSlot *prev;    // thread-local intrusive stack link
    uintptr_t cleanupSp; // non-zero only while unwinding may bypass this slot
    atomic_bool inUse;
} InFlightExceptionSlot;
_Static_assert(sizeof(((InFlightExceptionSlot *)0)->roots) ==
                   2U * sizeof(void *),
               "InFlightExceptionSlot.roots must be two contiguous pointers");
_Static_assert(sizeof(InFlightExceptionSlot) == 64U,
               "InFlightExceptionSlot must occupy exactly one 64B cache line");

typedef struct InFlightExceptionBlock {
    InFlightExceptionSlot slots[INFLIGHT_STATIC_SLOTS];
    struct InFlightExceptionBlock *_Atomic next;
} InFlightExceptionBlock;

static InFlightExceptionSlot staticInFlightPool[INFLIGHT_STATIC_SLOTS];
static InFlightExceptionBlock *_Atomic firstInFlightBlock = NULL;
static pthread_mutex_t inFlightBlocksLock = PTHREAD_MUTEX_INITIALIZER;
static InFlightExceptionBlock *lastInFlightBlock = NULL;
static atomic_uint nextInFlightHint = 0;
static _Thread_local unsigned threadInFlightHint = INFLIGHT_STATIC_SLOTS;
static _Thread_local InFlightExceptionSlot *threadInFlightHead = NULL;

static inline bool isFallbackWrapper(const ExceptionWrapper *wrapper) {
    uintptr_t addr = (uintptr_t)wrapper;
    uintptr_t lo = (uintptr_t)&fallbackExceptionPool[0];
    uintptr_t hi =
        (uintptr_t)&fallbackExceptionPool[FALLBACK_EXCEPTION_POOL_SIZE];
    return addr >= lo && addr < hi;
}

static inline void fallbackSpinPause(void) {
#if defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#else
    atomic_signal_fence(memory_order_seq_cst);
#endif
}

/* Takes a wrapper whose inFlight flag is clear. Reads the flag first: an
 * exchange on a wrapper in flight would only make the threads throwing it take
 * its cache line from each other. */
static inline bool tryClaimWrapper(ExceptionWrapper *wrapper) {
    return !atomic_load_explicit(&wrapper->inFlight, memory_order_relaxed) &&
           !atomic_exchange_explicit(&wrapper->inFlight, true,
                                     memory_order_acquire);
}

// Invoked strictly during STW by `GCHooks_scanDynamicRoots` while all Managed
// mutators are quiesced at a safepoint.
static void scanFallbackExceptionRoots(void *data, GC_ScanRangeFn *scan,
                                       void *ctx) {
    (void)data;
    for (size_t i = 0; i < FALLBACK_EXCEPTION_POOL_SIZE; i++) {
        if (atomic_load_explicit(&fallbackExceptionPool[i].wrapper.obj,
                                 memory_order_acquire) != NULL) {
            scan(ctx, (void *)&fallbackExceptionPool[i].wrapper.obj,
                 (void *)(&fallbackExceptionPool[i].wrapper.obj + 1));
        }
    }
    for (size_t i = 0; i < INFLIGHT_STATIC_SLOTS; i++) {
        if (atomic_load_explicit(&staticInFlightPool[i].roots[0],
                                 memory_order_acquire) != NULL ||
            atomic_load_explicit(&staticInFlightPool[i].roots[1],
                                 memory_order_acquire) != NULL) {
            scan(ctx, (void *)&staticInFlightPool[i].roots[0],
                 (void *)(&staticInFlightPool[i].roots[2]));
        }
    }
    for (InFlightExceptionBlock *block =
             atomic_load_explicit(&firstInFlightBlock, memory_order_acquire);
         block != NULL;
         block = atomic_load_explicit(&block->next, memory_order_acquire)) {
        for (size_t i = 0; i < INFLIGHT_STATIC_SLOTS; i++) {
            if (atomic_load_explicit(&block->slots[i].roots[0],
                                     memory_order_acquire) != NULL ||
                atomic_load_explicit(&block->slots[i].roots[1],
                                     memory_order_acquire) != NULL) {
                scan(ctx, (void *)&block->slots[i].roots[0],
                     (void *)(&block->slots[i].roots[2]));
            }
        }
    }
}

static inline bool tryClaimInFlightSlot(InFlightExceptionSlot *slot) {
    return !atomic_load_explicit(&slot->inUse, memory_order_relaxed) &&
           !atomic_exchange_explicit(&slot->inUse, true, memory_order_acquire);
}

static InFlightExceptionSlot *
claimInFlightInBlocks(InFlightExceptionBlock *block) {
    for (; block != NULL;
         block = atomic_load_explicit(&block->next, memory_order_acquire)) {
        for (size_t i = 0; i < INFLIGHT_STATIC_SLOTS; i++) {
            if (tryClaimInFlightSlot(&block->slots[i])) {
                return &block->slots[i];
            }
        }
    }
    return NULL;
}

static InFlightExceptionSlot *tryAcquireInFlightSlotOnce(void) {
    unsigned hint = threadInFlightHint;
    if (hint >= INFLIGHT_STATIC_SLOTS) {
        hint = atomic_fetch_add_explicit(&nextInFlightHint, 1U,
                                         memory_order_relaxed) %
               INFLIGHT_STATIC_SLOTS;
        threadInFlightHint = hint;
    }
    if (tryClaimInFlightSlot(&staticInFlightPool[hint])) {
        return &staticInFlightPool[hint];
    }
    for (size_t i = 0; i < INFLIGHT_STATIC_SLOTS; i++) {
        if (tryClaimInFlightSlot(&staticInFlightPool[i])) {
            threadInFlightHint = (unsigned)i;
            return &staticInFlightPool[i];
        }
    }
    return claimInFlightInBlocks(
        atomic_load_explicit(&firstInFlightBlock, memory_order_acquire));
}

static InFlightExceptionSlot *addInFlightBlockLocked(void) {
    // Recheck both the static pool and existing overflow blocks under the lock
    // before allocating a new permanent overflow block.
    InFlightExceptionSlot *taken = tryAcquireInFlightSlotOnce();
    if (taken != NULL) {
        return taken;
    }
    InFlightExceptionBlock *block = NULL;
    if (posix_memalign((void **)&block, _Alignof(InFlightExceptionBlock),
                       sizeof(InFlightExceptionBlock)) != 0 ||
        block == NULL) {
        return NULL;
    }
    memset(block, 0, sizeof(InFlightExceptionBlock));
    taken = &block->slots[0];
    atomic_store_explicit(&taken->inUse, true, memory_order_relaxed);
    if (lastInFlightBlock == NULL) {
        atomic_store_explicit(&firstInFlightBlock, block, memory_order_release);
    } else {
        atomic_store_explicit(&lastInFlightBlock->next, block,
                              memory_order_release);
    }
    lastInFlightBlock = block;
    return taken;
}

static void ensureFallbackRootsRegistered(void);

static InFlightExceptionSlot *
pushInFlightExceptionRoot(Exception obj, void *wrapper, uintptr_t cleanupSp) {
    ensureFallbackRootsRegistered();
    InFlightExceptionSlot *slot = tryAcquireInFlightSlotOnce();
    // Never enter a GC safepoint (`scalanative_GC_yield`) before `roots[0]`
    // holds `obj`; under extreme >64-thread simultaneous unwind + OS ENOMEM,
    // use a bounded `sched_yield` retry and abort on unrecoverable OOM
    // (matching `addWrapperBlock`, avoiding both unrooted safepoints and
    // unbounded STW deadlocks).
    for (unsigned retry = 0U; slot == NULL && retry < 1024U; retry++) {
        pthread_mutex_lock(&inFlightBlocksLock);
        slot = addInFlightBlockLocked();
        pthread_mutex_unlock(&inFlightBlocksLock);
        if (slot != NULL) {
            break;
        }
        fallbackSpinPause();
        sched_yield();
        slot = tryAcquireInFlightSlotOnce();
    }
    if (slot == NULL) {
        fprintf(stderr, "%s Failed to allocate in-flight exception root slot\n",
                SN_FATAL_ERROR_PREFIX);
        abort();
    }
    slot->prev = threadInFlightHead;
    slot->cleanupSp = cleanupSp;
    atomic_store_explicit(&slot->roots[0], obj, memory_order_release);
    atomic_store_explicit(&slot->roots[1], wrapper, memory_order_release);
    threadInFlightHead = slot;
    return slot;
}

static inline void setInFlightWrapperRoot(InFlightExceptionSlot *slot,
                                          void *wrapper) {
    if (slot != NULL) {
        atomic_store_explicit(&slot->roots[1], wrapper, memory_order_release);
    }
}

static inline void popSpecificInFlightSlot(InFlightExceptionSlot *slot) {
    if (slot == NULL) {
        return;
    }
    InFlightExceptionSlot **link = &threadInFlightHead;
    while (*link != NULL && *link != slot) {
        link = &(*link)->prev;
    }
    if (*link == slot) {
        *link = slot->prev;
    }
    slot->prev = NULL;
    slot->cleanupSp = 0U;
    atomic_store_explicit(&slot->roots[0], NULL, memory_order_release);
    atomic_store_explicit(&slot->roots[1], NULL, memory_order_release);
    atomic_store_explicit(&slot->inUse, false, memory_order_release);
}

// Reclaim any bypassed `cleanupSp != 0` slots whose C frame was strictly deeper
// on this downward-growing stack than `curSp` (e.g., an escaping exception or
// `longjmp` unwound past an outer `Exception_cleanup` or
// `acquireExceptionWrapper`). Bound the distance by 64 MiB so frames on an
// unrelated continuation stack are never falsely reclaimed.
static void reclaimBypassedInFlightSlots(uintptr_t curSp) {
    const uintptr_t maxSameStackDelta = (uintptr_t)64U << 20;
    while (threadInFlightHead != NULL) {
        InFlightExceptionSlot *top = threadInFlightHead;
        if (top->cleanupSp != 0U && top->cleanupSp <= curSp &&
            (curSp - top->cleanupSp) < maxSameStackDelta) {
            popSpecificInFlightSlot(top);
        } else {
            break;
        }
    }
}

static inline InFlightExceptionSlot *
findMatchingTopInFlightSlot(const void *wrapper) {
    InFlightExceptionSlot *top = threadInFlightHead;
    if (top != NULL &&
        atomic_load_explicit(&top->roots[1], memory_order_relaxed) == wrapper) {
        return top;
    }
    return NULL;
}

/* Prefer the GC-scanned `InFlightExceptionSlot` handle whenever one owns
 * `wrapper`: an embedded `ExceptionWrapper` resides inside a raw `BlobArray`
 * whose interior bytes are not rewritten if a moving GC relocates the owning
 * `Throwable` independently (e.g. during `Managed` admission). */
static inline Exception
loadInFlightExceptionObj(const ExceptionWrapper *wrapper,
                         const InFlightExceptionSlot *slot) {
    if (slot != NULL) {
        Exception rooted =
            atomic_load_explicit(&slot->roots[0], memory_order_acquire);
        if (rooted != NULL) {
            return rooted;
        }
    }
    return atomic_load_explicit(&wrapper->obj, memory_order_acquire);
}

static void ensureFallbackRootsRegistered(void) {
    int st = atomic_load_explicit(&fallbackRootsState, memory_order_acquire);
    if (st == 2)
        return;
    int expected = 0;
    if (atomic_compare_exchange_strong_explicit(&fallbackRootsState, &expected,
                                                1, memory_order_acq_rel,
                                                memory_order_acquire)) {
        if (!scalanative_GC_add_root_provider(scanFallbackExceptionRoots,
                                              NULL)) {
            fprintf(stderr, "%s Failed to register exception fallback roots\n",
                    SN_FATAL_ERROR_PREFIX);
            abort();
        }
        atomic_store_explicit(&fallbackRootsState, 2, memory_order_release);
        return;
    }
    while (atomic_load_explicit(&fallbackRootsState, memory_order_acquire) !=
           2) {
        // The CAS winner only runs `scalanative_GC_add_root_provider` (a
        // brief spinlock write with no safepoints or allocations), so busy-
        // pausing avoids entering a GC safepoint before `roots[0]` is stored.
        fallbackSpinPause();
    }
}

static ExceptionWrapper *acquireFallbackWrapper(Exception obj) {
    ensureFallbackRootsRegistered();
    ExceptionWrapper *hint = threadFallbackWrapper;
    if (hint != NULL && tryClaimWrapper(hint)) {
        atomic_store_explicit(&hint->cleanupFrame, NULL, memory_order_relaxed);
        atomic_store_explicit(&hint->obj, obj, memory_order_release);
        return hint;
    }
    for (size_t i = 0; i < FALLBACK_EXCEPTION_POOL_SIZE; i++) {
        ExceptionWrapper *slot = &fallbackExceptionPool[i].wrapper;
        if (tryClaimWrapper(slot)) {
            atomic_store_explicit(&slot->cleanupFrame, NULL,
                                  memory_order_relaxed);
            atomic_store_explicit(&slot->obj, obj, memory_order_release);
            threadFallbackWrapper = slot;
            return slot;
        }
    }
    return NULL;
}

/* Wrappers for a Throwable thrown while its embedded one is in flight, as a
 * shared singleton thrown by several threads at once. They live in blocks that
 * are never freed and that a GC root provider scans: rooting a wrapper per
 * throw would take the lock of the GC roots, which serializes such throws. A
 * slot is taken through its inFlight flag. Each thread starts from a slot of
 * its own in the first block, padded to a cache line, so threads rarely share
 * one. When all are taken, a block is added. */
#define POOLED_WRAPPERS 64
typedef struct PooledWrapper {
    _Alignas(128) ExceptionWrapper wrapper;
} PooledWrapper;
typedef struct WrapperBlock {
    PooledWrapper slots[POOLED_WRAPPERS];
    struct WrapperBlock *_Atomic next;
} WrapperBlock;
static WrapperBlock *_Atomic firstWrapperBlock = NULL;
// Guards adding a block; lastWrapperBlock is only read under it
static pthread_mutex_t wrapperBlocksLock = PTHREAD_MUTEX_INITIALIZER;
static WrapperBlock *lastWrapperBlock = NULL;
static atomic_uint nextPooledWrapper = 0;
// The slot of the first block this thread starts from, POOLED_WRAPPERS if not
// chosen yet
static _Thread_local unsigned pooledWrapperHint = POOLED_WRAPPERS;

static void scanPooledWrappers(void *data, GC_ScanRangeFn *scan, void *ctx) {
    (void)data;
    for (WrapperBlock *block =
             atomic_load_explicit(&firstWrapperBlock, memory_order_acquire);
         block != NULL;
         block = atomic_load_explicit(&block->next, memory_order_acquire))
        for (unsigned i = 0; i < POOLED_WRAPPERS; i++) {
            if (atomic_load_explicit(&block->slots[i].wrapper.obj,
                                     memory_order_acquire) != NULL) {
                scan(ctx, (void *)&block->slots[i].wrapper.obj,
                     (void *)(&block->slots[i].wrapper.obj + 1));
            }
        }
}

// Takes a free slot of `block` or of the blocks after it, NULL if none
static ExceptionWrapper *claimInBlocks(WrapperBlock *block) {
    for (; block != NULL;
         block = atomic_load_explicit(&block->next, memory_order_acquire))
        for (unsigned i = 0; i < POOLED_WRAPPERS; i++)
            if (tryClaimWrapper(&block->slots[i].wrapper))
                return &block->slots[i].wrapper;
    return NULL;
}

/* Takes a slot freed or added since the caller found none, else adds a block
 * and takes its first slot. */
static ExceptionWrapper *addWrapperBlock(void) {
    pthread_mutex_lock(&wrapperBlocksLock);
    ExceptionWrapper *taken = claimInBlocks(
        atomic_load_explicit(&firstWrapperBlock, memory_order_acquire));
    if (taken != NULL) {
        pthread_mutex_unlock(&wrapperBlocksLock);
        return taken;
    }
    WrapperBlock *block = NULL;
    if (posix_memalign((void **)&block, _Alignof(WrapperBlock),
                       sizeof(WrapperBlock)) != 0 ||
        (lastWrapperBlock == NULL &&
         !scalanative_GC_add_root_provider(scanPooledWrappers, NULL))) {
        fprintf(stderr, "%s Failed to allocate exception wrappers\n",
                SN_FATAL_ERROR_PREFIX);
        abort();
    }
    memset(block, 0, sizeof(WrapperBlock));
    for (unsigned i = 0; i < POOLED_WRAPPERS; i++) {
        block->slots[i].wrapper.nativeAllocated = true;
        block->slots[i].wrapper.pooled = true;
    }
    taken = &block->slots[0].wrapper;
    atomic_store_explicit(&taken->inFlight, true, memory_order_relaxed);
    if (lastWrapperBlock == NULL)
        atomic_store(&firstWrapperBlock, block);
    else
        atomic_store(&lastWrapperBlock->next, block);
    lastWrapperBlock = block;
    pthread_mutex_unlock(&wrapperBlocksLock);
    return taken;
}

static ExceptionWrapper *acquirePooledWrapper(void) {
    WrapperBlock *block =
        atomic_load_explicit(&firstWrapperBlock, memory_order_acquire);
    if (block == NULL)
        return addWrapperBlock();
    unsigned hint = pooledWrapperHint;
    if (hint == POOLED_WRAPPERS)
        hint = atomic_fetch_add_explicit(&nextPooledWrapper, 1,
                                         memory_order_relaxed) %
               POOLED_WRAPPERS;
    for (unsigned i = 0; i < POOLED_WRAPPERS; i++) {
        unsigned slot = (hint + i) % POOLED_WRAPPERS;
        ExceptionWrapper *wrapper = &block->slots[slot].wrapper;
        if (tryClaimWrapper(wrapper)) {
            pooledWrapperHint = slot;
            return wrapper;
        }
    }
    ExceptionWrapper *wrapper =
        claimInBlocks(atomic_load_explicit(&block->next, memory_order_acquire));
    return wrapper != NULL ? wrapper : addWrapperBlock();
}

/* An exception thrown into host code by scalanative_leave_managed_and_throw.
 * Each thread keeps those in flight or handled by a host catch block, the
 * innermost first, for scalanative_current_exception. One is released when
 * the host catch block ends, through its exception_cleanup, or when Scala
 * code catches it again, on the thread that raised it. */
typedef struct HostException {
    ExceptionWrapper wrapper; // First, shares the address of the HostException
    struct HostException *next;
} HostException;

static _Thread_local HostException *hostExceptions = NULL;

static void unlinkHostException(HostException *exception) {
    for (HostException **link = &hostExceptions; *link != NULL;
         link = &(*link)->next) {
        if (*link == exception) {
            *link = exception->next;
            return;
        }
    }
}

// Part of the public API (exceptions.h), exported by its declaration
void *scalanative_current_exception(void) {
    return hostExceptions != NULL
               ? atomic_load_explicit(&hostExceptions->wrapper.obj,
                                      memory_order_relaxed)
               : NULL;
}

#if defined(SCALANATIVE_HELIX_POST_OPT_SP) || defined(SCALANATIVE_PRECISE_STACK)
#define SCALANATIVE_HELIX_TOKEN_LP 1
#endif

#if defined(SCALANATIVE_HELIX_TOKEN_LP)
static void releaseExceptionWrapper(ExceptionWrapper *wrapper);

/* The landing pad holds the exception from here on, with no safepoint in
 * between. It does not run enterLandingPad, so its root slot ends here too,
 * and those of throws that ended early below the frame of the handler. */
__attribute__((always_inline)) static inline void
endInFlight(ExceptionWrapper *wrapper) {
    if (wrapper != NULL) {
        InFlightExceptionSlot *slot = findMatchingTopInFlightSlot(wrapper);
        if (slot != NULL)
            popSpecificInFlightSlot(slot);
        releaseExceptionWrapper(wrapper);
    }
    reclaimBypassedInFlightSlots((uintptr_t)__builtin_frame_address(0));
}

#if defined(SCALANATIVE_GC_HELIX)
// Store the in-flight exception in HelixMutatorThread so it is scanned with
// living mutator threads and never leaks a dangling TLS custom root on exit.
extern void HelixMutator_SetCurrentException(void *obj, void *wrapper);
extern void *HelixMutator_TakeCurrentException(void **outWrapper);

void scalanative_helix_set_current_exception(Exception obj,
                                             ExceptionWrapper *wrapper) {
    HelixMutator_SetCurrentException((void *)obj, (void *)wrapper);
}

SN_EH_NOINLINE Exception scalanative_take_current_exception(void) {
    uintptr_t callerSp = SN_HELIX_CALLER_SP();
    void *rawWrapper = NULL;
    Exception obj = (Exception)HelixMutator_TakeCurrentException(&rawWrapper);
    endInFlight((ExceptionWrapper *)rawWrapper);
    scalanative_helix_prune_stack_roots_below(callerSp);
    return obj;
}
#else
// Non-Helix precise-stack builds (Commix/Immix) also emit token landing pads
// that call scalanative_take_current_exception(). Use plain TLS slots here:
// fallback/pooled/native wrappers are GC-rooted during unwinding, and once
// unwinding transfers to excpad (popping scalanative_throw's frame), safety
// relies on having no safepoint between excpad and
// scalanative_take_current_exception() (and Commix/Immix being non-relocating).
static _Thread_local Exception tlsCurrentExceptionObj = NULL;
static _Thread_local ExceptionWrapper *tlsCurrentExceptionWrapper = NULL;

void scalanative_helix_set_current_exception(Exception obj,
                                             ExceptionWrapper *wrapper) {
    tlsCurrentExceptionObj = obj;
    tlsCurrentExceptionWrapper = wrapper;
}

Exception scalanative_take_current_exception(void) {
    Exception obj = tlsCurrentExceptionObj;
    ExceptionWrapper *wrapper = tlsCurrentExceptionWrapper;
    tlsCurrentExceptionObj = NULL;
    tlsCurrentExceptionWrapper = NULL;
    endInFlight(wrapper);
    return obj;
}
#endif
#endif

extern OnCatchHandler scalanative_Throwable_onCatchHandler(Exception exception);
extern char *scalanative_Throwable_describe(Exception exception,
                                            int withStackTrace);
// Start of the byte array a Throwable reserves for its wrapper, or NULL
extern void *scalanative_Throwable_exceptionWrapper(Exception exception);

/* The array data may be aligned to only 8 bytes (4 on 32-bit targets),
 * depending on the object header, less than _Unwind_Exception requires:
 * reserve room to align the wrapper within it. */
size_t scalanative_Throwable_sizeOfExceptionWrapper() {
    return sizeof(ExceptionWrapper) + _Alignof(ExceptionWrapper) - 1;
}

static inline ExceptionWrapper *embeddedExceptionWrapper(Exception obj) {
    uintptr_t storage = (uintptr_t)scalanative_Throwable_exceptionWrapper(obj);
    if (storage == 0)
        return NULL;
    uintptr_t mask = _Alignof(ExceptionWrapper) - 1;
    return (ExceptionWrapper *)((storage + mask) & ~mask);
}

static void Exception_cleanup(Exception *self) {
    OnCatchHandler handler = scalanative_Throwable_onCatchHandler(self);
    if (handler)
        handler(self);
}

static void releaseExceptionWrapper(ExceptionWrapper *wrapper) {
    if (wrapper->pooled) {
        // Scanned for good: do not keep the exception reachable
        atomic_store_explicit(&wrapper->obj, NULL, memory_order_release);
        atomic_store_explicit(&wrapper->cleanupFrame, NULL,
                              memory_order_relaxed);
        atomic_store_explicit(&wrapper->inFlight, false, memory_order_release);
    } else if (wrapper->hostException) {
        unlinkHostException((HostException *)wrapper);
        scalanative_GC_remove_roots((void *)&wrapper->obj,
                                    (void *)(&wrapper->obj + 1));
        free(wrapper);
    } else if (wrapper->nativeAllocated) {
        // Overflow native wrapper allocated when static fallbackExceptionPool
        // was full under wrapper == NULL (OOM/SOE): unroot and free.
        scalanative_GC_remove_roots((void *)&wrapper->obj,
                                    (void *)(&wrapper->obj + 1));
        free(wrapper);
    } else {
        // Clear conservative back-reference before releasing the inFlight
        // embedded or fallback-pool wrapper so caught Throwables do not stay
        // conservatively pinned or rooted by their wrapper.
        atomic_store_explicit(&wrapper->obj, NULL, memory_order_release);
        atomic_store_explicit(&wrapper->cleanupFrame, NULL,
                              memory_order_relaxed);
        atomic_store_explicit(&wrapper->inFlight, false, memory_order_release);
    }
}

// Cleanup function for the exception
void generic_exception_cleanup(_Unwind_Reason_Code code,
                               _Unwind_Exception *exception) {
    (void)code;
    ExceptionWrapper *exceptionWrapper = GetExceptionWrapper(exception);
    bool nativeAllocated = exceptionWrapper->nativeAllocated;
    InFlightExceptionSlot *slot = findMatchingTopInFlightSlot(exceptionWrapper);
    Exception obj = loadInFlightExceptionObj(exceptionWrapper, slot);
    // Clear `roots[1]` BEFORE releasing/freeing `exceptionWrapper` so GC never
    // observes a freed or recycled wrapper address.
    if (slot != NULL) {
        setInFlightWrapperRoot(slot, NULL);
        slot->cleanupSp = (uintptr_t)__builtin_frame_address(0);
    }
    releaseExceptionWrapper(exceptionWrapper);
    if (!nativeAllocated)
        Exception_cleanup(obj);
    if (slot != NULL) {
        popSpecificInFlightSlot(slot);
    }
    reclaimBypassedInFlightSlots((uintptr_t)__builtin_frame_address(0));
}

/* Runs right before control passes to a landing pad of Scala code. A token
 * landing pad does not get the unwind header. It takes the exception from the
 * thread, so the thread has to hold the one that lands here: an exception that
 * left a callback was taken by the wrapper of the callback, and is held by its
 * HostException since.
 * It may also cross a blocking extern call, whose return would have made the
 * thread managed again. Admission can wait for a collection that moves objects,
 * so it has to happen while the frame of the handler is still suspended at its
 * call: once the landing pad runs, no stack map describes its roots. */
static inline void prepareLandingPad(_Unwind_Exception *unwindException,
                                     uintptr_t landingPadSp) {
#if defined(SCALANATIVE_HELIX_TOKEN_LP)
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
#if defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_prune_stack_roots_below(landingPadSp);
#else
    (void)landingPadSp;
#endif
    ExceptionWrapper *wrapper = GetExceptionWrapper(unwindException);
    InFlightExceptionSlot *slot = findMatchingTopInFlightSlot(wrapper);
    scalanative_helix_set_current_exception(
        loadInFlightExceptionObj(wrapper, slot), wrapper);
#elif defined(SCALANATIVE_GC_HELIX)
    (void)unwindException;
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    scalanative_helix_prune_stack_roots_below(landingPadSp);
#else
    (void)unwindException;
    (void)landingPadSp;
#endif
}

static _Unwind_Reason_Code set_landing_pad(_Unwind_Context *context,
                                           _Unwind_Exception *unwindException,
                                           uintptr_t landing_pad,
                                           uint8_t type_index) {
    int r0 = __builtin_eh_return_data_regno(0);
    int r1 = __builtin_eh_return_data_regno(1);
#if defined(__arm__) && !defined(__USING_SJLJ_EXCEPTIONS__) &&                 \
    !defined(__ARM_DWARF_EH__)
    uintptr_t landingPadSp = (uintptr_t)_Unwind_GetGR(context, 13);
#else
    uintptr_t landingPadSp = (uintptr_t)_Unwind_GetCFA(context);
#endif

    prepareLandingPad(unwindException, landingPadSp);
    _Unwind_SetGR(context, r0, (uintptr_t)(unwindException));
    _Unwind_SetGR(context, r1, (uintptr_t)(type_index));

    _Unwind_SetIP(context, landing_pad);

    return _URC_INSTALL_CONTEXT;
}

// Catches all exceptions
static _Unwind_Reason_Code personality_impl(_Unwind_Action actions,
                                            _Unwind_Exception *unwindException,
                                            _Unwind_Context *context) {
    CallSite callSite;
    findCallSite((LSDA_ptr)_Unwind_GetLanguageSpecificData(context),
                 _Unwind_GetRegionStart(context), _Unwind_GetIP(context),
                 &callSite);
    if (callSite.landingPad == 0)
        return _URC_CONTINUE_UNWIND;
    // A forced unwind runs only cleanups
    if (callSite.handlerType != 0 && !(actions & _UA_FORCE_UNWIND)) {
        if (actions & _UA_SEARCH_PHASE)
            return _URC_HANDLER_FOUND;
        if (actions & _UA_CLEANUP_PHASE)
            return set_landing_pad(context, unwindException,
                                   callSite.landingPad, callSite.handlerType);
    }
    if (callSite.hasCleanup && (actions & _UA_CLEANUP_PHASE))
        return set_landing_pad(context, unwindException, callSite.landingPad,
                               0);
    return _URC_CONTINUE_UNWIND;
}

#if defined(__arm__) && !defined(__USING_SJLJ_EXCEPTIONS__) &&                 \
    !defined(__ARM_DWARF_EH__)
// ARM EHABI (IHI 0038): the personality unwinds frames itself
static _Unwind_Reason_Code continue_unwind(_Unwind_Exception *unwindException,
                                           _Unwind_Context *context) {
    if (__gnu_unwind_frame(unwindException, context) != _URC_OK)
        return _URC_FAILURE;
    return _URC_CONTINUE_UNWIND;
}

_Unwind_Reason_Code scalanative_personality(_Unwind_State state,
                                            _Unwind_Exception *unwindException,
                                            _Unwind_Context *context) {
    enum { IP = 12, SP = 13 };
    _Unwind_SetGR(context, IP, (uintptr_t)unwindException);

    _Unwind_Action actions;
    switch (state & _US_ACTION_MASK) {
    case _US_VIRTUAL_UNWIND_FRAME:
        actions = _UA_SEARCH_PHASE;
        break;
    case _US_UNWIND_FRAME_STARTING:
        actions = _UA_CLEANUP_PHASE;
        if (!(state & _US_FORCE_UNWIND) &&
            unwindException->barrier_cache.sp == _Unwind_GetGR(context, SP))
            actions |= _UA_HANDLER_FRAME;
        break;
    case _US_UNWIND_FRAME_RESUME:
        return continue_unwind(unwindException, context);
    default:
        return _URC_FAILURE;
    }

    _Unwind_Reason_Code code =
        personality_impl(actions, unwindException, context);
    switch (code) {
    case _URC_HANDLER_FOUND:
        unwindException->barrier_cache.sp = _Unwind_GetGR(context, SP);
        return code;
    case _URC_CONTINUE_UNWIND:
        return continue_unwind(unwindException, context);
    default:
        return code;
    }
}
#else
_Unwind_Reason_Code scalanative_personality(int version, _Unwind_Action actions,
                                            uint64_t exception_class,
                                            _Unwind_Exception *unwindException,
                                            _Unwind_Context *context) {
    return personality_impl(actions, unwindException, context);
}
#endif

// A Throwable can be thrown concurrently (e.g. shared ControlThrowable), only
// one throw at a time may use its embedded unwind header.
static ExceptionWrapper *acquireExceptionWrapper(Exception obj) {
    ExceptionWrapper *wrapper = embeddedExceptionWrapper(obj);
    if (wrapper == NULL) {
        ExceptionWrapper *fallback = acquireFallbackWrapper(obj);
        if (fallback != NULL)
            return fallback;
        // All static fallback pool slots are simultaneously in flight: prefer
        // a native wrapper to avoid waiting on another active raise, spinning
        // with a GC safepoint yield only if native calloc also fails under
        // total OOM.
        ExceptionWrapper *nestedWrapper = calloc(1, sizeof(ExceptionWrapper));
        if (nestedWrapper != NULL) {
            nestedWrapper->nativeAllocated = true;
            atomic_store_explicit(&nestedWrapper->obj, obj,
                                  memory_order_release);
            scalanative_GC_add_roots((void *)&nestedWrapper->obj,
                                     (void *)(&nestedWrapper->obj + 1));
            return nestedWrapper;
        }
        // Under total OS OOM when all 64 static slots are simultaneously in
        // flight and calloc fails, never hijack an owned slot out from under
        // another thread's active unwind: yield at GC safepoints (preventing
        // STW deadlock while in-flight threads reach enterLandingPad) and wait
        // for any slot to be released (`releaseExceptionWrapper` never
        // allocates, guaranteeing progress; caller's `keepAlive` pins `obj`).
        for (;;) {
            scalanative_GC_yield();
            fallbackSpinPause();
            fallback = acquireFallbackWrapper(obj);
            if (fallback != NULL)
                return fallback;
        }
    }
    if (tryClaimWrapper(wrapper)) {
        atomic_store_explicit(&wrapper->cleanupFrame, NULL,
                              memory_order_relaxed);
        return wrapper;
    }
    ExceptionWrapper *pooled = acquirePooledWrapper();
    atomic_store_explicit(&pooled->cleanupFrame, NULL, memory_order_relaxed);
    return pooled;
}

/* Releases the wrapper only if the raise ends here. */
static inline Exception enterLandingPad(_Unwind_Exception *unwindException,
                                        bool release, uintptr_t callerSp) {
    /* An exception can return from a blocking native call, bypassing its
     * normal managed-state restoration. Admit before invoking Scala hooks. */
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
#if defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_prune_stack_roots_below(callerSp);
#else
    (void)callerSp;
#endif
    ExceptionWrapper *exceptionWrapper = GetExceptionWrapper(unwindException);
    InFlightExceptionSlot *slot = findMatchingTopInFlightSlot(exceptionWrapper);
    Exception exception = loadInFlightExceptionObj(exceptionWrapper, slot);
    // Clear `roots[1]` BEFORE releasing/freeing `exceptionWrapper`, and anchor
    // `cleanupSp` across `Exception_cleanup` so an escaping throw from
    // `onCatchHandler` is reclaimed cleanly at the outer landing pad.
    if (slot != NULL) {
        setInFlightWrapperRoot(slot, NULL);
        slot->cleanupSp = (uintptr_t)__builtin_frame_address(0);
    }
    if (release)
        releaseExceptionWrapper(exceptionWrapper);
    Exception_cleanup(exception);
    if (slot != NULL) {
        popSpecificInFlightSlot(slot);
    }
    reclaimBypassedInFlightSlots((uintptr_t)__builtin_frame_address(0));
    return exception;
}

SN_EH_NOINLINE Exception scalanative_catch(_Unwind_Exception *unwindException) {
    uintptr_t callerSp = SN_HELIX_CALLER_SP();
    return enterLandingPad(unwindException, true, callerSp);
}

/* Reports a Scala exception no handler was found for, with its stack trace,
 * on stderr (#3595). The caller keeps obj reachable and aborts afterwards.
 * describe must run in managed state: enterManaged re-enters it for an
 * exception that left managed code but was not caught by the host. */
static void reportUnhandledException(Exception obj, bool enterManaged,
                                     _Unwind_Reason_Code code) {
    char *trace = enterManaged ? scalanative_exception_describe(obj, 1)
                               : scalanative_Throwable_describe(obj, 1);

    fflush(stdout);
    if (code == _URC_END_OF_STACK)
        fprintf(stderr,
                SN_FATAL_ERROR_MSG("Failed to throw exception, not found a "
                                   "valid catch handler for exception when "
                                   "unwinding execution stack.\n"));
    else
        fprintf(stderr,
                SN_FATAL_ERROR_MSG("Unhandled exception: "
                                   "_Unwind_RaiseException returned %d\n"),
                code);
    fprintf(stderr, "%s\n",
            trace ? trace : "Scala exception (description unavailable)");
    fflush(stderr);
    free(trace);
}

static _Unwind_Reason_Code
unhandledAtEndOfStack(int version, _Unwind_Action actions,
                      _Unwind_Exception_Class exceptionClass,
                      _Unwind_Exception *unwindException,
                      struct _Unwind_Context *context, void *parameter);
__attribute__((noreturn)) static void
unhandledException(ExceptionWrapper *exceptionWrapper);

/* The automatic wrapper has already caught this exception while managed.
 * Its native host may retain the foreign exception through further collections.
 * No Scala hook may execute after ownership has been relinquished. The one
 * exception is the fatal path: when no host frame catches it, ownership never
 * passed to the host, and the process aborts after describing it. */
__attribute__((noreturn)) void
scalanative_leave_managed_and_throw(scalanative_thread_scope_t scope,
                                    Exception obj) {
    HostException *hostException = calloc(1, sizeof(HostException));
    ExceptionWrapper *wrapper =
        hostException != NULL ? &hostException->wrapper : NULL;
    if (wrapper != NULL)
        atomic_store_explicit(&wrapper->obj, obj, memory_order_relaxed);
    if (wrapper == NULL ||
        !scalanative_externalGC_addRoots((void *)&wrapper->obj,
                                         (void *)(&wrapper->obj + 1))) {
        fprintf(stderr, "Scala Native external thread: exception root "
                        "allocation failure\n");
        abort();
    }
    wrapper->nativeAllocated = true;
    wrapper->hostException = true;
    wrapper->unwindException.exception_cleanup = generic_exception_cleanup;
    hostException->next = hostExceptions;
    hostExceptions = hostException;
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_on_stack_switch();
#endif
    scalanative_leave_managed(scope);
    _Unwind_Reason_Code code =
        _Unwind_RaiseException(&wrapper->unwindException);
#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
    if (code == _URC_END_OF_STACK &&
        scalanative_continuation_has_escape_target()) {
        _Unwind_ForcedUnwind(&wrapper->unwindException, unhandledAtEndOfStack,
                             NULL);
        unhandledException(wrapper);
    }
#endif
    // No host frame caught it, the wrapper still roots obj
    reportUnhandledException(
        atomic_load_explicit(&wrapper->obj, memory_order_acquire), true, code);
    abort();
}

#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
/* Escapes to the resumer of a continuation or to its boundary. Returns only if
 * there is no escape target, true if it released the wrapper. */
static bool escapeToContinuation(ExceptionWrapper *exceptionWrapper) {
    ContinuationExceptionHandler ceh =
        scalanative_continuation_exception_handler();
    bool hasResumer = ceh.env != NULL && ceh.exception_slot != NULL;
    if (!hasResumer && !scalanative_continuation_has_boundary_escape()) {
        return false;
    }
    /* Re-enter Managed BEFORE reading the handle or releasing the in-flight /
     * external root so an STW moving collection observed during admission
     * relocates the live root slot first. */
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    InFlightExceptionSlot *slot = findMatchingTopInFlightSlot(exceptionWrapper);
    Exception obj = loadInFlightExceptionObj(exceptionWrapper, slot);
    if (hasResumer) {
        jmp_buf *env = ceh.env;
        *ceh.exception_slot = obj;
        scalanative_continuation_exception_handler_clear();
        // Pop slot BEFORE releasing/freeing wrapper and before longjmp.
        if (slot != NULL) {
            popSpecificInFlightSlot(slot);
        }
        reclaimBypassedInFlightSlots((uintptr_t)env);
        releaseExceptionWrapper(exceptionWrapper);
#if defined(SCALANATIVE_GC_HELIX)
        scalanative_helix_prune_stack_roots_below((uintptr_t)env);
#endif
        // Do not run exception cleanup; we're transferring to the resumer.
        SN_CONTINUATION_LONGJMP(*env, 1);
        __builtin_unreachable();
    }
    // `scalanative_continuation_has_boundary_escape()` confirmed a valid
    // boundary handler, so `scalanative_continuation_exception_escape(obj)`
    // allocates `Failure(obj)` in Scala and jumps via `_lh_longjmp`. Release
    // both `slot` and `exceptionWrapper` (including `HostException`) so no root
    // or TLS node leaks across the boundary jump.
    if (slot != NULL) {
        popSpecificInFlightSlot(slot);
    }
    releaseExceptionWrapper(exceptionWrapper);
    if (scalanative_continuation_exception_escape(obj)) {
        __builtin_unreachable();
    }
    return true;
}
#endif

/* Escapes to a continuation, if there is one, or aborts. */
__attribute__((noreturn)) static void
unhandledException(ExceptionWrapper *exceptionWrapper) {
    bool hostException = exceptionWrapper->hostException;
    bool nativeAllocated = exceptionWrapper->nativeAllocated;
    bool released = false;
#if defined(SCALANATIVE_HELIX_TOKEN_LP)
    // Clear before escapeToContinuation releases/longjmps or cleanup runs so
    // no stale object pointer or freed ExceptionWrapper * lingers in TLS.
    scalanative_helix_set_current_exception(NULL, NULL);
#endif
#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
    released = escapeToContinuation(exceptionWrapper);
#endif
    InFlightExceptionSlot *slot = findMatchingTopInFlightSlot(exceptionWrapper);
    Exception obj = loadInFlightExceptionObj(exceptionWrapper, slot);
    if (hostException) {
        reportUnhandledException(obj, !released, _URC_END_OF_STACK);
        abort();
    }
    // A released wrapper may already belong to another throw or be freed.
    if (!released) {
        generic_exception_cleanup(_URC_END_OF_STACK,
                                  &exceptionWrapper->unwindException);
    } else if (!nativeAllocated) {
        Exception_cleanup(obj);
    }
    // Thrown from Scala code, still in managed state (`obj` remains rooted
    // through `reportUnhandledException` until process abort).
    reportUnhandledException(obj, false, _URC_END_OF_STACK);
    reclaimBypassedInFlightSlots((uintptr_t)__builtin_frame_address(0));
    abort();
}

/* Forced unwind stop function: gives up on the exception once all cleanup
 * pads ran. */
static _Unwind_Reason_Code
unhandledAtEndOfStack(int version, _Unwind_Action actions,
                      _Unwind_Exception_Class exceptionClass,
                      _Unwind_Exception *unwindException,
                      struct _Unwind_Context *context, void *parameter) {
    if (actions & _UA_END_OF_STACK)
        unhandledException(GetExceptionWrapper(unwindException));
    return _URC_NO_REASON;
}

#ifdef SCALANATIVE_THROW_TO_FIRST_HANDLER
/* Search up to the first frame with a personality: if it is ours and
 * catches, land there now, as the cleanup phase would only step the same
 * frames again. Otherwise return for _Unwind_RaiseException to unwind. */
__attribute__((noinline)) static void
throwToFirstHandler(_Unwind_Exception *unwindException) {
#if defined(__aarch64__) && defined(__linux__)
    // With MTE the cleanup phase untags the stack of the frames it leaves
    static atomic_int hasMTEcache = -1;
    int hasMTE = atomic_load_explicit(&hasMTEcache, memory_order_relaxed);
    if (hasMTE < 0) {
        hasMTE = (getauxval(AT_HWCAP2) & HWCAP2_MTE) != 0;
        atomic_store_explicit(&hasMTEcache, hasMTE, memory_order_relaxed);
    }
    if (hasMTE)
        return;
#endif
    unw_context_t context;
    unw_cursor_t cursor;
    if (unw_getcontext(&context) != UNW_ESUCCESS ||
        unw_init_local(&cursor, &context) != UNW_ESUCCESS)
        return;
    // Frames that will not return: this one and its callers below the handler
    unsigned walkedFrames = 0;
    while (unw_step(&cursor) > 0) {
        ++walkedFrames;
        unw_proc_info_t info;
        if (unw_get_proc_info(&cursor, &info) != UNW_ESUCCESS)
            return;
        if (info.handler == 0)
            continue;
        if (info.handler != (unw_word_t)&scalanative_personality)
            return;
        unw_word_t ip;
        if (unw_get_reg(&cursor, UNW_REG_IP, &ip) != UNW_ESUCCESS)
            return;
        CallSite callSite;
        findCallSite((LSDA_ptr)info.lsda, info.start_ip, ip, &callSite);
        if (callSite.landingPad == 0)
            continue;
        if (callSite.handlerType == 0)
            return;
        unw_word_t sp = 0;
        if (unw_get_reg(&cursor, UNW_REG_SP, &sp) != UNW_ESUCCESS)
            return;
        unwindException->private_1 = 0;
        unwindException->private_2 = sp;
        // Only unw_* here: a host's unwinder may provide the _Unwind_* API
        unw_set_reg(&cursor, __builtin_eh_return_data_regno(0),
                    (unw_word_t)unwindException);
        unw_set_reg(&cursor, __builtin_eh_return_data_regno(1),
                    callSite.handlerType);
        unw_set_reg(&cursor, UNW_REG_IP, callSite.landingPad);
        prepareLandingPad(unwindException, (uintptr_t)sp);
        unw_resume_with_frames_walked(&cursor, walkedFrames);
        return;
    }
}
#endif

__attribute__((noreturn)) void scalanative_throw(Exception obj) {
    volatile Exception keepAlive = obj;
    (void)keepAlive;
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_on_stack_switch();
#endif
#if defined(SCALANATIVE_HELIX_TOKEN_LP)
    // Getting the wrapper runs Scala code, which allocates and can collect.
    scalanative_helix_set_current_exception(obj, NULL);
#endif
    // Root and pin `obj` BEFORE `acquireExceptionWrapper(obj)` because the
    // first throw allocates `Throwable.exceptionWrapper: BlobArray` on the GC
    // heap, which can trigger a moving GC while C `eh.c` frames have no
    // Statepoint StackMap. Anchor `cleanupSp` during acquisition so any
    // escaping throw from `BlobArray.alloc` reclaims this slot cleanly.
    InFlightExceptionSlot *slot = pushInFlightExceptionRoot(
        obj, NULL, (uintptr_t)__builtin_frame_address(0));
    ExceptionWrapper *exceptionWrapper = acquireExceptionWrapper(obj);
    obj = atomic_load_explicit(&slot->roots[0], memory_order_acquire);
    slot->cleanupSp = 0U;
    exceptionWrapper->unwindException.exception_cleanup =
        generic_exception_cleanup;
    atomic_store_explicit(&exceptionWrapper->obj, obj, memory_order_release);
#if defined(SCALANATIVE_HELIX_TOKEN_LP)
    scalanative_helix_set_current_exception(obj, exceptionWrapper);
#endif
    setInFlightWrapperRoot(slot, exceptionWrapper);
    _Unwind_Exception *unwindException = &exceptionWrapper->unwindException;
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_on_stack_switch(); // getting the wrapper can collect
#endif
#ifdef SCALANATIVE_THROW_TO_FIRST_HANDLER
    throwToFirstHandler(unwindException);
#endif
    _Unwind_Reason_Code code = _Unwind_RaiseException(unwindException);

    if (code == _URC_END_OF_STACK) {
        /* No handler: run the cleanup landing pads, which the search phase
         * skipped, before escaping or aborting. Returns only if unwinding
         * fails before the end. */
        _Unwind_ForcedUnwind(unwindException, unhandledAtEndOfStack, NULL);
        unhandledException(exceptionWrapper);
    }
    reportUnhandledException(obj, false, code);
    abort();
}

/* Enters a cleanup landing pad. Only an embedded wrapper is kept for the
 * resume; pooled, host and fallback ones are released, so the rethrow raises
 * anew.
 * frame is a stack slot of the landing pad's function, set by the compiler. */
SN_EH_NOINLINE Exception
scalanative_enter_cleanup(_Unwind_Exception *unwindException, void *frame) {
    uintptr_t callerSp = SN_HELIX_CALLER_SP();
    ExceptionWrapper *wrapper = GetExceptionWrapper(unwindException);
    bool embedded = !wrapper->nativeAllocated && !isFallbackWrapper(wrapper);
    if (embedded)
        atomic_store_explicit(&wrapper->cleanupFrame, frame,
                              memory_order_relaxed);
    return enterLandingPad(unwindException, !embedded, callerSp);
}

/* Ends a cleanup landing pad: resumes the raise if frame owns the embedded
 * wrapper, otherwise throws anew. The header may dangle: it is only compared.
 * An abandoned cleanup leaves the embedded wrapper in flight. */
__attribute__((noreturn)) void
scalanative_rethrow(Exception obj, _Unwind_Exception *unwindException,
                    void *frame) {
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_on_stack_switch();
#endif
    // Keep the exception visible to the GC across `embeddedExceptionWrapper`
    // and `_Unwind_Resume` (both conservative stack slot and exact GCHooks
    // in-flight root slot for precise stacks).
    volatile Exception keepAlive = obj;
    (void)keepAlive;
    InFlightExceptionSlot *slot = pushInFlightExceptionRoot(
        obj, NULL, (uintptr_t)__builtin_frame_address(0));
    ExceptionWrapper *embedded = embeddedExceptionWrapper(obj);
    obj = atomic_load_explicit(&slot->roots[0], memory_order_acquire);
    if (embedded == NULL || unwindException != &embedded->unwindException ||
        !atomic_compare_exchange_strong_explicit(
            &embedded->cleanupFrame, &frame, NULL, memory_order_relaxed,
            memory_order_relaxed)) {
        popSpecificInFlightSlot(slot);
        scalanative_throw(obj);
    }
    // Refresh `embedded->obj` with the post-`finally` `obj` reference in case
    // a moving GC relocated `obj` while `finally` ran (when `obj` was no longer
    // pinned by `InFlightExceptionSlot`).
    slot->cleanupSp = 0U;
    atomic_store_explicit(&embedded->obj, obj, memory_order_release);
    setInFlightWrapperRoot(slot, embedded);
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_on_stack_switch(); // getting the wrapper can collect
#endif
    _Unwind_Resume(unwindException);
    __builtin_unreachable();
}
#endif

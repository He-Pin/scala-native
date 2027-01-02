#ifndef HELIX_MUTATOR_H
#define HELIX_MUTATOR_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/ScalaNativeGC.h"
#include "shared/GCTypes.h"
#include "shared/ThreadUtil.h"
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wattributes"
#endif
#include "immix_commix/RegistersCapture.h"
#include "shared/Asan.h"
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#ifdef _MSC_VER
#include <intrin.h>
#define HELIX_CURRENT_FRAME_ADDRESS() ((intptr_t)_AddressOfReturnAddress())
#else
#define HELIX_CURRENT_FRAME_ADDRESS() ((intptr_t)__builtin_frame_address(0))
#endif
#include "nativeThreadTLS.h"
#include "HelixConstants.h"
#include "HelixRegion.h"
#include "HelixSyncPrimitives.h"

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
#define HELIX_WAKEUP_CONDVAR
#endif

// Bit 0 set in `stackTop` while a mutator transitions from Unmanaged -> Managed
// without taking `mutatorThreadsLock` when no GC stop is active (PR #5766).
#define HELIX_MUTATOR_ADMITTING_TAG ((intptr_t)1)

// Thread-local bump allocator buffer (used for both Young TLAB and Copy PLAB).
// Kept at exactly 32 bytes so `tlab` + cached fast-path pointers fit inside
// the first 64-byte L1 cache line of `HelixMutatorThread`.
typedef struct HelixAllocBuffer {
    uintptr_t cursor;
    uintptr_t limit;
    uintptr_t spanStart; // base of current TLAB span for zero-cost metrics
    uint32_t regionId;   // UINT32_MAX when none
    uint32_t
        nextPlabSize; // adaptive PLAB chunk size (0 => HELIX_PLAB_MIN_SIZE)
} HelixAllocBuffer;

// Per-age Young Survivor PLAB set (indexed by
// targetAge 1..HELIX_MAX_PROMOTION_AGE-1; slot 0 reserved as fallback).
// Eliminates cross-age PLAB eviction ping-pong when evacuating graphs that mix
// age-0 Eden and age-1+ Survivor edges.
typedef struct HelixYoungPlabSet {
    HelixAllocBuffer byAge[HELIX_MAX_PROMOTION_AGE];
} HelixYoungPlabSet;

// Thread-local SATB pre-write buffer flushed into global Old mark queue.
typedef struct HelixSatbBuffer {
    void *items[HELIX_SATB_BUFFER_CAPACITY];
    size_t count;
} HelixSatbBuffer;

// Cold-tail thread-local batch buffer for late Old Phase 4 LVB To-Space copies
// (cuts oldLvbCopyQueue mutex & chunk overhead 32x while keeping bytes 0..63
// hot allocation TLS cache line completely untouched).
typedef struct HelixOldLvbBuffer {
    void *items[HELIX_OLD_LVB_BUF_CAPACITY];
    size_t count;
} HelixOldLvbBuffer;

// Cold-tail thread-local batch buffer for concurrent Young LVB To-Space copies
// (doorbell-batches 32 items into a single lock-free MPSC stripe push,
// eliminating single-item `youngWorkQueue.pushLock` mutex contention across
// mutators while keeping hot allocation cache line 0..63 untouched).
typedef struct HelixYoungLvbBuffer {
    void *items[HELIX_YOUNG_LVB_BUF_CAPACITY];
    size_t count;
} HelixYoungLvbBuffer;

#define HELIX_MUTATOR_SPECIAL_BUF_CAP 128U

// Hot-line pending-buffer mask stored next to `state` / `inHost` so
// `EnterUnmanaged`, `SafeYieldBackoff`, and `helix_enterUnmanagedForGcWork`
// skip cold-tail `youngLvbBuf` / `oldLvbBuf` cache-line loads on >99.9% of
// `@blocking` syscalls while keeping PreFlush 100% lossless.
#define HELIX_MUTATOR_PENDING_YOUNG_LVB ((uint8_t)(1U << 0))
#define HELIX_MUTATOR_PENDING_OLD_LVB ((uint8_t)(1U << 1))

// Packed 64-bit mutator allocation-stall deadline & exemption word:
// - Bit 63 (`HELIX_ALLOC_CTX_EXEMPT_BIT`): thread exempt from stall timeouts.
// - Bits 0..62 (`HELIX_ALLOC_CTX_DEADLINE_MASK`): request monotonic deadline
//   in `Time_current_nanos()` nanoseconds (`0` = no request deadline).
#define HELIX_ALLOC_CTX_EXEMPT_BIT (1ULL << 63)
#define HELIX_ALLOC_CTX_DEADLINE_MASK (~HELIX_ALLOC_CTX_EXEMPT_BIT)

typedef struct HelixMutatorThread {
    // Hot allocation cache line (offset 0, isolated from remotely-polled
    // safepoint coordination fields below so STW TTSP polling never bounces
    // MESI lines against mutator `tlab.cursor` stores):
    // Young generation TLAB at offset 0 (cursor/limit load in one ldp).
    // Young regions use TLAB-slice anchor bits in allocBitmap so fast-path
    // scalanative_GC_alloc_small performs zero bitmap RMW instructions.
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixAllocBuffer tlab;
    // Per-thread flushed allocated bytes metric (TLAB deltas flushed on
    // refill/retire; exact queries add `tlab.cursor - tlab.spanStart`).
    atomic_uint_least64_t allocatedBytes;
    ThreadInfo *threadInfo;

    // Remotely-polled safepoint / STW coordination cache line:
    // Isolated from `tlab` so STW TTSP loops reading `state`/`stackTop`/
    // `isWaiting` never false-share with active mutator allocations on 32B,
    // 64B, 128B, or 256B CPUs.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(GC_MutatorThreadState) state;
    atomic_intptr_t stackTop;
    atomic_bool isWaiting;
    atomic_bool inHost;
    uint8_t lvbPendingMask;
    RegistersBuffer registersBuffer;
    word_t **stackBottom;
    // Mutator-GC stack boundary captured when this mutator drives a GC cycle
    // itself: keeps stack scanning strictly above collector/retire/root-scan
    // frames so GC-internal pointers (e.g. retired TLAB cursors) never falsely
    // cycle-pin mutator Young regions.
    atomic_intptr_t gcEntryStackTop;
    RegistersBuffer gcEntryRegisters;
    // AddressSanitizer fake stack pointer captured alongside `stackTop` or
    // `gcEntryStackTop` (0 when ASan is disabled or no fake stack is active).
    atomic_uintptr_t asanFakeStack;

    // Copy PLAB for mutator LVB slow-path Old evacuation (per-age Young
    // Survivor PLABs and Old-Leaf PLAB live at the cold tail below).
    HelixAllocBuffer oldCopyPlab;

    // Thread-local SATB buffer for concurrent old marking.
    HelixSatbBuffer satb;

#ifdef _WIN32
    HANDLE threadHandle;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    HANDLE wakeupEvent;
    _Atomic(int32_t) parkedCpu;
#endif
#else
    thread_t thread;
#ifdef __linux__
    pid_t kernelThreadId;
#endif
#ifdef HELIX_WAKEUP_CONDVAR
    pthread_mutex_t wakeupLock;
    pthread_cond_t wakeupCond;
    bool wakeupPending;
    bool wakeupInitialized;
#endif
#endif
    // Addresses of this OS thread's managed TLS slots (currentThread,
    // currentNativeThread, currentLockStack) for virtual-thread-safe scanning.
    void **tlsSlots[3];
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    uintptr_t safepointResumePc;
#endif
    struct HelixMutatorThread *next;

    // Cold-tail per-mutator buffers (placed strictly beyond hot cache line
    // 0..63 to avoid TLS displacement inflation per MPLR '26 §4.5):
    HelixAllocBuffer oldLeafCopyPlab;
    HelixAllocBuffer rawPtrLab;
    HelixAllocBuffer leafTlab;
    HelixYoungPlabSet youngCopyPlabs;
    HelixOldLvbBuffer oldLvbBuf;
    HelixYoungLvbBuffer youngLvbBuf;
    // Thread-local staging buffer for virtual-thread SuspendedStacks owners
    // registered via `scalanative_GC_trace_owned`: active ping-pong VTs resume
    // and compact out locally in L1 with zero global mutex contention.
    Object *specialBuf[HELIX_MUTATOR_SPECIAL_BUF_CAP];
    uint32_t specialBufCount;
    // Caffeine StripedBuffer/Striped64 per-thread collision probe hash shared
    // across all active region pools (`activeYoungPool`, `activePinnedPool`,
    // `activeRawPtrPool`, copy pools): zero cost when `stripeCount == 1`;
    // xorshift32 rehashed on genuine CAS collision so colliding threads
    // immediately escape onto disjoint stripes.
    uint32_t poolProbe;
    // Reusable spare chunk for lock-free MPSC `specialBuf` overflow submission
    // (eliminates per-flush malloc/free churn on steady-state winner drains).
    struct HelixSpecialChunk *specialSpareChunk;
    // Cold-tail TLAB-boundary geometric allocation sampler state (0 fast-path
    // instructions; touched only on ~32 KiB TLAB slow paths or when sampling
    // is explicitly enabled):
    uintptr_t tlabSampleEnd;
    uintptr_t tlabSampleLastCursor;
    uint64_t allocSampleRemBytes;
    uint64_t allocSampleRng;
    // Cold-tail cached OS thread stack reservation size (for O(1) footprint).
    size_t stackReservedBytes;
    // Cold-tail reactive allocation-stall deadline & exemption context
    // (0 fast-path instructions; swapped across VirtualThread.mount/unmount):
    uint64_t allocDeadlineContext;
    uint64_t activeSlowAllocDeadlineNs;
    // FUGC-inspired deterministic ragged-safepoint SATB soft-handshake state
    // isolated onto its own tail cache line so Old GC coordinator polling of
    // `satbHasPending`/`satbAckEpoch` never false-shares with mutator slow-path
    // `specialBufCount`/`poolProbe`/sampler writes.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) satbAckEpoch;
    _Atomic(uint8_t) satbHasPending;
} HelixMutatorThread;

_Static_assert(offsetof(HelixMutatorThread, tlab) == 0U,
               "HelixMutatorThread.tlab must stay at offset 0");
_Static_assert(
    (offsetof(HelixMutatorThread, state) % HELIX_CACHE_LINE_SIZE) == 0U &&
        (offsetof(HelixMutatorThread, state) / HELIX_CACHE_LINE_SIZE) >
            ((offsetof(HelixMutatorThread, tlab) +
              sizeof(((HelixMutatorThread *)0)->tlab) - 1U) /
             HELIX_CACHE_LINE_SIZE),
    "HelixMutatorThread.state must occupy a disjoint cache line from tlab");
_Static_assert((offsetof(HelixMutatorThread, satbAckEpoch) %
                HELIX_CACHE_LINE_SIZE) == 0U,
               "HelixMutatorThread.satbAckEpoch must be cache-line isolated");
_Static_assert(
    (sizeof(HelixMutatorThread) % HELIX_CACHE_LINE_SIZE) == 0U,
    "HelixMutatorThread must be padded to a hardware cache-line multiple");

// Alias expected by shared/SafepointPollTrampoline.c
typedef HelixMutatorThread MutatorThread;

extern HelixAllocBuffer helixEmptyTlabSentinel;
SN_THREAD_LOCAL_DECLARE(MutatorThread *, currentMutatorThread);
#define currentMutatorThread SN_THREAD_LOCAL(currentMutatorThread)
SN_THREAD_LOCAL_DECLARE_LINKAGE(HELIX_INTERNAL, HelixAllocBuffer *,
                                helixCurrentTlab);
#define helixCurrentTlab SN_THREAD_LOCAL(helixCurrentTlab)

static inline void HelixMutator_SetCurrent(MutatorThread *self) {
    currentMutatorThread = self;
    helixCurrentTlab = (self != NULL) ? &self->tlab : &helixEmptyTlabSentinel;
}

extern MutatorThread *helixMutatorThreads;
extern atomic_uint_least64_t helixExitedAllocatedBytes;
extern atomic_bool HelixSynchronizer_stopThreads;

// Thread-local GC buffer / copy-PLAB eligibility predicate:
// Only a registered mutator currently executing in `Managed` state outside any
// active STW pause (`!HelixSynchronizer_stopThreads`) has exclusive ownership
// of its non-atomic thread-local buffers (`satb`, `youngLvbBuf`, `oldLvbBuf`,
// `specialBuf`, `*CopyPlab*`). Registered threads in `Unmanaged` state (e.g.
// FFI `pin_raw_ptr` / `pin_scoped`, or a mutator coordinator after
// `helix_enterUnmanagedForGcWork`), foreign threads (`self == NULL`), and STW
// coordinator contexts (`HelixSynchronizer_stopThreads == true`, e.g.
// `HelixStableRef_EvacuateCSetRootsSTW`) MUST bypass thread-local buffers and
// publish directly to global work queues / shared copy pools.
static inline bool HelixMutatorThread_IsManagedFast(const MutatorThread *self) {
    return self != NULL &&
           atomic_load_explicit(&self->state, memory_order_relaxed) ==
               GC_MutatorThreadState_Managed;
}

static inline bool
HelixMutatorThread_CanUseThreadLocalGcBuffers(const MutatorThread *self) {
    return HelixMutatorThread_IsManagedFast(self) &&
           !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_relaxed);
}

void HelixMutatorThreads_Init(void);
void HelixMutator_MarkInternalGCThread(void);
void HelixMutatorThreads_LockRead(void);
void HelixMutatorThreads_UnlockRead(void);
void HelixMutatorThreads_LockWrite(void);
void HelixMutatorThreads_UnlockWrite(void);
void HelixMutatorThreads_AfterForkChild(void);

bool HelixMutatorThread_Init(word_t **stackBottom);
NOINLINE bool HelixMutatorThread_Register(word_t **stackBottom);
void HelixMutatorThread_Admit(MutatorThread *self);
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
bool HelixMutatorThread_Rebind(word_t **stackBottom, ThreadInfo *info);
void HelixMutatorThread_SuspendContext(MutatorThread *self);
#endif
void HelixMutatorThread_Delete(MutatorThread *self);
static inline void
HelixMutatorThread_CaptureAsanFakeStack(MutatorThread *self) {
#ifdef SN_ASAN
    atomic_store_explicit(&self->asanFakeStack,
                          (uintptr_t)AsanFakeStack_current(),
                          memory_order_relaxed);
#else
    (void)self;
#endif
}

static inline void *
HelixMutatorThread_LoadAsanFakeStack(const MutatorThread *self) {
#ifdef SN_ASAN
    return (void *)atomic_load_explicit(&self->asanFakeStack,
                                        memory_order_acquire);
#else
    (void)self;
    return NULL;
#endif
}

NOINLINE void HelixMutatorThread_SwitchState(MutatorThread *self,
                                             GC_MutatorThreadState newState);
NOINLINE void HelixMutatorThread_PreFlushSatbSlow(MutatorThread *self);
NOINLINE void HelixMutatorThread_PreFlushYoungLvbSlow(MutatorThread *self);
NOINLINE void HelixMutatorThread_PreFlushOldLvbSlow(MutatorThread *self);
NOINLINE void
HelixMutatorThread_PreFlushBeforeUnmanagedSlow(MutatorThread *self);

// Zero-overhead thread-local fast-gate for flushing buffered SATB entries
// before transitioning a Managed mutator into Unmanaged runtime waits or bulk
// page zeroing/madvise (checks strictly thread-local `satb.count` BEFORE
// loading global `HelixSynchronizer_stopThreads` in the slow path so >99.9% of
// `@blocking` syscalls touch zero shared cache lines).
static inline void HelixMutatorThread_PreFlushSatb(MutatorThread *self) {
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 self->satb.count > 0U)) {
        HelixMutatorThread_PreFlushSatbSlow(self);
    }
}

// Hot-line fast-gate (`lvbPendingMask` shares `self->state`'s cache line) for
// flushing buffered Young LVB To-Space copies before entering Unmanaged waits
// so concurrent Young workers drain reachable subgraphs outside STW without
// touching cold-tail or shared global cache lines on empty `@blocking` calls.
static inline void HelixMutatorThread_PreFlushYoungLvb(MutatorThread *self) {
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 (self->lvbPendingMask & HELIX_MUTATOR_PENDING_YOUNG_LVB) !=
                     0U)) {
        HelixMutatorThread_PreFlushYoungLvbSlow(self);
    }
}

// Hot-line fast-gate (`lvbPendingMask` shares `self->state`'s cache line) for
// flushing buffered Old Phase 4 LVB copies before entering Unmanaged waits so
// Phase 4.3b drains them concurrently outside Finish-Group-g STW.
static inline void HelixMutatorThread_PreFlushOldLvb(MutatorThread *self) {
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 (self->lvbPendingMask & HELIX_MUTATOR_PENDING_OLD_LVB) !=
                     0U)) {
        HelixMutatorThread_PreFlushOldLvbSlow(self);
    }
}

static inline void
HelixMutatorThread_PreFlushBeforeUnmanaged(MutatorThread *self) {
    // Check strictly thread-local `state == Managed` and buffer indicators
    // BEFORE loading global `HelixSynchronizer_stopThreads` inside the
    // NOINLINE slow path so >99.9% of `@blocking` syscalls touch zero shared
    // cache lines, inline call sites stay compact, and already-Unmanaged
    // callers never read non-atomic buffer fields concurrently with STW flush.
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 (self->lvbPendingMask != 0U || self->satb.count > 0U))) {
        HelixMutatorThread_PreFlushBeforeUnmanagedSlow(self);
    }
}
NOINLINE MutatorThread *HelixMutatorThread_Current(void);
NOINLINE void HelixMutatorThread_EnterUnmanaged(MutatorThread *self);
void HelixMutatorThread_ReturnToHost(MutatorThread *self);
void HelixMutatorThread_SetThreadInfo(MutatorThread *self, ThreadInfo *info);

word_t **HelixMutatorThread_GetStackTop(MutatorThread *thread,
                                        bool allowEstimated);
bool HelixMutatorThread_IsAtSafepoint(MutatorThread *thread);
bool HelixMutatorThread_HasTerminated(MutatorThread *thread);
bool HelixMutatorThread_IsAlive(MutatorThread *thread);
void HelixMutatorThread_Reap(MutatorThread *thread);
void HelixMutatorThread_FlushTlabMetrics(MutatorThread *thread);
void HelixMutatorThread_FlushRawPtrLabMetrics(MutatorThread *thread);
void HelixMutatorThread_RetireRawPtrLab(MutatorThread *thread);
void HelixMutatorThread_FlushLeafTlabMetrics(MutatorThread *thread);
void HelixMutatorThread_RetireLeafTlab(MutatorThread *thread);
uintptr_t HelixMutatorThread_AlignTlabForSnapshot(MutatorThread *thread,
                                                  size_t alignment);
void HelixMutatorThread_RetireBuffersEx(MutatorThread *thread,
                                        bool clearActiveYoungPool);
void HelixMutatorThread_RetireBuffers(MutatorThread *thread);
uint64_t HelixMutatorThread_AllocatedBytesExact(const MutatorThread *thread);
uint64_t HelixMutatorThread_AllocatedBytesRacy(const MutatorThread *thread);
uint64_t HelixMutatorThreads_TotalAllocatedBytes(void);
void HelixMutator_SetAllocDeadlineNs(uint64_t deadlineMonoNs);
uint64_t HelixMutator_GetAllocDeadlineNs(void);
void HelixMutator_SetAllocStallExempt(bool exempt);
bool HelixMutator_IsAllocStallExempt(void);
uint64_t HelixMutator_SwapAllocDeadlineContext(uint64_t packedCtx);
void HelixMutator_SetModuleInitActive(bool active);
bool HelixMutator_IsModuleInitActive(void);

// Never gate the Managed -> Unmanaged safepoint transition on
// `currentThreadInfo.isInitialized`: any thread with `currentMutatorThread !=
// NULL` is already registered in `helixMutatorThreads`, so STW handshakes wait
// for it regardless of whether higher-level Scala ThreadInfo finished init.
static inline void HelixMutator_SafeYieldBackoff(bool callerIsMutator) {
    MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
    bool switched = false;
    if (self != NULL &&
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
        switched = true;
    }
    Helix_MicroYield();
    if (switched) {
        HelixMutatorThread_Admit(self);
    }
}

#define HelixMutatorThreads_ForEach(node)                                      \
    for (MutatorThread *node = helixMutatorThreads; node != NULL;              \
         node = node->next)

#endif // HELIX_MUTATOR_H

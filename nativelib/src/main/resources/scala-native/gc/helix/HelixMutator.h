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
#pragma GCC diagnostic ignored "-Wattributes"
#endif
#include "immix_commix/RegistersCapture.h"
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#include "nativeThreadTLS.h"
#include "HelixConstants.h"
#include "HelixRegion.h"
#include "HelixSyncPrimitives.h"

#if defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS) && !defined(_WIN32)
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

#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
#define HELIX_WM_MAX_TRAPS 16
#define HELIX_WM_MAX_TIERS 3
typedef struct HelixWatermarkTrap {
    uintptr_t *retSlot;
    uintptr_t origRetAddr;
    uintptr_t frameSp;
} HelixWatermarkTrap;
#endif

// Intrusive stack-allocated root frame for exact in-place relocation of
// RefKind fields inside stack-allocated Op.Lambda closures.
typedef struct HelixStackRootFrame {
    struct HelixStackRootFrame *prev;
    uint64_t count;
    void **slots;
} HelixStackRootFrame;
// Cold-tail thread-local batch buffer for late Old Phase 4 LVB To-Space copies
// (cuts oldLvbCopyQueue mutex & chunk overhead 32x while keeping bytes 0..63
// hot allocation TLS cache line completely untouched).
typedef struct HelixOldLvbBuffer {
    void *items[HELIX_OLD_LVB_BUF_CAPACITY];
    size_t count;
} HelixOldLvbBuffer;

#define HELIX_MUTATOR_SPECIAL_BUF_CAP 128U

typedef struct HelixMutatorThread {
    // Hot allocation cache line (bytes 0..63):
    // Young generation TLAB at offset 0 (cursor/limit load in one ldp).
    // Young regions use TLAB-slice anchor bits in allocBitmap so fast-path
    // scalanative_GC_alloc_small performs zero bitmap RMW instructions.
    HelixAllocBuffer tlab;
    // Per-thread flushed allocated bytes metric (TLAB deltas flushed on
    // refill/retire; exact queries add `tlab.cursor - tlab.spanStart`).
    atomic_uint_least64_t allocatedBytes;
    ThreadInfo *threadInfo;

    _Atomic(GC_MutatorThreadState) state;
    atomic_intptr_t stackTop;
    atomic_bool isWaiting;
    atomic_bool inHost;
    RegistersBuffer registersBuffer;
    word_t **stackBottom;
    // Mutator-GC stack boundary captured when this mutator drives a GC cycle
    // itself: keeps stack scanning strictly above collector/retire/root-scan
    // frames so GC-internal pointers (e.g. retired TLAB cursors) never falsely
    // cycle-pin mutator Young regions.
    atomic_intptr_t gcEntryStackTop;
    RegistersBuffer gcEntryRegisters;

    // Copy PLAB for mutator LVB slow-path Old evacuation (per-age Young
    // Survivor PLABs and Old-Leaf PLAB live at the cold tail below).
    HelixAllocBuffer oldCopyPlab;

    // Thread-local SATB buffer for concurrent old marking.
    HelixSatbBuffer satb;

#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
    // Opt-in return-barrier / concurrent stack watermark (GC_HELIX_STACK_WATERMARK=1).
    uintptr_t stackWatermark;
    atomic_intptr_t wmExactFp;
    atomic_uintptr_t wmTierFloor[HELIX_WM_MAX_TIERS];
    uintptr_t wmTierSpanEnd[HELIX_WM_MAX_TIERS];
    uint32_t wmTierFrames[HELIX_WM_MAX_TIERS];
    uintptr_t wmShallowTrapSp;
    uint64_t wmCleanEpoch;
    HelixWatermarkTrap wmTraps[HELIX_WM_MAX_TRAPS];
    uint32_t wmTrapCount;
#endif

#ifdef _WIN32
    HANDLE threadHandle;
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    HANDLE wakeupEvent;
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
#if defined(SCALANATIVE_HELIX_POST_OPT_SP) || defined(SCALANATIVE_PRECISE_STACK)
    void *currentException;
    void *currentExceptionWrapper;
#endif
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    uintptr_t safepointResumePc;
#endif
    // Linked list of active stack-allocated closure root frames (LIFO,
    // pruned automatically against stackTop / frame address on unwind).
    HelixStackRootFrame *stackRootFrames;
    struct HelixMutatorThread *next;

    // Cold-tail per-mutator buffers (placed strictly beyond hot cache line
    // 0..63 to avoid TLS displacement inflation per MPLR '26 §4.5):
    HelixAllocBuffer oldLeafCopyPlab;
    HelixYoungPlabSet youngCopyPlabs;
    HelixOldLvbBuffer oldLvbBuf;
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
} HelixMutatorThread;

// Alias expected by shared/SafepointPollTrampoline.c
typedef HelixMutatorThread MutatorThread;

SN_THREAD_LOCAL_DECLARE(MutatorThread *, currentMutatorThread);
#define currentMutatorThread SN_THREAD_LOCAL(currentMutatorThread)
extern MutatorThread *helixMutatorThreads;
extern atomic_uint_least64_t helixExitedAllocatedBytes;

void HelixMutatorThreads_Init(void);
void HelixMutator_MarkInternalGCThread(void);
void HelixMutatorThreads_LockRead(void);
void HelixMutatorThreads_UnlockRead(void);
void HelixMutatorThreads_LockWrite(void);
void HelixMutatorThreads_UnlockWrite(void);
void HelixMutatorThreads_AfterForkChild(void);
static inline bool HelixMutator_InActiveStackSegment(MutatorThread *thread,
                                                     uintptr_t addr) {
    if (thread == NULL || thread->stackBottom == NULL) {
        return false;
    }
    uintptr_t high = (uintptr_t)thread->stackBottom;
    if (addr >= high) {
        return false;
    }
    ThreadInfo *info = thread->threadInfo;
    if (info != NULL && info->stackTop != NULL &&
        (uintptr_t)info->stackTop < high) {
        return addr >= (uintptr_t)info->stackTop;
    }
    const uintptr_t maxWin = 8ULL * 1024ULL * 1024ULL;
    return (high - addr) <= maxWin;
}

void scalanative_helix_push_stack_roots(HelixStackRootFrame *frame,
                                        void **slots, uint64_t count);
void scalanative_helix_pop_stack_roots(HelixStackRootFrame *frame);
void *scalanative_helix_swap_stack_roots(void *newHead);
void scalanative_helix_scan_suspended_stack_roots(
    void *head, void (*scan)(void *ctx, void *low, void *high), void *ctx);

bool HelixMutatorThread_Init(word_t **stackBottom);
NOINLINE bool HelixMutatorThread_Register(word_t **stackBottom);
void HelixMutatorThread_Admit(MutatorThread *self);
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
bool HelixMutatorThread_Rebind(word_t **stackBottom, ThreadInfo *info);
void HelixMutatorThread_SuspendContext(MutatorThread *self);
#endif
void HelixMutatorThread_Delete(MutatorThread *self);
NOINLINE void HelixMutatorThread_SwitchState(MutatorThread *self,
                                             GC_MutatorThreadState newState);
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
uintptr_t HelixMutatorThread_AlignTlabForSnapshot(MutatorThread *thread,
                                                  size_t alignment);
void HelixMutatorThread_RetireBuffers(MutatorThread *thread);
uint64_t HelixMutatorThread_AllocatedBytesExact(const MutatorThread *thread);
uint64_t HelixMutatorThread_AllocatedBytesRacy(const MutatorThread *thread);
uint64_t HelixMutatorThreads_TotalAllocatedBytes(void);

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

#ifndef HELIX_SYNCHRONIZER_H
#define HELIX_SYNCHRONIZER_H

#include <stdatomic.h>
#include <stdbool.h>
#include "shared/GCTypes.h"
#include "HelixConstants.h"

extern atomic_bool HelixSynchronizer_stopThreads;
extern atomic_bool HelixSynchronizer_ttspActive;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
extern atomic_int HelixSynchronizer_lifecycleWaiters;
#if defined(__linux__)
// Full cache-line padded container so linkers cannot pack mutable .bss scalars
// (e.g. STW telemetry or futex epoch counters) into bytes [+1..+lineSize-1] of
// this read-mostly flag's cache line.
typedef struct HelixMembarrierFlag {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_bool enabled;
    uint8_t pad[HELIX_CACHE_LINE_SIZE - sizeof(atomic_bool)];
} HelixMembarrierFlag;
_Static_assert(sizeof(HelixMembarrierFlag) == HELIX_CACHE_LINE_SIZE,
               "HelixMembarrierFlag must occupy a full isolated cache line");
extern HelixMembarrierFlag HelixSynchronizer_membarrier;
#endif
#endif

// Asymmetric safepoint handshake barrier pair (Linux
// membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED)):
// - Fast side (HelixMutatorThread_Admit): compiles to a compiler-only
//   atomic_signal_fence(memory_order_seq_cst) when Linux membarrier is
//   registered, eliminating hardware mfence/dmb on every @blocking return.
// - Heavy side (acquireCommonLocked STW entry): issues
//   syscall(SYS_membarrier, MEMBARRIER_CMD_PRIVATE_EXPEDITED, 0) once per STW
//   after suspendThreads(), falling back to symmetric seq_cst fences when
//   unavailable or disabled via GC_HELIX_MEMBARRIER=0.
static inline void HelixSynchronizer_AsymmetricFastBarrier(void) {
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    if (LIKELY(atomic_load_explicit(&HelixSynchronizer_membarrier.enabled,
                                    memory_order_relaxed))) {
        atomic_signal_fence(memory_order_seq_cst);
        return;
    }
#endif
    atomic_thread_fence(memory_order_seq_cst);
}

void HelixSynchronizer_AsymmetricHeavyBarrier(void);
bool HelixSynchronizer_IsMembarrierEnabled(void);

#if !defined(_WIN32)
// Exposed for signal-classification regression tests (PR #5082).
bool HelixSynchronizer_IsAccessPermissionFault(int sig, int si_code);
#endif

void HelixSynchronizer_Init(void);
// Stop all mutators at a safepoint. Returns true if this thread became the
// STW owner; false if another STW was already in progress (caller yielded).
bool HelixSynchronizer_Acquire(void);
// Stop all mutators unconditionally (spins/yields until STW ownership is won).
// Used by GC background worker threads that are not registered as mutators.
void HelixSynchronizer_AcquireBlocking(bool callerIsMutator);
void HelixSynchronizer_Release(bool callerIsMutator);

// Open (or reopen) the STW pause telemetry CSV file and register the atexit
// flush handler once. If a previous stats file is active, buffered records are
// flushed to it before closing. Returns true if the file was opened and stats
// enabled.
bool HelixSynchronizer_OpenStatsFile(const char *path);
// Flush buffered STW pause telemetry and close GC_STATS_FILE safely at process
// exit without deadlocking against an active background GC safepoint pause.
//
// Contract: if called from a Managed mutator thread, this function transitions
// the caller to GC_MutatorThreadState_Unmanaged and intentionally leaves it
// Unmanaged without re-admitting (process exit will not re-enter managed code).
// Any non-exit caller (such as unit tests) continuing managed execution MUST
// call HelixMutatorThread_Admit(currentMutatorThread) after this returns.
// Under a pathological 3-way exit race, the bounded tryLock wait may skip
// draining up to HELIX_STW_STATS_BATCH - 1 buffered tail records rather than
// deadlocking process exit.
void HelixSynchronizer_FlushStatsOnExit(void);
uint64_t HelixSynchronizer_DiagSlowStwNs(void);

// Record a concurrent GC phase duration (e.g. `old_crdt`) into `GC_STATS_FILE`
// as a `concurrent_phase` CSV row (strictly outside STW; zero overhead when
// stats are disabled, never mixed into `stw_pause` rows).
void HelixSynchronizer_RecordConcurrentPhase(const char *phaseLabel,
                                             uint64_t startNs, uint64_t workNs,
                                             uint64_t totalNs);

// Named Synchronizer_yield so shared/SafepointPollTrampoline.c binds directly.
void Synchronizer_yield(void);

// Wake any STW coordinator parked in event-driven TTSP wait as soon as
// `mutatorThread` publishes its Unmanaged safepoint state (eliminates OS
// nanosleep timer-coalescing wake slop on macOS XNU / oversubscribed hosts).
// Pass the explicit transitioning `MutatorThread *` (NULL falls back to TLS).
void HelixSynchronizer_NotifyMutatorSafepoint(const void *mutatorThread);

// Called from concurrent GC worker loops (never inside STW tasks) when an STW
// safepoint handshake is armed so chasing background workers immediately step
// off CPU cores instead of starving Managed mutators trying to reach TTSP.
void HelixSynchronizer_YieldForPendingStw(void);

static inline void HelixSynchronizer_YieldIfStopPending(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_relaxed))) {
        HelixSynchronizer_YieldForPendingStw();
    }
#endif
}

#endif // HELIX_SYNCHRONIZER_H

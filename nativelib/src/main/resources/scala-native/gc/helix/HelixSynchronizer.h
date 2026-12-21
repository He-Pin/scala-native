#ifndef HELIX_SYNCHRONIZER_H
#define HELIX_SYNCHRONIZER_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

extern atomic_bool HelixSynchronizer_stopThreads;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
extern atomic_int HelixSynchronizer_lifecycleWaiters;
#endif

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

// Optional zero-overhead STW phase timing (GC_HELIX_STW_STATS=1).
enum {
    HELIX_STW_PHASE_PARK = 0,
    HELIX_STW_PHASE_ROOTS = 1,
    HELIX_STW_PHASE_RELOC = 2,
    HELIX_STW_PHASE_COUNT = 3
};
extern atomic_bool HelixSynchronizer_stwPhaseStatsEnabled;
void HelixSynchronizer_RecordStwPhase(int phase, uint64_t elapsedNs);

// Named Synchronizer_yield so shared/SafepointPollTrampoline.c binds directly.
void Synchronizer_yield(void);

#endif // HELIX_SYNCHRONIZER_H

#ifndef HELIX_SYNCHRONIZER_H
#define HELIX_SYNCHRONIZER_H

#include <stdatomic.h>
#include <stdbool.h>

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
// flush handler once. Returns true if the file was opened and stats enabled.
bool HelixSynchronizer_OpenStatsFile(const char *path);
// Flush buffered STW pause telemetry and close GC_STATS_FILE safely at process
// exit without deadlocking against an active background GC safepoint pause.
void HelixSynchronizer_FlushStatsOnExit(void);

// Named Synchronizer_yield so shared/SafepointPollTrampoline.c binds directly.
void Synchronizer_yield(void);

#endif // HELIX_SYNCHRONIZER_H

#ifndef JADE_SYNCHRONIZER_H
#define JADE_SYNCHRONIZER_H

#include <stdatomic.h>
#include <stdbool.h>

extern atomic_bool JadeSynchronizer_stopThreads;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
extern atomic_int JadeSynchronizer_lifecycleWaiters;
#endif

#if !defined(_WIN32)
// Exposed for signal-classification regression tests (PR #5082).
bool JadeSynchronizer_IsAccessPermissionFault(int sig, int si_code);
#endif

void JadeSynchronizer_Init(void);
// Stop all mutators at a safepoint. Returns true if this thread became the
// STW owner; false if another STW was already in progress (caller yielded).
bool JadeSynchronizer_Acquire(void);
// Stop all mutators unconditionally (spins/yields until STW ownership is won).
// Used by GC background worker threads that are not registered as mutators.
void JadeSynchronizer_AcquireBlocking(bool callerIsMutator);
void JadeSynchronizer_Release(bool callerIsMutator);

// Named Synchronizer_yield so shared/SafepointPollTrampoline.c binds directly.
void Synchronizer_yield(void);

#endif // JADE_SYNCHRONIZER_H

// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Two-Cycle STW Deferred Wake Race
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixSynchronizer.c
//     - waitForResumption()         (while (stopThreads) epoch/waiters/futex)
//     - HelixSynchronizer_Release() (unlock synchronizerLock -> deferred wake!)
//     - acquireCommonLocked()       (second coordinator enters STW #2 while
//                                    STW #1's deferred wake is still in flight)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixMutator.c
//     - HelixMutatorThread_Admit()  (Unmanaged -> Managed Dekker safepoint
//     gate)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across:
//   - Mutator parked Unmanaged in STW #1, waking up, and re-entering Managed
//     via `HelixMutatorThread_Admit()`
//   - Coordinator 1 releasing STW #1, unlocking `syncLock`, and issuing wake
//     STRICTLY AFTER unlock (matching Linux FUTEX_WAKE_PRIVATE & macOS 14.4+
//     os_sync_wake_by_address_all)
//   - Coordinator 2 immediately acquiring `syncLock`, starting STW #2, waiting
//     for Managed mutator safepoint, running STW #2, and releasing STW #2:
//   1. Zero premature Managed execution during STW #2 (`prematureViolation==0`)
//      even when STW #1's delayed wake arrives inside STW #2!
//   2. Zero lost wakeups after STW #2 finishes (`mutParked==0`).
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): weakens `waitForResumption`
//      epoch/waiter Dekker ordering to `memory_order_relaxed`; GenMC MUST
//      catch the lost wakeup (`mutParked != 0`) under BOTH RC11 & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#ifdef HELIX_GENMC_BROKEN_MODEL
#define EPOCH_ORDER memory_order_relaxed
#define WAITER_ORDER memory_order_relaxed
#define STOP_CHECK_ORDER memory_order_relaxed
#else
#define EPOCH_ORDER memory_order_seq_cst
#define WAITER_ORDER memory_order_seq_cst
#define STOP_CHECK_ORDER memory_order_seq_cst
#endif

static pthread_mutex_t syncLock = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t futexLock = PTHREAD_MUTEX_INITIALIZER;

static _Atomic(bool) stopThreads = true;
static _Atomic(uint32_t) g_resumeEpoch = 0U;
static _Atomic(uint32_t) g_resumeWaiters = 0U;
static _Atomic(int) mutState = 0; // 0 = Unmanaged, 1 = Managed
static _Atomic(int) stw2Active = 0;
static _Atomic(int) stw1Released = 0;
static _Atomic(int) prematureViolation = 0;
static _Atomic(int) mutParked = 0;

// Faithful non-blocking kernel futex hash-bucket model (matches
// futex_sync_dpor.c so lost wakeups surface directly as `mutParked == 1`
// rather than being pruned by spin-assume):
// returns true if the thread slept in kernel (requiring a subsequent wake).
static bool kernelFutexWait(uint32_t expectedEpoch) {
    pthread_mutex_lock(&futexLock);
    uint32_t cur = atomic_load_explicit(&g_resumeEpoch, memory_order_seq_cst);
    bool slept = false;
    if (cur == expectedEpoch) {
        atomic_store_explicit(&mutParked, 1, memory_order_release);
        slept = true;
    }
    pthread_mutex_unlock(&futexLock);
    return slept;
}

static void kernelFutexWakeAll(void) {
    pthread_mutex_lock(&futexLock);
    atomic_store_explicit(&mutParked, 0, memory_order_release);
    pthread_mutex_unlock(&futexLock);
}

static void *mutatorThread(void *arg) {
    (void)arg;
    // Bounded 2-cycle waitForResumption + Admit mirror:
    // If STW #1's delayed wake arrives during STW #2, Admit re-checks
    // `stopThreads` (`seq_cst`), rolls back to Unmanaged, and re-enters
    // `waitForResumption` for STW #2.
    for (int attempt = 0; attempt < 2; attempt++) {
        if (atomic_load_explicit(&stopThreads, memory_order_acquire)) {
            uint32_t epoch = atomic_load_explicit(&g_resumeEpoch, EPOCH_ORDER);
            atomic_fetch_add_explicit(&g_resumeWaiters, 1U, WAITER_ORDER);
            bool slept = false;
            if (atomic_load_explicit(&stopThreads, STOP_CHECK_ORDER)) {
                slept = kernelFutexWait(epoch);
            }
            if (!slept) {
                atomic_fetch_sub_explicit(&g_resumeWaiters, 1U,
                                          memory_order_relaxed);
            } else if (atomic_load_explicit(&mutParked, memory_order_acquire) ==
                       0) {
                // Woken by a coordinator (including STW #1's delayed wake
                // arriving inside STW #2!): mirror waitForResumption's
                // post-futex waiter decrement and proceed into the Admit
                // Dekker gate -> rollback -> STW #2 re-park path.
                atomic_fetch_sub_explicit(&g_resumeWaiters, 1U,
                                          memory_order_relaxed);
            } else {
                // Still parked in kernel; do not spin-wait (would be pruned by
                // spin-assume and hide lost wakeups). Return and let main()
                // verify `mutParked == 0` after both coordinators finish.
                return NULL;
            }
        }
        // Fast-path Admit Dekker handshake:
        atomic_store_explicit(&mutState, 1, memory_order_seq_cst);
        if (!atomic_load_explicit(&stopThreads, memory_order_seq_cst)) {
            if (atomic_load_explicit(&stw2Active, memory_order_acquire) != 0) {
                atomic_store_explicit(&prematureViolation, 1,
                                      memory_order_relaxed);
            }
            atomic_store_explicit(&mutState, 0, memory_order_release);
            return NULL;
        }
        atomic_store_explicit(&mutState, 0, memory_order_release);
    }
    return NULL;
}

static void *coordinator1(void *arg) {
    (void)arg;
    pthread_mutex_lock(&syncLock);
    atomic_store_explicit(&stopThreads, false, memory_order_release);
    atomic_fetch_add_explicit(&g_resumeEpoch, 1U, EPOCH_ORDER);
    uint32_t waiters1 = atomic_load_explicit(&g_resumeWaiters, WAITER_ORDER);
    atomic_store_explicit(&stw1Released, 1, memory_order_release);
    pthread_mutex_unlock(&syncLock);

    // Delayed wake outside syncLock — can race directly into STW #2!
    if (waiters1 > 0U) {
        kernelFutexWakeAll();
    }
    return NULL;
}

static void *coordinator2(void *arg) {
    (void)arg;
    while (atomic_load_explicit(&stw1Released, memory_order_acquire) == 0) {
    }
    pthread_mutex_lock(&syncLock);
    atomic_store_explicit(&stopThreads, true, memory_order_seq_cst);
    // Asymmetric heavy barrier + wait for mutator to be Unmanaged (safepoint)
    while (atomic_load_explicit(&mutState, memory_order_seq_cst) != 0) {
    }
    atomic_store_explicit(&stw2Active, 1, memory_order_release);
    // STW #2 critical section
    atomic_store_explicit(&stw2Active, 0, memory_order_release);
    atomic_store_explicit(&stopThreads, false, memory_order_release);
    atomic_fetch_add_explicit(&g_resumeEpoch, 1U, EPOCH_ORDER);
    uint32_t waiters2 = atomic_load_explicit(&g_resumeWaiters, WAITER_ORDER);
    pthread_mutex_unlock(&syncLock);

    if (waiters2 > 0U) {
        kernelFutexWakeAll();
    }
    return NULL;
}

int main(void) {
    pthread_t tMut, tC1, tC2;
    assert(pthread_create(&tMut, NULL, mutatorThread, NULL) == 0);
    assert(pthread_create(&tC1, NULL, coordinator1, NULL) == 0);
    assert(pthread_create(&tC2, NULL, coordinator2, NULL) == 0);

    assert(pthread_join(tMut, NULL) == 0);
    assert(pthread_join(tC1, NULL) == 0);
    assert(pthread_join(tC2, NULL) == 0);

    if (atomic_load_explicit(&prematureViolation, memory_order_relaxed) != 0) {
        assert(0 && "Mutator entered Managed during active STW #2");
        abort();
    }
    if (atomic_load_explicit(&mutParked, memory_order_relaxed) != 0) {
        assert(0 && "Lost wakeup across back-to-back STW #1 -> STW #2");
        abort();
    }
    return 0;
}

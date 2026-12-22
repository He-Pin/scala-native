// =============================================================================
// Helix GC Layer 6 (GenMC RC11 DPOR): Linux Futex Resume Epoch Handshake
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixSynchronizer.c
//     - waitForResumption()       (:578-592)
//     - HelixSynchronizer_Release (:914-968)
//
// Models Linux kernel `FUTEX_WAIT_PRIVATE(&g_helixResumeEpoch, epoch)` and
// `FUTEX_WAKE_PRIVATE(&g_helixResumeEpoch, INT_MAX)` using a faithful kernel
// hash-bucket mutex (`futexBucketLock`).
//
// Proves under exhaustive RC11 weak-memory DPOR across 2 mutators + 1 GC
// coordinator:
//   1. Zero lost wakeups: no mutator ever remains parked after STW release.
//   2. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) drops `seq_cst` on
//      `g_helixResumeWaiters` / `g_helixResumeEpoch`; GenMC RC11 MUST catch
//      the lost wakeup!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#ifdef HELIX_GENMC_BROKEN_MODEL
#define EPOCH_ORDER memory_order_relaxed
#define WAITER_ORDER memory_order_relaxed
#define STOP_CHECK_ORDER memory_order_relaxed
#else
#define EPOCH_ORDER memory_order_seq_cst
#define WAITER_ORDER memory_order_seq_cst
#define STOP_CHECK_ORDER memory_order_seq_cst
#endif

static _Atomic(bool) stopThreads = true;
static _Atomic(uint32_t) g_helixResumeEpoch = 0U;
static _Atomic(uint32_t) g_helixResumeWaiters = 0U;

// Faithful model of Linux kernel futex hash-bucket lock + wait queue state.
static pthread_mutex_t futexBucketLock = PTHREAD_MUTEX_INITIALIZER;
static int parked[2] = {0, 0};

static bool kernelFutexWait(int tid, uint32_t expectedEpoch) {
    pthread_mutex_lock(&futexBucketLock);
    // Kernel reads *uaddr atomically under hash-bucket spinlock; returns
    // EAGAIN immediately if *uaddr != expectedEpoch.
    uint32_t curEpoch =
        atomic_load_explicit(&g_helixResumeEpoch, memory_order_seq_cst);
    bool slept = false;
    if (curEpoch == expectedEpoch) {
        parked[tid] = 1;
        slept = true;
    }
    pthread_mutex_unlock(&futexBucketLock);
    return slept;
}

static void kernelFutexWakeAll(void) {
    pthread_mutex_lock(&futexBucketLock);
    parked[0] = 0;
    parked[1] = 0;
    pthread_mutex_unlock(&futexBucketLock);
}

static void *mutatorWaiter(void *arg) {
    int tid = *(int *)arg;
    // Exact mirror of `waitForResumption()` one-shot check
    // (`HelixSynchronizer.c:579-592`):
    if (atomic_load_explicit(&stopThreads, memory_order_acquire)) {
        uint32_t epoch = atomic_load_explicit(&g_helixResumeEpoch, EPOCH_ORDER);
        atomic_fetch_add_explicit(&g_helixResumeWaiters, 1U, WAITER_ORDER);
        bool calledFutex = false;
        bool slept = false;
        if (atomic_load_explicit(&stopThreads, STOP_CHECK_ORDER)) {
            calledFutex = true;
            slept = kernelFutexWait(tid, epoch);
        }
        // In real Linux, a thread that sleeps inside FUTEX_WAIT_PRIVATE does
        // NOT return to user space (and thus does NOT decrement
        // g_helixResumeWaiters) until FUTEX_WAKE_PRIVATE wakes it.
        if (!slept) {
            atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                      memory_order_relaxed);
            // If kernelFutexWait returned EAGAIN (epoch already incremented),
            // `stopThreads == false` MUST be immediately visible on re-check
            // (zero infinite spurious EAGAIN spin loop under RC11/ARMv8).
            if (calledFutex) {
                assert(
                    !atomic_load_explicit(&stopThreads, memory_order_acquire));
            }
        }
    }
    return NULL;
}

static void *gcReleaser(void *arg) {
    (void)arg;
    // Exact mirror of `HelixSynchronizer_Release()`
    // (`HelixSynchronizer.c:914-968`):
    atomic_store_explicit(&stopThreads, false, memory_order_release);
    atomic_fetch_add_explicit(&g_helixResumeEpoch, 1U, EPOCH_ORDER);
    uint32_t deferredFutexWaiters =
        atomic_load_explicit(&g_helixResumeWaiters, WAITER_ORDER);
    if (deferredFutexWaiters > 0U) {
        kernelFutexWakeAll();
    }
    return NULL;
}

int main(void) {
    int id0 = 0, id1 = 1;
    pthread_t m0, m1, gc;
    pthread_create(&m0, NULL, mutatorWaiter, &id0);
    pthread_create(&m1, NULL, mutatorWaiter, &id1);
    pthread_create(&gc, NULL, gcReleaser, NULL);

    pthread_join(m0, NULL);
    pthread_join(m1, NULL);
    pthread_join(gc, NULL);

    // Every mutator must have either bypassed futex_wait (saw stopThreads=false
    // or EAGAIN on incremented epoch) OR been woken by FUTEX_WAKE_PRIVATE.
    assert(parked[0] == 0);
    assert(parked[1] == 0);
    return 0;
}

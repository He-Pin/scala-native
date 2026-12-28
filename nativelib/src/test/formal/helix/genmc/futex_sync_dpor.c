// =============================================================================
// Helix GC Layer 6 (GenMC RC11 DPOR): Per-CPU Bucket Futex / os_sync Resume
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixSynchronizer.c
//     - Synchronizer_yield()      (bounded acquire spin bypass before sleep)
//     - waitForResumption()       (per-CPU bucket epoch + mask Dekker sleep)
//     - HelixSynchronizer_Release (STW publish + remote-bucket-first wake)
//
// Models Linux `FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE` and macOS 14.4+
// `os_sync_wait_on_address` / `os_sync_wake_by_address_all` across 2 distinct
// per-CPU buckets (`g_helixResumeBucketEpoch[2]`) with per-bucket kernel
// waitqueue locks (`futexBucketLock[2]`).
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 mutators on
// distinct buckets (0 and 1) + 1 GC coordinator on bucket 1:
//   1. Zero lost wakeups: neither mutator ever remains parked after STW
//      release across spin-bypass, EAGAIN-mismatch, and futex-sleep paths.
//   2. STW publication visibility (`stwPayload == 0xDEADBEEFULL`, non-atomic)
//      with ZERO data races on ALL paths.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) drops `seq_cst` on
//      `stopThreads` / `g_helixResumeBucketMask` / `g_helixResumeBucketEpoch`;
//      GenMC RC11/ARMv8 MUST catch the lost wakeup!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#ifdef HELIX_GENMC_BROKEN_MODEL
#define EPOCH_ORDER memory_order_relaxed
#define MASK_ORDER memory_order_relaxed
#define STOP_RELEASE_ORDER memory_order_release
#define STOP_CHECK_ORDER memory_order_relaxed
#else
#define EPOCH_ORDER memory_order_seq_cst
#define MASK_ORDER memory_order_seq_cst
#define STOP_RELEASE_ORDER memory_order_seq_cst
#define STOP_CHECK_ORDER memory_order_seq_cst
#endif

static _Atomic(bool) stopThreads = true;
static _Atomic(uint32_t) g_helixResumeBucketEpoch[2] = {0U, 0U};
static _Atomic(uint64_t) g_helixResumeBucketMask = 0ULL;
static _Atomic(uint32_t) g_helixResumeWaiters = 0U;
// Non-atomic metadata published inside STW before releasing mutators (e.g.,
// armed csetTable / swapped cardTable).
static uint64_t stwPayload = 0ULL;

// Faithful model of per-bucket kernel waitqueue locks + parked state.
static pthread_mutex_t futexBucketLock[2] = {PTHREAD_MUTEX_INITIALIZER,
                                             PTHREAD_MUTEX_INITIALIZER};
static int parked[2] = {0, 0};

static bool kernelFutexWait(int bucket, int tid, uint32_t expectedEpoch) {
    pthread_mutex_lock(&futexBucketLock[bucket]);
    // Kernel reads *uaddr atomically under hash-bucket spinlock; returns
    // EAGAIN immediately if *uaddr != expectedEpoch.
    uint32_t curEpoch = atomic_load_explicit(&g_helixResumeBucketEpoch[bucket],
                                             memory_order_seq_cst);
    bool slept = false;
    if (curEpoch == expectedEpoch) {
        parked[tid] = 1;
        slept = true;
    }
    pthread_mutex_unlock(&futexBucketLock[bucket]);
    return slept;
}

static void kernelFutexWakeBucket(int bucket) {
    pthread_mutex_lock(&futexBucketLock[bucket]);
    parked[bucket] = 0;
    pthread_mutex_unlock(&futexBucketLock[bucket]);
}

static void *mutatorWaiter(void *arg) {
    int tid = *(int *)arg;
    int bucket = tid;
    uint64_t bucketBit = 1ULL << (uint32_t)bucket;
    // Bounded pre-sleep spin in `Synchronizer_yield()`: if STW releases during
    // spin, bypass bucket mask and futex entirely; acquire load of
    // `stopThreads == false` must still observe non-atomic `stwPayload`.
    for (int spin = 0; spin < 2; spin++) {
        if (!atomic_load_explicit(&stopThreads, memory_order_acquire)) {
            assert(stwPayload == 0xDEADBEEFULL);
            return NULL;
        }
    }
    // Exact mirror of `waitForResumption()` one-shot Dekker check:
    if (atomic_load_explicit(&stopThreads, memory_order_acquire)) {
        uint32_t epoch = atomic_load_explicit(&g_helixResumeBucketEpoch[bucket],
                                              EPOCH_ORDER);
        atomic_fetch_add_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_relaxed);
        atomic_fetch_or_explicit(&g_helixResumeBucketMask, bucketBit,
                                 MASK_ORDER);
        bool calledFutex = false;
        bool slept = false;
        if (atomic_load_explicit(&stopThreads, STOP_CHECK_ORDER)) {
            calledFutex = true;
            slept = kernelFutexWait(bucket, tid, epoch);
        }
        if (!slept) {
            atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                      memory_order_relaxed);
            // If kernelFutexWait returned EAGAIN (epoch already incremented),
            // `stopThreads == false` MUST be immediately visible on re-check.
            if (calledFutex) {
                assert(
                    !atomic_load_explicit(&stopThreads, memory_order_acquire));
            }
            assert(stwPayload == 0xDEADBEEFULL);
        }
    } else {
        assert(stwPayload == 0xDEADBEEFULL);
    }
    return NULL;
}

static void *gcReleaser(void *arg) {
    (void)arg;
    // Exact mirror of STW metadata publication + `HelixSynchronizer_Release()`:
    stwPayload = 0xDEADBEEFULL;
    atomic_store_explicit(&stopThreads, false, STOP_RELEASE_ORDER);
    uint64_t deferredBucketMask =
        atomic_exchange_explicit(&g_helixResumeBucketMask, 0ULL, MASK_ORDER);
    for (uint32_t b = 0U; b < 2U; b++) {
        if ((deferredBucketMask & (1ULL << b)) != 0ULL) {
            atomic_fetch_add_explicit(&g_helixResumeBucketEpoch[b], 1U,
                                      EPOCH_ORDER);
        }
    }
    // Coordinator runs on bucket 1: wake remote bucket 0 before self bucket 1.
    const uint32_t selfBucket = 1U;
    uint64_t otherMask = deferredBucketMask & ~(1ULL << selfBucket);
    if ((otherMask & 1ULL) != 0ULL) {
        kernelFutexWakeBucket(0);
    }
    if ((deferredBucketMask & (1ULL << selfBucket)) != 0ULL) {
        kernelFutexWakeBucket((int)selfBucket);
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
    // or EAGAIN on incremented epoch) OR been woken by per-bucket wake.
    assert(parked[0] == 0);
    assert(parked[1] == 0);
    return 0;
}

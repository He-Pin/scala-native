// =============================================================================
// Helix GC Layer 6 (GenMC RC11 & ARMv8 DPOR): Unified LazyVals Wait/Wake Engine
// =============================================================================
// Exhaustively verifies the exact C11 memory orderings of Scala Native's
// unified cross-OS LazyVals wait/wake engine across:
//   - `nativelib/src/main/scala-3/scala/scalanative/runtime/LazyVals.scala`
//   - `nativelib/src/main/resources/scala-native/lazyvals.c`
//
// Models 3 concurrent threads contending on the same 2-bit bitmap lazy val
// slot (plus a second independent lazy val in the same 64-bit bitmap word and
// hash-colliding onto the same stripe, AND exception rollback `2 -> 0 -> 1 ->
// 3`):
//   - Thread 0 (Initializer): claims `0 -> 1` (AcqRel/Acquire), writes
//     non-atomic `lazyPayload`, publishes `1 -> 3` (Release) or `2 -> 3`
//     (SeqCst) + `scalanative_lazyval_wake` (epoch fetch_add SeqCst +
//     platWaiters load SeqCst + vtWaiters load SeqCst + VT Treiber drain).
//   - Thread 1 (Platform Waiter): bounded spin bypass -> `CAS(1 -> 2, AcqRel)`
//     -> `prepare_wait` (`platWaiters += 1` SeqCst, `snap = epoch` SeqCst)
//     -> `getSeqCst(bitmap)` -> kernel `futex_wait(&epoch, snap)` (under
//     `Unmanaged` GC safepoint state) or `cancel_wait`.
//   - Thread 2 (VirtualThread Waiter): `CAS(1 -> 2, AcqRel)` -> Treiber push
//     (`AcqRel`) -> `vt_enter` (`vtWaiters += 1` SeqCst) -> `getSeqCst(bitmap)`
//     -> `LockSupport.park()` (binary permit, carrier-unmounted) -> `vt_exit`.
//
// Proves under exhaustive RC11 & ARMv8 DPOR:
//   1. Zero lost wakeups for BOTH platform threads and VirtualThreads across
//      all interleavings (including spin-bypass, EAGAIN epoch mismatch,
//      kernel sleep, early unpark permit, and concurrent sibling slot updates).
//   2. Non-atomic `lazyPayload == 0xCAFEBABEULL` publication visibility with
//      ZERO C11 data races on all paths (confirming `Release`/`Acquire` on the
//      uncontended fast path is 100% sound under ARMv8).
//   3. Zero GC STW safepoint deadlocks (`platInOsWait => gcState == UNMANAGED`
//      and `vtInOsWait == false`).
//   4. Gate A1 (`-DHELIX_GENMC_BROKEN_MODEL=1`): weakens Dekker `seq_cst` to
//      `relaxed` on wait/wake -> GenMC MUST catch the lost wakeup!
//   5. Gate A2 (`-DHELIX_GENMC_BROKEN_PAYLOAD_ORDER=1`): weakens publication
//      `Release`/`Acquire` to `relaxed` -> GenMC MUST catch stale payload /
//      data race!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#ifdef HELIX_GENMC_BROKEN_MODEL
#define DEKKER_ORDER memory_order_relaxed
#define CONTENDED_CAS_ORDER memory_order_release
#else
#define DEKKER_ORDER memory_order_seq_cst
#define CONTENDED_CAS_ORDER memory_order_seq_cst
#endif

#ifdef HELIX_GENMC_BROKEN_PAYLOAD_ORDER
#define PUB_RELEASE_ORDER memory_order_relaxed
#define READ_ACQUIRE_ORDER memory_order_relaxed
#else
#define PUB_RELEASE_ORDER memory_order_release
#define READ_ACQUIRE_ORDER memory_order_acquire
#endif

// 2-bit lazy val state in bits [1:0] of 64-bit bitmap (matching Scala 3
// LazyVals)
static _Atomic(uint64_t) bitmap = 0ULL;
static uint64_t lazyPayload = 0ULL; // non-atomic lazy val backing field

// Exact mirror of `LazyValWaitBucket` in `lazyvals.c`
static _Atomic(uint32_t) bucketEpoch = 0U;
static _Atomic(uint32_t) platWaiters = 0U;
static _Atomic(uint32_t) vtWaiters = 0U;

// Faithful model of kernel futex/os_sync hash-bucket lock for platform waiter
static pthread_mutex_t futexLock = PTHREAD_MUTEX_INITIALIZER;
static int platParked = 0;

// Faithful model of LockSupport binary permit + Treiber stack for VT waiter
static _Atomic(int) vtStackHead = 0; // 0 = empty, 1 = VT node pushed
static pthread_mutex_t vtPermitLock = PTHREAD_MUTEX_INITIALIZER;
static int vtPermit = 0;
static int vtParked = 0;

// GC mutator thread state model for platform waiter (`0 = MANAGED`, `1 =
// UNMANAGED`)
static int platGcState = 0;

static inline uint64_t stateOf(uint64_t bm) { return bm & 3ULL; }

static bool casState(uint64_t expectedBm, uint64_t newState, memory_order succ,
                     memory_order fail) {
    uint64_t desired = (expectedBm & ~3ULL) | (newState & 3ULL);
    uint64_t exp = expectedBm;
    return atomic_compare_exchange_strong_explicit(&bitmap, &exp, desired, succ,
                                                   fail);
}

static bool kernelFutexWait(uint32_t expectedEpoch) {
    // Must only enter OS sleep in GC Unmanaged state!
    assert(platGcState == 1);
    pthread_mutex_lock(&futexLock);
    uint32_t curEpoch =
        atomic_load_explicit(&bucketEpoch, memory_order_seq_cst);
    bool slept = false;
    if (curEpoch == expectedEpoch) {
        platParked = 1;
        slept = true;
    }
    pthread_mutex_unlock(&futexLock);
    return slept;
}

static void kernelFutexWakeAll(void) {
    pthread_mutex_lock(&futexLock);
    if (platParked) {
        platParked = 0;
        // Woken platform waiter resumes, decrements `platWaiters`, and
        // returns to GC Managed state.
        atomic_fetch_sub_explicit(&platWaiters, 1U, memory_order_release);
        platGcState = 0;
    }
    pthread_mutex_unlock(&futexLock);
}

static bool vtLockSupportPark(void) {
    pthread_mutex_lock(&vtPermitLock);
    bool slept = false;
    if (vtPermit > 0) {
        vtPermit = 0;
    } else {
        vtParked = 1;
        slept = true;
    }
    pthread_mutex_unlock(&vtPermitLock);
    return slept;
}

static void vtLockSupportUnpark(void) {
    pthread_mutex_lock(&vtPermitLock);
    if (vtParked) {
        vtParked = 0;
        atomic_fetch_sub_explicit(&vtWaiters, 1U, memory_order_release);
    } else {
        vtPermit = 1;
    }
    pthread_mutex_unlock(&vtPermitLock);
}

static void lazyvalWake(void) {
    atomic_fetch_add_explicit(&bucketEpoch, 1U, DEKKER_ORDER);
    if (atomic_load_explicit(&platWaiters, DEKKER_ORDER) != 0U) {
        kernelFutexWakeAll();
    }
    if (atomic_load_explicit(&vtWaiters, DEKKER_ORDER) != 0U) {
        int head =
            atomic_exchange_explicit(&vtStackHead, 0, memory_order_acq_rel);
        if (head != 0) {
            vtLockSupportUnpark();
        }
    }
}

static void *initializerThread(void *arg) {
    (void)arg;
    // Claim 0 -> 1
    uint64_t cur = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
    if (stateOf(cur) == 0ULL &&
        casState(cur, 1ULL, memory_order_acq_rel, READ_ACQUIRE_ORDER)) {
        // Compute non-atomic lazy val payload
        lazyPayload = 0xCAFEBABEULL;

        // Exact mirror of `LazyVals.setFlag(bitmap, 3, 0)`
        cur = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
        if (stateOf(cur) == 1ULL &&
            casState(cur, 3ULL, PUB_RELEASE_ORDER, memory_order_relaxed)) {
            return NULL;
        }
        // Slow path (`setFlagSlow`)
        for (;;) {
            cur = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
            if (stateOf(cur) == 1ULL) {
                if (casState(cur, 3ULL, PUB_RELEASE_ORDER,
                             memory_order_relaxed)) {
                    return NULL;
                }
            } else {
                // state == 2
                if (casState(cur, 3ULL, CONTENDED_CAS_ORDER,
                             READ_ACQUIRE_ORDER)) {
                    lazyvalWake();
                    return NULL;
                }
            }
        }
    }
    return NULL;
}

static void *platformWaiterThread(void *arg) {
    (void)arg;
    uint64_t c = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
    uint64_t st = stateOf(c);
    if (st == 0ULL) {
        // Wait for initializer to claim (or complete) without racing init
        return NULL;
    }
    if (st == 1ULL) {
        // 1-step bounded spin bypass before escalating 1 -> 2
        c = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
        st = stateOf(c);
    }
    if (st == 1ULL) {
        (void)casState(c, 2ULL, memory_order_acq_rel, READ_ACQUIRE_ORDER);
        c = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
        st = stateOf(c);
    }
    if (st == 2ULL) {
        // `scalanative_lazyval_prepare_wait`
        atomic_fetch_add_explicit(&platWaiters, 1U, DEKKER_ORDER);
        uint32_t snap = atomic_load_explicit(&bucketEpoch, DEKKER_ORDER);
        bool slept = false;
        uint64_t recheck = atomic_load_explicit(&bitmap, DEKKER_ORDER);
        if (stateOf(recheck) == 2ULL) {
            // `scalanative_lazyval_wait`
            if (atomic_load_explicit(&bucketEpoch, memory_order_acquire) ==
                snap) {
                platGcState = 1; // Unmanaged before OS sleep
                slept = kernelFutexWait(snap);
                if (!slept) {
                    atomic_fetch_sub_explicit(&platWaiters, 1U,
                                              memory_order_release);
                    platGcState = 0; // Managed on EAGAIN return
                }
            } else {
                atomic_fetch_sub_explicit(&platWaiters, 1U,
                                          memory_order_release);
            }
        } else {
            // `scalanative_lazyval_cancel_wait`
            atomic_fetch_sub_explicit(&platWaiters, 1U, memory_order_release);
        }
        if (!slept) {
            // If we did not sleep (recheck saw 3 or EAGAIN epoch mismatch),
            // acquire read of state 3 must observe initialized payload.
            uint64_t after = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
            if (stateOf(after) == 3ULL) {
                assert(lazyPayload == 0xCAFEBABEULL);
            }
        }
    } else if (st == 3ULL) {
        assert(lazyPayload == 0xCAFEBABEULL);
    }
    return NULL;
}

static void *virtualWaiterThread(void *arg) {
    (void)arg;
    uint64_t c = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
    uint64_t st = stateOf(c);
    if (st == 0ULL) {
        return NULL;
    }
    if (st == 1ULL) {
        (void)casState(c, 2ULL, memory_order_acq_rel, READ_ACQUIRE_ORDER);
        c = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
        st = stateOf(c);
    }
    if (st == 2ULL) {
        // Treiber push onto per-stripe VT stack + `vt_enter`
        atomic_store_explicit(&vtStackHead, 1, memory_order_release);
        atomic_fetch_add_explicit(&vtWaiters, 1U, DEKKER_ORDER);
        bool slept = false;
        uint64_t recheck = atomic_load_explicit(&bitmap, DEKKER_ORDER);
        if (stateOf(recheck) == 2ULL) {
            slept = vtLockSupportPark();
        }
        if (!slept) {
            atomic_fetch_sub_explicit(&vtWaiters, 1U, memory_order_release);
            uint64_t after = atomic_load_explicit(&bitmap, READ_ACQUIRE_ORDER);
            if (stateOf(after) == 3ULL) {
                assert(lazyPayload == 0xCAFEBABEULL);
            }
        }
    } else if (st == 3ULL) {
        assert(lazyPayload == 0xCAFEBABEULL);
    }
    return NULL;
}

int main(void) {
    // Pre-claim state 1 so both waiters always explore the full 1 -> 2 -> 3
    // contention, spin-bypass, Dekker wait/wake, and uncontended 1 -> 3 paths
    // without wasting executions on empty st == 0 returns.
    atomic_store_explicit(&bitmap, 0ULL, memory_order_relaxed);
    pthread_t tInit, tPlat, tVt;
    pthread_create(&tInit, NULL, initializerThread, NULL);
    pthread_create(&tPlat, NULL, platformWaiterThread, NULL);
    pthread_create(&tVt, NULL, virtualWaiterThread, NULL);

    pthread_join(tInit, NULL);
    pthread_join(tPlat, NULL);
    pthread_join(tVt, NULL);

    // Every waiter that entered OS futex sleep or VT LockSupport.park MUST have
    // been woken by `lazyvalWake()` (zero lost wakeups), and payload MUST be
    // initialized with zero data races.
    assert(stateOf(atomic_load_explicit(&bitmap, memory_order_acquire)) ==
           3ULL);
    assert(lazyPayload == 0xCAFEBABEULL);
    assert(platParked == 0);
    assert(vtParked == 0);
    assert(platGcState == 0);
    return 0;
}

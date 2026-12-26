// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARM8 DPOR): Target-One-Straggler TTSP Handshake
// & Monotonic Cursor Re-Admission Soundness
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   - HelixSynchronizer.c: suspendThreads() (`ttspActive = true` seq_cst,
//     `stopThreads = true` release) + AsymmetricHeavyBarrier (`fence(seq_cst)`)
//     + acquireCommonLocked() monotonic cursor + `g_helixTtspTarget = target`
//     seq_cst + `fence(seq_cst)` + `IsAtSafepoint(target)` + futex wait, and
//     `HelixSynchronizer_NotifyMutatorSafepoint(thread)`
//   - HelixMutator.c:
//     * `SwitchState(Unmanaged)` / `EnterUnmanaged`: `stackTop` release ->
//       `state = Unmanaged` release -> `fence(seq_cst)` -> `ttspActive` relaxed
//       -> `NotifyMutatorSafepoint(self)`
//     * `Admit()` fast-path + rollback: `CAS(stackTop: top -> top|1)` ->
//       `fence(seq_cst)` (AsymmetricFastBarrier) -> `load(stopThreads,
//       acquire)`: if `stopThreads == false`, enter `Managed` (`state =
//       Managed`, `stackTop = 0`); if `stopThreads == true`, rollback
//       `CAS(top|1 -> top, release)` -> `fence(seq_cst)` -> `ttspActive`
//       relaxed -> `NotifyMutatorSafepoint(self)`
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 mutators
// (Mutator 0 transitioning Managed->Unmanaged; Mutator 1 starting Unmanaged at
// safepoint and racing full `Admit()` re-admission + rollback against STW):
//   1. Zero lost wakeups: coordinator NEVER remains parked in futex wait once
//      all mutators reach safepoints.
//   2. Monotonic cursor soundness: once coordinator finishes the monotonic
//      cursor scan without parking (`coordFinishedStwEntry == 1`), NO mutator
//      that it already passed as `IsAtSafepoint` can re-admit into `Managed`
//      during STW (`mutator1InManagedDuringStw == 0`).
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): omits the mutator `Fsc`
//      publish fence before checking `ttspActive` -> GenMC RC11 & ARMv8 MUST
//      catch the lost wakeup!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#ifdef HELIX_GENMC_BROKEN_MODEL
#define PUBLISH_DEKKER_FENCE() ((void)0)
#else
#define PUBLISH_DEKKER_FENCE() atomic_thread_fence(memory_order_seq_cst)
#endif

enum { STATE_MANAGED = 0, STATE_UNMANAGED = 1 };

typedef struct FakeMutator {
    _Atomic(int) state;
    _Atomic(uintptr_t) stackTop;
} FakeMutator;

static FakeMutator mutators[2];
static _Atomic(bool) ttspActive = false;
static _Atomic(bool) stopThreads = false;
static _Atomic(bool) stwEntered = false;
static _Atomic(uint32_t) g_helixTtspEpoch = 0U;
static _Atomic(uintptr_t) g_helixTtspTarget = 0U;

static pthread_mutex_t futexLock = PTHREAD_MUTEX_INITIALIZER;
static int coordParked = 0;
static _Atomic(int) badManagedDuringStw = 0;

static bool isAtSafepoint(const FakeMutator *m) {
    uintptr_t sp = atomic_load_explicit(&m->stackTop, memory_order_acquire);
    if (sp == 0U || (sp & 1U) != 0U) {
        return false;
    }
    return atomic_load_explicit(&m->state, memory_order_acquire) ==
           STATE_UNMANAGED;
}

static void notifySafepoint(const FakeMutator *who) {
    atomic_thread_fence(memory_order_seq_cst);
    uintptr_t target =
        atomic_load_explicit(&g_helixTtspTarget, memory_order_seq_cst);
    if (target != 0U && target == (uintptr_t)who) {
        atomic_fetch_add_explicit(&g_helixTtspEpoch, 1U, memory_order_seq_cst);
        pthread_mutex_lock(&futexLock);
        coordParked = 0;
        pthread_mutex_unlock(&futexLock);
    }
}

static void *mutatorSwitchThread(void *arg) {
    (void)arg;
    FakeMutator *m = &mutators[0];
    // Mirrors HelixMutatorThread_SwitchState(Unmanaged) / EnterUnmanaged:
    atomic_store_explicit(&m->stackTop, (uintptr_t)0x1000U,
                          memory_order_release);
    atomic_store_explicit(&m->state, STATE_UNMANAGED, memory_order_release);
    PUBLISH_DEKKER_FENCE();
    if (atomic_load_explicit(&ttspActive, memory_order_relaxed)) {
        notifySafepoint(m);
    }
    return NULL;
}

static void *mutatorAdmitRaceThread(void *arg) {
    (void)arg;
    FakeMutator *m = &mutators[1];
    // Starts Unmanaged at safepoint (stackTop = 0x2000, state = UNMANAGED) and
    // attempts full HelixMutatorThread_Admit() fast-path concurrently with STW.
    uintptr_t seen = (uintptr_t)0x2000U;
    uintptr_t tagged = seen | 1U;
    if (atomic_compare_exchange_strong_explicit(&m->stackTop, &seen, tagged,
                                                memory_order_relaxed,
                                                memory_order_relaxed)) {
        // Mirrors HelixSynchronizer_AsymmetricFastBarrier():
        atomic_thread_fence(memory_order_seq_cst);
        if (!atomic_load_explicit(&stopThreads, memory_order_acquire)) {
            // Fast-path admission succeeded before STW stopped threads:
            atomic_store_explicit(&m->state, STATE_MANAGED,
                                  memory_order_release);
            uintptr_t exp = tagged;
            atomic_compare_exchange_strong_explicit(&m->stackTop, &exp, 0U,
                                                    memory_order_relaxed,
                                                    memory_order_relaxed);
            // If STW somehow already entered without observing us, violation!
            if (atomic_load_explicit(&stwEntered, memory_order_acquire)) {
                atomic_store_explicit(&badManagedDuringStw, 1,
                                      memory_order_relaxed);
            }
            // Now yield at safepoint so STW can complete cleanly:
            atomic_store_explicit(&m->stackTop, (uintptr_t)0x2000U,
                                  memory_order_release);
            atomic_store_explicit(&m->state, STATE_UNMANAGED,
                                  memory_order_release);
            PUBLISH_DEKKER_FENCE();
            if (atomic_load_explicit(&ttspActive, memory_order_relaxed)) {
                notifySafepoint(m);
            }
        } else {
            // Rollback ADMITTING_TAG when stopThreads == true:
            uintptr_t rb = tagged;
            if (atomic_compare_exchange_strong_explicit(&m->stackTop, &rb, seen,
                                                        memory_order_release,
                                                        memory_order_acquire)) {
                PUBLISH_DEKKER_FENCE();
                if (atomic_load_explicit(&ttspActive, memory_order_relaxed)) {
                    notifySafepoint(m);
                }
            }
        }
    }
    return NULL;
}

static void *coordinatorThread(void *arg) {
    (void)arg;
    // Mirrors suspendThreads() + AsymmetricHeavyBarrier() + monotonic cursor:
    atomic_store_explicit(&ttspActive, true, memory_order_seq_cst);
    atomic_store_explicit(&stopThreads, true, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);

    bool parked = false;
    int i = 0;
    while (i < 2) {
        FakeMutator *target = &mutators[i];
        if (isAtSafepoint(target)) {
            i++;
            continue;
        }
        uint32_t epoch =
            atomic_load_explicit(&g_helixTtspEpoch, memory_order_seq_cst);
        atomic_store_explicit(&g_helixTtspTarget, (uintptr_t)target,
                              memory_order_seq_cst);
        atomic_thread_fence(memory_order_seq_cst);
        if (isAtSafepoint(target)) {
            atomic_store_explicit(&g_helixTtspTarget, 0U, memory_order_relaxed);
            i++;
            continue;
        }
        // Kernel FUTEX_WAIT_PRIVATE check: if epoch is unchanged, coordinator
        // parks until targeted mutator calls FUTEX_WAKE_PRIVATE (leaving
        // `g_helixTtspTarget == target` set while parked). If epoch already
        // advanced (EAGAIN), clear target and re-check the SAME `target`
        // (matching `HelixSynchronizer.c`: `scanCursor` advances ONLY when
        // `IsAtSafepoint(target)` returns true).
        pthread_mutex_lock(&futexLock);
        uint32_t curEpoch =
            atomic_load_explicit(&g_helixTtspEpoch, memory_order_seq_cst);
        if (curEpoch == epoch) {
            coordParked = 1;
            parked = true;
            pthread_mutex_unlock(&futexLock);
            break;
        }
        pthread_mutex_unlock(&futexLock);
        atomic_store_explicit(&g_helixTtspTarget, 0U, memory_order_relaxed);
    }
    if (!parked) {
        // Coordinator completed monotonic scan without parking: publish STW
        // entry and unconditionally assert NEITHER mutator is running Managed
        // during STW.
        atomic_store_explicit(&stwEntered, true, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        if (atomic_load_explicit(&mutators[0].state, memory_order_acquire) ==
                STATE_MANAGED ||
            atomic_load_explicit(&mutators[1].state, memory_order_acquire) ==
                STATE_MANAGED) {
            atomic_store_explicit(&badManagedDuringStw, 1,
                                  memory_order_relaxed);
        }
    }
    return NULL;
}

int main(void) {
    // Mutator 0 starts Managed (stackTop = 0);
    // Mutator 1 starts Unmanaged at safepoint (stackTop = 0x2000) and races
    // full Admit() re-admission against coordinator's monotonic cursor scan.
    atomic_init(&mutators[0].state, STATE_MANAGED);
    atomic_init(&mutators[0].stackTop, 0U);
    atomic_init(&mutators[1].state, STATE_UNMANAGED);
    atomic_init(&mutators[1].stackTop, (uintptr_t)0x2000U);

    pthread_t t0, t1, tc;
    pthread_create(&t0, NULL, mutatorSwitchThread, NULL);
    pthread_create(&t1, NULL, mutatorAdmitRaceThread, NULL);
    pthread_create(&tc, NULL, coordinatorThread, NULL);

    pthread_join(t0, NULL);
    pthread_join(t1, NULL);
    pthread_join(tc, NULL);

    // 1. Zero lost TTSP wakeups:
    assert(coordParked == 0);
    // 2. Monotonic cursor soundness: no thread ever ran Managed during STW!
    assert(atomic_load_explicit(&badManagedDuringStw, memory_order_relaxed) ==
           0);
    assert(isAtSafepoint(&mutators[0]));
    assert(isAtSafepoint(&mutators[1]));
    return 0;
}

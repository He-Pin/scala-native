// =============================================================================
// Helix GC Layer 6 (GenMC RC11 & ARMv8 DPOR): Symmetric seq_cst Admit CAS &
// Demand-Armed Safepoint Trap Page (`HelixMutatorThread_Admit` vs
// `acquireCommonLocked` / `HelixSynchronizer_Release`)
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixMutator.c
//     - HelixMutatorThread_Admit() (`HELIX_ADMIT_CAS_IMPLIES_SEQ_CST` path:
//         CAS(&stackTop, seen -> tagged, seq_cst, relaxed) ->
//         load(&stopThreads, seq_cst) -> state=Managed release ->
//         CAS(&stackTop, tagged -> 0, relaxed, relaxed); rollback release on
//         stopThreads==true)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixSynchronizer.c
//     - publishStopFlags()        (stopThreads = true, seq_cst)
//     - AsymmetricHeavyBarrier()  (atomic_thread_fence(seq_cst))
//     - acquireCommonLocked()     (demand-armed `trapArmed`: skip arming when
//                                  every mutator is already `isAtSafepoint`;
//                                  arm once on first `!isAtSafepoint`)
//     - HelixSynchronizer_Release() (conditional disarm + stopThreads=false)
//
// Proves under exhaustive RC11 & ARMv8 DPOR across 2 mutators + 1 coordinator:
//   1. When both mutators are already at safepoints after `stopThreads = true`
//      + `fence(seq_cst)`, skipping trap arming (`trapArmed == false`) still
//      guarantees strict STW mutual exclusion (zero mutator enters Managed CS
//      or races on non-atomic `managedHeapWord` / `registersCaptured`).
//   2. When Mutator 0 is executing Managed code (`!isAtSafepoint`), the
//      coordinator reliably arms `trapArmed = true` and stops Mutator 0 with
//      zero livelock and zero non-atomic data races.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): downgrades Admit's CAS +
//      `stopThreads` load to `relaxed` / `acquire` without a StoreLoad barrier
//      (simulating dropping `membarrier` without `seq_cst` CAS); GenMC MUST
//      catch concurrent Managed mutation during STW under both RC11 and ARMv8.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum { STATE_UNMANAGED = 0, STATE_MANAGED = 1 };

#define BASE_STACK_TOP ((intptr_t)0x2000)
#define ADMITTING_TAG ((intptr_t)1)

typedef struct MutatorSlot {
    _Atomic(int) state;
    _Atomic(intptr_t) stackTop;
    _Atomic(int) inManagedCS;
    uint64_t registersCaptured;
    uint64_t managedHeapWord;
} MutatorSlot;

static MutatorSlot mutators[2];
static _Atomic(bool) stopThreads = false;
static _Atomic(bool) trapArmed = false;
static pthread_mutex_t mutatorThreadsLock = PTHREAD_MUTEX_INITIALIZER;

static bool isAtSafepoint(MutatorSlot *m) {
    intptr_t sp = atomic_load_explicit(&m->stackTop, memory_order_acquire);
    if (sp == 0 || (sp & ADMITTING_TAG)) {
        return false;
    }
    return atomic_load_explicit(&m->state, memory_order_acquire) ==
           STATE_UNMANAGED;
}

static void switchToUnmanaged(MutatorSlot *m, uint64_t regSnapshot) {
    m->registersCaptured = regSnapshot;
    atomic_store_explicit(&m->stackTop, BASE_STACK_TOP, memory_order_release);
    atomic_store_explicit(&m->state, STATE_UNMANAGED, memory_order_release);
}

static void admitMutator(MutatorSlot *m) {
    intptr_t seen = atomic_load_explicit(&m->stackTop, memory_order_relaxed);
    intptr_t top = seen & ~ADMITTING_TAG;
    intptr_t tagged = top | ADMITTING_TAG;
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken model: relaxed CAS + acquire load with NO asymmetric membarrier
    // and NO seq_cst StoreLoad barrier on Admit.
    if (top != 0 && atomic_compare_exchange_strong_explicit(
                        &m->stackTop, &seen, tagged, memory_order_relaxed,
                        memory_order_relaxed)) {
        if (!atomic_load_explicit(&stopThreads, memory_order_acquire)) {
#else
    // Production `HELIX_ADMIT_CAS_IMPLIES_SEQ_CST` Dekker side: `seq_cst` CAS
    // (`lock cmpxchg` on x86/x86_64) followed by `seq_cst` load of
    // `stopThreads`.
    if (top != 0 && atomic_compare_exchange_strong_explicit(
                        &m->stackTop, &seen, tagged, memory_order_seq_cst,
                        memory_order_relaxed)) {
        if (!atomic_load_explicit(&stopThreads, memory_order_seq_cst)) {
#endif
            atomic_store_explicit(&m->state, STATE_MANAGED,
                                  memory_order_release);
            intptr_t expected = tagged;
            if (atomic_compare_exchange_strong_explicit(&m->stackTop, &expected,
                                                        0, memory_order_relaxed,
                                                        memory_order_relaxed) ||
                expected == 0) {
                return;
            }
        } else {
            intptr_t rollbackExpected = tagged;
            (void)atomic_compare_exchange_strong_explicit(
                &m->stackTop, &rollbackExpected, top, memory_order_release,
                memory_order_acquire);
        }
    }

    // Slow path: synchronize on mutatorThreadsLock until STW releases.
    pthread_mutex_lock(&mutatorThreadsLock);
    assert(!atomic_load_explicit(&stopThreads, memory_order_acquire));
    atomic_store_explicit(&m->stackTop, 0, memory_order_relaxed);
    atomic_store_explicit(&m->state, STATE_MANAGED, memory_order_release);
    pthread_mutex_unlock(&mutatorThreadsLock);
}

// Mutator 0 starts Unmanaged and attempts lock-free `seq_cst` Admit
// concurrently with coordinator's demand-armed STW.
static void *admittingMutatorThread(void *arg) {
    (void)arg;
    MutatorSlot *m = &mutators[0];
    admitMutator(m);

    atomic_store_explicit(&m->inManagedCS, 1, memory_order_relaxed);
    m->managedHeapWord = 0x101ULL;
    atomic_store_explicit(&m->inManagedCS, 0, memory_order_relaxed);

    // Poll safepoint trap page before returning to Unmanaged.
    if (atomic_load_explicit(&trapArmed, memory_order_acquire)) {
        switchToUnmanaged(m, 0xA001ULL);
    } else {
        switchToUnmanaged(m, 0xA002ULL);
    }
    return NULL;
}

// Mutator 1 starts Managed and only yields to Unmanaged once either the
// demand-armed trap page fires (`trapArmed == true`) or its bounded work
// slice completes (checking trap page between steps).
static void *managedMutatorThread(void *arg) {
    (void)arg;
    MutatorSlot *m = &mutators[1];

    atomic_store_explicit(&m->inManagedCS, 1, memory_order_relaxed);
    m->managedHeapWord = 0x202ULL;
    atomic_store_explicit(&m->inManagedCS, 0, memory_order_relaxed);

    // Hardware safepoint poll: if coordinator armed the trap page, trap to
    // Unmanaged immediately; otherwise complete work and exit Managed cleanly.
    if (atomic_load_explicit(&trapArmed, memory_order_acquire)) {
        switchToUnmanaged(m, 0xB001ULL);
        return NULL;
    }
    switchToUnmanaged(m, 0xB002ULL);
    return NULL;
}

static void *coordinatorThread(void *arg) {
    (void)arg;
    pthread_mutex_lock(&mutatorThreadsLock);
    atomic_store_explicit(&stopThreads, true, memory_order_seq_cst);
    atomic_thread_fence(memory_order_seq_cst);

    bool armedThisPause = false;
    for (int i = 0; i < 2; i++) {
        if (!isAtSafepoint(&mutators[i])) {
            if (!armedThisPause) {
                atomic_store_explicit(&trapArmed, true, memory_order_release);
                armedThisPause = true;
            }
            while (!isAtSafepoint(&mutators[i])) {
                // Pure spin-wait (no side effects inside loop body).
            }
        }
    }

    // STW critical section (valid whether `armedThisPause` is false or true):
    // zero mutator may be in Managed state or racing on non-atomic heap/reg
    // words.
    for (int i = 0; i < 2; i++) {
        assert(atomic_load_explicit(&mutators[i].inManagedCS,
                                    memory_order_relaxed) == 0);
        assert(atomic_load_explicit(&mutators[i].state, memory_order_acquire) ==
               STATE_UNMANAGED);
        uint64_t r = mutators[i].registersCaptured;
        uint64_t h = mutators[i].managedHeapWord;
        assert(r == 0xDEAD00ULL || r == 0xA001ULL || r == 0xA002ULL ||
               r == 0xB001ULL || r == 0xB002ULL);
        assert(h == 0ULL || h == 0x101ULL || h == 0x202ULL);
    }

    if (armedThisPause) {
        atomic_store_explicit(&trapArmed, false, memory_order_release);
    }
    atomic_store_explicit(&stopThreads, false, memory_order_release);
    pthread_mutex_unlock(&mutatorThreadsLock);
    return NULL;
}

int main(void) {
    // Mutator 0 starts Unmanaged (tests demand-armed quiescent exclusion +
    // lock-free seq_cst Admit Dekker race).
    atomic_init(&mutators[0].state, STATE_UNMANAGED);
    atomic_init(&mutators[0].stackTop, BASE_STACK_TOP);
    atomic_init(&mutators[0].inManagedCS, 0);
    mutators[0].registersCaptured = 0xDEAD00ULL;
    mutators[0].managedHeapWord = 0ULL;

    // Mutator 1 starts Managed (tests demand-armed trap activation when an
    // active mutator has not reached safepoint yet).
    atomic_init(&mutators[1].state, STATE_MANAGED);
    atomic_init(&mutators[1].stackTop, 0);
    atomic_init(&mutators[1].inManagedCS, 0);
    mutators[1].registersCaptured = 0xDEAD00ULL;
    mutators[1].managedHeapWord = 0ULL;

    pthread_t t0, t1, tc;
    assert(pthread_create(&t0, NULL, admittingMutatorThread, NULL) == 0);
    assert(pthread_create(&t1, NULL, managedMutatorThread, NULL) == 0);
    assert(pthread_create(&tc, NULL, coordinatorThread, NULL) == 0);

    assert(pthread_join(t0, NULL) == 0);
    assert(pthread_join(t1, NULL) == 0);
    assert(pthread_join(tc, NULL) == 0);
    return 0;
}

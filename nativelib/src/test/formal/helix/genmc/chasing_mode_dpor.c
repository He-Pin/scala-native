// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Chasing-Mode Stall Lifecycle
// =============================================================================
// Mirrors exact C11 atomic memory orders & workerLock serialization from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixAlloc.c
//     - handleAllocationStall()
//   nativelib/src/main/resources/scala-native/gc/helix/HelixWorkers.c
//     - HelixHeap_EnterChasingMode()
//     - HelixHeap_LeaveChasingMode()
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 3 stalling
// mutators (`m0`, `m1`, `m2`):
//   1. Zero chasingMode leak: when all stalled mutators exit
//      (`stalledMutators == 0`), `chasingMode` MUST be `false` — even when
//      Mutator A entered first (`prevStalled == 0`, `enteredChasing == false`),
//      Mutator B entered chasing (`prevStalled > 0`) and exited first, and
//      Mutator A exited on step 0 without having called EnterChasingMode.
//   2. Zero premature chasingMode clear: while a mutator holds `+1` in
//      `stalledMutators` and has completed `EnterChasingMode`, a concurrent
//      exiting mutator from a prior stall wave MUST NOT clear `chasingMode`.
//   3. Gate A negative self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1`: restores the legacy `&&
//      enteredChasing`
//        exit guard -> GenMC MUST catch the `chasingMode == true` leak!
//      - `-DHELIX_GENMC_BROKEN_RACE_MODEL=1`: drops `workerLock` +
//        `stalledMutators == 0` recheck in `LeaveChasingMode` -> GenMC MUST
//        catch the premature-clear race against an active chasing mutator!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

static _Atomic(uint64_t) stalledMutators = 0U;
static _Atomic(bool) chasingMode = false;
static pthread_mutex_t workerLock = PTHREAD_MUTEX_INITIALIZER;

static void enterChasingMode(void) {
#ifdef HELIX_GENMC_BROKEN_RACE_MODEL
    atomic_exchange_explicit(&chasingMode, true, memory_order_acq_rel);
#else
    pthread_mutex_lock(&workerLock);
    atomic_exchange_explicit(&chasingMode, true, memory_order_acq_rel);
    pthread_mutex_unlock(&workerLock);
#endif
}

static void leaveChasingMode(void) {
#ifdef HELIX_GENMC_BROKEN_RACE_MODEL
    atomic_store_explicit(&chasingMode, false, memory_order_release);
#else
    pthread_mutex_lock(&workerLock);
    if (atomic_load_explicit(&stalledMutators, memory_order_acquire) == 0U) {
        atomic_store_explicit(&chasingMode, false, memory_order_release);
    }
    pthread_mutex_unlock(&workerLock);
#endif
}

static void runStallCycle(bool forceStep1Chasing, bool verifyLiveChasing) {
    uint64_t prevStalled =
        atomic_fetch_add_explicit(&stalledMutators, 1U, memory_order_acq_rel);
    bool enteredChasing = false;
    if (prevStalled > 0U || forceStep1Chasing) {
        enterChasingMode();
        enteredChasing = true;
    }

    if (verifyLiveChasing) {
        // This mutator still holds +1 in `stalledMutators` and completed
        // `enterChasingMode()`: no exiting mutator may clear `chasingMode`
        // underneath us!
        assert(atomic_load_explicit(&chasingMode, memory_order_acquire));
    }

#ifdef HELIX_GENMC_BROKEN_MODEL
    if (atomic_fetch_sub_explicit(&stalledMutators, 1U, memory_order_acq_rel) ==
            1U &&
        enteredChasing) {
        leaveChasingMode();
    }
#else
    if (atomic_fetch_sub_explicit(&stalledMutators, 1U, memory_order_acq_rel) ==
            1U &&
        (enteredChasing ||
         atomic_load_explicit(&chasingMode, memory_order_acquire))) {
        leaveChasingMode();
    }
#endif
}

static void *mutatorStep0(void *arg) {
    (void)arg;
    runStallCycle(false, false);
    return NULL;
}

static void *mutatorChasing(void *arg) {
    (void)arg;
    runStallCycle(true, true);
    return NULL;
}

int main(void) {
    pthread_t m0, m1, m2;
    pthread_create(&m0, NULL, mutatorStep0, NULL);
    pthread_create(&m1, NULL, mutatorStep0, NULL);
    pthread_create(&m2, NULL, mutatorChasing, NULL);

    pthread_join(m0, NULL);
    pthread_join(m1, NULL);
    pthread_join(m2, NULL);

    assert(atomic_load_explicit(&stalledMutators, memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&chasingMode, memory_order_acquire));
    return 0;
}

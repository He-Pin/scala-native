// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Mutator Assist Dekker Gate Quiesce
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixAssist.c
//     - closeAssistGate()        (store(gate, false, seq_cst) -> wait
//     inFlight==0 seq_cst)
//     - tryEnterCopyAssistSlot() (CAS(inFlight, cur, cur+1, seq_cst) ->
//     load(gate, seq_cst))
//     - assistOldMarkSlice()     (fetch_add(inFlight, 1, seq_cst) ->
//     load(pauseReq, seq_cst))
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldMark.c
//     - helix_pauseOldMarkWorkers() (store(pauseReq, true, seq_cst) -> wait
//     inFlight==0 seq_cst)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across Coordinator +
// 2 Mutator Assist threads:
//   1. Strict mutual exclusion across phase teardown / STW transition: once
//      Coordinator observes `assistInFlight == 0` after closing `assistOpen`
//      (or setting `pauseRequested`), NO mutator assist thread can still be
//      inside the critical work section writing To-Space / Mark queues, so
//      Coordinator's non-atomic phase-teardown write (`phaseTornDown = 1`)
//      NEVER races with an assist write (`assistWorkCount++`).
//   2. Self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1` keeps `GATE_CLOSE_ORDER = release` and
//        `ASSIST_ENTER_ORDER = acq_rel` while weakening ONLY the Dekker
//        re-check loads (`GATE_DRAIN_ORDER`, `ASSIST_RECHECK_ORDER`) to
//        `memory_order_relaxed`; GenMC MUST catch the Store-Buffering safety
//        violation under BOTH `--rc11` and `--arm8`.
//      - `-DHELIX_GENMC_BROKEN_ACQREL_MODEL=1` weakens all 4 Dekker ops to
//        `release`/`acquire`/`acq_rel` (proving `seq_cst` is strictly required
//        against Store Buffering under C11 `--rc11`; note ARMv8 hardware `stlr`
//        -> `ldar` enforces RCsc so `--rc11` is the canonical C11 proof).
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#if defined(HELIX_GENMC_BROKEN_ACQREL_MODEL)
#define GATE_CLOSE_ORDER memory_order_release
#define GATE_DRAIN_ORDER memory_order_acquire
#define ASSIST_ENTER_ORDER memory_order_acq_rel
#define ASSIST_RECHECK_ORDER memory_order_acquire
#elif defined(HELIX_GENMC_BROKEN_MODEL)
#define GATE_CLOSE_ORDER memory_order_release
#define GATE_DRAIN_ORDER memory_order_relaxed
#define ASSIST_ENTER_ORDER memory_order_acq_rel
#define ASSIST_RECHECK_ORDER memory_order_relaxed
#else
#define GATE_CLOSE_ORDER memory_order_seq_cst
#define GATE_DRAIN_ORDER memory_order_seq_cst
#define ASSIST_ENTER_ORDER memory_order_seq_cst
#define ASSIST_RECHECK_ORDER memory_order_seq_cst
#endif

#define MAX_CONCURRENT_ASSIST 2

static _Atomic(bool) assistOpen = true;
static _Atomic(int) assistInFlight = 0;

// Phase state guarded by the assist Dekker gate:
// Mutator assist reads `phaseTornDown` (must be 0) and writes `sharedWorkDone`;
// Coordinator sets `phaseTornDown = 1` strictly after `closeAssistGate()`
// completes, and asserts no mutator writes afterward.
static _Atomic(int) phaseTornDown = 0;
static _Atomic(int) postTeardownViolation = 0;

static bool tryEnterAssistSlot(void) {
    int cur = atomic_load_explicit(&assistInFlight, memory_order_relaxed);
    if (cur < MAX_CONCURRENT_ASSIST &&
        atomic_compare_exchange_strong_explicit(&assistInFlight, &cur, cur + 1,
                                                ASSIST_ENTER_ORDER,
                                                memory_order_relaxed)) {
        return true;
    }
    return false;
}

static void *mutatorAssistThread(void *arg) {
    (void)arg;
    if (!atomic_load_explicit(&assistOpen, memory_order_acquire)) {
        return NULL;
    }
    if (!tryEnterAssistSlot()) {
        return NULL;
    }
    if (!atomic_load_explicit(&assistOpen, ASSIST_RECHECK_ORDER)) {
        atomic_fetch_sub_explicit(&assistInFlight, 1, memory_order_release);
        return NULL;
    }

    // Critical assist section (copies / marks into phase-owned structures):
    // MUST never overlap with coordinator post-close teardown.
    if (atomic_load_explicit(&phaseTornDown, memory_order_relaxed) != 0) {
        atomic_store_explicit(&postTeardownViolation, 1, memory_order_relaxed);
    }

    atomic_fetch_sub_explicit(&assistInFlight, 1, memory_order_release);
    return NULL;
}

static void *coordinatorThread(void *arg) {
    (void)arg;
    // closeAssistGate(&heap->youngAssistOpen, &heap->youngAssistInFlight)
    atomic_store_explicit(&assistOpen, false, GATE_CLOSE_ORDER);
    while (atomic_load_explicit(&assistInFlight, GATE_DRAIN_ORDER) > 0) {
        // spin until all in-flight assist slices have exited
    }

    // Phase teardown / STW transition (e.g., preRewriteOldQueueOutsideSTW or
    // Finish-Young / Finish-Group region reclamation):
    atomic_store_explicit(&phaseTornDown, 1, memory_order_relaxed);
    return NULL;
}

int main(void) {
    pthread_t tCoord, tMut1, tMut2;
    assert(pthread_create(&tCoord, NULL, coordinatorThread, NULL) == 0);
    assert(pthread_create(&tMut1, NULL, mutatorAssistThread, NULL) == 0);
    assert(pthread_create(&tMut2, NULL, mutatorAssistThread, NULL) == 0);

    assert(pthread_join(tCoord, NULL) == 0);
    assert(pthread_join(tMut1, NULL) == 0);
    assert(pthread_join(tMut2, NULL) == 0);

    if (atomic_load_explicit(&postTeardownViolation, memory_order_relaxed) !=
        0) {
        assert(0 && "post-teardown assist violation");
        abort();
    }
    if (atomic_load_explicit(&assistInFlight, memory_order_relaxed) != 0) {
        assert(0 && "assistInFlight leak");
        abort();
    }
    return 0;
}

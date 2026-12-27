// =============================================================================
// Helix GC Layer 6 (GenMC RC11 & ARMv8 DPOR): OOM Escalation Gap-Free Async
// Old GC Handoff, Entry-Target Monotonicity & Zero-Reclaim Publication
// (`HelixAlloc.c` vs `HelixWorkers.c` / `HelixOldEvac.c`)
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixAlloc.c
//     - helix_isGcActiveOrOldPending()  (acquire `bgRequestOld` ->
//                                        acquire `bgOldRunning` ->
//                                        acquire `oldGcActive`)
//     - helix_computeEntryOldTarget()   (acquire `c0 = oldGcCount` ->
//                                        acquire `oldGcActive || bgOldRunning`
//                                        -> acquire `c1 = oldGcCount`)
//     - helix_chooseAllocEscalation()   (acquire `oldGcCount` ->
//                                        acquire
//                                        `consecutiveZeroReclaimOldGcs`)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixWorkers.c
//     - oldBgThread handoff             (release `bgOldRunning = true` ->
//                                        acq_rel `bgRequestOld = false`)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldEvac.c
//     - final bookkeeping under regionLock:
//                                        release `consecutiveZeroReclaimOldGcs`
//                                        BEFORE `fetch_add(oldGcCount,
//                                        release)` BEFORE release `oldGcActive
//                                        = false` BEFORE release `bgOldRunning
//                                        = false`
//
// Proves under exhaustive RC11 & ARMv8 DPOR across 3 threads
// (requester mutator + oldBgThread + escalating sibling mutator):
//   1. Gap-free handoff: once `HelixHeap_RequestAsyncGC(false, true)` publishes
//      `bgRequestOld = true`, a sibling mutator observing that request can
//      NEVER observe `bgRequestOld == false && bgOldRunning == false &&
//      oldGcActive == false && oldGcCount < nextOldCount` (zero handoff blind
//      spot -> zero premature Full-STW escalation).
//   2. Release-acquire zero-reclaim visibility: whenever the sibling mutator
//      observes `oldGcCount == 2`, its subsequent acquire-load of
//      `consecutiveZeroReclaimOldGcs` MUST observe `2` (never stale `< 2`),
//      guaranteeing bounded termination on 100%-live heaps.
//   3. Exact `helix_computeEntryOldTarget` monotonicity: whenever the pre-entry
//      Old GC #2 (`oldGcCount: 1 -> 2`) is already active (`oldActive`) or
//      completed (`c1 >= 2`), `c0 -> oldActive -> c1 -> delta = (oldActive &&
//      c1 == c0) ? 2 : 1` ALWAYS returns `entryTarget >= 3`, so pre-entry
//      cycle #2 can NEVER satisfy `curOldGcCount >= entryTarget`.
//   4. Gate A negative self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1` reverses the observer's read order
//        (`bgOldRunning` before `bgRequestOld`) and publishes
//        `consecutiveZeroReclaimOldGcs` after `oldGcCount`;
//      - `-DHELIX_GENMC_BROKEN_TARGET_MODEL=1` (wired independently as Gate A2
//        in `scripts/check-helix-genmc.sh`) uses the broken post-`c1`
//        `oldActive` re-check;
//      GenMC MUST find a concrete counterexample for both under RC11 and ARMv8.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

static _Atomic(bool) bgRequestOld = false;
static _Atomic(bool) bgOldRunning = false;
static _Atomic(bool) oldGcActive = false;
static _Atomic(bool) reqPublished = false;
static _Atomic(uint64_t) oldGcCount = 1ULL;
static _Atomic(uint32_t) consecutiveZeroReclaimOldGcs = 1U;

static void *requesterMutator(void *arg) {
    (void)arg;
    // Mirrors `HelixHeap_RequestAsyncGC(heap, false, true)` inside
    // `handleAllocationStallEx(..., forceOld=true)`.
    atomic_store_explicit(&bgRequestOld, true, memory_order_release);
    atomic_store_explicit(&reqPublished, true, memory_order_release);
    return NULL;
}

static void *oldBgWorker(void *arg) {
    (void)arg;
    while (!atomic_load_explicit(&bgRequestOld, memory_order_acquire)) {
        // Pure spin-wait for GenMC spin-assume.
    }
    // Exact `HelixWorkers.c:908-911` reverse publication handoff:
    // publish `bgOldRunning = true` BEFORE clearing `bgRequestOld = false`.
    atomic_store_explicit(&bgOldRunning, true, memory_order_release);
    (void)atomic_exchange_explicit(&bgRequestOld, false, memory_order_acq_rel);

    // Exact `HelixOldEvac.c` cycle lifecycle: enter `oldGcActive`, then finish
    // a 2nd consecutive zero-reclaim Old GC.
    atomic_store_explicit(&oldGcActive, true, memory_order_release);
    uint32_t nextZeroCount = atomic_load_explicit(&consecutiveZeroReclaimOldGcs,
                                                  memory_order_relaxed) +
                             1U;
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken: publishes `oldGcCount` BEFORE `consecutiveZeroReclaimOldGcs`.
    (void)atomic_fetch_add_explicit(&oldGcCount, 1ULL, memory_order_release);
    atomic_store_explicit(&consecutiveZeroReclaimOldGcs, nextZeroCount,
                          memory_order_release);
#else
    // Production `HelixOldEvac.c`: publishes `consecutiveZeroReclaimOldGcs`
    // (release) BEFORE atomically incrementing `oldGcCount` (release).
    atomic_store_explicit(&consecutiveZeroReclaimOldGcs, nextZeroCount,
                          memory_order_release);
    (void)atomic_fetch_add_explicit(&oldGcCount, 1ULL, memory_order_release);
#endif
    atomic_store_explicit(&oldGcActive, false, memory_order_release);
    atomic_store_explicit(&bgOldRunning, false, memory_order_release);
    return NULL;
}

static void *siblingEscalatingMutator(void *arg) {
    (void)arg;
    while (!atomic_load_explicit(&reqPublished, memory_order_acquire)) {
        // Pure spin-wait until `bgRequestOld = true` has been published.
    }

    uint64_t c0 = atomic_load_explicit(&oldGcCount, memory_order_acquire);
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken: reads `bgOldRunning` BEFORE `bgRequestOld`, creating a handoff
    // blind spot when `oldBgWorker` flips `bgOldRunning=true ->
    // bgRequestOld=false` in between.
    bool running = atomic_load_explicit(&bgOldRunning, memory_order_acquire);
    bool pending = atomic_load_explicit(&bgRequestOld, memory_order_acquire);
    bool active = atomic_load_explicit(&oldGcActive, memory_order_acquire);
#else
    // Production `helix_isGcActiveOrOldPending`: reads `bgRequestOld` BEFORE
    // `bgOldRunning` BEFORE `oldGcActive` (exact reverse of `oldBgWorker`).
    bool pending = atomic_load_explicit(&bgRequestOld, memory_order_acquire);
    bool running = atomic_load_explicit(&bgOldRunning, memory_order_acquire);
    bool active = atomic_load_explicit(&oldGcActive, memory_order_acquire);
#endif
    uint64_t c1 = atomic_load_explicit(&oldGcCount, memory_order_acquire);
    uint32_t zeroCnt = atomic_load_explicit(&consecutiveZeroReclaimOldGcs,
                                            memory_order_acquire);

    int gcActiveOrPending = (int)pending | (int)running | (int)active;
    // Invariant 1 (Gap-free handoff): after `bgRequestOld = true` was
    // published, the sibling mutator must either see GC pending/active OR see
    // the completed Old GC (`c1 >= 2`).
    if (gcActiveOrPending == 0) {
        assert(c1 >= 2ULL);
    }

    // Invariant 2 (Zero stale zero-reclaim verdict): once `c1 >= 2`, the
    // sibling mutator MUST observe `consecutiveZeroReclaimOldGcs >= 2` so
    // `ChooseAllocEscalation` terminates cleanly into Full STW on 100%-live
    // heaps without launching a redundant 3rd zero-reclaim Old GC.
    if (c1 >= 2ULL) {
        assert(zeroCnt >= 2U);
    }

    // Invariant 3 (`helix_computeEntryOldTarget` monotonicity): whenever the
    // in-flight Old GC #2 is already active (`running || active`) or completed
    // (`c1 >= 2`), the computed fresh-Old target MUST be `>= 3` (never `== 2`,
    // which would let the pre-entry cycle satisfy `curOld >= entryTarget`).
    int oldActive = (int)active | (int)running;
    uint64_t delta = 1ULL;
#if defined(HELIX_GENMC_BROKEN_TARGET_MODEL)
    if (oldActive != 0) {
        bool reActive =
            atomic_load_explicit(&oldGcActive, memory_order_acquire);
        bool reRunning =
            atomic_load_explicit(&bgOldRunning, memory_order_acquire);
        if (((int)reActive | (int)reRunning) != 0) {
            delta = 2ULL;
        }
    }
#else
    if (oldActive != 0) {
        if (c1 == c0) {
            delta = 2ULL;
        }
    }
#endif
    uint64_t entryTarget = c1 + delta;
    if (oldActive != 0) {
        assert(entryTarget >= 3ULL);
    }
    if (c1 >= 2ULL) {
        assert(entryTarget >= 3ULL);
    }
    return NULL;
}

int main(void) {
    pthread_t tReq, tBg, tSib;
    assert(pthread_create(&tReq, NULL, requesterMutator, NULL) == 0);
    assert(pthread_create(&tBg, NULL, oldBgWorker, NULL) == 0);
    assert(pthread_create(&tSib, NULL, siblingEscalatingMutator, NULL) == 0);
    assert(pthread_join(tReq, NULL) == 0);
    assert(pthread_join(tBg, NULL) == 0);
    assert(pthread_join(tSib, NULL) == 0);
    return 0;
}

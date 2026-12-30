// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Pure 3-State 1C+
// `oldGroupCardSnapshot` Anti-Snowball Protocol
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   - HelixYoungGC.c: Preemptive Young GC #1 union-scans `cardSnapshot |
//     oldGroupCardSnapshot`, re-dirties surviving Old->Young cards via
//     `CAS(0 -> 2)` into `cardTable`, and sets `oldGroupSnapYoungConsumed =
//     true` (`release`) inside Finish-Young STW; Preemptive Young GC #2
//     observes `oldGroupSnapYoungConsumed == true` (`acquire`) and skips
//     `oldGroupCardSnapshot` (`oldGroupSnap = NULL`).
//   - HelixCollector.c (`inOldPhase4EvacWorker`):
//     * Phase 4.2 copies (`oldGroupPhase43Started == false`): mark
//       `oldGroupCardSnapshot` (`release`), and when
//       `oldGroupSnapYoungConsumed == true` (`acquire`), dual-mark active
//       `cardTable` via `CAS(0 -> 2)`.
//     * Phase 4.3 late copies (`oldGroupPhase43Started == true`): mark ONLY
//       active `cardTable` via `CAS(0 -> 2)` (NEVER `oldGroupCardSnapshot`),
//       giving Phase 4.3 workers exclusive single-writer ownership to prune
//       non-Young dirty cards from `oldGroupCardSnapshot` (`1 -> 0`).
//   - HelixOldEvac.c (`helix_workerOldUpdateRefs` &
//   `helix_workerOldMergeCards`):
//     * Phase 4.3 prunes pure-Old dirty cards from `oldGroupCardSnapshot` while
//       concurrent mutators write new Old->Young refs (`cardTable = DIRTY`) and
//       concurrent Phase 4.3 late copies mark `cardTable` via `CAS(0 -> 2)`.
//
// Proves under exhaustive RC11 & ARMv8 DPOR:
//   1. Post-YGC-#1 Phase 4.2 copy (`cG0ToY`) racing with a concurrent mutator
//      write preserves BOTH Old->Young visibility for Preemptive YGC #2 (which
//      skips `oldGroupCardSnapshot`) AND mutator `HELIX_CARD_DIRTY (1)`.
//   2. Phase 4.3 dead-card pruning on `oldGroupCardSnapshot[cPureOld]` racing
//      with a concurrent mutator write into `cPureOld` and a concurrent Phase
//      4.3 late copy into `cPureOld` has ZERO RC11/ARMv8 data races, leaves
//      `oldGroupCardSnapshot[cPureOld] == CLEAN`, preserves mutator `DIRTY` on
//      `cardTable[cPureOld]`, and preserves `YOUNG_ONLY` on `cardTable[cLate]`.
//   3. Independent Gate A negative self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1`: omits the Phase 4.2 `CAS(0 -> 2)`
//        dual-mark after `oldGroupSnapYoungConsumed == true` -> Preemptive YGC
//        #2 misses `cG0ToY` under RC11 & ARMv8!
//      - `-DHELIX_GENMC_BROKEN_LATE_RACE_MODEL=1`: Phase 4.3 late copy writes
//        `oldGroupCardSnapshot` instead of `cardTable` while Phase 4.3 prunes
//        `oldGroupCardSnapshot` -> lost Old->Young card / race caught under
//        RC11 & ARMv8!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum { HELIX_CARD_CLEAN = 0, HELIX_CARD_DIRTY = 1, HELIX_CARD_YOUNG_ONLY = 2 };

// Cards:
//   0 = cYoung  : persistent Old->Young card in oldGroupCardSnapshot at Init-G0
//   1 = cG0ToY  : Phase 4.2 To-Space copy created AFTER Preemptive YGC #1
//   2 = cPureOld: pre-G0 pure-Old dirty card pruned in Phase 4.3 while a
//                 concurrent mutator writes a new Old->Young edge into it
//   3 = cLate   : Phase 4.3 late copy created while Phase 4.3 is pruning
enum { C_YOUNG = 0, C_G0_TO_Y = 1, C_PURE_OLD = 2, C_LATE = 3, NUM_CARDS = 4 };

static _Atomic(uint8_t) cardTable[NUM_CARDS] = {
    HELIX_CARD_CLEAN, HELIX_CARD_CLEAN, HELIX_CARD_CLEAN, HELIX_CARD_CLEAN};
static _Atomic(uint8_t) oldGroupSnap[NUM_CARDS] = {
    HELIX_CARD_YOUNG_ONLY, HELIX_CARD_CLEAN, HELIX_CARD_DIRTY,
    HELIX_CARD_CLEAN};
static _Atomic(bool) oldGroupSnapYoungConsumed = false;
static _Atomic(bool) oldGroupPhase43Started = false;
static _Atomic(uint32_t) g0ToYSlot = 0U;
static _Atomic(uint32_t) lateSlot = 0U;
static _Atomic(uint32_t) pureOldMutSlot = 0U;

static inline void markCardYoungOnly(_Atomic(uint8_t) *card) {
    uint8_t expected = HELIX_CARD_CLEAN;
    (void)atomic_compare_exchange_strong_explicit(
        card, &expected, HELIX_CARD_YOUNG_ONLY, memory_order_release,
        memory_order_relaxed);
}

// =============================================================================
// Scenario A: Post-YGC-#1 Phase 4.2 Dual-Mark vs Concurrent Mutator Write
// =============================================================================
static void *phase42WorkerAfterYgc1(void *arg) {
    (void)arg;
    // Phase 4.2 worker copies Group-g object containing an Old->Young edge
    // (`g0ToYSlot = 1`) into `C_G0_TO_Y`.
    atomic_store_explicit(&g0ToYSlot, 1U, memory_order_relaxed);
    atomic_store_explicit(&oldGroupSnap[C_G0_TO_Y], HELIX_CARD_DIRTY,
                          memory_order_release);
#ifndef HELIX_GENMC_BROKEN_MODEL
    if (atomic_load_explicit(&oldGroupSnapYoungConsumed,
                             memory_order_acquire)) {
        markCardYoungOnly(&cardTable[C_G0_TO_Y]);
    }
#endif
    return NULL;
}

static void *mutatorDuringPhase42(void *arg) {
    (void)arg;
    // Concurrent mutator writes a future-group edge into C_G0_TO_Y (`DIRTY`).
    atomic_store_explicit(&cardTable[C_G0_TO_Y], HELIX_CARD_DIRTY,
                          memory_order_relaxed);
    return NULL;
}

// =============================================================================
// Scenario B: Phase 4.3 Pruning vs Concurrent Mutator + Phase 4.3 Late Copy
// =============================================================================
static void *phase43PruneWorker(void *arg) {
    (void)arg;
    // Models Phase 4.3 scanning `C_PURE_OLD` when `snapYoungConsumed == false`
    // (tested independently on `oldGroupSnap[C_PURE_OLD]` & `C_LATE`): observes
    // no pre-existing Young target in `C_PURE_OLD` and clears
    // `oldGroupSnap[C_PURE_OLD]` to CLEAN.
    if (atomic_load_explicit(&oldGroupSnap[C_PURE_OLD], memory_order_acquire) ==
        HELIX_CARD_DIRTY) {
        atomic_store_explicit(&oldGroupSnap[C_PURE_OLD], HELIX_CARD_CLEAN,
                              memory_order_release);
    }
#ifdef HELIX_GENMC_BROKEN_LATE_RACE_MODEL
    // Simulate a Phase 4.3 sibling scanning `C_LATE` (`!sawYoungTarget` before
    // late copy wrote payload) and clearing `oldGroupSnap[C_LATE] = CLEAN`.
    if (atomic_load_explicit(&oldGroupSnap[C_LATE], memory_order_acquire) ==
        HELIX_CARD_DIRTY) {
        atomic_store_explicit(&oldGroupSnap[C_LATE], HELIX_CARD_CLEAN,
                              memory_order_release);
    }
#endif
    return NULL;
}

static void *phase43LateCopyWorker(void *arg) {
    (void)arg;
    atomic_store_explicit(&lateSlot, 1U, memory_order_relaxed);
#ifdef HELIX_GENMC_BROKEN_LATE_RACE_MODEL
    // BROKEN: writes `oldGroupSnap[C_LATE]` during Phase 4.3 instead of
    // `cardTable[C_LATE]`, racing with `phase43PruneWorker`'s `1 -> 0` clear!
    atomic_store_explicit(&oldGroupSnap[C_LATE], HELIX_CARD_DIRTY,
                          memory_order_release);
#else
    if (atomic_load_explicit(&oldGroupPhase43Started, memory_order_acquire)) {
        markCardYoungOnly(&cardTable[C_LATE]);
    }
#endif
    return NULL;
}

static void *mutatorDuringPhase43(void *arg) {
    (void)arg;
    // Concurrent mutator writes a brand-new Old->Young edge into `C_PURE_OLD`
    // and executes the 2-instruction inline card write barrier (`DIRTY`).
    atomic_store_explicit(&pureOldMutSlot, 1U, memory_order_relaxed);
    atomic_store_explicit(&cardTable[C_PURE_OLD], HELIX_CARD_DIRTY,
                          memory_order_relaxed);
    return NULL;
}

int main(void) {
    // -------------------------------------------------------------------------
    // Step 1: Preemptive Young GC #1 during Group g (`oldGroupSnapYoungConsumed
    // == false`): scans `oldGroupSnap[C_YOUNG]`, re-dirties
    // `cardTable[C_YOUNG]` via `CAS(0 -> 2)`, and sets
    // `oldGroupSnapYoungConsumed = true` inside Finish-Young STW.
    // -------------------------------------------------------------------------
    assert(!atomic_load_explicit(&oldGroupSnapYoungConsumed,
                                 memory_order_acquire));
    if (atomic_load_explicit(&oldGroupSnap[C_YOUNG], memory_order_acquire) !=
        HELIX_CARD_CLEAN) {
        markCardYoungOnly(&cardTable[C_YOUNG]);
    }
    atomic_store_explicit(&oldGroupSnapYoungConsumed, true,
                          memory_order_release);

    // -------------------------------------------------------------------------
    // Step 2: Resumed Phase 4.2 worker copies `C_G0_TO_Y` while concurrent
    // mutator writes `DIRTY` to `cardTable[C_G0_TO_Y]`. Join models Init-Young
    // STW of Preemptive Young GC #2.
    // -------------------------------------------------------------------------
    pthread_t tP42, tMut42;
    pthread_create(&tP42, NULL, phase42WorkerAfterYgc1, NULL);
    pthread_create(&tMut42, NULL, mutatorDuringPhase42, NULL);
    pthread_join(tP42, NULL);
    pthread_join(tMut42, NULL);

    // Preemptive Young GC #2 sees `oldGroupSnapYoungConsumed == true` -> skips
    // `oldGroupSnap` and inspects ONLY `cardTable` (swapped to `cardSnapshot`).
    // Both `C_YOUNG` and `C_G0_TO_Y` MUST be non-zero, and `C_G0_TO_Y` MUST
    // preserve the mutator's `HELIX_CARD_DIRTY (1)` (never overwritten by 2)!
    assert(
        atomic_load_explicit(&oldGroupSnapYoungConsumed, memory_order_acquire));
    assert(atomic_load_explicit(&cardTable[C_YOUNG], memory_order_acquire) ==
           HELIX_CARD_YOUNG_ONLY);
    assert(atomic_load_explicit(&g0ToYSlot, memory_order_acquire) == 1U);
    uint8_t cG0ToY =
        atomic_load_explicit(&cardTable[C_G0_TO_Y], memory_order_acquire);
    assert(cG0ToY == HELIX_CARD_DIRTY);

    // -------------------------------------------------------------------------
    // Step 3: Phase 4.2 completes -> `oldGroupPhase43Started = true` ->
    // Phase 4.3 worker prunes `oldGroupSnap[C_PURE_OLD]` while concurrent
    // Phase 4.3 late copy marks `C_LATE` and concurrent mutator writes
    // `C_PURE_OLD`. Join models Finish-Group-g STW.
    // -------------------------------------------------------------------------
    atomic_store_explicit(&oldGroupPhase43Started, true, memory_order_release);

    pthread_t tP43, tLate, tMut43;
    pthread_create(&tP43, NULL, phase43PruneWorker, NULL);
    pthread_create(&tLate, NULL, phase43LateCopyWorker, NULL);
    pthread_create(&tMut43, NULL, mutatorDuringPhase43, NULL);
    pthread_join(tP43, NULL);
    pthread_join(tLate, NULL);
    pthread_join(tMut43, NULL);

    // 1. `C_PURE_OLD` was pruned in `oldGroupSnap` AND the concurrent mutator
    //    write is preserved in `cardTable[C_PURE_OLD] == HELIX_CARD_DIRTY`.
    assert(atomic_load_explicit(&oldGroupSnap[C_PURE_OLD],
                                memory_order_acquire) == HELIX_CARD_CLEAN);
    assert(atomic_load_explicit(&pureOldMutSlot, memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&cardTable[C_PURE_OLD], memory_order_acquire) ==
           HELIX_CARD_DIRTY);

    // 2. `C_LATE` MUST be covered by `cardTable[C_LATE]` OR
    //    `oldGroupSnap[C_LATE]` (under the fixed model, strictly in
    //    `cardTable[C_LATE] == YOUNG_ONLY` with `oldGroupSnap[C_LATE] ==
    //    CLEAN`; under BROKEN_LATE_RACE_MODEL, `phase43PruneWorker` can clear
    //    `oldGroupSnap[C_LATE]` back to CLEAN after `phase43LateCopyWorker`
    //    wrote it, dropping the Old->Young card!).
    assert(atomic_load_explicit(&lateSlot, memory_order_acquire) == 1U);
    uint8_t lateActive =
        atomic_load_explicit(&cardTable[C_LATE], memory_order_acquire);
    uint8_t lateSnap =
        atomic_load_explicit(&oldGroupSnap[C_LATE], memory_order_acquire);
    assert(lateActive != HELIX_CARD_CLEAN || lateSnap != HELIX_CARD_CLEAN);
#ifndef HELIX_GENMC_BROKEN_LATE_RACE_MODEL
    assert(lateActive == HELIX_CARD_YOUNG_ONLY);
    assert(lateSnap == HELIX_CARD_CLEAN);
#endif

    // Also verify solo-Phase-4.2 dual-mark without concurrent mutator write:
    // reset `cardTable[C_G0_TO_Y]` to CLEAN and invoke `phase42WorkerAfterYgc1`
    // directly -> MUST become `YOUNG_ONLY` (caught by BROKEN_MODEL!).
    atomic_store_explicit(&cardTable[C_G0_TO_Y], HELIX_CARD_CLEAN,
                          memory_order_release);
    phase42WorkerAfterYgc1(NULL);
    assert(atomic_load_explicit(&cardTable[C_G0_TO_Y], memory_order_acquire) ==
           HELIX_CARD_YOUNG_ONLY);

    return 0;
}

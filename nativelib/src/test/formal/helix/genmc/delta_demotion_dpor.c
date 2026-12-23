// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Phase 4 Delta-to-RSet Demotion
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   tools/src/main/scala/scala/scalanative/codegen/Lower.scala
//     - genHelixCardPostWrite(): 2-instruction inline card write barrier
//       (`store atomic i8 1, ptr &cardTableBias[slot >> 9] monotonic`, i.e.,
//       C11 `memory_order_relaxed`).
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldEvac.c
//     - helix_workerOldMergeCards(): CAS(CLEAN -> YOUNG_ONLY) on active
//       cardTable[c] racing with concurrent mutator inline relaxed `store 1`.
//     - helix_workerOldUpdateRefs(): acquire-loading `oldGroupCardSnapshot`
//       written with release by a concurrent Phase 4.2/4.3 late copy, reading
//       the published To-Space slot payload (`demotedSlot`), and routing
//       future-group targets (`dstG > g`) via `HelixBitmap_SetAtomic`
//       (`groupRSetNext`).
//   nativelib/src/main/resources/scala-native/gc/helix/HelixYoungGC.c
//     - helix_workerYoungEvac(): re-dirtying persistent Old->Young cards with
//       CAS(CLEAN -> YOUNG_ONLY) when `oldActive == true`.
//
// Proves under exhaustive RC11 & ARMv8 DPOR:
//   1. Zero lost mutator writes: if a mutator writes a future-group Old->Old
//      reference into card `c` and executes relaxed `cardTable[c] = 1`
//      concurrently with `workerOldMergeCards` and/or Young GC re-dirtying
//      `CAS(CLEAN -> YOUNG_ONLY)`, then at the subsequent `Init-Group-(g+1)`
//      STW swap, `cardTable[c]` is STRICTLY `HELIX_CARD_DIRTY (1)` (never
//      downgraded to `HELIX_CARD_YOUNG_ONLY (2)` or `0`) and the slot write
//      is visible.
//   2. Old->Young preservation: on a quiet card `cQuiet` with no mutator
//      writes, `CAS(CLEAN -> YOUNG_ONLY)` leaves `cardTable[cQuiet] == 2`
//      (non-zero for Young GC, skipped by Group g+1 Old->Old scan).
//   3. Non-vacuous Phase 4.3 release-acquire late-copy handoff: `demotedSlot`
//      starts `REF_NONE` and `oldGroupCardSnap` starts `HELIX_CARD_CLEAN`;
//      the late-copy producer writes `demotedSlot = REF_FUTURE_GROUP` and
//      publishes `oldGroupCardSnap = HELIX_CARD_DIRTY` with `release`. Any
//      Phase 4.3 worker observing `oldGroupCardSnap == DIRTY` via `acquire`
//      MUST see `demotedSlot == REF_FUTURE_GROUP` (zero stale reads or RC11
//      data races) and routes bit 0 into `groupRSetNext`; if Phase 4.3 ran
//      before the late-copy mark, `Finish-Group-g STW` drains `oldLvbCopyQueue`
//      and routes the edge.
//   4. Co-running Young->Old promotion on a `YOUNG_ONLY (2)` card (`promoSlot`
//      + `oldDeltaCardsPromo`): models `workerYoungEvac` (`youngVisitSlot`)
//      racing with a mutator LVB (`helixLoadBarrierEvacSlow`) to promote a
//      `HELIX_CSET_YOUNG` target into `HELIX_REGION_OLD`. Because
//      `cardSnapshot` is `HELIX_CARD_YOUNG_ONLY (2)`, BOTH paths MUST mark
//      `oldDeltaCardsPromo = HELIX_CARD_DIRTY (1)` (release) so even if the
//      mutator LVB wins the slot CAS before `workerYoungEvac` reads
//      `promoSlot`, `oldDeltaCardsPromo == 1` is strictly visible at
//      `Init-Group-0 STW` (`pthread_join`).
//   5. Independent Gate A self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1` replaces `CAS(0 -> 2)` in
//        `workerOldMergeCards` with a plain `atomic_store(..., YOUNG_ONLY)`;
//        GenMC MUST catch the lost mutator `DIRTY` card under RC11 & ARMv8.
//      - `-DHELIX_GENMC_BROKEN_PROMO_MODEL=1` keeps `CAS(0 -> 2)` and
//        `youngVisitSlot` intact and omits ONLY `oldDeltaCardsPromo = DIRTY`
//        in `helixLoadBarrierEvacSlow`; GenMC MUST independently catch the
//        LVB-win race leaving `oldDeltaCardsPromo == CLEAN` under RC11 & ARMv8!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum { HELIX_CARD_CLEAN = 0, HELIX_CARD_DIRTY = 1, HELIX_CARD_YOUNG_ONLY = 2 };

#define REF_NONE 0U
#define REF_FUTURE_GROUP 0xA5A5U
#define REF_YOUNG_CSET 0x1111U
#define REF_PROMOTED_OLD 0x2222U

// Card 0: contended card where mutator writes a future-group reference while
// workerOldMergeCards & Young GC re-dirty carried-over Old->Young state.
// Card 1: quiet Old->Young card (no mutator writes).
static _Atomic(uint8_t) activeCardTable[2] = {HELIX_CARD_CLEAN,
                                              HELIX_CARD_CLEAN};
static _Atomic(uint32_t) holderSlot = REF_NONE;

// Card 2 (`cPromo`): Old slot holding a `HELIX_CSET_YOUNG` reference whose
// snapshot byte is `HELIX_CARD_YOUNG_ONLY (2)` during a co-running Young GC
// while `oldGcActive == true`. Mutator LVB (`helixLoadBarrierEvacSlow`) and
// Young worker (`youngVisitSlot`) race to promote & self-heal `promoSlot` and
// mark `oldDeltaCardsPromo = HELIX_CARD_DIRTY`.
static _Atomic(uint32_t) promoSlot = REF_YOUNG_CSET;
static _Atomic(uint8_t) oldDeltaCardsPromo = HELIX_CARD_CLEAN;

// Phase 4.3 concurrent late-copy demotion handoff (starts CLEAN / REF_NONE):
// late-copy worker publishes `demotedSlot = REF_FUTURE_GROUP` then stores
// `oldGroupCardSnap = HELIX_CARD_DIRTY` (release); Phase 4.3 worker acquire-
// loads `oldGroupCardSnap` and routes the published slot into `groupRSetNext`.
static _Atomic(uint64_t) groupRSetNext = 0ULL;
static _Atomic(uint8_t) oldGroupCardSnap = HELIX_CARD_CLEAN;
static uint32_t demotedSlot = REF_NONE;

static inline void demoteActiveCardYoungOnly(_Atomic(uint8_t) *card) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    // BROKEN: plain store can overwrite a concurrent mutator's relaxed
    // `store 1` (`HELIX_CARD_DIRTY`), causing Group g+1 to skip the card!
    atomic_store_explicit(card, HELIX_CARD_YOUNG_ONLY, memory_order_relaxed);
#else
    uint8_t expected = HELIX_CARD_CLEAN;
    (void)atomic_compare_exchange_strong_explicit(
        card, &expected, HELIX_CARD_YOUNG_ONLY, memory_order_release,
        memory_order_relaxed);
#endif
}

static void *mutatorThread(void *arg) {
    (void)arg;
    // Mutator stores a pointer to a future Old Group (dstG > g) and runs the
    // 2-instruction inline write barrier (`store atomic i8 1 ... monotonic`,
    // C11 `memory_order_relaxed`). Subsequent Init-Group-(g+1) STW
    // (`pthread_join`) provides full safepoint happens-before visibility for
    // both `holderSlot` and `activeCardTable[0]`.
    atomic_store_explicit(&holderSlot, REF_FUTURE_GROUP, memory_order_relaxed);
    atomic_store_explicit(&activeCardTable[0], HELIX_CARD_DIRTY,
                          memory_order_relaxed);

    // Mutator LVB (`helixLoadBarrierEvacSlow`) reads `promoSlot`, sees
    // `REF_YOUNG_CSET`, promotes it to `REF_PROMOTED_OLD` (`HELIX_REGION_OLD`),
    // CAS self-heals `promoSlot`, and marks `oldDeltaCardsPromo = DIRTY`.
    uint32_t lv = atomic_load_explicit(&promoSlot, memory_order_acquire);
    if (lv == REF_YOUNG_CSET) {
        uint32_t exp = REF_YOUNG_CSET;
        if (atomic_compare_exchange_strong_explicit(
                &promoSlot, &exp, REF_PROMOTED_OLD, memory_order_release,
                memory_order_relaxed)) {
#ifndef HELIX_GENMC_BROKEN_PROMO_MODEL
            atomic_store_explicit(&oldDeltaCardsPromo, HELIX_CARD_DIRTY,
                                  memory_order_release);
#endif
        }
    }
    return NULL;
}

static void *mergeAndDemoteWorker(void *arg) {
    (void)arg;
    // Models `helix_workerOldMergeCards`: merges carried-over Old->Young cards
    // from `oldGroupCardSnapshot` into `activeCardTable` without re-arming
    // Old->Old rescanning in Group g+1.
    demoteActiveCardYoungOnly(&activeCardTable[0]);
    demoteActiveCardYoungOnly(&activeCardTable[1]);

    // Models concurrent Phase 4.3 worker acquire-loading `oldGroupCardSnap`:
    // if it observes the late copy's `HELIX_CARD_DIRTY` mark, release-acquire
    // synchronization guarantees non-atomic `demotedSlot == REF_FUTURE_GROUP`
    // is race-free and strictly visible before routing into `groupRSetNext`.
    if (atomic_load_explicit(&oldGroupCardSnap, memory_order_acquire) ==
        HELIX_CARD_DIRTY) {
        assert(demotedSlot == REF_FUTURE_GROUP);
        atomic_fetch_or_explicit(&groupRSetNext, 1ULL, memory_order_relaxed);
    }
    return NULL;
}

static void *youngReDirtyAndLateCopyWorker(void *arg) {
    (void)arg;
    // Models a concurrent Young GC worker re-dirtying a persistent Old->Young
    // card with CAS(CLEAN -> YOUNG_ONLY) and a Phase 4.2/4.3 late copy writing
    // its To-Space payload `demotedSlot` before release-marking
    // `oldGroupCardSnap = HELIX_CARD_DIRTY`.
    demoteActiveCardYoungOnly(&activeCardTable[0]);
    // Models `workerYoungEvac` (`youngVisitSlot`) scanning a carried-over
    // `HELIX_CARD_YOUNG_ONLY (2)` snapshot card (which does NOT propagate to
    // `oldDeltaCards` on its own): when `youngVisitSlot` sees `REF_YOUNG_CSET`
    // and wins `CAS(REF_YOUNG_CSET -> REF_PROMOTED_OLD)`, it explicitly marks
    // `oldDeltaCardsPromo = HELIX_CARD_DIRTY`. If the mutator LVB already
    // self-healed `promoSlot == REF_PROMOTED_OLD` first, this worker skips the
    // `HELIX_CSET_YOUNG` branch and relies on LVB having marked
    // `oldDeltaCardsPromo`.
    uint32_t sv = atomic_load_explicit(&promoSlot, memory_order_acquire);
    if (sv == REF_YOUNG_CSET) {
        uint32_t exp = REF_YOUNG_CSET;
        if (atomic_compare_exchange_strong_explicit(
                &promoSlot, &exp, REF_PROMOTED_OLD, memory_order_release,
                memory_order_relaxed)) {
            atomic_store_explicit(&oldDeltaCardsPromo, HELIX_CARD_DIRTY,
                                  memory_order_release);
        }
    }
    demotedSlot = REF_FUTURE_GROUP;
    atomic_store_explicit(&oldGroupCardSnap, HELIX_CARD_DIRTY,
                          memory_order_release);
    return NULL;
}

int main(void) {
    pthread_t tMut, tMerge, tSibling;
    pthread_create(&tMut, NULL, mutatorThread, NULL);
    pthread_create(&tMerge, NULL, mergeAndDemoteWorker, NULL);
    pthread_create(&tSibling, NULL, youngReDirtyAndLateCopyWorker, NULL);

    // Join models `Finish-Group-g` / `Init-Group-(g+1)` STW synchronization.
    pthread_join(tMut, NULL);
    pthread_join(tMerge, NULL);
    pthread_join(tSibling, NULL);

    // If `mergeAndDemoteWorker` scanned before the late copy marked
    // `oldGroupCardSnap`, Finish-Group-g STW drains `oldLvbCopyQueue` and
    // routes the remaining edge into `groupRSetNext`.
    if ((atomic_load_explicit(&groupRSetNext, memory_order_acquire) & 1ULL) ==
        0ULL) {
        assert(atomic_load_explicit(&oldGroupCardSnap, memory_order_acquire) ==
               HELIX_CARD_DIRTY);
        assert(demotedSlot == REF_FUTURE_GROUP);
        atomic_fetch_or_explicit(&groupRSetNext, 1ULL, memory_order_release);
    }

    // 1. Contended card 0: mutator's `HELIX_CARD_DIRTY (1)` MUST survive all
    //    concurrent `CAS(0 -> 2)` calls so Group g+1 scans card 0 and updates
    //    `holderSlot == REF_FUTURE_GROUP`.
    uint8_t c0 =
        atomic_load_explicit(&activeCardTable[0], memory_order_acquire);
    assert(c0 == HELIX_CARD_DIRTY);
    assert(atomic_load_explicit(&holderSlot, memory_order_acquire) ==
           REF_FUTURE_GROUP);

    // 2. Quiet Old->Young card 1: strictly `HELIX_CARD_YOUNG_ONLY (2)`
    //    (non-zero so future Young GCs scan it; != DIRTY so Group g+1 skips!).
    uint8_t c1 =
        atomic_load_explicit(&activeCardTable[1], memory_order_acquire);
    assert(c1 == HELIX_CARD_YOUNG_ONLY);

    // 3. Future-group RSet demotion bit is strictly visible at Group g+1.
    assert((atomic_load_explicit(&groupRSetNext, memory_order_acquire) &
            1ULL) == 1ULL);

    // 4. Co-running Young->Old promotion from a `YOUNG_ONLY (2)` snapshot card
    //    MUST leave BOTH `promoSlot == REF_PROMOTED_OLD` AND
    //    `oldDeltaCardsPromo == HELIX_CARD_DIRTY` regardless of whether
    //    `youngVisitSlot` or mutator LVB (`helixLoadBarrierEvacSlow`) won CAS.
    assert(atomic_load_explicit(&promoSlot, memory_order_acquire) ==
           REF_PROMOTED_OLD);
    assert(atomic_load_explicit(&oldDeltaCardsPromo, memory_order_acquire) ==
           HELIX_CARD_DIRTY);

    return 0;
}

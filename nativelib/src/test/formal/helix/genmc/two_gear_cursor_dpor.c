// =============================================================================
// Helix GC Layer 6 (GenMC RC11 DPOR): Two-Gear Monotonic CAS Card Cursor
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixYoungGC.c:294-390
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldMark.c:826-930
//
// Heap topology under test (3 regions x 2 cards = 6 cards, fineBatch = 1):
//   - Region 0: ACTIVE with populated prefix top = 1 card ([0..1), tail card 1)
//   - Region 1: INACTIVE (FREE, cards [2..4) MUST NEVER be read)
//   - Region 2: HUMONGOUS (both cards [4..6) populated)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 workers:
//   1. Exact-once coverage of every active card (`cardVisited[c] == 1`) with
//      ZERO RC11 data races on NON-ATOMIC `cardVisited[]`.
//   2. Zero empty-region or unallocated-tail reads (`cardVisited[1..3] == 0`).
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) uses non-CAS store on Fast
//      Gear 2 tail skip; GenMC MUST catch the double-claim data race / count.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define NUM_REGIONS 3U
#define CARDS_PER_REGION 2U
#define TOTAL_CARDS (NUM_REGIONS * CARDS_PER_REGION)
#define FINE_BATCH 1U

enum { REG_INACTIVE = 0, REG_ACTIVE = 1, REG_HUMONGOUS = 2 };

static const uint8_t regionState[NUM_REGIONS] = {REG_ACTIVE, REG_INACTIVE,
                                                 REG_HUMONGOUS};
static const size_t regionTopCards[NUM_REGIONS] = {1U, 0U, 2U};

static _Atomic(size_t) youngCardCursor = 0U;
// Deliberately NON-ATOMIC: any overlapping slice claim between two workers is
// immediately caught by GenMC's RC11 data-race detector!
static uint32_t cardVisited[TOTAL_CARDS];

static void *workerLoop(void *arg) {
    (void)arg;
    for (;;) {
        size_t cur =
            atomic_load_explicit(&youngCardCursor, memory_order_relaxed);
        if (cur >= TOTAL_CARDS) {
            break;
        }
        uint32_t rIdx = (uint32_t)(cur / CARDS_PER_REGION);
        size_t regionBaseCard = (size_t)rIdx * CARDS_PER_REGION;
        size_t regionEndCard = regionBaseCard + CARDS_PER_REGION;

        // Fast Gear 1: Contiguous Inactive run -> single monotonic CAS.
        if (regionState[rIdx] == REG_INACTIVE) {
            uint32_t nextR = rIdx + 1U;
            while (nextR < NUM_REGIONS && regionState[nextR] == REG_INACTIVE) {
                nextR++;
            }
            size_t skipTarget = (size_t)nextR * CARDS_PER_REGION;
            atomic_compare_exchange_strong_explicit(
                &youngCardCursor, &cur, skipTarget, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        size_t activeEnd = regionEndCard;
        if (regionState[rIdx] != REG_HUMONGOUS) {
            size_t topCard = regionBaseCard + regionTopCards[rIdx];
            if (topCard < activeEnd) {
                activeEnd = topCard;
            }
        }

        // Fast Gear 2: Unallocated tail [activeEnd, regionEndCard) -> CAS.
        if (cur >= activeEnd) {
#ifdef HELIX_GENMC_BROKEN_MODEL
            // Deliberate bug: blind relaxed store overwrites sibling progress!
            atomic_store_explicit(&youngCardCursor, regionEndCard,
                                  memory_order_relaxed);
#else
            atomic_compare_exchange_strong_explicit(
                &youngCardCursor, &cur, regionEndCard, memory_order_relaxed,
                memory_order_relaxed);
#endif
            continue;
        }

        // Fine Gear: Bounded slice claim inside populated region `rIdx`.
        size_t scanEnd = cur + FINE_BATCH;
        if (scanEnd > activeEnd) {
            scanEnd = activeEnd;
        }
        if (!atomic_compare_exchange_strong_explicit(
                &youngCardCursor, &cur, scanEnd, memory_order_relaxed,
                memory_order_relaxed)) {
            continue;
        }

        // Exclusive ownership of [cur, scanEnd) guaranteed.
        for (size_t c = cur; c < scanEnd; c++) {
            assert(regionState[rIdx] != REG_INACTIVE);
            assert(c < activeEnd);
            cardVisited[c]++;
        }
    }
    return NULL;
}

int main(void) {
    pthread_t w0, w1;
    pthread_create(&w0, NULL, workerLoop, NULL);
    pthread_create(&w1, NULL, workerLoop, NULL);

    pthread_join(w0, NULL);
    pthread_join(w1, NULL);

    // Region 0 active prefix [0..1) visited exactly once; tail card 1
    // untouched.
    assert(cardVisited[0] == 1U);
    assert(cardVisited[1] == 0U);
    // Region 1 inactive [2..4) strictly untouched (zero empty DRAM reads).
    assert(cardVisited[2] == 0U);
    assert(cardVisited[3] == 0U);
    // Region 2 humongous [4..6) visited exactly once.
    assert(cardVisited[4] == 1U);
    assert(cardVisited[5] == 1U);
    return 0;
}

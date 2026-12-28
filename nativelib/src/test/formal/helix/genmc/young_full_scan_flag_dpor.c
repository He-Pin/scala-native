// =============================================================================
// GenMC RC11/ARMv8 DPOR Kernel #32: O(1) Init-Young STW Non-CSet Full-Scan Flag
// (`HELIX_REGION_FLAG_YOUNG_FULL_SCAN`) Visibility, Deferred Retry & Cleanup
// =============================================================================
// Models the exact synchronization protocol replacing `Init-Young` STW
// `memset(cardTable, ...)` (`HelixYoungGC.c`):
//   1. Coordinator inside `Init-Young` STW swaps `cardTable <-> cardSnapshot`
//      (so `cardSnapshot` is exclusively owned by Young card-scan workers while
//      mutators write only to the fresh `cardTable`), release-sets
//      `YOUNG_FULL_SCAN` on two recorded non-CSet regions (`r0`: overflow Young
//      with clean card 0 + pre-existing `HELIX_CARD_DIRTY` card 1; `r1`:
//      second non-CSet recorded region with clean cards 0 & 1 — covering both
//      pinned Young under `oldActive` and in-place tenured `OLD` under
//      `!oldActive`), records both IDs in `recordedFullScan[0..1]`, and
//      dispatches two parallel workers.
//   2. Worker 0 claims `r0` (hitting a concurrent `allocBitmap` materialization
//      deferral, so `r0` is retried via `deferred[]`!) while Worker 1 finishes
//      materializing `r0` and claims `r1`.
//   3. Both workers acquire-load `regionFlags`, scan clean cards whenever
//      `YOUNG_FULL_SCAN` is set, clear non-zero `cardSnapshot` bytes, and
//      propagate ONLY genuine `HELIX_CARD_DIRTY` cards into `oldDeltaCards`
//      (never polluting clean cards!).
//   4. After BOTH workers signal completion (`workersDone == 2`), Coordinator
//      clears `YOUNG_FULL_SCAN` on every recorded ID (covering BOTH `r0` and
//      in-place tenured `r1`) BEFORE `Finish-Young` STW reclaims CSet.
//
// Negative self-tests:
//   - `-DHELIX_GENMC_BROKEN_MODEL=1`: Coordinator clears `YOUNG_FULL_SCAN`
//     BEFORE waiting for workers to join -> Worker observes cleared flag on
//     clean card and misses Young->CSet edge!
//   - `-DHELIX_GENMC_BROKEN_DEFERRED_MODEL=1`: `deferred[]` retry skips clean
//     `cardSnapshot` entries without checking `YOUNG_FULL_SCAN` -> misses edge!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define FLAG_YOUNG_FULL_SCAN (1U << 10)
#define CARD_CLEAN 0U
#define CARD_DIRTY 1U

// Two regions: r0 = overflow Young (clean card 0 + dirty card 1),
//              r1 = pinned Young tenured in-place to OLD (clean card 0).
static _Atomic(uint32_t) g_regionFlags[2];
static _Atomic(uint8_t) g_cardSnap[2][2];
static _Atomic(uint8_t) g_oldDelta[2][2];
static _Atomic(int) g_edgeForwarded[2];
static _Atomic(int) g_bitmapReady;
static _Atomic(int) g_dispatchOpen;
static _Atomic(int) g_workersDone;

static uint32_t g_recordedIds[2];
static uint32_t g_recordedCount;

static void scan_region_slice(uint32_t rIdx, int isDeferredRetry) {
    uint32_t flags =
        atomic_load_explicit(&g_regionFlags[rIdx], memory_order_acquire);
    int fullScan = (flags & FLAG_YOUNG_FULL_SCAN) != 0U ? 1 : 0;

    for (uint32_t c = 0U; c < 2U; c++) {
        uint8_t sv =
            atomic_load_explicit(&g_cardSnap[rIdx][c], memory_order_relaxed);
        int shouldScan = 0;
#ifdef HELIX_GENMC_BROKEN_DEFERRED_MODEL
        if (isDeferredRetry) {
            if (sv != CARD_CLEAN) {
                shouldScan = 1;
            }
        } else {
            if (fullScan != 0) {
                shouldScan = 1;
            } else if (sv != CARD_CLEAN) {
                shouldScan = 1;
            }
        }
#else
        (void)isDeferredRetry;
        if (fullScan != 0) {
            shouldScan = 1;
        } else if (sv != CARD_CLEAN) {
            shouldScan = 1;
        }
#endif
        if (shouldScan != 0) {
            if (sv != CARD_CLEAN) {
                atomic_store_explicit(&g_cardSnap[rIdx][c], CARD_CLEAN,
                                      memory_order_relaxed);
                if (sv == CARD_DIRTY) {
                    atomic_store_explicit(&g_oldDelta[rIdx][c], CARD_DIRTY,
                                          memory_order_release);
                }
            }
            if (c == 0U) {
                atomic_store_explicit(&g_edgeForwarded[rIdx], 1,
                                      memory_order_release);
            }
        }
    }
}

static void *worker0_fn(void *arg) {
    (void)arg;
    while (atomic_load_explicit(&g_dispatchOpen, memory_order_acquire) == 0) {
    }
    // Simulate TryEnsureRegionBitmapMaterialized returning false -> defer r0,
    // then retry r0 in `deferred[]` after bitmap materialization completes.
    int deferredR0 = 0;
    if (atomic_load_explicit(&g_bitmapReady, memory_order_acquire) == 0) {
        deferredR0 = 1;
    } else {
        scan_region_slice(0U, 0);
    }
    if (deferredR0 != 0) {
        while (atomic_load_explicit(&g_bitmapReady, memory_order_acquire) ==
               0) {
        }
        scan_region_slice(0U, 1);
    }
    atomic_fetch_add_explicit(&g_workersDone, 1, memory_order_release);
    return NULL;
}

static void *worker1_fn(void *arg) {
    (void)arg;
    while (atomic_load_explicit(&g_dispatchOpen, memory_order_acquire) == 0) {
    }
    // Materialize r0's allocBitmap, then scan r1 (in-place tenured OLD).
    atomic_store_explicit(&g_bitmapReady, 1, memory_order_release);
    scan_region_slice(1U, 0);
    atomic_fetch_add_explicit(&g_workersDone, 1, memory_order_release);
    return NULL;
}

int main(void) {
    // Initial state at Init-Young STW entry (`cardSnapshot` is the frozen
    // swapped snapshot exclusively owned by Young workers; mutators write only
    // to `cardTable`):
    // r0 has clean card 0 (Young->CSet edge) + dirty card 1 (`oldActive` edge).
    // r1 (recorded non-CSet region: pinned Young or in-place tenured OLD) has
    // clean cards 0 & 1 (Young->CSet edge on card 0).
    atomic_init(&g_regionFlags[0], 0U);
    atomic_init(&g_regionFlags[1], 0U);
    atomic_init(&g_cardSnap[0][0], CARD_CLEAN);
    atomic_init(&g_cardSnap[0][1], CARD_DIRTY);
    atomic_init(&g_cardSnap[1][0], CARD_CLEAN);
    atomic_init(&g_cardSnap[1][1], CARD_CLEAN);
    atomic_init(&g_oldDelta[0][0], CARD_CLEAN);
    atomic_init(&g_oldDelta[0][1], CARD_CLEAN);
    atomic_init(&g_oldDelta[1][0], CARD_CLEAN);
    atomic_init(&g_oldDelta[1][1], CARD_CLEAN);
    atomic_init(&g_edgeForwarded[0], 0);
    atomic_init(&g_edgeForwarded[1], 0);
    atomic_init(&g_bitmapReady, 0);
    atomic_init(&g_dispatchOpen, 0);
    atomic_init(&g_workersDone, 0);

    // Init-Young STW: O(1) flag set + ID recording (0 cardTable memsets!).
    g_recordedCount = 0U;
    atomic_fetch_or_explicit(&g_regionFlags[0], FLAG_YOUNG_FULL_SCAN,
                             memory_order_release);
    g_recordedIds[g_recordedCount++] = 0U;
    atomic_fetch_or_explicit(&g_regionFlags[1], FLAG_YOUNG_FULL_SCAN,
                             memory_order_release);
    g_recordedIds[g_recordedCount++] = 1U;

    pthread_t t0, t1;
    pthread_create(&t0, NULL, worker0_fn, NULL);
    pthread_create(&t1, NULL, worker1_fn, NULL);

    // Release Init-Young STW & dispatch parallel card-scan workers.
    atomic_store_explicit(&g_dispatchOpen, 1, memory_order_release);

#ifdef HELIX_GENMC_BROKEN_MODEL
    // BROKEN: clear YOUNG_FULL_SCAN BEFORE joining workers!
    for (uint32_t k = 0U; k < g_recordedCount; k++) {
        atomic_fetch_and_explicit(&g_regionFlags[g_recordedIds[k]],
                                  ~FLAG_YOUNG_FULL_SCAN, memory_order_release);
    }
    while (atomic_load_explicit(&g_workersDone, memory_order_acquire) < 2) {
    }
#else
    // Wait for RunYoungEvacTask worker join barrier first.
    while (atomic_load_explicit(&g_workersDone, memory_order_acquire) < 2) {
    }
    // Post-join quiescent cleanup outside STW across all recorded IDs.
    for (uint32_t k = 0U; k < g_recordedCount; k++) {
        atomic_fetch_and_explicit(&g_regionFlags[g_recordedIds[k]],
                                  ~FLAG_YOUNG_FULL_SCAN, memory_order_release);
    }
#endif

    pthread_join(t0, NULL);
    pthread_join(t1, NULL);

    // Finish-Young STW postconditions:
    // 1. Both clean-card Young->CSet edges MUST have been scanned & forwarded.
    assert(atomic_load_explicit(&g_edgeForwarded[0], memory_order_acquire) ==
           1);
    assert(atomic_load_explicit(&g_edgeForwarded[1], memory_order_acquire) ==
           1);
    // 2. Genuine DIRTY card on r0[1] preserved into oldDelta; clean cards on
    //    BOTH r0 and r1 NOT spuriously dirtied in oldDelta.
    assert(atomic_load_explicit(&g_oldDelta[0][1], memory_order_acquire) ==
           CARD_DIRTY);
    assert(atomic_load_explicit(&g_oldDelta[0][0], memory_order_acquire) ==
           CARD_CLEAN);
    assert(atomic_load_explicit(&g_oldDelta[1][0], memory_order_acquire) ==
           CARD_CLEAN);
    assert(atomic_load_explicit(&g_oldDelta[1][1], memory_order_acquire) ==
           CARD_CLEAN);
    // 3. cardSnapshot completely clean across all 4 cards.
    assert(atomic_load_explicit(&g_cardSnap[0][0], memory_order_acquire) ==
           CARD_CLEAN);
    assert(atomic_load_explicit(&g_cardSnap[0][1], memory_order_acquire) ==
           CARD_CLEAN);
    assert(atomic_load_explicit(&g_cardSnap[1][0], memory_order_acquire) ==
           CARD_CLEAN);
    assert(atomic_load_explicit(&g_cardSnap[1][1], memory_order_acquire) ==
           CARD_CLEAN);
    // 4. Zero leaked YOUNG_FULL_SCAN flags (including on in-place tenured r1).
    assert((atomic_load_explicit(&g_regionFlags[0], memory_order_acquire) &
            FLAG_YOUNG_FULL_SCAN) == 0U);
    assert((atomic_load_explicit(&g_regionFlags[1], memory_order_acquire) &
            FLAG_YOUNG_FULL_SCAN) == 0U);
    return 0;
}

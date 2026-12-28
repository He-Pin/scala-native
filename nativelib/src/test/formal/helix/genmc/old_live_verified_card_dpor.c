// =============================================================================
// GenMC RC11/ARMv8 DPOR Kernel #33: Live-Filtered Verified-Start Card Scan
// Dekker Handoff (`youngGcActive` / `oldLiveBitmapValid`) & Zero-RFO Bitmap
// =============================================================================
// Protocol-design DPOR model (64-bit GenMC host, where `_Atomic(uint64_t)` is
// lock-free) of the C11 weak-memory protocol coupling `helix_collectYoungImpl`
// (`youngGcActive` + `youngOldLiveValid`) with `helix_collectOldImpl`
// (`oldLiveBitmapValid` invalidation + `helix_waitYoungGcIdle` before
// `HELIX_TASK_OLD_PRECLEAR_METADATA` zeroes `liveBitmap` via non-atomic
// `memset`), plus concurrent zero-RFO `allocBitmap` slice materialization
// (`acquire` load -> conditional `release` `fetch_or`) in
// `HelixHeap_VerifyAndMaterializeObjectStartInSlice`.
//
// Threads:
//   - Thread 0 (Young GC Coordinator + Worker 0):
//       1. `CAS(youngGcActive, 0 -> 1, seq_cst)` (`HelixYoungGC.c:2218-2220`)
//       2. `snap = load(oldLiveBitmapValid, seq_cst)` (Init-Young STW)
//       3. Uses `snap` as the SINGLE boolean for BOTH `filterLiveOld` and
//          `cardVerified`:
//          - If `snap == 1`: reads non-atomic `g_liveBitmapWord` (modeling
//            `HelixBitmap_Test` vs non-atomic `memset` in
//            `HelixBitmap_ClearAlignedRange`), asserts `== 1` AND zero C11
//            data races, skips dead pre-TAMS corpse, and evacuates live Old
//            edge with `cardVerified = 1` (0 slice walks).
//          - If `snap == 0`: skips `liveBitmap`, keeps `cardVerified = 0`,
//            writes non-atomic `g_objHeaderA`, publishes bit 1 via zero-RFO
//            `acquire` check + conditional `release` `fetch_or`, rejects dead
//            corpse interior pointer (bit 3 == 0), and accepts valid start.
//       4. Cross-checks non-atomic `g_objHeaderB` if bit 2 is visible via
//          `acquire` load (proving `release`->`acquire` publication).
//       5. `store(youngGcActive, 0, release)`
//   - Thread 1 (Concurrent Old GC #2 Preclear):
//       1. `wasValid = exchange(oldLiveBitmapValid, 0, seq_cst)`
//       2. If `wasValid && load(youngGcActive, seq_cst) != 0`: waits for
//          `load(youngGcActive, acquire) == 0` (`helix_waitYoungGcIdle`).
//       3. Non-atomic `g_liveBitmapWord = 0` (`HelixBitmap_ClearAlignedRange`).
//   - Thread 2 (Sibling Young GC Worker 1):
//       Writes non-atomic `g_objHeaderB`, publishes bit 2 (adjacent granule in
//       the same 64-bit `allocBitmap` word) via zero-RFO `acquire` check +
//       conditional `release` `fetch_or`, re-checks idempotently, and verifies
//       `g_objHeaderA` if bit 1 is observed via `acquire` load.
//
// Negative self-tests (Gate A):
//   - `-DHELIX_GENMC_BROKEN_MODEL=1`: Thread 1 skips waiting on `youngGcActive`
//     before non-atomic `g_liveBitmapWord = 0` -> C11 non-atomic data race or
//     assertion violation!
//   - `-DHELIX_GENMC_BROKEN_TOCTOU_MODEL=1`: Thread 0 computes `cardVerified`
//     from `snap`, but `filterLiveOld` re-reads `oldLiveBitmapValid` -> visits
//     dead corpse with `cardVerified == 1` -> assertion violation!
//   - `-DHELIX_GENMC_BROKEN_ACQREL_MODEL=1` (RC11): weakens Dekker `seq_cst`
//     pair to `acq_rel` -> RC11 store-buffer reordering lets Thread 0 read
//     non-atomic `g_liveBitmapWord` concurrently with Thread 1 zeroing it ->
//     C11 data race or assertion violation!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

// Initial post-Old-GC-#1 steady state: `oldLiveBitmapValid == 1`, non-atomic
// `g_liveBitmapWord == 1` (proves C11 data-race freedom under RC11), and
// relaxed `_Atomic(int) g_liveBitmapZeroed == 0` (adds zero ordering barriers
// while making the zeroed state observable under hardware dependency models
// like ARMv8 where non-atomic race checks are disabled).
static _Atomic(int) g_youngGcActive = 0;
static _Atomic(int) g_oldLiveBitmapValid = 1;
static int g_liveBitmapWord = 1;
static _Atomic(int) g_liveBitmapZeroed = 0;

// Shared 64-bit `allocBitmap` word (bit 0 = TLAB anchor, bit 1 = live obj A,
// bit 2 = live obj B, bit 3 = interior offset — never set).
static _Atomic(uint64_t) g_allocBitmapWord = 1ULL;
static int g_objHeaderA = 0;
static int g_objHeaderB = 0;

static void publish_alloc_bits_zero_rfo(uint64_t mask) {
    uint64_t prev =
        atomic_load_explicit(&g_allocBitmapWord, memory_order_acquire);
    if ((prev & mask) != mask) {
        atomic_fetch_or_explicit(&g_allocBitmapWord, mask,
                                 memory_order_release);
    }
}

static void *young_gc_thread(void *arg) {
    (void)arg;
    int expected = 0;
#ifdef HELIX_GENMC_BROKEN_ACQREL_MODEL
    int entered = atomic_compare_exchange_strong_explicit(
        &g_youngGcActive, &expected, 1, memory_order_acq_rel,
        memory_order_acquire);
    assert(entered != 0);
    int snap =
        atomic_load_explicit(&g_oldLiveBitmapValid, memory_order_acquire);
#else
    int entered = atomic_compare_exchange_strong_explicit(
        &g_youngGcActive, &expected, 1, memory_order_seq_cst,
        memory_order_acquire);
    assert(entered != 0);
    int snap =
        atomic_load_explicit(&g_oldLiveBitmapValid, memory_order_seq_cst);
#endif

    int cardVerified = (snap != 0) ? 1 : 0;
#ifdef HELIX_GENMC_BROKEN_TOCTOU_MODEL
    // Broken: `scanCardPreciseSlots` re-reads `oldLiveBitmapValid` separately
    // from `cardVerified`.
    int filterLiveOld =
        atomic_load_explicit(&g_oldLiveBitmapValid, memory_order_acquire);
#else
    int filterLiveOld = snap;
#endif

    // Publish non-atomic object A metadata once before any bit-1 publication.
    g_objHeaderA = 0xA1;

    if (filterLiveOld != 0) {
        // Non-atomic read modeling `HelixBitmap_Test`: proves BOTH zero C11
        // data race against `HelixBitmap_ClearAlignedRange`'s `memset` (RC11)
        // AND `g_liveBitmapZeroed == 0` (RC11 + ARMv8).
        int liveBit = g_liveBitmapWord;
        assert(liveBit == 1);
        assert(atomic_load_explicit(&g_liveBitmapZeroed,
                                    memory_order_relaxed) == 0);
        // Dead pre-TAMS corpse is skipped by `liveBitmap == 0`; live Old parent
        // is evacuated with `cardVerified == 1` (zero slice walks).
    } else {
        // Dead pre-TAMS corpse IS visited when `filterLiveOld == 0`:
        // `cardVerified` MUST be 0 so the interior pointer (bit 3 == 0) is
        // verified and rejected instead of dereferenced as an object start!
        assert(cardVerified == 0);
        publish_alloc_bits_zero_rfo(1ULL << 1);
        uint64_t bm =
            atomic_load_explicit(&g_allocBitmapWord, memory_order_acquire);
        // Live object A (bit 1) accepted; interior pointer (bit 3) rejected.
        assert((bm & (1ULL << 1)) != 0ULL);
        assert((bm & (1ULL << 3)) == 0ULL);
        if ((bm & (1ULL << 2)) != 0ULL) {
            assert(g_objHeaderB == 0xB2);
        }
    }

    // Exercise idempotent zero-RFO bitmap path concurrently with sibling worker
    // on all executions and verify release->acquire publication of obj B.
    publish_alloc_bits_zero_rfo(1ULL << 1);
    uint64_t bmAfter =
        atomic_load_explicit(&g_allocBitmapWord, memory_order_acquire);
    if ((bmAfter & (1ULL << 2)) != 0ULL) {
        assert(g_objHeaderB == 0xB2);
    }

    atomic_store_explicit(&g_youngGcActive, 0, memory_order_release);
    return NULL;
}

static void *old_preclear_thread(void *arg) {
    (void)arg;
#ifdef HELIX_GENMC_BROKEN_ACQREL_MODEL
    int wasValid = atomic_exchange_explicit(&g_oldLiveBitmapValid, 0,
                                            memory_order_acq_rel);
    int yActive = atomic_load_explicit(&g_youngGcActive, memory_order_acquire);
#else
    int wasValid = atomic_exchange_explicit(&g_oldLiveBitmapValid, 0,
                                            memory_order_seq_cst);
    int yActive = atomic_load_explicit(&g_youngGcActive, memory_order_seq_cst);
#endif

#ifndef HELIX_GENMC_BROKEN_MODEL
    if (wasValid != 0 && yActive != 0) {
        while (atomic_load_explicit(&g_youngGcActive, memory_order_acquire) !=
               0) {
        }
    }
#else
    (void)wasValid;
    (void)yActive;
#endif

    // Non-atomic store modeling `HELIX_TASK_OLD_PRECLEAR_METADATA` calling
    // `HelixBitmap_ClearAlignedRange` (`memset`) on `liveBitmap`, paired with a
    // relaxed atomic mirror (no barrier) for ARMv8 visibility.
    g_liveBitmapWord = 0;
    atomic_store_explicit(&g_liveBitmapZeroed, 1, memory_order_relaxed);
    return NULL;
}

static void *sibling_bitmap_worker(void *arg) {
    (void)arg;
    // Publish non-atomic object B metadata before setting bit 2 (adjacent
    // granule in the exact same 64-bit bitmap word), then re-check idempotently
    // (zero-RFO fast path).
    g_objHeaderB = 0xB2;
    publish_alloc_bits_zero_rfo(1ULL << 2);
    publish_alloc_bits_zero_rfo(1ULL << 2);
    uint64_t bm =
        atomic_load_explicit(&g_allocBitmapWord, memory_order_acquire);
    if ((bm & (1ULL << 1)) != 0ULL) {
        assert(g_objHeaderA == 0xA1);
    }
    return NULL;
}

int main(void) {
    pthread_t tYoung, tOld, tSib;
    pthread_create(&tYoung, NULL, young_gc_thread, NULL);
    pthread_create(&tOld, NULL, old_preclear_thread, NULL);
    pthread_create(&tSib, NULL, sibling_bitmap_worker, NULL);

    pthread_join(tYoung, NULL);
    pthread_join(tOld, NULL);
    pthread_join(tSib, NULL);

    assert(atomic_load_explicit(&g_youngGcActive, memory_order_acquire) == 0);
    assert(atomic_load_explicit(&g_oldLiveBitmapValid, memory_order_acquire) ==
           0);
    assert(g_liveBitmapWord == 0);
    assert(atomic_load_explicit(&g_liveBitmapZeroed, memory_order_acquire) ==
           1);
    assert(g_objHeaderA == 0xA1);
    assert(g_objHeaderB == 0xB2);
    uint64_t finalBm =
        atomic_load_explicit(&g_allocBitmapWord, memory_order_acquire);
    assert(finalBm == ((1ULL << 0) | (1ULL << 1) | (1ULL << 2)));
    return 0;
}

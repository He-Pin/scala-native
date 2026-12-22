// =============================================================================
// Helix GC Layer 6 (GenMC RC11 DPOR): Lazy allocBitmap Materialization State
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeap.c:3687-3717
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldMark.c:139-145
//
// Proves under exhaustive RC11 weak-memory DPOR across 3 racing threads:
//   1. Strictly one thread wins CAS(ANCHORS_ONLY -> MATERIALIZING).
//   2. Every thread returning from `EnsureRegionBitmapMaterialized` observes
//      all materialized `allocBitmap` bits even via `memory_order_relaxed`
//      (`HelixBitmap_TestRelaxed`) because `bitmapState = FULL (release)`
//      synchronizes-with `bitmapState == FULL (acquire)`.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) downgrades `bitmapState =
//   FULL`
//      to `memory_order_relaxed`; GenMC RC11 catches the ARM64 stale-bitmap bug
//      invisible on x86 TSO and TSan!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum {
    HELIX_BM_ANCHORS_ONLY = 0,
    HELIX_BM_MATERIALIZING = 1,
    HELIX_BM_FULL = 2
};

#ifdef HELIX_GENMC_BROKEN_MODEL
#define BM_PUBLISH_ORDER memory_order_relaxed
#else
#define BM_PUBLISH_ORDER memory_order_release
#endif

static _Atomic(uint8_t) bitmapState = HELIX_BM_ANCHORS_ONLY;
static _Atomic(uint64_t) allocBitmapWord = 0x1ULL; // anchor bit 0 initially set
// Non-atomic counter written ONLY by the single CAS winner -> GenMC verifies
// strict mutual exclusion of the materializer!
static uint32_t materializerWinners = 0U;

static bool tryEnsureMaterialized(void) {
    if (atomic_load_explicit(&bitmapState, memory_order_acquire) ==
        HELIX_BM_FULL) {
        return true;
    }
    uint8_t expected = HELIX_BM_ANCHORS_ONLY;
    if (atomic_compare_exchange_strong_explicit(
            &bitmapState, &expected, HELIX_BM_MATERIALIZING,
            memory_order_acq_rel, memory_order_acquire)) {
        materializerWinners++;
        // Models `materializeYoungRegionBitmapLocked` publishing non-anchor
        // object-start bits via `atomic_fetch_or_explicit(..., release)`.
        atomic_fetch_or_explicit(&allocBitmapWord, 0x6ULL,
                                 memory_order_release);
        atomic_store_explicit(&bitmapState, HELIX_BM_FULL, BM_PUBLISH_ORDER);
        return true;
    }
    return atomic_load_explicit(&bitmapState, memory_order_acquire) ==
           HELIX_BM_FULL;
}

static void ensureMaterialized(void) {
    if (tryEnsureMaterialized()) {
        return;
    }
    while (atomic_load_explicit(&bitmapState, memory_order_acquire) !=
           HELIX_BM_FULL) {
        // spin wait (automatically handled by GenMC spin-assume)
    }
}

static void *readerWorker(void *arg) {
    (void)arg;
    ensureMaterialized();
    // Exact match to `HelixBitmap_TestRelaxed` in `HelixOldMark.c:143`:
    uint64_t w = atomic_load_explicit(&allocBitmapWord, memory_order_relaxed);
    assert((w & 0x7ULL) == 0x7ULL);
    return NULL;
}

int main(void) {
    pthread_t t0, t1, t2;
    pthread_create(&t0, NULL, readerWorker, NULL);
    pthread_create(&t1, NULL, readerWorker, NULL);
    pthread_create(&t2, NULL, readerWorker, NULL);

    pthread_join(t0, NULL);
    pthread_join(t1, NULL);
    pthread_join(t2, NULL);

    assert(materializerWinners == 1U);
    return 0;
}

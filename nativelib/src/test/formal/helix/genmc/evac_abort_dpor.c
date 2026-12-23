// =============================================================================
// Helix GC Layer 6 (GenMC RC11 DPOR): Evacuation Abort Striped Quiesce Dekker
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixCollector.c
//     - triggerEvacAbortQuiesce()  (:48-73)
//     - handleEvacAbortReturn()    (:75-92)
//     - helix_evacuateObjectImpl() (:210-248)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixObject.h
//     - HelixObject_TryInstallForwarding() (:50-57, acq_rel / acquire)
//
// Proves under exhaustive RC11 weak-memory DPOR across Copier + Aborter +
// Reader threads:
//   1. Zero post-quiesce forwarding: if Aborter observes an unforwarded header
//      after `evacAbortState == QUIESCED`, Copier NEVER installs a forwarding
//      pointer afterward (preventing `scrubForwardedShellsInPinnedRegionSTW`
//      from zeroing a live object's header).
//   2. Payload publication visibility with ZERO RC11 data races: whenever
//      Aborter or Reader observes the forwarding pointer, non-atomic
//      `copyPayload == 0xCAFEBABEULL` is strictly visible via the release fence
//      + acq_rel forwarding CAS + acquire header load.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) weakens the copier's Dekker
//      `fetch_add`/`abortState` check to `memory_order_relaxed`; GenMC RC11
//      MUST catch the post-quiesce forwarding violation!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum {
    HELIX_EVAC_NORMAL = 0,
    HELIX_EVAC_ABORTING = 1,
    HELIX_EVAC_QUIESCED = 2
};

#define ORIG_HEADER ((uintptr_t)0x1000U)
#define COPY_FWD_HEADER ((uintptr_t)0x2003U)
#define EXPECTED_PAYLOAD 0xCAFEBABEULL

#ifdef HELIX_GENMC_BROKEN_MODEL
#define COPIER_ENTER_ORDER memory_order_relaxed
#define COPIER_CHECK_ORDER memory_order_relaxed
#else
#define COPIER_ENTER_ORDER memory_order_seq_cst
#define COPIER_CHECK_ORDER memory_order_seq_cst
#endif

static _Atomic(uint8_t) evacAbortState = HELIX_EVAC_NORMAL;
static _Atomic(int32_t) evacStripe = 0;
static _Atomic(uintptr_t) objHeader = ORIG_HEADER;

// Deliberately NON-ATOMIC object body copied to To-Space before release fence.
static uint64_t copyPayload = 0ULL;
static _Atomic(bool) aborterSawUnforwarded = false;
static _Atomic(bool) readerSawUnforwarded = false;

static void *copierThread(void *arg) {
    (void)arg;
    // Copy object body into To-Space; release publication is guaranteed by the
    // `seq_cst` evacStripe RMW + `acq_rel` forwarding CAS (no redundant fence).
    copyPayload = EXPECTED_PAYLOAD;

    atomic_fetch_add_explicit(&evacStripe, 1, COPIER_ENTER_ORDER);
    if (atomic_load_explicit(&evacAbortState, COPIER_CHECK_ORDER) !=
        HELIX_EVAC_NORMAL) {
        atomic_fetch_sub_explicit(&evacStripe, 1, memory_order_release);
        return NULL;
    }

    uintptr_t expected = ORIG_HEADER;
    (void)atomic_compare_exchange_strong_explicit(
        &objHeader, &expected, COPY_FWD_HEADER, memory_order_acq_rel,
        memory_order_acquire);

    atomic_fetch_sub_explicit(&evacStripe, 1, memory_order_release);
    return NULL;
}

static void *aborterThread(void *arg) {
    (void)arg;
    // triggerEvacAbortQuiesce()
    atomic_store_explicit(&evacAbortState, HELIX_EVAC_ABORTING,
                          memory_order_seq_cst);
    while (atomic_load_explicit(&evacStripe, memory_order_seq_cst) != 0) {
        // spin wait until all in-flight TryInstallForwarding copiers exit
    }
    atomic_store_explicit(&evacAbortState, HELIX_EVAC_QUIESCED,
                          memory_order_seq_cst);

    // handleEvacAbortReturn()
    uintptr_t finalH = atomic_load_explicit(&objHeader, memory_order_acquire);
    if (finalH == COPY_FWD_HEADER) {
        // Must observe complete To-Space payload with zero RC11 data race.
        assert(copyPayload == EXPECTED_PAYLOAD);
    } else {
        assert(finalH == ORIG_HEADER);
        atomic_store_explicit(&aborterSawUnforwarded, true,
                              memory_order_release);
    }
    return NULL;
}

static void *readerThread(void *arg) {
    (void)arg;
    // Models a sibling thread entering `handleEvacAbortReturn()` concurrently
    // (spinning while ABORTING, then checking `objHeader` with acquire).
    uint8_t st = atomic_load_explicit(&evacAbortState, memory_order_acquire);
    while (st == HELIX_EVAC_ABORTING) {
        st = atomic_load_explicit(&evacAbortState, memory_order_acquire);
    }
    uintptr_t h = atomic_load_explicit(&objHeader, memory_order_acquire);
    if (h == COPY_FWD_HEADER) {
        assert(copyPayload == EXPECTED_PAYLOAD);
    } else if (st == HELIX_EVAC_QUIESCED) {
        assert(h == ORIG_HEADER);
        atomic_store_explicit(&readerSawUnforwarded, true,
                              memory_order_release);
    }
    return NULL;
}

int main(void) {
    pthread_t tCopier, tAborter, tReader;
    pthread_create(&tCopier, NULL, copierThread, NULL);
    pthread_create(&tAborter, NULL, aborterThread, NULL);
    pthread_create(&tReader, NULL, readerThread, NULL);

    pthread_join(tCopier, NULL);
    pthread_join(tAborter, NULL);
    pthread_join(tReader, NULL);

    // Core Evacuation-Abort Safety Invariant: if Aborter or sibling Reader saw
    // unforwarded after QUIESCED, NO copier may have installed forwarding!
    if (atomic_load_explicit(&aborterSawUnforwarded, memory_order_acquire) ||
        atomic_load_explicit(&readerSawUnforwarded, memory_order_acquire)) {
        assert(atomic_load_explicit(&objHeader, memory_order_seq_cst) ==
               ORIG_HEADER);
    }
    return 0;
}

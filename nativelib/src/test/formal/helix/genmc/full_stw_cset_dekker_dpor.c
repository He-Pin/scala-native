// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Full-STW Pin-Gate & CSet Dekker
// Mutual Exclusion with Concurrent Unmanaged `pin` / `pin_raw_ptr` /
// `pin_scoped`
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixFullGC.c
//     - collectFullSTWLocked(): publishes `phase = HELIX_PHASE_FULL_STW`
//       (`seq_cst`) -> acquires `fullStwPinGate` writer bit
//       (`HELIX_FULL_STW_PIN_GATE_WRITER`, `seq_cst`) and drains active
//       Unmanaged pinners (`fullStwPinGate == WRITER`, `acquire`) before
//       touching `csetTable`, `pinBitmap`, or `compactPlab`.
//     - helixFullArmRegionDekkerSTW(): stores `csetTable[r] = HELIX_CSET_OLD`
//       (`seq_cst`) -> loads `transientPinCount` & `permanentPinCount`
//       (`seq_cst`); if > 0, disarms `csetTable[r] = NONE` (`seq_cst`) and
//       skips region `r`.
//     - helixFullDisarmAndReclaimCSetRegionSTW(): stores `csetTable[r] = NONE`
//       (`seq_cst`) -> `seq_cst` fence -> re-checks `transientPinCount` &
//       `permanentPinCount` before freeing or scrubbing `r`.
//     - Releases `HELIX_FULL_STW_PIN_GATE_WRITER` (`release`) after resetting
//       `phase = HELIX_PHASE_IDLE`.
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - scalanative_GC_helix_pin() / scalanative_GC_helix_pin_raw_ptr() /
//       scalanative_GC_pin_scoped():
//       For Unmanaged callers, enters `fullStwPinGate` reader CAS
//       (`acq_rel`, waiting if `WRITER` bit is set), executes Dekker
//       `transientPinCount++ (seq_cst)` -> `load(csetTable, seq_cst)`, and
//       exits `fullStwPinGate` (`fetch_sub(1, release)`).
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. Strict mutual exclusion between Full STW compaction
//   (`fullStwCompactActive`,
//      `csetTable`, `compactPlab`, `pinBitmap`, `regionFreed`) and concurrent
//      Unmanaged `pin` / `pin_raw_ptr` / `pin_scoped` calls.
//   2. Any Unmanaged pin that wins before Full STW acquires `fullStwPinGate`
//      is unconditionally observed by `helixFullArmRegionDekkerSTW`
//      (`transientPinCount > 0`), preventing evacuation or free of the pinned
//      region (`!(pinnedBeforeStw && (objWasForwarded || regionFreed))`).
//   3. Zero deadlock & zero livelock: `WRITER` bit blocks new Unmanaged
//      entrants while draining existing non-blocking readers to 0.
//   4. Gate A1 (`-DHELIX_GENMC_BROKEN_MODEL=1`): omits `fullStwPinGate` AND
//      `seq_cst` Dekker re-check on Full STW arming (legacy plain write) ->
//      GenMC catches UAF.
//   5. Gate A2 (`-DHELIX_GENMC_BROKEN_EVAC_EXCLUSION=1`): omits
//   `fullStwPinGate`
//      and allows Unmanaged `pin_scoped` to enter concurrent LVB evacuation
//      during `FULL_STW` -> GenMC catches `compactPlab` race.
//   6. Gate A3 (`-DHELIX_GENMC_BROKEN_GATE_DRAIN=1`): sets `WRITER` bit without
//      draining in-flight readers -> GenMC catches concurrent overlap with
//      single-threaded Full STW compaction.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum {
    PHASE_IDLE = 0,
    PHASE_FULL_STW = 1,
};

enum {
    CSET_NONE = 0,
    CSET_OLD = 2,
};

#define FULL_STW_PIN_GATE_WRITER ((uint32_t)0x80000000U)

static _Atomic(int) heapPhase = PHASE_IDLE;
static _Atomic(uint32_t) fullStwPinGate = 0U;
static _Atomic(uint8_t) csetTable = CSET_NONE;
static _Atomic(uint32_t) transientPinCount = 0U;
static _Atomic(uint32_t) permanentPinCount = 0U;
static _Atomic(int) objWasForwarded = 0;
static _Atomic(int) regionFreed = 0;
static _Atomic(int) fullStwCompactActive = 0;

// 1 = pinned live From-Space before Full STW; 2 = ran cleanly after Full STW
// completed (on a stack-rooted / non-freed object); 3 = arrived after region
// freed (`FindObjectContaining == NULL`).
static _Atomic(int) pinOutcome = 0;

static void enterPinGateRead(void) {
    uint32_t cur = atomic_load_explicit(&fullStwPinGate, memory_order_acquire);
    for (;;) {
        if ((cur & FULL_STW_PIN_GATE_WRITER) != 0U) {
            cur = atomic_load_explicit(&fullStwPinGate, memory_order_acquire);
            continue;
        }
        if (atomic_compare_exchange_strong_explicit(
                &fullStwPinGate, &cur, cur + 1U, memory_order_acq_rel,
                memory_order_acquire)) {
            return;
        }
    }
}

static void exitPinGateRead(void) {
    atomic_fetch_sub_explicit(&fullStwPinGate, 1U, memory_order_release);
}

static void *unmanagedPinThread(void *arg) {
    (void)arg;
#if !defined(HELIX_GENMC_BROKEN_MODEL) &&                                      \
    !defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
    enterPinGateRead();
#endif

    // Assert zero concurrent overlap with single-threaded Full STW compaction.
    assert(atomic_load_explicit(&fullStwCompactActive, memory_order_acquire) ==
           0);

    // Models `HelixHeap_FindObjectContaining(heap, cur)` after acquiring the
    // gate: if Full STW already freed the region before we entered,
    // `allocBitmap` is cleared and `FindObjectContaining` returns NULL.
    if (atomic_load_explicit(&regionFreed, memory_order_acquire) != 0) {
#if !defined(HELIX_GENMC_BROKEN_MODEL) &&                                      \
    !defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
        exitPinGateRead();
#endif
        atomic_store_explicit(&pinOutcome, 3, memory_order_release);
        return NULL;
    }

    uint8_t csetBefore = atomic_load_explicit(&csetTable, memory_order_acquire);
    if (csetBefore != CSET_NONE) {
#if defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
        // Broken: enters concurrent LVB evacuation while Full STW owns
        // compactPlab!
        assert(atomic_load_explicit(&fullStwCompactActive,
                                    memory_order_acquire) == 0);
#endif
    }

    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_seq_cst);
    uint8_t csetAfter = atomic_load_explicit(&csetTable, memory_order_seq_cst);
    if (csetAfter == CSET_NONE) {
        atomic_store_explicit(&pinOutcome, 1, memory_order_release);
#if !defined(HELIX_GENMC_BROKEN_MODEL) &&                                      \
    !defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
        exitPinGateRead();
#endif
        // Region must NEVER be freed while `transientPinCount > 0`!
        assert(atomic_load_explicit(&regionFreed, memory_order_acquire) == 0);
        return NULL;
    }

    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_release);
#if !defined(HELIX_GENMC_BROKEN_MODEL) &&                                      \
    !defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
    exitPinGateRead();
#endif
    atomic_store_explicit(&pinOutcome, 2, memory_order_release);
    return NULL;
}

static void *fullStwCompactThread(void *arg) {
    (void)arg;
    atomic_store_explicit(&heapPhase, PHASE_FULL_STW, memory_order_seq_cst);

#if !defined(HELIX_GENMC_BROKEN_MODEL) &&                                      \
    !defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
    atomic_fetch_or_explicit(&fullStwPinGate, FULL_STW_PIN_GATE_WRITER,
                             memory_order_seq_cst);
#if !defined(HELIX_GENMC_BROKEN_GATE_DRAIN)
    while (atomic_load_explicit(&fullStwPinGate, memory_order_acquire) !=
           FULL_STW_PIN_GATE_WRITER) {
    }
#endif
#endif

    // Pre-check before arming window (models defrag gap).
    if (atomic_load_explicit(&transientPinCount, memory_order_acquire) > 0U ||
        atomic_load_explicit(&permanentPinCount, memory_order_acquire) > 0U) {
        goto done;
    }

#if defined(HELIX_GENMC_BROKEN_MODEL)
    // Broken: arm without seq_cst re-check of transientPinCount /
    // permanentPinCount!
    atomic_store_explicit(&csetTable, CSET_OLD, memory_order_relaxed);
#else
    atomic_store_explicit(&csetTable, CSET_OLD, memory_order_seq_cst);
    if (atomic_load_explicit(&transientPinCount, memory_order_seq_cst) > 0U ||
        atomic_load_explicit(&permanentPinCount, memory_order_seq_cst) > 0U) {
        atomic_store_explicit(&csetTable, CSET_NONE, memory_order_seq_cst);
        goto done;
    }
#endif

    // Single-threaded compaction of armed region.
    atomic_store_explicit(&fullStwCompactActive, 1, memory_order_release);
    atomic_store_explicit(&objWasForwarded, 1, memory_order_release);
    atomic_store_explicit(&fullStwCompactActive, 0, memory_order_release);

    // Disarm with seq_cst + fence before checking pin counts for free.
    atomic_store_explicit(&csetTable, CSET_NONE, memory_order_seq_cst);
    atomic_thread_fence(memory_order_seq_cst);
    if (atomic_load_explicit(&transientPinCount, memory_order_acquire) == 0U &&
        atomic_load_explicit(&permanentPinCount, memory_order_acquire) == 0U) {
        atomic_store_explicit(&regionFreed, 1, memory_order_release);
    }

done:
    atomic_store_explicit(&heapPhase, PHASE_IDLE, memory_order_release);
#if !defined(HELIX_GENMC_BROKEN_MODEL) &&                                      \
    !defined(HELIX_GENMC_BROKEN_EVAC_EXCLUSION)
    atomic_fetch_and_explicit(&fullStwPinGate, ~FULL_STW_PIN_GATE_WRITER,
                              memory_order_release);
#endif
    return NULL;
}

int main(void) {
    pthread_t tPin, tStw;
    pthread_create(&tPin, NULL, unmanagedPinThread, NULL);
    pthread_create(&tStw, NULL, fullStwCompactThread, NULL);
    pthread_join(tPin, NULL);
    pthread_join(tStw, NULL);

    int out = atomic_load_explicit(&pinOutcome, memory_order_acquire);
    int freed = atomic_load_explicit(&regionFreed, memory_order_acquire);
    int fwd = atomic_load_explicit(&objWasForwarded, memory_order_acquire);

    assert(out == 1 || out == 3);
    if (out == 1) {
        assert(freed == 0);
        assert(fwd == 0);
        uint32_t prev = atomic_fetch_sub_explicit(&transientPinCount, 1U,
                                                  memory_order_release);
        assert(prev == 1U);
    } else {
        assert(freed == 1 && fwd == 1);
    }
    assert(atomic_load_explicit(&transientPinCount, memory_order_acquire) ==
           0U);
    assert(atomic_load_explicit(&fullStwPinGate, memory_order_acquire) == 0U);
    return 0;
}

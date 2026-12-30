// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): External Memory Pressure Baseline
// Dekker Ratchet & Managed-Thread Already-Pinned `pin_raw_ptr` Fast Path
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   1. `HelixHeap_CompleteExternalMemoryGcCycle` &
//      `HelixHeap_RatchetExternalBaselineDown` (`HelixHeap.c`):
//      - Cleaner release (`add_memory_pressure(-X)`):
//          `extBytes -= X` (`seq_cst`) -> load `baseline` (`seq_cst`), ratchet
//          down if `after < baseline`.
//      - Old GC cycle end (`CompleteExternalMemoryGcCycle`):
//          store `baseline = extAfter` (`seq_cst`) -> reload `extBytes`
//          (`seq_cst`) & ratchet down if concurrent Cleaner dropped `extBytes`
//          below `extAfter` before `baseline` became visible.
//   2. `scalanative_GC_helix_pin_raw_ptr` (`HelixBarrier.c`):
//      - Managed thread (`mutatorState == MANAGED`) observing
//        `csetTable == NONE` performs first-time permanent pin
//        (`PIN_BITMAP_DIRTY` -> `pinBitmap` -> `permanentPinCount`) without
//        `transientPinCount` / `seq_cst` Dekker fences because STW cannot arm
//        `csetTable` until the mutator parks at a safepoint (release-acquire
//        happens-before to Init-Young STW).
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. After concurrent Old GC completion and Cleaner release settle,
//      `externalBaseline <= externalBytes` ALWAYS holds (zero stale high
//      baseline that could suppress future leak detection!).
//   2. After a Managed mutator executes the zero-Dekker first-time
//      `pin_raw_ptr` fast path and parks at a safepoint, Init-Young STW MUST
//      observe `PIN_BITMAP_DIRTY == 1`, `pinBitmap == 1`, and
//      `permanentPinCount >= 1` and NEVER arm `csetTable = HELIX_CSET_YOUNG`
//      on the pinned region.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): omits the post-store
//      Dekker reload in `CompleteExternalMemoryGcCycle` (or weakens `seq_cst`
//      to `relaxed`), allowing a stale `externalBaseline > externalBytes`;
//      GenMC MUST catch the violation under BOTH `--rc11` and `--arm8`.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#if defined(HELIX_GENMC_BROKEN_MODEL)
#define EXT_STORE_ORDER memory_order_relaxed
#define EXT_LOAD_ORDER memory_order_relaxed
#else
#define EXT_STORE_ORDER memory_order_seq_cst
#define EXT_LOAD_ORDER memory_order_seq_cst
#endif

static _Atomic(uint64_t) externalBytes = 64ULL;
static _Atomic(uint64_t) externalBaseline = 0ULL;
static _Atomic(uint64_t) releaseEpoch = 0ULL;
static _Atomic(uint32_t) zeroExtOldGcs = 0U;

// Phase 2 state: Managed zero-Dekker first-time `pin_raw_ptr` + STW safepoint.
static _Atomic(uint8_t) csetTable0 = 0U; // 0 = NONE, 1 = YOUNG
static _Atomic(uint32_t) regionFlags = 0U;
static _Atomic(uint64_t) pinBitmap0 = 0ULL;
static _Atomic(uint32_t) permanentPinCount = 0U;
static _Atomic(uint32_t) safepointParked = 0U;
static _Atomic(uint32_t) stwArmFailedUnsafe = 0U;

static void ratchetBaselineDown(uint64_t currentExt) {
    uint64_t base = atomic_load_explicit(&externalBaseline, EXT_LOAD_ORDER);
    while (currentExt < base) {
        if (atomic_compare_exchange_strong_explicit(
                &externalBaseline, &base, currentExt, memory_order_acq_rel,
                memory_order_acquire)) {
            atomic_store_explicit(&zeroExtOldGcs, 0U, memory_order_release);
            return;
        }
    }
}

static void *cleanerReleaseThread(void *arg) {
    (void)arg;
    // Simulates `scalanative_GC_add_memory_pressure(-64)` in HelixGC.c:
    // decrement externalBytes, bump releaseEpoch (`seq_cst`), then ratchet
    // `externalBaseline` down (`seq_cst`).
    uint64_t prev =
        atomic_fetch_sub_explicit(&externalBytes, 64ULL, memory_order_acq_rel);
    uint64_t after = prev - 64ULL;
    atomic_fetch_add_explicit(&releaseEpoch, 1ULL, EXT_STORE_ORDER);
    ratchetBaselineDown(after);
    return NULL;
}

static void *oldGcCompleteThread(void *arg) {
    (void)arg;
    // Mirrors `HelixHeap_CompleteExternalMemoryGcCycle` in HelixHeap.h:
    // sample `releaseEpoch` & `externalBytes`, store `zeroExtOldGcs` BEFORE
    // `externalBaseline` (`seq_cst`), then re-check `releaseEpoch` (`seq_cst`).
    uint64_t curEpoch =
        atomic_load_explicit(&releaseEpoch, memory_order_acquire);
    uint64_t extAfter =
        atomic_load_explicit(&externalBytes, memory_order_acquire);
    if (extAfter > 0ULL) {
        atomic_store_explicit(&zeroExtOldGcs, 1U, EXT_STORE_ORDER);
        atomic_store_explicit(&externalBaseline, extAfter, EXT_STORE_ORDER);
#ifndef HELIX_GENMC_BROKEN_MODEL
        if (atomic_load_explicit(&releaseEpoch, EXT_LOAD_ORDER) != curEpoch) {
            uint64_t liveNow =
                atomic_load_explicit(&externalBytes, memory_order_acquire);
            ratchetBaselineDown(liveNow);
        }
#endif
    }
    return NULL;
}

static void *managedPinMutatorThread(void *arg) {
    (void)arg;
    // Mirrors `scalanative_GC_helix_pin_raw_ptr` Step 1 + 1b for Managed
    // mutator: load `csetTable[rIdx]` (acquire), observe NONE, publish
    // `PIN_BITMAP_DIRTY` -> `pinBitmap` -> `permanentPinCount` without
    // `transientPinCount` / `seq_cst` Dekker fence, then park at safepoint
    // (`memory_order_release`).
    uint8_t csetBefore =
        atomic_load_explicit(&csetTable0, memory_order_acquire);
    assert(csetBefore == 0U);
    if ((atomic_load_explicit(&regionFlags, memory_order_relaxed) & 1U) == 0U) {
        atomic_fetch_or_explicit(&regionFlags, 1U, memory_order_release);
    }
    uint64_t prev =
        atomic_fetch_or_explicit(&pinBitmap0, 1ULL, memory_order_acq_rel);
    if ((prev & 1ULL) == 0ULL) {
        atomic_fetch_add_explicit(&permanentPinCount, 1U, memory_order_acq_rel);
    }
    // Safepoint handshake release before STW can begin.
    atomic_store_explicit(&safepointParked, 1U, memory_order_release);
    return NULL;
}

int main(void) {
    // Phase 1: Concurrent external memory pressure Dekker ratchet.
    pthread_t tCleaner, tGc;
    pthread_create(&tCleaner, NULL, cleanerReleaseThread, NULL);
    pthread_create(&tGc, NULL, oldGcCompleteThread, NULL);
    pthread_join(tCleaner, NULL);
    pthread_join(tGc, NULL);

    uint64_t finalExt =
        atomic_load_explicit(&externalBytes, memory_order_acquire);
    uint64_t finalBase =
        atomic_load_explicit(&externalBaseline, memory_order_acquire);
    assert(finalExt == 0ULL);
    // Core Dekker invariant: baseline must never remain stuck above live bytes!
    assert(finalBase <= finalExt);
    assert(atomic_load_explicit(&zeroExtOldGcs, memory_order_acquire) == 0U);

    // Phase 2: Managed zero-Dekker first-time `pin_raw_ptr` -> safepoint ->
    // STW.
    pthread_t tMut;
    pthread_create(&tMut, NULL, managedPinMutatorThread, NULL);
    // Spin-wait for Managed mutator to reach safepoint (release-acquire).
    while (atomic_load_explicit(&safepointParked, memory_order_acquire) == 0U) {
    }
    // Inside Init-Young STW: relaxed reads MUST see the pin and forbid
    // `HELIX_CSET_YOUNG` admission.
    uint32_t fl = atomic_load_explicit(&regionFlags, memory_order_relaxed);
    uint64_t bm = atomic_load_explicit(&pinBitmap0, memory_order_relaxed);
    uint32_t pc =
        atomic_load_explicit(&permanentPinCount, memory_order_relaxed);
    if ((fl & 1U) == 0U || (bm & 1ULL) == 0ULL || pc == 0U) {
        atomic_store_explicit(&stwArmFailedUnsafe, 1U, memory_order_relaxed);
        atomic_store_explicit(&csetTable0, 1U, memory_order_seq_cst);
    }
    pthread_join(tMut, NULL);
    assert(atomic_load_explicit(&stwArmFailedUnsafe, memory_order_relaxed) ==
           0U);
    assert(atomic_load_explicit(&csetTable0, memory_order_relaxed) == 0U);
    return 0;
}

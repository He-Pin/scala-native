// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Bitmap-Segmented StableRef Protocol
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixStableRef.c
//     - scalanative_GC_stable_ref_create():
//         CAS claimedMask 0->1 (acq_rel) -> activeCount++ (release) ->
//         store slots[i] = val (release) -> fetch_or activeMask (seq_cst)
//     - scalanative_GC_stable_ref_get():
//         load slots[i] (acquire) -> LVB evacuate -> CAS self-heal
//         (raw -> evac, release)
//     - scalanative_GC_stable_ref_dispose():
//         fetch_and activeMask 1->0 (acq_rel; single-winner guard) ->
//         exchange slots[i] = 0 (acq_rel) -> fetch_and claimedMask 1->0
//         (release) -> activeCount-- (release)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 3 concurrent
// threads (Disposer of handle #1 + Concurrent LVB Getter/Self-Healer on
// handle #1 + Re-Creator claiming freed slot for handle #2):
//   1. Zero LVB self-heal resurrection: a concurrent `get()` self-healing a
//      forwarded pointer via CAS(VAL1 -> VAL1_EVAC) can NEVER overwrite a
//      concurrent `dispose()` zeroing `slot0` or a re-created `VAL2`!
//   2. Clean slot recycling: once `reCreator` wins `CAS(claimedMask, 0 -> 1)`,
//      `slot0` is guaranteed to be `0` before storing `VAL2`, and ends intact
//      with `slot0 == VAL2`, `activeMask == 1`, `claimedMask == 1`,
//      `activeCount == 1`.
//   3. Strict subset invariant: `activeMask ⊆ claimedMask`.
//   4. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): replaces the CAS self-heal
//      in `get()` with an unconditional store (`slot0 = VAL1_EVAC`) -> GenMC
//      MUST catch the resurrected/corrupted slot under BOTH `--rc11` and
//      `--arm8`.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define VAL1 ((uintptr_t)0x1110U)
#define VAL1_EVAC ((uintptr_t)0x1120U)
#define VAL2 ((uintptr_t)0x2220U)

static _Atomic(uintptr_t) slot0 = VAL1;
static _Atomic(uint64_t) claimedMask = 1ULL;
static _Atomic(uint64_t) activeMask = 1ULL;
static _Atomic(size_t) activeCount = 1U;
static _Atomic(int) reCreateWon = 0;

static void *disposerThread(void *arg) {
    (void)arg;
    uint64_t prevActive =
        atomic_fetch_and_explicit(&activeMask, ~1ULL, memory_order_acq_rel);
    if ((prevActive & 1ULL) == 0ULL) {
        return NULL;
    }
    (void)atomic_exchange_explicit(&slot0, 0U, memory_order_acq_rel);
    atomic_fetch_and_explicit(&claimedMask, ~1ULL, memory_order_release);
    atomic_fetch_sub_explicit(&activeCount, 1U, memory_order_release);
    return NULL;
}

static void *getterLvbThread(void *arg) {
    (void)arg;
    uintptr_t raw = atomic_load_explicit(&slot0, memory_order_acquire);
    if (raw == VAL1) {
        // Simulate LVB evacuating VAL1 -> VAL1_EVAC and self-healing slot0.
#if defined(HELIX_GENMC_BROKEN_MODEL)
        atomic_store_explicit(&slot0, VAL1_EVAC, memory_order_release);
#else
        uintptr_t expected = VAL1;
        atomic_compare_exchange_strong_explicit(&slot0, &expected, VAL1_EVAC,
                                                memory_order_release,
                                                memory_order_relaxed);
#endif
    }
    return NULL;
}

static void *reCreatorThread(void *arg) {
    (void)arg;
    uint64_t expected = 0ULL;
    if (atomic_compare_exchange_strong_explicit(&claimedMask, &expected, 1ULL,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        uintptr_t preVal = atomic_load_explicit(&slot0, memory_order_acquire);
        assert(preVal == 0U);
        atomic_fetch_add_explicit(&activeCount, 1U, memory_order_release);
        atomic_store_explicit(&slot0, VAL2, memory_order_release);
        atomic_fetch_or_explicit(&activeMask, 1ULL, memory_order_seq_cst);
        atomic_store_explicit(&reCreateWon, 1, memory_order_release);
    }
    return NULL;
}

int main(void) {
    pthread_t tDisp, tGet, tCreate;
    pthread_create(&tDisp, NULL, disposerThread, NULL);
    pthread_create(&tGet, NULL, getterLvbThread, NULL);
    pthread_create(&tCreate, NULL, reCreatorThread, NULL);
    pthread_join(tDisp, NULL);
    pthread_join(tGet, NULL);
    pthread_join(tCreate, NULL);

    int won = atomic_load_explicit(&reCreateWon, memory_order_relaxed);
    uint64_t cm = atomic_load_explicit(&claimedMask, memory_order_relaxed);
    uint64_t am = atomic_load_explicit(&activeMask, memory_order_relaxed);
    size_t cnt = atomic_load_explicit(&activeCount, memory_order_relaxed);
    uintptr_t sv = atomic_load_explicit(&slot0, memory_order_relaxed);

    // Strict subset invariant: activeMask ⊆ claimedMask.
    assert((am & ~cm) == 0ULL);

    if (won) {
        assert(cm == 1ULL);
        assert(am == 1ULL);
        assert(cnt == 1U);
        assert(sv == VAL2);
    } else {
        // Disposed cleanly: concurrent LVB self-heal must NEVER resurrect
        // VAL1_EVAC into a disposed slot!
        assert(cm == 0ULL);
        assert(am == 0ULL);
        assert(cnt == 0U);
        assert(sv == 0U);
    }
    return 0;
}

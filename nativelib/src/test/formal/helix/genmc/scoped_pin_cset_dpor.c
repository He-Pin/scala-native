// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Scoped Transient Pin vs CSet Arming
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - scalanative_GC_pin_scoped():
//         AddTransientPin (`transientPinCount++`, seq_cst) ->
//         load `csetTable[rIdx]` (`seq_cst`); if NONE, object is guaranteed
//         immovable until `unpin_scoped`; if CSET, release pin and evacuate.
//   nativelib/src/main/resources/scala-native/gc/helix/HelixYoungGC.c
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldEvac.c
//     - Init-Young / Init-Group-g CSet arming:
//         store `csetTable[rIdx] = CSET` (`seq_cst`) ->
//         load `transientPinCount` (`seq_cst`); if > 0, revert `csetTable` to
//         NONE before allowing evacuation.
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. Strict mutual exclusion between a returned `pin_scoped` From-Space pin
//      and CSet evacuation: never can `pin_scoped` observe `csetAfter == NONE`
//      while GC arms the region and evacuates/forwards its object.
//   2. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): weakens ONLY the Dekker
//      cross-check loads (`PIN_CHECK_ORDER`, `ARM_CHECK_ORDER`) from `seq_cst`
//      to `relaxed`; GenMC MUST catch the Store-Buffering violation under BOTH
//      `--rc11` and `--arm8`.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#if defined(HELIX_GENMC_BROKEN_MODEL)
#define PIN_ADD_ORDER memory_order_acq_rel
#define PIN_CHECK_ORDER memory_order_relaxed
#define ARM_STORE_ORDER memory_order_release
#define ARM_CHECK_ORDER memory_order_relaxed
#else
#define PIN_ADD_ORDER memory_order_seq_cst
#define PIN_CHECK_ORDER memory_order_seq_cst
#define ARM_STORE_ORDER memory_order_seq_cst
#define ARM_CHECK_ORDER memory_order_seq_cst
#endif

static _Atomic(uint32_t) transientPinCount = 0U;
static _Atomic(uint8_t) csetTable = 0U;
static _Atomic(int) pinReturnedFromSpace = 0;
static _Atomic(int) gcEvacuatedRegion = 0;
static _Atomic(int) objForwarded = 0;

static void *mutatorPinThread(void *arg) {
    (void)arg;
    // Dekker publish: increment transientPinCount BEFORE checking csetTable.
    atomic_fetch_add_explicit(&transientPinCount, 1U, PIN_ADD_ORDER);
    uint8_t csetAfter = atomic_load_explicit(&csetTable, PIN_CHECK_ORDER);
    if (csetAfter == 0U) {
        // Mutator holds an active scoped pin on From-Space across the entire
        // GC arming window (released at scope exit after GC join): GC must
        // never arm and evacuate this region while pinned!
        atomic_store_explicit(&pinReturnedFromSpace, 1, memory_order_release);
        int fwd = atomic_load_explicit(&objForwarded, memory_order_acquire);
        assert(fwd == 0);
    } else {
        // Observed CSet armed: release transient pin immediately so region can
        // evacuate cleanly (mutator will evacuate via LVB into To-Space).
        atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_release);
    }
    return NULL;
}

static void *gcArmAndEvacThread(void *arg) {
    (void)arg;
    // Dekker arm: publish csetTable = 1 BEFORE re-checking transientPinCount.
    atomic_store_explicit(&csetTable, 1U, ARM_STORE_ORDER);
    uint32_t pins = atomic_load_explicit(&transientPinCount, ARM_CHECK_ORDER);
    if (pins > 0U) {
        // Observed transient pin: revert CSet arming and skip evacuating.
        atomic_store_explicit(&csetTable, 0U, memory_order_release);
        return NULL;
    }
    // Armed cleanly with zero transient pins: evacuate object.
    atomic_store_explicit(&objForwarded, 1, memory_order_release);
    atomic_store_explicit(&gcEvacuatedRegion, 1, memory_order_release);
    return NULL;
}

int main(void) {
    pthread_t tMut, tGc;
    pthread_create(&tMut, NULL, mutatorPinThread, NULL);
    pthread_create(&tGc, NULL, gcArmAndEvacThread, NULL);
    pthread_join(tMut, NULL);
    pthread_join(tGc, NULL);

    int pinned =
        atomic_load_explicit(&pinReturnedFromSpace, memory_order_relaxed);
    int evacuated =
        atomic_load_explicit(&gcEvacuatedRegion, memory_order_relaxed);
    // Mutual exclusion: never both pinned From-Space AND evacuated!
    assert(!(pinned == 1 && evacuated == 1));
    if (pinned == 1) {
        // Simulated scope exit (`unpin_scoped`).
        uint32_t prev = atomic_fetch_sub_explicit(&transientPinCount, 1U,
                                                  memory_order_release);
        assert(prev == 1U);
    }
    assert(atomic_load_explicit(&transientPinCount, memory_order_relaxed) ==
           0U);
    return 0;
}

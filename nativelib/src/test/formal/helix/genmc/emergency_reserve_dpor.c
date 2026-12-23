// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Emergency OOM Reserve CAS Protocol
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeap.c
//     - HelixHeap_Init() (`emergencyRegionId = UINT32_MAX`,
//       `emergencyClaimed = true`)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixAlloc.c
//     - HelixHeap_RefillEmergencyReserve()
//     - HelixHeap_BeginEmergencyAllocation()
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 concurrent GC
// coordinators (`gc0`, `gc1`, modeling co-running Young GC + Old GC finishing
// deferred reclaim) and 1 OOM-throwing mutator (`mut`):
//   1. Zero HELIX_REGION_RESERVED region leaks: every allocated reserve region
//      is accounted for in either `emergencyRegionId`, the claiming mutator,
//      or returned via `freeRegion()`.
//   2. Ownership invariant: whenever `beginEmergencyAllocation()` succeeds, it
//      receives a valid `rId != UINT32_MAX`; and at quiescent completion,
//      `(!emergencyClaimed) <=> (emergencyRegionId != UINT32_MAX)`.
//   3. Gate A negative self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): restores the
//      legacy blind `atomic_store(&emergencyRegionId, r)` without CAS +
//      free-on-loss -> GenMC MUST catch the leaked reserved region!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

static _Atomic(uint32_t) emergencyRegionId = UINT32_MAX;
static _Atomic(bool) emergencyClaimed = true;

// Region accounting trackers (models HelixHeap_AllocRegion / FreeRegion).
static _Atomic(uint32_t) nextRegionId = 1U;
static _Atomic(uint32_t) reservedAllocCount = 0U;
static _Atomic(uint32_t) reservedFreeCount = 0U;
static _Atomic(uint32_t) mutClaimedId = UINT32_MAX;

static uint32_t allocReservedRegion(void) {
    uint32_t id =
        atomic_fetch_add_explicit(&nextRegionId, 1U, memory_order_relaxed);
    atomic_fetch_add_explicit(&reservedAllocCount, 1U, memory_order_relaxed);
    return id;
}

static void freeReservedRegion(uint32_t id) {
    assert(id != UINT32_MAX);
    atomic_fetch_add_explicit(&reservedFreeCount, 1U, memory_order_relaxed);
}

static void refillEmergencyReserve(void) {
    if (atomic_load_explicit(&emergencyRegionId, memory_order_acquire) !=
        UINT32_MAX) {
        return;
    }
    uint32_t rId = allocReservedRegion();
#ifdef HELIX_GENMC_BROKEN_MODEL
    atomic_store_explicit(&emergencyRegionId, rId, memory_order_release);
    atomic_store_explicit(&emergencyClaimed, false, memory_order_release);
#else
    uint32_t expected = UINT32_MAX;
    if (!atomic_compare_exchange_strong_explicit(&emergencyRegionId, &expected,
                                                 rId, memory_order_acq_rel,
                                                 memory_order_relaxed)) {
        freeReservedRegion(rId);
        return;
    }
    atomic_store_explicit(&emergencyClaimed, false, memory_order_release);
#endif
}

static bool beginEmergencyAllocation(void) {
    bool expected = false;
    if (!atomic_compare_exchange_strong_explicit(&emergencyClaimed, &expected,
                                                 true, memory_order_acq_rel,
                                                 memory_order_relaxed)) {
        return false;
    }
    uint32_t rId = atomic_exchange_explicit(&emergencyRegionId, UINT32_MAX,
                                            memory_order_acq_rel);
    // Invariant `(!emergencyClaimed) => (emergencyRegionId != UINT32_MAX)` must
    // guarantee the single CAS winner always observes a valid reserve region!
    assert(rId != UINT32_MAX);
    atomic_store_explicit(&mutClaimedId, rId, memory_order_relaxed);
    return true;
}

static void *gcRefiller(void *arg) {
    (void)arg;
    refillEmergencyReserve();
    return NULL;
}

static void *oomMutator(void *arg) {
    (void)arg;
    (void)beginEmergencyAllocation();
    return NULL;
}

int main(void) {
    pthread_t gc0, gc1, mut;
    pthread_create(&gc0, NULL, gcRefiller, NULL);
    pthread_create(&gc1, NULL, gcRefiller, NULL);
    pthread_create(&mut, NULL, oomMutator, NULL);

    pthread_join(gc0, NULL);
    pthread_join(gc1, NULL);
    pthread_join(mut, NULL);

    uint32_t slotId =
        atomic_load_explicit(&emergencyRegionId, memory_order_acquire);
    bool claimed =
        atomic_load_explicit(&emergencyClaimed, memory_order_acquire);
    uint32_t mutId = atomic_load_explicit(&mutClaimedId, memory_order_relaxed);
    uint32_t allocs =
        atomic_load_explicit(&reservedAllocCount, memory_order_relaxed);
    uint32_t frees =
        atomic_load_explicit(&reservedFreeCount, memory_order_relaxed);

    // Zero leaked HELIX_REGION_RESERVED regions!
    uint32_t inSlot = (slotId != UINT32_MAX) ? 1U : 0U;
    uint32_t inMut = (mutId != UINT32_MAX) ? 1U : 0U;
    assert(allocs == frees + inSlot + inMut);

    // Distinctness & exact ownership invariant at quiescent state.
    if (inSlot && inMut) {
        assert(slotId != mutId);
    }
    assert((!claimed) == (slotId != UINT32_MAX));
    return 0;
}

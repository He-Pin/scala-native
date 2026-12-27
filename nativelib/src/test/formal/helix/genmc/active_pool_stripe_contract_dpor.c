// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Bidirectional MIMD Stripe
// Contraction & Retired Hint-Slot Sweep
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeap.h
//     - HelixActivePool_NoteContention()     (TTAS contentionActive mark)
//     - HelixActivePool_ContractOnIdleEx()   (stripeCount 2->1 acq_rel CAS,
//                                             stripeRefillMask acquire check,
//                                             slots[1] acq_rel CAS clear)
//     - HelixActivePool_SweepRetiredSlots()  (finite-step upper-slot cleanup)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixAlloc.c
//     - tryRefillFromActivePoolEx()          (stripeCount acquire load,
//                                             power-of-two mask indexing,
//                                             slots[i] acquire load, r->top
//                                             acq_rel CAS)
//     - allocFromBufferOrNewRegionEx()       (stripeRefillMask acq_rel lock
//                                             bit, region publication before
//                                             slots[i] release store)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. `stripeCount` stays strictly inside power-of-two set {1, 2}, so every
//      mutator stripe index `(salt & (stripes - 1))` stays in `[0, stripes)`
//      with zero out-of-bounds access.
//   2. Concurrent mutator fast-path claims, slow-path refills on stripe 1, and
//      background idle contraction (`2 -> 1` + retired slot clearing) claim
//      strictly disjoint granules with zero non-atomic data races.
//   3. Zero orphaned/unscanned regions: every region with any claimed granule
//      (`regionTop[r] > 0`) ALWAYS preserves `regionState[r] == REGION_YOUNG`
//      and its bit set in `youngRegionBitmap`, even when `slots[1]` is retired
//      concurrently.
//   4. Second idle sweep after mutators quiesce leaves retired `slots[1]`
//      strictly cleared to `SLOT_NONE` (finite-step convergence).
//   5. Gate A (`-DHELIX_GENMC_BROKEN_MODEL=1`): falsely treats retired
//      `slots[1]` as an ownership root and resets `regionState[r] = FREE` when
//      clearing `slots[1]` -> caught under BOTH RC11 & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define MAX_STRIPES 2U
#define NUM_REGIONS 3U
#define GRANULES_PER_REGION 1U
#define SLOT_NONE 0xFFFFFFFFU
#define REGION_FREE 0U
#define REGION_YOUNG 1U

static _Atomic(uint32_t) stripeCount = 2U;
static _Atomic(uint32_t) slots[MAX_STRIPES] = {0U, 1U};
static _Atomic(uint32_t) stripeRefillMask = 0U;
static _Atomic(uint32_t) contentionActive = 0U;
static _Atomic(uint32_t) contentionCounter = 0U;

static _Atomic(uint32_t) nextFreeRegion = 2U;
static _Atomic(uint32_t) regionState[NUM_REGIONS] = {REGION_YOUNG, REGION_YOUNG,
                                                     REGION_FREE};
static _Atomic(uint32_t) regionTop[NUM_REGIONS] = {0U, 0U, 0U};
static _Atomic(uint64_t) youngRegionBitmap = (1ULL << 0) | (1ULL << 1);

// Non-atomic payload per granule: any overlapping granule claim triggers a
// GenMC non-atomic data race or payload mismatch.
static uint32_t heapGranules[NUM_REGIONS * GRANULES_PER_REGION];

static bool tryClaimSlice(uint32_t rId, uint32_t *outGranuleIdx) {
    if (rId >= NUM_REGIONS) {
        return false;
    }
    if (atomic_load_explicit(&regionState[rId], memory_order_acquire) !=
        REGION_YOUNG) {
        return false;
    }
    uint32_t cur = atomic_load_explicit(&regionTop[rId], memory_order_relaxed);
    for (;;) {
        if (cur >= GRANULES_PER_REGION) {
            return false;
        }
        if (atomic_compare_exchange_strong_explicit(
                &regionTop[rId], &cur, cur + 1U, memory_order_acq_rel,
                memory_order_relaxed)) {
            *outGranuleIdx = rId * GRANULES_PER_REGION + cur;
            return true;
        }
    }
}

static uint32_t slowRefillStripe(uint32_t stripeIdx) {
    assert(stripeIdx < MAX_STRIPES);
    uint32_t bit = 1U << stripeIdx;
    uint32_t prevMask =
        atomic_fetch_or_explicit(&stripeRefillMask, bit, memory_order_acq_rel);
    if ((prevMask & bit) != 0U) {
        return SLOT_NONE;
    }
    // Re-check whether a concurrent installer already placed a usable region.
    uint32_t existing =
        atomic_load_explicit(&slots[stripeIdx], memory_order_acquire);
    if (existing < NUM_REGIONS &&
        atomic_load_explicit(&regionTop[existing], memory_order_relaxed) <
            GRANULES_PER_REGION) {
        atomic_fetch_and_explicit(&stripeRefillMask, ~bit,
                                  memory_order_release);
        return existing;
    }
    uint32_t rId =
        atomic_fetch_add_explicit(&nextFreeRegion, 1U, memory_order_acq_rel);
    if (rId >= NUM_REGIONS) {
        atomic_fetch_and_explicit(&stripeRefillMask, ~bit,
                                  memory_order_release);
        return SLOT_NONE;
    }
    // Exact production publication order (`HelixHeap.c`):
    // youngRegionBitmap (acq_rel) -> regionState (release) -> slots[i]
    // (acq_rel CAS under per-stripe `stripeRefillMask` lock bit).
    atomic_fetch_or_explicit(&youngRegionBitmap, 1ULL << rId,
                             memory_order_acq_rel);
    atomic_store_explicit(&regionState[rId], REGION_YOUNG,
                          memory_order_release);
    (void)atomic_compare_exchange_strong_explicit(&slots[stripeIdx], &existing,
                                                  rId, memory_order_acq_rel,
                                                  memory_order_relaxed);
    atomic_fetch_and_explicit(&stripeRefillMask, ~bit, memory_order_release);
    return rId;
}

static uint32_t mutatorAlloc(uint32_t preferredSalt, uint32_t tag,
                             bool allowSlowRefill) {
    uint32_t s = atomic_load_explicit(&stripeCount, memory_order_acquire);
    assert(s == 1U || s == 2U);
    uint32_t idx = preferredSalt & (s - 1U);
    assert(idx < MAX_STRIPES);

    uint32_t gIdx = SLOT_NONE;
    uint32_t rId = atomic_load_explicit(&slots[idx], memory_order_acquire);
    if (rId != SLOT_NONE) {
        assert(rId < NUM_REGIONS);
        assert((atomic_load_explicit(&youngRegionBitmap, memory_order_acquire) &
                (1ULL << rId)) != 0ULL);
        if (tryClaimSlice(rId, &gIdx)) {
            heapGranules[gIdx] = tag;
            return gIdx;
        }
    }
    if (allowSlowRefill) {
        uint32_t fresh = slowRefillStripe(idx);
        if (fresh != SLOT_NONE && tryClaimSlice(fresh, &gIdx)) {
            heapGranules[gIdx] = tag;
            return gIdx;
        }
    }
    // Fallback to stripe 0 if stripe 1 was full or retired.
    if (idx != 0U) {
        uint32_t r0 = atomic_load_explicit(&slots[0], memory_order_acquire);
        if (r0 != SLOT_NONE && tryClaimSlice(r0, &gIdx)) {
            heapGranules[gIdx] = tag;
            return gIdx;
        }
    }
    return SLOT_NONE;
}

static void sweepRetiredUpperSlots(uint32_t activeStripes) {
    for (uint32_t i = activeStripes; i < MAX_STRIPES; i++) {
        if (atomic_load_explicit(&slots[i], memory_order_acquire) ==
            SLOT_NONE) {
            continue;
        }
        uint32_t bit = 1U << i;
        if ((atomic_fetch_or_explicit(&stripeRefillMask, bit,
                                      memory_order_acq_rel) &
             bit) != 0U) {
            continue;
        }
        uint32_t rId = atomic_load_explicit(&slots[i], memory_order_acquire);
        if (rId != SLOT_NONE) {
            if (atomic_compare_exchange_strong_explicit(
                    &slots[i], &rId, SLOT_NONE, memory_order_acq_rel,
                    memory_order_relaxed)) {
#ifdef HELIX_GENMC_BROKEN_MODEL
                // BUG: Falsely treat retired hint slot as region ownership root
                // and reset `regionState[rId]` to FREE while mutators may have
                // live objects in `rId`!
                atomic_store_explicit(&regionState[rId], REGION_FREE,
                                      memory_order_release);
#endif
            }
        }
        atomic_fetch_and_explicit(&stripeRefillMask, ~bit,
                                  memory_order_release);
    }
}

static void contractOnce(void) {
    uint32_t cur = atomic_load_explicit(&stripeCount, memory_order_acquire);
    if (cur <= 1U) {
        sweepRetiredUpperSlots(1U);
        return;
    }
    uint32_t wasActive =
        atomic_exchange_explicit(&contentionActive, 0U, memory_order_acq_rel);
    uint32_t recentCnt =
        atomic_exchange_explicit(&contentionCounter, 0U, memory_order_acq_rel);
    uint32_t refillMask =
        atomic_load_explicit(&stripeRefillMask, memory_order_acquire);
    if (wasActive != 0U || recentCnt != 0U || refillMask != 0U) {
        return;
    }
    uint32_t nextStripes = cur >> 1;
    uint32_t expected = cur;
    uint32_t activeStripes = cur;
    if (atomic_compare_exchange_strong_explicit(
            &stripeCount, &expected, nextStripes, memory_order_acq_rel,
            memory_order_relaxed)) {
        activeStripes = nextStripes;
    }
    sweepRetiredUpperSlots(activeStripes);
}

static uint32_t claimedM1 = SLOT_NONE;
static uint32_t claimedM2 = SLOT_NONE;

static void *mutatorFastOnStripe1(void *arg) {
    (void)arg;
    claimedM1 = mutatorAlloc(1U, 0xA101U, false);
    return NULL;
}

static void *mutatorSlowRefillOnStripe1(void *arg) {
    (void)arg;
    claimedM2 = mutatorAlloc(1U, 0xB202U, true);
    return NULL;
}

static void *bgIdleContractThread(void *arg) {
    (void)arg;
    contractOnce();
    return NULL;
}

int main(void) {
    pthread_t t1, t2, tBg;
    assert(pthread_create(&t1, NULL, mutatorFastOnStripe1, NULL) == 0);
    assert(pthread_create(&t2, NULL, mutatorSlowRefillOnStripe1, NULL) == 0);
    assert(pthread_create(&tBg, NULL, bgIdleContractThread, NULL) == 0);

    assert(pthread_join(t1, NULL) == 0);
    assert(pthread_join(t2, NULL) == 0);
    assert(pthread_join(tBg, NULL) == 0);

    // 1. Disjoint claims and intact non-atomic payloads.
    if (claimedM1 != SLOT_NONE) {
        assert(claimedM1 < NUM_REGIONS * GRANULES_PER_REGION);
        assert(heapGranules[claimedM1] == 0xA101U);
    }
    if (claimedM2 != SLOT_NONE) {
        assert(claimedM2 < NUM_REGIONS * GRANULES_PER_REGION);
        assert(heapGranules[claimedM2] == 0xB202U);
    }
    if (claimedM1 != SLOT_NONE && claimedM2 != SLOT_NONE) {
        assert(claimedM1 != claimedM2);
    }

    // 2. Zero orphaned regions: every region that accepted any allocation
    //    remains REGION_YOUNG and marked in `youngRegionBitmap`.
    uint64_t yb =
        atomic_load_explicit(&youngRegionBitmap, memory_order_acquire);
    for (uint32_t r = 0U; r < NUM_REGIONS; r++) {
        if (atomic_load_explicit(&regionTop[r], memory_order_acquire) > 0U) {
            assert(atomic_load_explicit(&regionState[r],
                                        memory_order_acquire) == REGION_YOUNG);
            assert((yb & (1ULL << r)) != 0ULL);
        }
    }

    // 3. Finite-step convergence: one quiescent idle tick after mutators settle
    //    MUST contract `stripeCount` to 1 and clear retired `slots[1]`.
    contractOnce();
    assert(atomic_load_explicit(&stripeCount, memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&slots[1], memory_order_acquire) == SLOT_NONE);

    // Re-verify zero orphaned regions after quiescent convergence tick as well.
    for (uint32_t r = 0U; r < NUM_REGIONS; r++) {
        if (atomic_load_explicit(&regionTop[r], memory_order_acquire) > 0U) {
            assert(atomic_load_explicit(&regionState[r],
                                        memory_order_acquire) == REGION_YOUNG);
            assert((yb & (1ULL << r)) != 0ULL);
        }
    }
    return 0;
}

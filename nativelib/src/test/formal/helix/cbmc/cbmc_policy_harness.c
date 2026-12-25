// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixPolicy.c` Pure-Policy Proofs
// =============================================================================
// Directly links and symbolically verifies the PRODUCTION pure-function policy
// engine in `nativelib/src/main/resources/scala-native/gc/helix/HelixPolicy.c`:
//   - HelixPolicy_MinFreeReserveForCommitted
//   - HelixPolicy_ChooseRegionShift
//   - HelixPolicy_HasUsableRecycledGapHeadroom
//   - HelixPolicy_ShouldTriggerYoungGC
//   - HelixPolicy_ComputeOldTriggerRegions
//   - HelixPolicy_ComputeOldHysteresisFloor
//   - HelixPolicy_ComputeNextTenuringThreshold
//
// Proves bit-precisely across symbolic heap geometries, survival profiles, and
// edge boundaries:
//   1. Zero integer overflow/underflow, zero invalid shift, zero divide-by-zero
//   2. `ChooseRegionShift` stays within `[HELIX_MIN_REGION_SHIFT,
//      HELIX_MAX_REGION_SHIFT]` and satisfies compact <=16M vs >=32M floor
//   3. `HasUsableRecycledGapHeadroom` always escapes at `misses >= 4`
//   4. `ComputeOldHysteresisFloor` NEVER exceeds `committed - reserveR - 2`
//      when `committed > reserveR + 2` (non-stall reachability invariant)
//   5. `ComputeNextTenuringThreshold` stays inside `[minAge, maxPromotionAge]`,
//      never jumps by > +1/cycle, and snaps to `minAge` on small/high-surv/
//      high-cohort-retention workloads
//   6. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): asserts a false postcondition so
//      CBMC MUST report VERIFICATION FAILED (non-vacuity proof).
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define HELIX_POLICY_NO_GROUPING 1
#include "HelixPolicy.c"

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
extern uint64_t nondet_uint64(void);
extern uint8_t nondet_uint8(void);
extern size_t nondet_size(void);
extern bool nondet_bool(void);
#else
static uint32_t nondet_uint32(void) { return 256U; }
static uint64_t nondet_uint64(void) { return 4ULL; }
static uint8_t nondet_uint8(void) { return 2U; }
static size_t nondet_size(void) { return (size_t)64U << 20; }
static bool nondet_bool(void) { return false; }
#endif

int main(void) {
    // 1. ChooseRegionShift bounds & compact vs >=32M floor.
    size_t minHeap = nondet_size();
    size_t maxHeap = nondet_size();
    size_t cfgReg = nondet_size();
#ifdef __CPROVER__
#if UINTPTR_MAX == UINT64_MAX
    __CPROVER_assume(minHeap >= ((size_t)4U << 20) &&
                     minHeap <= ((size_t)128U << 30));
    __CPROVER_assume(maxHeap >= minHeap && maxHeap <= ((size_t)1024U << 30));
    __CPROVER_assume(cfgReg == 0U || (cfgReg >= ((size_t)128U << 10) &&
                                      cfgReg <= ((size_t)128U << 20)));
#else
    __CPROVER_assume(minHeap >= ((size_t)1U << 20) &&
                     minHeap <= ((size_t)512U << 20));
    __CPROVER_assume(maxHeap >= minHeap && maxHeap <= ((size_t)1536U << 20));
    __CPROVER_assume(cfgReg == 0U || (cfgReg >= ((size_t)16U << 10) &&
                                      cfgReg <= ((size_t)128U << 20)));
#endif
#else
    minHeap = (size_t)16U << 20;
    maxHeap = (size_t)64U << 20;
    cfgReg = 0U;
#endif
    uint32_t shift = HelixPolicy_ChooseRegionShift(minHeap, maxHeap, cfgReg);
    assert(shift >= HELIX_MIN_REGION_SHIFT && shift <= HELIX_MAX_REGION_SHIFT);
    if (cfgReg == 0U && maxHeap > ((size_t)16U << 20)) {
        assert(((size_t)1U << shift) >= ((size_t)256U << 10));
    }
    if (cfgReg == 0U && ((uint64_t)maxHeap >> 30) >= 16ULL &&
        minHeap >= ((size_t)128U << 20)) {
        size_t regBytes = (size_t)1U << shift;
        assert(regBytes >= ((size_t)2U << 20));
        assert(maxHeap <= (regBytes << 13) + (regBytes - 1U) ||
               shift == HELIX_MAX_REGION_SHIFT);
    }

    // 2. Recycled gap headroom 4-miss escape invariant.
    size_t gapBytes = nondet_size();
    size_t minRefill = nondet_size();
    uint32_t misses = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(minRefill >= 4096U && minRefill <= 65536U);
    __CPROVER_assume(misses <= 8U);
#else
    gapBytes = 65536U;
    minRefill = 16384U;
    misses = 4U;
#endif
    bool hasGaps =
        HelixPolicy_HasUsableRecycledGapHeadroom(gapBytes, minRefill, misses);
    if (misses >= 4U || gapBytes < minRefill) {
        assert(!hasGaps);
    } else {
        assert(hasGaps);
    }

    // 3. MinFreeReserveForCommitted + ComputeOldHysteresisFloor reachability.
    uint32_t postCommitted = nondet_uint32();
    uint32_t maxRegions = nondet_uint32();
    uint32_t survivingOldR = nondet_uint32();
    uint32_t baseDyn = nondet_uint32();
#ifdef __CPROVER__
#if UINTPTR_MAX == UINT64_MAX
    __CPROVER_assume(postCommitted >= 16U && postCommitted <= 65536U);
    __CPROVER_assume(maxRegions >= postCommitted && maxRegions <= 65536U);
#else
    __CPROVER_assume(postCommitted >= 16U && postCommitted <= 2048U);
    __CPROVER_assume(maxRegions >= postCommitted && maxRegions <= 2048U);
#endif
    __CPROVER_assume(survivingOldR <= postCommitted);
    __CPROVER_assume(baseDyn >= 1U && baseDyn <= postCommitted);
#else
    postCommitted = 2048U;
    maxRegions = 2048U;
    survivingOldR = 1890U;
    baseDyn = 1300U;
#endif
    uint32_t reserveR =
        HelixPolicy_MinFreeReserveForCommitted(postCommitted, maxRegions);
    assert(reserveR >= HELIX_MIN_FREE_RESERVE_REGIONS);
    if (postCommitted < maxRegions) {
        assert(reserveR == HELIX_MIN_FREE_RESERVE_REGIONS);
    }
    uint32_t hFloor = HelixPolicy_ComputeOldHysteresisFloor(
        postCommitted, maxRegions, survivingOldR, baseDyn);
    if (survivingOldR < baseDyn) {
        assert(hFloor == 0U);
    } else if (postCommitted > reserveR + 2U) {
        assert(hFloor <= postCommitted - reserveR - 2U);
    }

    // 4. ShouldTriggerYoungGC sanity & gap suppression + stress-evac contract.
    HelixYoungTriggerInput yIn;
    uint32_t youngR = nondet_uint32();
    uint32_t freeR = nondet_uint32();
    uint32_t pinnedY = nondet_uint32();
    uint32_t survPm = nondet_uint32();
    uint32_t peakPm = nondet_uint32();
    uint64_t yCount = nondet_uint64();
    bool stress = nondet_bool();
    bool gapsFlag = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(youngR <= postCommitted);
    __CPROVER_assume(freeR <= postCommitted);
    __CPROVER_assume(pinnedY <= youngR);
    __CPROVER_assume(survPm <= 1000U && peakPm <= 1000U);
    __CPROVER_assume(yCount <= 100ULL);
#else
    youngR = 32U;
    freeR = 128U;
    pinnedY = 0U;
    survPm = 150U;
    peakPm = 250U;
    yCount = 3ULL;
    stress = true;
    gapsFlag = false;
#endif
    yIn.committed = postCommitted;
    yIn.maxRegions = maxRegions;
    yIn.minRegions = 16U;
    yIn.regionShift = 20U;
    yIn.regionSize = (size_t)1U << 20;
    yIn.heapMaxBytes = (size_t)maxRegions << 20;
    yIn.youngR = youngR;
    yIn.freeR = freeR;
    yIn.pinnedYoung = pinnedY;
    yIn.consecutiveYoungSkips = 0U;
    yIn.youngGcCount = yCount;
    yIn.youngSurvivalPermille = survPm;
    yIn.youngSurvivalPeakPermille = peakPm;
    yIn.estimatedYoungGcNs = 1000000ULL;
    yIn.maxRecentYoungGcNs = 2000000ULL;
    yIn.youngAllocRateBps = (uint64_t)500U << 20;
    yIn.youngTriggerRatio = 0.25;
    yIn.minYoungRatio = 0.25;
    yIn.maxYoungRatio = 0.50;
    yIn.youngTriggerExplicit = 0U;
    yIn.maxYoungRatioExplicit = 0U;
    yIn.oldGcActive = 0U;
    yIn.hasUsableRecycledGaps = gapsFlag ? 1U : 0U;
    yIn.stressEvacEnabled = stress ? 1U : 0U;
    uint32_t symMaxYoungCap = nondet_uint32();
    uint32_t symSoftMaxCeil = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symMaxYoungCap <= maxRegions);
    __CPROVER_assume(symSoftMaxCeil <= maxRegions);
#else
    symMaxYoungCap = 64U;
    symSoftMaxCeil = maxRegions;
#endif
    yIn.maxYoungCapRegions = symMaxYoungCap;
    yIn.softMaxCeiling = symSoftMaxCeil;
    bool trigY = HelixPolicy_ShouldTriggerYoungGC(&yIn);
    if (youngR == 0U || gapsFlag) {
        assert(!trigY);
    } else if (stress && (youngR - pinnedY) >= 2U) {
        assert(trigY);
    } else if (yCount > 0ULL && symMaxYoungCap >= 8U &&
               (youngR - pinnedY) >= symMaxYoungCap) {
        assert(trigY);
    } else if (yCount == 0ULL && pinnedY == 0U && symSoftMaxCeil > 0U &&
               symSoftMaxCeil < maxRegions &&
               (uint64_t)postCommitted >=
                   ((uint64_t)symSoftMaxCeil * 3ULL) / 4ULL &&
               (uint64_t)youngR * 4ULL >=
                   ((uint64_t)youngR + (uint64_t)freeR)) {
        // Explicit softMaxCeiling drops hasGrowthHeadroom -> initRatio falls
        // from maxYoungRatio (0.50) to youngTriggerRatio (0.25), so >= 25%
        // young/avail MUST trigger Young GC #1.
        assert(trigY);
    }

    // 5. Dynamic tenuring threshold bounds, +1/cycle ramp, and mortality snap.
    HelixTenuringInput tIn;
    uint8_t maxPromo = nondet_uint8();
    uint8_t curT = nondet_uint8();
    size_t csetSurvIn = nondet_size();
    size_t promoBytes = nondet_size();
    size_t regSz = (size_t)1U << 20;
#ifdef __CPROVER__
    __CPROVER_assume(maxPromo <= HELIX_MAX_PROMOTION_AGE);
    __CPROVER_assume(curT <= HELIX_MAX_PROMOTION_AGE);
    __CPROVER_assume(csetSurvIn <= ((size_t)128U << 20));
    __CPROVER_assume(promoBytes <= ((size_t)128U << 20));
#else
    maxPromo = HELIX_MAX_PROMOTION_AGE;
    curT = 0U;
    csetSurvIn = (size_t)4U << 20;
    promoBytes = (size_t)3U << 20;
#endif
    tIn.committedEnd = postCommitted;
    tIn.regionSize = regSz;
    tIn.nonOldRegions = youngR + freeR;
    tIn.maxPromotionAge = maxPromo;
    tIn.curThreshold = curT;
    tIn.partialYoungCSet = 0U;
    tIn.hadFallbackPromo = 0U;
    tIn.emergencyPinnedYoung = 0U;
    tIn.csetSurvInputBytes = csetSurvIn;
    tIn.promotedBytes = promoBytes;
    tIn.youngSurvivalPermille = survPm;
    for (uint8_t a = 0U; a <= HELIX_MAX_PROMOTION_AGE; a++) {
        tIn.survAgeBytes[a] = 0U;
        tIn.unpinnedSurvAgeBytes[a] = 0U;
        tIn.survAgeRegions[a] = 0U;
    }
    tIn.survAgeBytes[1] = (size_t)512U << 10;
    tIn.survAgeRegions[1] = 1U;
    tIn.unpinnedSurvAgeBytes[2] = (size_t)512U << 10;

    uint8_t nextT = HelixPolicy_ComputeNextTenuringThreshold(&tIn);
    uint8_t effMaxPromo = maxPromo < (uint8_t)HELIX_MIN_PROMOTION_AGE
                              ? (uint8_t)HELIX_MIN_PROMOTION_AGE
                              : maxPromo;
    uint8_t minAge = effMaxPromo < (uint8_t)HELIX_PROMOTION_AGE
                         ? effMaxPromo
                         : (uint8_t)HELIX_PROMOTION_AGE;
    if (minAge < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        minAge = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    assert(nextT >= minAge && nextT <= effMaxPromo);
    if (curT >= minAge) {
        assert(nextT <= (uint8_t)(curT + 1U));
    }
    if (postCommitted < 64U || survPm >= 350U) {
        assert(nextT == minAge);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim `hFloor` is always 0 even when
    // `survivingOldR >= baseDyn`; CBMC must synthesize a counterexample.
    assert(hFloor == 0U);
#endif

    return 0;
}

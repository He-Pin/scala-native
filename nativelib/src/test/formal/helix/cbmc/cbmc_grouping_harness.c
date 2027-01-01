// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixGrouping.c` Verification
// =============================================================================
// Directly compiles and symbolically verifies the PRODUCTION C11 implementation
// in `nativelib/src/main/resources/scala-native/gc/helix/HelixGrouping.c`
// (zero hand-copied mirror model!) using CBMC bit-precise SMT/SAT checking:
//   - Zero buffer OOB, signed overflow, undefined shift, or pointer UB
//   - Strict 256 MiB per-group live-byte cap enforced on EVERY group
//     `0 .. groupCount - 1` (including the final group `maxGroups - 1`!)
//   - Zero stale `groupId` on unselected regions, zero duplicate region IDs
//   - Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): simulates an uncapped final group
//     and verifies CBMC produces a concrete counterexample.
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);

// Bounded deterministic insertion-sort implementation of libc `qsort` so CBMC
// verifies the exact `compareTrackedRegionByLiveBytes` comparator from
// `HelixGrouping.c` without an unmodeled libc `qsort` body.
void qsort(void *base, size_t nmemb, size_t size,
           int (*compar)(const void *, const void *)) {
    unsigned char *arr = (unsigned char *)base;
    if (size == 16U) {
        typedef struct {
            uint32_t a;
            uint32_t b;
            uint64_t c;
        } Elem16;
        Elem16 *e = (Elem16 *)base;
        for (size_t i = 1U; i < nmemb; i++) {
            for (size_t j = i; j > 0U && compar(&e[j - 1U], &e[j]) > 0; j--) {
                Elem16 t = e[j - 1U];
                e[j - 1U] = e[j];
                e[j] = t;
            }
        }
        return;
    }
    unsigned char tmp[32];
    assert(size <= sizeof(tmp));
    for (size_t i = 1U; i < nmemb; i++) {
        for (size_t j = i;
             j > 0U && compar(arr + (j - 1U) * size, arr + j * size) > 0; j--) {
            memcpy(tmp, arr + (j - 1U) * size, size);
            memcpy(arr + (j - 1U) * size, arr + j * size, size);
            memcpy(arr + j * size, tmp, size);
        }
    }
}
#else
static uint32_t nondet_uint32(void) { return 1U; }
#endif

// Directly compile production `HelixGrouping.c` (zero hand-copied mirror!)
#include "HelixGrouping.c"

// Small bounded region count with large regionSize (512 MiB) so
// `N * regionSize = 3 GiB >= 2 GiB`, directly triggering the 256 MiB per-group
// cap (`HELIX_OLD_GROUP_MAX_LIVE_BYTES`) across all 4 groups in ~2 seconds!
#define CBMC_REGIONS 5U
#define CBMC_MAX_GROUPS 4U

int main(void) {
#ifdef HELIX_CBMC_SUB2G_MODEL
    // -------------------------------------------------------------------------
    // Proof 4: Continuous Proportional Per-Group Cap on < 2 GiB Heaps
    // Directly compiles production `HelixGrouping.c` on a 320 MiB (< 2 GiB)
    // heap (10 x 32 MiB regions, maxGroups = 4 -> exact proportional cap
    // `320 MiB >> 3 = 40 MiB`, strictly above `regionSize = 32 MiB` and below
    // `256 MiB`). Verifies bit-precisely across symbolic bimodal/uniform
    // live-byte combinations on BOTH --64 and --32 --arch i386:
    //   1. Every multi-region group (`count > 1`) strictly satisfies
    //      `totalLiveBytes <= 40 MiB` (zero < 2 GiB Group 1 blowout).
    //   2. Zero duplicate region IDs, zero stale `groupId`, zero overflow/UB.
    //   3. Gate A (`HELIX_CBMC_BROKEN_MODEL`): asserts tighter `28 MiB` bound
    //      so CBMC emits a concrete multi-region SAT counterexample (40 > 28).
    // -------------------------------------------------------------------------
    const uint32_t subN = 10U;
    const uint32_t subOldN = 6U; // 6 symbolic OLD + 4 FREE -> 320 MiB < 2 GiB
    const size_t subRegSz = (size_t)32U << 20; // 32 MiB -> 320 MiB < 2 GiB
    const size_t expectedPropCap = (size_t)40U << 20; // 320 MiB / 8 = 40 MiB
    HelixRegion subRegs[10];
    size_t subMaxSingle = 0U;
    for (uint32_t i = 0U; i < subN; i++) {
        subRegs[i].id = i;
        subRegs[i].humongousSpan = 1U;
        atomic_init(&subRegs[i].regionFlags, HELIX_REGION_FLAG_NONE);
        atomic_init(&subRegs[i].state,
                    (int)(i < subOldN ? HELIX_REGION_OLD : HELIX_REGION_FREE));
        atomic_init(&subRegs[i].permanentPinCount, 0U);
        atomic_init(&subRegs[i].transientPinCount, 0U);
        atomic_init(&subRegs[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
        atomic_init(&subRegs[i].groupId, (int8_t)2);
        atomic_init(&subRegs[i].tams, (uintptr_t)0x100000ULL);
        atomic_init(&subRegs[i].top, (uintptr_t)0x100000ULL);
        size_t live = 0U;
        if (i < subOldN) {
            uint32_t chunks = nondet_uint32();
#ifdef __CPROVER__
            __CPROVER_assume(chunks <= 6U); // 0..24 MiB (< 85% of 32 MiB)
#else
            chunks = (i < 2U) ? 1U : 6U;
#endif
            live = (size_t)chunks * ((size_t)4U << 20);
        }
        atomic_init(&subRegs[i].liveBytes, live);
        if (live > subMaxSingle) {
            subMaxSingle = live;
        }
    }
    uint32_t subFreeR = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(subFreeR >= 1U && subFreeR <= 4U);
#else
    subFreeR = 2U;
#endif
    HelixGroupingInput subIn;
    subIn.regions = subRegs;
    subIn.regionCount = subN;
    subIn.regionSize = subRegSz;
    subIn.freeRegionCount = subFreeR;
    subIn.promotionRateBytesPerSec = 0.0;
    subIn.estimatedGcTimeSec = 0.0;
    subIn.youngRatio = 0.25;
    subIn.liveThreshold = 0.85;
    subIn.maxGroups = 4U;
    subIn.activeCopyRegionIds = NULL;
    subIn.activeCopyRegionCount = 0U;
    subIn.hotMutationSketch = NULL;

    HelixGroupPlan subPlan;
    HelixGroupPlan_Init(&subPlan);
    HelixGrouping_ConstructGroups(&subIn, &subPlan);

    assert(subPlan.groupCount <= 4U);
    assert(subPlan.totalSelectedRegions <= subN);

#ifdef HELIX_CBMC_BROKEN_MODEL
    size_t brokenSubCap = (size_t)28U << 20;
    for (uint32_t g = 0U; g < subPlan.groupCount; g++) {
        if (subPlan.groups[g].count > 1U) {
            assert(subPlan.groups[g].totalLiveBytes <= brokenSubCap);
        }
    }
#endif

    size_t subAllowedSingle = expectedPropCap;
    if (subMaxSingle > subAllowedSingle) {
        subAllowedSingle = subMaxSingle;
    }
    bool subSeen[10];
    for (uint32_t i = 0U; i < subN; i++) {
        subSeen[i] = false;
    }
    uint32_t subSum = 0U;
    for (uint32_t g = 0U; g < subPlan.groupCount; g++) {
        const HelixGroup *grp = &subPlan.groups[g];
        assert(grp->count > 0U && grp->count <= subN);
        if (grp->count > 1U) {
            assert(grp->totalLiveBytes <= expectedPropCap);
        } else {
            assert(grp->totalLiveBytes <= subAllowedSingle);
        }
        subSum += grp->count;
        for (uint32_t j = 0U; j < grp->count; j++) {
            uint32_t rId = grp->regionIds[j];
            assert(rId < subN && !subSeen[rId]);
            subSeen[rId] = true;
            assert(atomic_load_explicit(&subRegs[rId].groupId,
                                        memory_order_relaxed) == (int8_t)g);
        }
    }
    assert(subSum == subPlan.totalSelectedRegions);
    for (uint32_t i = 0U; i < subN; i++) {
        if (!subSeen[i]) {
            assert(atomic_load_explicit(&subRegs[i].groupId,
                                        memory_order_relaxed) == -1);
        }
    }
    HelixGroupPlan_Destroy(&subPlan);
    return 0;
#elif defined(HELIX_CBMC_SUPER_MODEL)
    // -------------------------------------------------------------------------
    // Proof 2: 4x Logical Medium Super-Region Atomic Grouping & Pin Closure
    // Regions [0..3] form a 4x Medium Super-Region (`SUPER_HEAD` + 3
    // `SUPER_CONT`) alongside normal Old region [4]. Verify bit-precisely that:
    //   1. All 4 constituent regions ALWAYS receive identical `groupId`
    //      (either all selected into the same group `g >= 0` or all `-1`).
    //   2. Pinning ANY constituent `k in 0..3` excludes ALL 4 regions.
    //   3. Gate A (`HELIX_CBMC_BROKEN_MODEL`): asserts super-region is never
    //      selected, proving CBMC reaches genuine selection paths.
    // -------------------------------------------------------------------------
    HelixRegion superRegions[5];
    const size_t superRegSize = (size_t)256U << 10; // 256 KiB
    uint32_t pinMask = nondet_uint32();
    uint32_t transPinMask = nondet_uint32();
    uint32_t cycPinMask = nondet_uint32();
    uint32_t superFreeR = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(pinMask <= 15U);
    __CPROVER_assume(transPinMask <= 15U);
    __CPROVER_assume(cycPinMask <= 15U);
    __CPROVER_assume(superFreeR >= 1U && superFreeR <= 8U);
#else
    pinMask = 0U;
    transPinMask = 0U;
    cycPinMask = 0U;
    superFreeR = 4U;
#endif
    for (uint32_t i = 0U; i < 5U; i++) {
        superRegions[i].id = i;
        atomic_init(&superRegions[i].state, (int)HELIX_REGION_OLD);
        atomic_init(&superRegions[i].permanentPinCount,
                    (i < 4U && ((pinMask >> i) & 1U) != 0U) ? 1U : 0U);
        atomic_init(&superRegions[i].transientPinCount,
                    (i < 4U && ((transPinMask >> i) & 1U) != 0U) ? 1U : 0U);
        atomic_init(&superRegions[i].cyclePinned,
                    (i < 4U && ((cycPinMask >> i) & 1U) != 0U)
                        ? HELIX_CYCLE_PIN_OLD_GROUP
                        : HELIX_CYCLE_PIN_NONE);
        atomic_init(&superRegions[i].groupId, (int8_t)-1);
        uintptr_t rBase = (uintptr_t)0x100000ULL + (uintptr_t)i * superRegSize;
        atomic_init(&superRegions[i].tams, rBase);
        atomic_init(&superRegions[i].top, rBase);
        if (i == 0U) {
            superRegions[i].humongousSpan = HELIX_MEDIUM_SUPER_SPAN;
            atomic_init(&superRegions[i].regionFlags,
                        HELIX_REGION_FLAG_SUPER_HEAD);
        } else if (i < 4U) {
            superRegions[i].humongousSpan = i;
            atomic_init(&superRegions[i].regionFlags,
                        HELIX_REGION_FLAG_SUPER_CONT);
        } else {
            superRegions[i].humongousSpan = 1U;
            atomic_init(&superRegions[i].regionFlags, HELIX_REGION_FLAG_NONE);
        }
        uint32_t c = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(c <= 4U);
#else
        c = (i == 0U || i == 4U) ? 1U : 0U;
#endif
        atomic_init(&superRegions[i].liveBytes,
                    (size_t)c * ((size_t)64U << 10));
    }
    HelixGroupingInput superIn;
    superIn.regions = superRegions;
    superIn.regionCount = 5U;
    superIn.regionSize = superRegSize;
    superIn.freeRegionCount = superFreeR;
    superIn.promotionRateBytesPerSec = 0.0;
    superIn.estimatedGcTimeSec = 0.0;
    superIn.youngRatio = 0.25;
    superIn.liveThreshold = 0.85;
    superIn.maxGroups = 2U;
    superIn.activeCopyRegionIds = NULL;
    superIn.activeCopyRegionCount = 0U;
    HelixFreqSketch superSketch;
    HelixFreqSketch_Init(&superSketch, 0U);
    uint32_t superHotIdx = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(superHotIdx <= 4U);
#else
    superHotIdx = 0U;
#endif
    for (uint32_t h = 0U; h < 4U; h++) {
        HelixFreqSketch_Increment(&superSketch, superHotIdx);
    }
    superIn.hotMutationSketch = &superSketch;

    HelixGroupPlan superPlan;
    HelixGroupPlan_Init(&superPlan);
    HelixGrouping_ConstructGroups(&superIn, &superPlan);

    int8_t gHead =
        atomic_load_explicit(&superRegions[0].groupId, memory_order_relaxed);
    assert(gHead == -1 || (gHead >= 0 && gHead < (int8_t)superIn.maxGroups));
    for (uint32_t k = 1U; k < 4U; k++) {
        assert(atomic_load_explicit(&superRegions[k].groupId,
                                    memory_order_relaxed) == gHead);
    }
    if (pinMask != 0U || transPinMask != 0U || cycPinMask != 0U) {
        assert(gHead == -1);
    }
#ifdef HELIX_CBMC_BROKEN_MODEL
    assert(gHead == -1);
#endif
    HelixGroupPlan_Destroy(&superPlan);
    return 0;
#elif defined(HELIX_CBMC_SORT_KEY_MODEL)
    // -------------------------------------------------------------------------
    // Proof 3: Universal Bit-Precise Total-Order Isomorphism of
    // `trackedRegionSortKey` vs `compareTrackedRegionByLiveBytes`
    // Proves across ALL symbolic 32/64-bit `(liveBytes, hotFreq, id)` pairs
    // with `idA < idB` (covering `live < 16` zero-penalty tiers, score
    // collisions such as `(live=16, tier=1)` vs `(live=17, tier=0)`, and full
    // dynamic ranges up to `HELIX_TRACKED_SORT_MAX_SCORE_GUARD`) that stable
    // 256-radix LSD sorting on `trackedRegionSortKey` over ascending-`id` input
    // orders `eA` before `eB` iff `compareTrackedRegionByLiveBytes(&eA,&eB)<0`.
    // Gate A (`HELIX_CBMC_BROKEN_MODEL`): omits the `(live >> 4) == 0`
    // `effTier` clamp and verifies CBMC synthesizes a concrete `live < 16`
    // tie-break inversion counterexample!
    // -------------------------------------------------------------------------
    uint32_t symIdA = nondet_uint32();
    uint32_t symIdB = nondet_uint32();
    uint32_t symFreqA = nondet_uint32();
    uint32_t symFreqB = nondet_uint32();
#ifdef __CPROVER__
    extern size_t nondet_size(void);
    size_t symLiveA = nondet_size();
    size_t symLiveB = nondet_size();
    __CPROVER_assume(symIdA < symIdB);
    __CPROVER_assume(symFreqA <= 15U && symFreqB <= 15U);
#else
    size_t symLiveA = 16U;
    size_t symLiveB = 17U;
    symIdA = 5U;
    symIdB = 10U;
    symFreqA = 4U;
    symFreqB = 0U;
#endif
    TrackedRegionEntry eA = {
        .id = symIdA,
        .span = 1U,
        .hotFreq = (uint8_t)symFreqA,
        .pad = 0U,
        .liveBytes = symLiveA,
    };
    TrackedRegionEntry eB = {
        .id = symIdB,
        .span = 1U,
        .hotFreq = (uint8_t)symFreqB,
        .pad = 0U,
        .liveBytes = symLiveB,
    };
    uint64_t scoreA = trackedRegionSortScore(&eA);
    uint64_t scoreB = trackedRegionSortScore(&eB);
#ifdef __CPROVER__
    __CPROVER_assume((uint64_t)symLiveA <= HELIX_TRACKED_SORT_MAX_LIVE_GUARD &&
                     (uint64_t)symLiveB <= HELIX_TRACKED_SORT_MAX_LIVE_GUARD);
#endif
    assert(scoreA < (1ULL << 62) && scoreB < (1ULL << 62));
    uint64_t keyA = trackedRegionSortKey(&eA);
    uint64_t keyB = trackedRegionSortKey(&eB);
    int cmpAB = compareTrackedRegionByLiveBytes(&eA, &eB);
    int cmpBA = compareTrackedRegionByLiveBytes(&eB, &eA);
    assert(cmpAB != 0 && cmpBA == -cmpAB);
    assert((keyA <= keyB) == (cmpAB < 0));
    assert((keyB < keyA) == (cmpBA < 0));
#ifdef HELIX_CBMC_BROKEN_MODEL
    uint64_t brokenKeyA = (scoreA << 2) | (3ULL - (uint64_t)(eA.hotFreq >> 2));
    uint64_t brokenKeyB = (scoreB << 2) | (3ULL - (uint64_t)(eB.hotFreq >> 2));
    assert((brokenKeyA <= brokenKeyB) == (cmpAB < 0));
#endif
    return 0;
#else
    HelixRegion regions[CBMC_REGIONS];
    const size_t regionSize = (size_t)512U << 20; // 512 MiB -> 3 GiB total heap

    size_t maxSingleLive = 0U;
    for (uint32_t i = 0U; i < CBMC_REGIONS; i++) {
        regions[i].id = i;
        regions[i].humongousSpan = 1U;
        atomic_init(&regions[i].regionFlags, HELIX_REGION_FLAG_NONE);
        atomic_init(&regions[i].state, (int)HELIX_REGION_OLD);
        atomic_init(&regions[i].permanentPinCount, 0U);
        atomic_init(&regions[i].transientPinCount, 0U);
        atomic_init(&regions[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
        // Pre-seed stale groupId from a prior Old GC cycle to prove
        // HelixGrouping_ConstructGroups clears stale IDs on unselected regions.
        atomic_init(&regions[i].groupId, (int8_t)3);
        atomic_init(&regions[i].tams, (uintptr_t)0x100000ULL);
        atomic_init(&regions[i].top, (uintptr_t)0x100000ULL);

        // Symbolic pre-TAMS live bytes in 32 MiB steps [0 .. 448 MiB] (< 0.90)
        uint32_t chunks = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(chunks <= 14U);
#else
        chunks = 5U;
#endif
        size_t live = (size_t)chunks * ((size_t)32U << 20);
        atomic_init(&regions[i].liveBytes, live);
        if (live > maxSingleLive) {
            maxSingleLive = live;
        }
    }

    uint32_t freeR = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(freeR >= 1U && freeR <= 4U);
#else
    freeR = 2U;
#endif

    HelixGroupingInput input;
    input.regions = regions;
    input.regionCount = CBMC_REGIONS;
    input.regionSize = regionSize;
    input.freeRegionCount = freeR;
    input.promotionRateBytesPerSec = 0.0;
    input.estimatedGcTimeSec = 0.0;
    input.youngRatio = 0.25;
    input.liveThreshold = 0.85;
    input.maxGroups = CBMC_MAX_GROUPS;
    input.activeCopyRegionIds = NULL;
    input.activeCopyRegionCount = 0U;
    HelixFreqSketch hotSketch;
    HelixFreqSketch_Init(&hotSketch, 0U);
    uint32_t useHotSketch = nondet_uint32();
    uint32_t hotRegionId = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(useHotSketch <= 1U);
    __CPROVER_assume(hotRegionId < CBMC_REGIONS);
#else
    useHotSketch = 1U;
    hotRegionId = 0U;
#endif
    if (useHotSketch != 0U) {
        for (uint32_t h = 0U; h < 5U; h++) {
            HelixFreqSketch_Increment(&hotSketch, hotRegionId);
        }
        input.hotMutationSketch = &hotSketch;
    } else {
        input.hotMutationSketch = NULL;
    }

    HelixGroupPlan plan;
    HelixGroupPlan_Init(&plan);
    HelixGrouping_ConstructGroups(&input, &plan);

    assert(plan.groupCount <= CBMC_MAX_GROUPS);
    assert(plan.totalSelectedRegions <= CBMC_REGIONS);

    size_t allowedMaxLive = HELIX_OLD_GROUP_MAX_LIVE_BYTES;
    if (maxSingleLive > allowedMaxLive) {
        allowedMaxLive = maxSingleLive;
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: inject an artificially violated cap assertion that
    // mirrors the legacy uncapped-final-group bug (3x128MiB = 384MiB > 256MiB)
    // to prove CBMC non-vacuously explores multi-group saturation
    // counterexamples.
    size_t brokenCap = (size_t)128U << 20;
    for (uint32_t g = 0U; g < plan.groupCount; g++) {
        if (plan.groups[g].count > 1U) {
            assert(plan.groups[g].totalLiveBytes <= brokenCap);
        }
    }
#endif

    bool seen[CBMC_REGIONS];
    for (uint32_t i = 0U; i < CBMC_REGIONS; i++) {
        seen[i] = false;
    }

    uint32_t sumSelected = 0U;
    for (uint32_t g = 0U; g < plan.groupCount; g++) {
        const HelixGroup *grp = &plan.groups[g];
        assert(grp->count > 0U);
        assert(grp->count <= CBMC_REGIONS);
        // Core Wave 2A invariant: EVERY group (including final group
        // maxGroups-1) strictly obeys the 256 MiB cap unless a single region
        // alone exceeds 256 MiB (forward-progress singleton exception).
        if (grp->count > 1U) {
            assert(grp->totalLiveBytes <= HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        } else {
            assert(grp->totalLiveBytes <= allowedMaxLive);
        }
        sumSelected += grp->count;
        for (uint32_t j = 0U; j < grp->count; j++) {
            uint32_t rId = grp->regionIds[j];
            assert(rId < CBMC_REGIONS);
            assert(!seen[rId]);
            seen[rId] = true;
            assert(atomic_load_explicit(&regions[rId].groupId,
                                        memory_order_relaxed) == (int8_t)g);
        }
    }
    assert(sumSelected == plan.totalSelectedRegions);

    // Every unselected region must have had its stale `groupId` reset to -1.
    for (uint32_t i = 0U; i < CBMC_REGIONS; i++) {
        if (!seen[i]) {
            assert(atomic_load_explicit(&regions[i].groupId,
                                        memory_order_relaxed) == -1);
        }
    }

    HelixGroupPlan_Destroy(&plan);

    // Non-vacuous hot-mutation tie-break proof: with two equal-liveBytes Old
    // regions (id 0 hot freq >= 4, id 1 cold freq == 0) and tight 1-region /
    // 1-group budget where only one fits, `hotMutationSketch != NULL` MUST
    // strictly select cold region 1 ahead of hot region 0 (whereas NULL selects
    // lower-ID region 0 first).
    {
        HelixRegion tieRegs[2];
        const size_t tieRegSize = (size_t)256U << 10;
        const size_t tieLive = (size_t)160U << 10; // 62.5% each -> only 1 fits
        for (uint32_t i = 0U; i < 2U; i++) {
            tieRegs[i].id = i;
            tieRegs[i].humongousSpan = 1U;
            atomic_init(&tieRegs[i].regionFlags, HELIX_REGION_FLAG_NONE);
            atomic_init(&tieRegs[i].state, (int)HELIX_REGION_OLD);
            atomic_init(&tieRegs[i].permanentPinCount, 0U);
            atomic_init(&tieRegs[i].transientPinCount, 0U);
            atomic_init(&tieRegs[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
            atomic_init(&tieRegs[i].groupId, (int8_t)-1);
            atomic_init(&tieRegs[i].tams, (uintptr_t)0x100000ULL);
            atomic_init(&tieRegs[i].top, (uintptr_t)0x100000ULL);
            atomic_init(&tieRegs[i].liveBytes, tieLive);
        }
        HelixFreqSketch tieSketch;
        HelixFreqSketch_Init(&tieSketch, 0U);
        for (uint32_t h = 0U; h < 4U; h++) {
            HelixFreqSketch_Increment(&tieSketch, 0U);
        }
        HelixGroupingInput tieIn;
        tieIn.regions = tieRegs;
        tieIn.regionCount = 2U;
        tieIn.regionSize = tieRegSize;
        tieIn.freeRegionCount = 1U;
        tieIn.promotionRateBytesPerSec = 0.0;
        tieIn.estimatedGcTimeSec = 0.0;
        tieIn.youngRatio = 0.0;
        tieIn.liveThreshold = 0.85;
        tieIn.maxGroups = 1U;
        tieIn.activeCopyRegionIds = NULL;
        tieIn.activeCopyRegionCount = 0U;
        tieIn.hotMutationSketch = &tieSketch;

        HelixGroupPlan tiePlan;
        HelixGroupPlan_Init(&tiePlan);
        HelixGrouping_ConstructGroups(&tieIn, &tiePlan);
        assert(tiePlan.groupCount == 1U);
        assert(tiePlan.groups[0].count == 1U);
        assert(tiePlan.groups[0].regionIds[0] == 1U);
        assert(tiePlan.groups[0].totalLiveBytes == tieLive);

        tieIn.hotMutationSketch = NULL;
        HelixGrouping_ConstructGroups(&tieIn, &tiePlan);
        assert(tiePlan.groupCount == 1U);
        assert(tiePlan.groups[0].count == 1U);
        assert(tiePlan.groups[0].regionIds[0] == 0U);
        HelixGroupPlan_Destroy(&tiePlan);
    }
    return 0;
#endif
}

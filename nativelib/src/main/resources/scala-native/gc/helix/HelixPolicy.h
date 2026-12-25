#ifndef HELIX_POLICY_H
#define HELIX_POLICY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"

// =============================================================================
// Helix GC Pure-Function Policy Engine (Zero Atomics / Zero Locks)
// =============================================================================
// Single source of truth for pacing, region sizing, Young CSet budgeting,
// dynamic tenuring, Old trigger/hysteresis, and Hand-Over-Hand grouping.
//
// Directly compiled and linked into:
//   1. Production Helix runtime (`HelixHeap`, `HelixYoungGC`, `HelixAssist`,
//      `HelixOldEvac`, `HelixGrouping`);
//   2. `scripts/check-helix-pacing.py` via `ctypes` (`libhelix_policy`),
//      eliminating hand-copied Python/C policy mirror drift;
//   3. `nativelib/src/test/formal/helix/cbmc/cbmc_policy_harness.c` for
//      bit-precise bounded model checking.

typedef struct HelixYoungTriggerInput {
    uint32_t committed;
    uint32_t maxRegions;
    uint32_t minRegions;
    uint32_t regionShift;
    size_t regionSize;
    size_t heapMaxBytes;
    uint32_t youngR;
    uint32_t freeR;
    uint32_t pinnedYoung;
    uint32_t consecutiveYoungSkips;
    uint64_t youngGcCount;
    uint32_t youngSurvivalPermille;
    uint32_t youngSurvivalPeakPermille;
    uint64_t estimatedYoungGcNs;
    uint64_t maxRecentYoungGcNs;
    uint64_t youngAllocRateBps;
    double youngTriggerRatio;
    double minYoungRatio;
    double maxYoungRatio;
    uint8_t youngTriggerExplicit;
    uint8_t maxYoungRatioExplicit;
    uint8_t oldGcActive;
    uint8_t hasUsableRecycledGaps;
    uint8_t stressEvacEnabled;
    uint32_t maxYoungCapRegions;
    uint32_t softMaxCeiling;
} HelixYoungTriggerInput;

typedef struct HelixYoungBudgetInput {
    uint32_t committed;
    uint32_t freeNow;
    uint32_t growableR;
    uint32_t reserveR;
    uint32_t youngSurvivalPermille;
    uint32_t youngSurvivalPeakPermille;
    uint64_t youngGcCount;
    uint32_t normalWorkers;
    uint8_t maxPromotionAge;
} HelixYoungBudgetInput;

typedef struct HelixYoungBudgetOutput {
    uint32_t maxYoungCSet;
    double estSurv;
    uint32_t toSpaceBudgetCap;
} HelixYoungBudgetOutput;

typedef struct HelixYoungToSpaceReserveInput {
    uint32_t committed;
    uint32_t freeNow;
    uint32_t growableR;
    uint32_t reserveR;
    uint32_t csetCount;
    double estSurv;
    uint32_t toSpaceBudgetCap;
    uint32_t youngSurvivalPermille;
    uint32_t youngSurvivalPeakPermille;
    uint64_t youngGcCount;
    uint32_t normalWorkers;
    uint8_t maxPromotionAge;
} HelixYoungToSpaceReserveInput;

typedef struct HelixOldTriggerInput {
    uint32_t committed;
    uint32_t maxRegions;
    size_t regionSize;
    uint64_t completedOld;
    double oldTriggerRatio;
    uint64_t promotionRateBps;
    uint64_t youngAllocRateBps;
    uint32_t youngSurvivalPermille;
    uint64_t estimatedOldGcNs;
    uint32_t softMaxCeiling;
} HelixOldTriggerInput;

typedef struct HelixTenuringInput {
    uint32_t committedEnd;
    size_t regionSize;
    uint32_t nonOldRegions;
    uint8_t maxPromotionAge;
    uint8_t curThreshold;
    uint8_t partialYoungCSet;
    uint8_t hadFallbackPromo;
    uint32_t emergencyPinnedYoung;
    size_t csetSurvInputBytes;
    size_t promotedBytes;
    uint32_t youngSurvivalPermille;
    size_t survAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    size_t unpinnedSurvAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    uint32_t survAgeRegions[HELIX_MAX_PROMOTION_AGE + 1];
} HelixTenuringInput;

// ABI struct-size & constant probe for Python `ctypes` load-time validation:
// writes [sizeof(HelixYoungTriggerInput), sizeof(HelixYoungBudgetInput),
// sizeof(HelixYoungBudgetOutput), sizeof(HelixOldTriggerInput),
// sizeof(HelixTenuringInput), HELIX_MAX_PROMOTION_AGE, HELIX_MAX_GROUPS].
size_t HelixPolicy_AbiStructSizes(size_t *outSizes, size_t count);

uint32_t HelixPolicy_MinFreeReserveForCommitted(uint32_t committed,
                                                uint32_t maxRegions);

uint32_t HelixPolicy_ChooseRegionShiftEx(size_t minHeapBytes,
                                         size_t maxHeapBytes,
                                         size_t configuredRegionSize,
                                         bool allowMicroRegions);

uint32_t HelixPolicy_ChooseRegionShift(size_t minHeapBytes, size_t maxHeapBytes,
                                       size_t configuredRegionSize);

bool HelixPolicy_HasUsableRecycledGapHeadroom(size_t recycledGapBytes,
                                              size_t tlabMinRefillSize,
                                              uint32_t recycledGapMisses);

bool HelixPolicy_ShouldTriggerYoungGC(const HelixYoungTriggerInput *in);

void HelixPolicy_ComputeYoungCSetBudget(const HelixYoungBudgetInput *in,
                                        HelixYoungBudgetOutput *out);

uint32_t
HelixPolicy_ComputeYoungToSpaceReserve(const HelixYoungToSpaceReserveInput *in);

uint32_t HelixPolicy_ComputeOldTriggerRegions(const HelixOldTriggerInput *in);

uint32_t HelixPolicy_ComputeOldHysteresisFloor(uint32_t postCommitted,
                                               uint32_t maxRegions,
                                               uint32_t survivingOldR,
                                               uint32_t baseDyn);

uint8_t HelixPolicy_ComputeNextTenuringThreshold(const HelixTenuringInput *in);

#ifndef HELIX_POLICY_NO_GROUPING
// Flat C ABI wrappers directly invoking production `HelixGrouping.c` so Python
// `ctypes` tests execute the exact compiled grouping implementation.
size_t HelixPolicy_EstimateGroupingFreeSpace(size_t regionSize,
                                             uint32_t freeRegionCount,
                                             double promotionRateBytesPerSec,
                                             double estimatedGcTimeSec,
                                             double youngRatio);

uint32_t HelixPolicy_ConstructGroupsFlat(
    uint32_t totalCommittedRegions, size_t regionSize, uint32_t freeRegionCount,
    double promotionRateBytesPerSec, double estimatedGcTimeSec,
    double liveThreshold, double youngRatio, uint32_t maxGroups,
    const uint32_t *oldRegionIds, const size_t *oldLiveBytes,
    const uint8_t *oldPinned, uint32_t oldCount, uint32_t *outGroupOffsets,
    uint32_t outOffsetsCap, uint32_t *outGroupRegionIds, uint32_t outIdsCap,
    size_t *outEstimatedFreeBytes, uint32_t *outTotalSelected);
#endif

#endif // HELIX_POLICY_H

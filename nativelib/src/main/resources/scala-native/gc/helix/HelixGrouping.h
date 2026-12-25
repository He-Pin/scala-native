#ifndef HELIX_GROUPING_H
#define HELIX_GROUPING_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"
#include "HelixRegion.h"

// Simulation-based hand-over-hand grouping plan for group-wise old GC.

struct HelixFreqSketch;

typedef struct HelixGroup {
    uint32_t *regionIds;
    uint32_t count;
    uint32_t capacity;
    size_t totalLiveBytes;
} HelixGroup;

typedef struct HelixGroupPlan {
    HelixGroup groups[HELIX_MAX_GROUPS];
    uint32_t groupCount;
    uint32_t totalSelectedRegions;
    size_t estimatedFreeBytes;
} HelixGroupPlan;

typedef struct HelixGroupingInput {
    HelixRegion *regions;
    uint32_t regionCount;
    size_t regionSize;
    uint32_t freeRegionCount;
    // Historical promotion rate (bytes per second) and estimated remaining old
    // GC time (seconds).
    double promotionRateBytesPerSec;
    double estimatedGcTimeSec;
    // Configurable ratios (defaults: 0.85, 0.85, 16).
    double liveThreshold;
    double youngRatio;
    uint32_t maxGroups;
    // Optional active Old To-Space regions currently being filled post-TAMS
    // (0% pre-TAMS garbage) to keep dense instead of abandoning & re-copying.
    const uint32_t *activeCopyRegionIds;
    uint32_t activeCopyRegionCount;
    // Optional 4-bit TinyLFU mutation-frequency sketch tracking chronically
    // dirty Old regions; when non-NULL, applies a bounded (+0..18.75%) live
    // sort-key tie-break penalty so cold regions evacuate ahead of hot-mutating
    // caches without altering exact `liveBytes` accounting or 256 MiB caps.
    const struct HelixFreqSketch *hotMutationSketch;
} HelixGroupingInput;

void HelixGroupPlan_Init(HelixGroupPlan *plan);
void HelixGroupPlan_Reset(HelixGroupPlan *plan);
void HelixGroupPlan_Destroy(HelixGroupPlan *plan);

// Estimate free space available for old GC evacuation.
size_t HelixGrouping_EstimateFreeSpace(const HelixGroupingInput *input);

// Construct collection groups via hand-over-hand free-space simulation.
// Assigns region->groupId = g for selected regions and -1 for unselected ones.
void HelixGrouping_ConstructGroups(const HelixGroupingInput *input,
                                   HelixGroupPlan *plan);

#endif // HELIX_GROUPING_H

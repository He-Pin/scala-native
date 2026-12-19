#ifndef JADE_GROUPING_H
#define JADE_GROUPING_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "JadeConstants.h"
#include "JadeRegion.h"

// Simulation-based hand-over-hand grouping plan (Paper Section 3.2 & 4.2,
// Algorithm 1 and Algorithm 2).

typedef struct JadeGroup {
    uint32_t *regionIds;
    uint32_t count;
    uint32_t capacity;
    size_t totalLiveBytes;
} JadeGroup;

typedef struct JadeGroupPlan {
    JadeGroup groups[JADE_MAX_GROUPS];
    uint32_t groupCount;
    uint32_t totalSelectedRegions;
    size_t estimatedFreeBytes;
} JadeGroupPlan;

typedef struct JadeGroupingInput {
    JadeRegion *regions;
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
} JadeGroupingInput;

void JadeGroupPlan_Init(JadeGroupPlan *plan);
void JadeGroupPlan_Reset(JadeGroupPlan *plan);
void JadeGroupPlan_Destroy(JadeGroupPlan *plan);

// Algorithm 2: Estimating free space size for old GC evacuation.
size_t JadeGrouping_EstimateFreeSpace(const JadeGroupingInput *input);

// Algorithm 1: Constructing collection groups via hand-over-hand simulation.
// Assigns region->groupId = g for selected regions and -1 for unselected ones.
void JadeGrouping_ConstructGroups(const JadeGroupingInput *input,
                                  JadeGroupPlan *plan);

#endif // JADE_GROUPING_H

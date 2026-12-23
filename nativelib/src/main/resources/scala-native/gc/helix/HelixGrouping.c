#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixGrouping.h"
#include <stdlib.h>
#include <string.h>

typedef struct TrackedRegionEntry {
    uint32_t id;
    size_t liveBytes;
} TrackedRegionEntry;

static int compareTrackedRegionByLiveBytes(const void *a, const void *b) {
    const TrackedRegionEntry *ra = (const TrackedRegionEntry *)a;
    const TrackedRegionEntry *rb = (const TrackedRegionEntry *)b;
    if (ra->liveBytes < rb->liveBytes)
        return -1;
    if (ra->liveBytes > rb->liveBytes)
        return 1;
    if (ra->id < rb->id)
        return -1;
    if (ra->id > rb->id)
        return 1;
    return 0;
}

void HelixGroupPlan_Init(HelixGroupPlan *plan) {
    memset(plan, 0, sizeof(HelixGroupPlan));
}

void HelixGroupPlan_Reset(HelixGroupPlan *plan) {
    for (uint32_t i = 0; i < HELIX_MAX_GROUPS; i++) {
        plan->groups[i].count = 0;
        plan->groups[i].totalLiveBytes = 0;
    }
    plan->groupCount = 0;
    plan->totalSelectedRegions = 0;
    plan->estimatedFreeBytes = 0;
}

void HelixGroupPlan_Destroy(HelixGroupPlan *plan) {
    for (uint32_t i = 0; i < HELIX_MAX_GROUPS; i++) {
        free(plan->groups[i].regionIds);
        plan->groups[i].regionIds = NULL;
        plan->groups[i].capacity = 0;
        plan->groups[i].count = 0;
        plan->groups[i].totalLiveBytes = 0;
    }
    plan->groupCount = 0;
    plan->totalSelectedRegions = 0;
}

static void HelixGroup_Add(HelixGroup *group, uint32_t regionId,
                           size_t liveBytes) {
    if (group->count == group->capacity) {
        uint32_t newCap = group->capacity == 0 ? 16U : group->capacity * 2U;
        uint32_t *buf =
            (uint32_t *)realloc(group->regionIds, newCap * sizeof(uint32_t));
        if (buf == NULL) {
            abort();
        }
        group->regionIds = buf;
        group->capacity = newCap;
    }
    group->regionIds[group->count++] = regionId;
    group->totalLiveBytes += liveBytes;
}

// Estimate free space available for group-wise old GC evacuation.
size_t HelixGrouping_EstimateFreeSpace(const HelixGroupingInput *input) {
    double freeSpace =
        (double)input->freeRegionCount * (double)input->regionSize;
    double promoBytes =
        input->promotionRateBytesPerSec * input->estimatedGcTimeSec;
    if (promoBytes > 0.0) {
        freeSpace -= promoBytes;
    }
    if (freeSpace <= 0.0) {
        // Reserve at least one region's worth when free regions exist so
        // hand-over-hand evacuation can still make forward progress.
        return input->freeRegionCount > 0 ? input->regionSize : 0;
    }
    double youngRatio = input->youngRatio;
    if (youngRatio < 0.0)
        youngRatio = 0.0;
    if (youngRatio > 0.99)
        youngRatio = 0.99;
    double freeBytes = freeSpace * (1.0 - youngRatio);
    if (freeBytes < (double)input->regionSize && input->freeRegionCount > 0) {
        // Ensure at least one region can be evacuated when we have free space.
        freeBytes = (double)input->regionSize;
    }
    return (size_t)freeBytes;
}

// Construct collection groups via hand-over-hand free-space simulation.
void HelixGrouping_ConstructGroups(const HelixGroupingInput *input,
                                   HelixGroupPlan *plan) {
    HelixGroupPlan_Reset(plan);

    uint32_t regionCount = input->regionCount;
    size_t regionSize = input->regionSize;
    double threshold = input->liveThreshold;
    uint32_t maxGroups = input->maxGroups;
    if (maxGroups == 0 || maxGroups > HELIX_MAX_GROUPS) {
        maxGroups = HELIX_MAX_GROUPS;
    }

    TrackedRegionEntry *tracked =
        (TrackedRegionEntry *)malloc(regionCount * sizeof(TrackedRegionEntry));
    if (tracked == NULL) {
        abort();
    }
    uint32_t trackedCount = 0;

    // Lines 1-6: Collect eligible old regions whose live ratio < threshold and
    // that are not pinned.
    for (uint32_t i = 0; i < regionCount; i++) {
        HelixRegion *r = &input->regions[i];
        if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            HELIX_REGION_OLD) {
            atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
            continue;
        }
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        if (HelixRegion_IsPinned(r)) {
            continue;
        }
        size_t preTamsLive =
            atomic_load_explicit(&r->liveBytes, memory_order_acquire);
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
        // Keep freshly-allocated post-TAMS Old To-Space / pinned regions
        // currently installed in `activeCopyRegionIds` (preTamsLive == 0 =>
        // 0% dead pre-TAMS garbage) out of collection groups so promotions and
        // Phase 4 copies pack densely into 100%-full regions instead of
        // fragmenting across dozens of 15%-full Old regions on tight heaps.
        if (preTamsLive == 0U && input->activeCopyRegionIds != NULL &&
            input->activeCopyRegionCount > 0U) {
            bool isActiveCopy = false;
            for (uint32_t ac = 0U; ac < input->activeCopyRegionCount; ac++) {
                if (input->activeCopyRegionIds[ac] == i) {
                    isActiveCopy = true;
                    break;
                }
            }
            if (isActiveCopy) {
                continue;
            }
        }
        size_t liveBytes = preTamsLive;
        if (top > tams) {
            liveBytes += (size_t)(top - tams);
        }
        // Regions with 0 live bytes (and top == tams) are reclaimed immediately
        // right after final mark without evacuation, so only regions with
        // liveBytes > 0 need copying.
        if (liveBytes == 0) {
            continue;
        }
        double liveRatio = (double)liveBytes / (double)regionSize;
        if (liveRatio < threshold) {
            tracked[trackedCount].id = r->id;
            tracked[trackedCount].liveBytes = liveBytes;
            trackedCount++;
        }
    }

    if (trackedCount == 0) {
        free(tracked);
        return;
    }

    // Line 8: Sort tracked list ascending by live bytes.
    qsort(tracked, trackedCount, sizeof(TrackedRegionEntry),
          compareTrackedRegionByLiveBytes);

    // Line 9: Estimate free bytes available for the first group's evacuation.
    size_t estimatedFreeBytes = HelixGrouping_EstimateFreeSpace(input);
    plan->estimatedFreeBytes = estimatedFreeBytes;
    if (estimatedFreeBytes == 0) {
        free(tracked);
        return;
    }

    // Per-group live-byte cap on >= 2 GiB heaps (HELIX_OLD_GROUP_MAX_LIVE_BYTES
    // = 256 MiB): strictly enforced on EVERY group (0..maxGroups-1) so no final
    // group can ever absorb multi-GiB live tails and breach < 1 ms STW; if
    // total fragmented live data exceeds maxGroups * 256 MiB (8 GiB), the
    // sparsest, highest-reclaim-yield regions are compacted in this cycle and
    // remaining denser regions wait cleanly for the next Old GC cycle.
    // Forward progress is always guaranteed when `group->count == 0` even if a
    // single region exceeds `groupLiveCap`.
    const size_t totalHeapBytes = (size_t)regionCount * regionSize;
    const size_t groupLiveCap =
        (totalHeapBytes >= ((size_t)2U << 30) && maxGroups >= 4U)
            ? HELIX_OLD_GROUP_MAX_LIVE_BYTES
            : SIZE_MAX;

    // Lines 10-37: Partition tracked regions into collection groups.
    uint32_t cursor = 0;
    uint32_t groupSize = 0;
    int64_t simulatedFreeBytes = (int64_t)estimatedFreeBytes;

    while (cursor < trackedCount && plan->groupCount < maxGroups) {
        HelixGroup *group = &plan->groups[plan->groupCount];
        group->count = 0;
        group->totalLiveBytes = 0;

        if (plan->groupCount == 0) {
            // Lines 13-23: Constructing the first group.
            int64_t remainingFree = (int64_t)estimatedFreeBytes;
            while (cursor < trackedCount) {
                TrackedRegionEntry entry = tracked[cursor];
                if (group->count > 0 &&
                    group->totalLiveBytes + entry.liveBytes > groupLiveCap) {
                    break;
                }
                int64_t nextFree = remainingFree - (int64_t)entry.liveBytes;
                if (nextFree < 0) {
                    // If even the lightest region exceeds remainingFree and
                    // group is still empty, include it if it fits in a single
                    // free region so we still reclaim garbage.
                    if (group->count == 0 && entry.liveBytes <= regionSize &&
                        input->freeRegionCount > 0) {
                        HelixGroup_Add(group, entry.id, entry.liveBytes);
                        atomic_store_explicit(&input->regions[entry.id].groupId,
                                              0, memory_order_release);
                        cursor++;
                        remainingFree = 0;
                    }
                    break;
                }
                remainingFree = nextFree;
                HelixGroup_Add(group, entry.id, entry.liveBytes);
                atomic_store_explicit(&input->regions[entry.id].groupId, 0,
                                      memory_order_release);
                cursor++;
            }
            groupSize = group->count;
            if (groupSize == 0) {
                break;
            }
            simulatedFreeBytes =
                remainingFree + (int64_t)group->count * (int64_t)regionSize;
        } else {
            // Unified hand-over-hand group construction: dynamically recompute
            // `targetCount` from remaining tracked regions and `groupsLeft`
            // while respecting BOTH `simulatedFreeBytes` and `groupLiveCap`.
            // Avoids fixed-`groupSize` under-selection on bimodal sparse+dense
            // heaps and enforces `groupLiveCap` on every group through the
            // final group.
            uint32_t groupsLeft = maxGroups - plan->groupCount;
            uint32_t remRegions = trackedCount - cursor;
            uint32_t targetCount = (remRegions + groupsLeft - 1U) / groupsLeft;
            if (targetCount < groupSize)
                targetCount = groupSize;
            int64_t remainingFree = simulatedFreeBytes;
            while (group->count < targetCount && cursor < trackedCount) {
                TrackedRegionEntry entry = tracked[cursor];
                if (group->count > 0 &&
                    (remainingFree < (int64_t)entry.liveBytes ||
                     group->totalLiveBytes + entry.liveBytes > groupLiveCap)) {
                    break;
                }
                remainingFree -= (int64_t)entry.liveBytes;
                if (remainingFree < 0)
                    remainingFree = 0;
                HelixGroup_Add(group, entry.id, entry.liveBytes);
                atomic_store_explicit(&input->regions[entry.id].groupId,
                                      (int8_t)plan->groupCount,
                                      memory_order_release);
                cursor++;
            }
            simulatedFreeBytes =
                remainingFree + (int64_t)group->count * (int64_t)regionSize;
        }

        if (group->count > 0) {
            plan->totalSelectedRegions += group->count;
            plan->groupCount++;
        } else {
            break;
        }
    }

    free(tracked);
}

#endif // SCALANATIVE_GC_HELIX

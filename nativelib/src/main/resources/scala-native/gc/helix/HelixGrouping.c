#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixGrouping.h"
#include "HelixFreqSketch.h"
#include <stdlib.h>
#include <string.h>

typedef struct TrackedRegionEntry {
    uint32_t id;
    uint16_t span;
    uint8_t hotFreq;
    uint8_t pad;
    size_t liveBytes;
} TrackedRegionEntry;

_Static_assert(HELIX_MEDIUM_SUPER_SPAN <= UINT16_MAX,
               "TrackedRegionEntry.span must fit HELIX_MEDIUM_SUPER_SPAN");

static inline uint64_t trackedRegionSortScore(const TrackedRegionEntry *r) {
    // Bounded +0% / +6.25% / +12.5% / +18.75% sort penalty for chronically
    // hot-mutating Old regions (`hotFreq >= 4`, max 15 -> tier 0..3). Computed
    // in 64-bit so 32-bit ILP32 512 MiB regions never overflow, preserving a
    // strict weak ordering (with deterministic region-ID tie-break) while
    // leaving exact `liveBytes` untouched.
    uint64_t live = (uint64_t)r->liveBytes;
    uint64_t tier = (uint64_t)(r->hotFreq >> 2);
    return live + ((live >> 4) * tier);
}

static int compareTrackedRegionByLiveBytes(const void *a, const void *b) {
    const TrackedRegionEntry *ra = (const TrackedRegionEntry *)a;
    const TrackedRegionEntry *rb = (const TrackedRegionEntry *)b;
    uint64_t aScore = trackedRegionSortScore(ra);
    uint64_t bScore = trackedRegionSortScore(rb);
    if (aScore < bScore)
        return -1;
    if (aScore > bScore)
        return 1;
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

static void HelixGroup_AddRange(HelixGroup *group, uint32_t startId,
                                uint32_t span, size_t liveBytes) {
    if (UNLIKELY(span != 1U && span != HELIX_MEDIUM_SUPER_SPAN)) {
        span = 1U;
    }
    uint32_t needed = group->count + span;
    if (needed > group->capacity) {
        uint32_t newCap = group->capacity == 0U ? 16U : group->capacity * 2U;
        if (newCap < needed) {
            newCap = needed;
        }
        uint32_t *buf =
            (uint32_t *)realloc(group->regionIds, newCap * sizeof(uint32_t));
        if (buf == NULL) {
            abort();
        }
        group->regionIds = buf;
        group->capacity = newCap;
    }
    if (LIKELY(span == 1U)) {
        group->regionIds[group->count++] = startId;
    } else {
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            group->regionIds[group->count++] = startId + k;
        }
    }
    group->totalLiveBytes += liveBytes;
}

static inline void HelixGroup_AssignGroupId(HelixRegion *regions,
                                            uint32_t startId, uint32_t span,
                                            int8_t groupId) {
    if (LIKELY(span == 1U)) {
        atomic_store_explicit(&regions[startId].groupId, groupId,
                              memory_order_release);
    } else {
        // Publish continuations first and head LAST with release ordering so
        // any concurrent acquire reader observing head->groupId sees uniform
        // groupIds across all constituent regions.
        for (uint32_t k = span; k-- > 1U;) {
            atomic_store_explicit(&regions[startId + k].groupId, groupId,
                                  memory_order_release);
        }
        atomic_store_explicit(&regions[startId].groupId, groupId,
                              memory_order_release);
    }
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
    if (freeBytes >= (double)SIZE_MAX) {
        return SIZE_MAX;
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
    uint32_t totalTrackedRegions = 0;
    bool hasAnySuper = false;

    // Lines 1-6: Collect eligible old regions whose live ratio < threshold and
    // that are not pinned. 4x Logical Medium Super-Regions (`SUPER_HEAD` +
    // `SUPER_CONT`) are aggregated atomically as a single multi-region unit.
    for (uint32_t i = 0; i < regionCount; i++) {
        HelixRegion *r = &input->regions[i];
        if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            HELIX_REGION_OLD) {
            atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
            continue;
        }
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT)) {
            continue;
        }
        uint32_t span = 1U;
        if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
            if (r->humongousSpan != HELIX_MEDIUM_SUPER_SPAN ||
                i + HELIX_MEDIUM_SUPER_SPAN > regionCount) {
                // Fail closed on malformed SUPER_HEAD instead of splitting.
                continue;
            }
            span = HELIX_MEDIUM_SUPER_SPAN;
        }
        bool anyPinned = false;
        size_t preTamsLive = 0U;
        size_t liveBytes = 0U;
        if (LIKELY(span == 1U)) {
            if (HelixRegion_IsPinned(r)) {
                continue;
            }
            preTamsLive =
                atomic_load_explicit(&r->liveBytes, memory_order_acquire);
            uintptr_t rTams =
                atomic_load_explicit(&r->tams, memory_order_acquire);
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_acquire);
            liveBytes = preTamsLive;
            if (rTop > rTams) {
                liveBytes += (size_t)(rTop - rTams);
            }
        } else {
            for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
                HelixRegion *rk = &input->regions[i + k];
                atomic_store_explicit(&rk->groupId, -1, memory_order_relaxed);
                if (atomic_load_explicit(&rk->state, memory_order_acquire) !=
                        HELIX_REGION_OLD ||
                    (k > 0U &&
                     !HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_SUPER_CONT)) ||
                    HelixRegion_IsPinned(rk)) {
                    anyPinned = true;
                    break;
                }
                size_t kPre =
                    atomic_load_explicit(&rk->liveBytes, memory_order_acquire);
                uintptr_t kTams =
                    atomic_load_explicit(&rk->tams, memory_order_acquire);
                uintptr_t kTop =
                    atomic_load_explicit(&rk->top, memory_order_acquire);
                preTamsLive += kPre;
                liveBytes += kPre;
                if (kTop > kTams) {
                    liveBytes += (size_t)(kTop - kTams);
                }
            }
            if (anyPinned) {
                continue;
            }
        }
        // Keep freshly-allocated post-TAMS Old To-Space / pinned / active
        // Medium Super-Regions currently installed in `activeCopyRegionIds`
        // (preTamsLive == 0 => 0% dead pre-TAMS garbage) out of collection
        // groups so promotions and Phase 4 copies pack densely into 100%-full
        // regions instead of fragmenting across dozens of 15%-full Old regions
        // on tight heaps.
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
        // Regions with 0 live bytes (and top == tams) are reclaimed immediately
        // right after final mark without evacuation, so only regions with
        // liveBytes > 0 need copying.
        if (liveBytes == 0) {
            continue;
        }
        double liveRatio =
            (span == 1U) ? ((double)liveBytes / (double)regionSize)
                         : ((double)liveBytes /
                            (double)(regionSize * HELIX_MEDIUM_SUPER_SPAN));
        if (liveRatio < threshold) {
            if (span > 1U) {
                hasAnySuper = true;
            }
            uint8_t hotFreq = 0U;
            if (input->hotMutationSketch != NULL) {
                if (LIKELY(span == 1U)) {
                    hotFreq = (uint8_t)HelixFreqSketch_Frequency(
                        input->hotMutationSketch, r->id);
                } else {
                    for (uint32_t k = 0U; k < span; k++) {
                        uint8_t f = (uint8_t)HelixFreqSketch_Frequency(
                            input->hotMutationSketch, r->id + k);
                        if (f > hotFreq) {
                            hotFreq = f;
                        }
                    }
                }
            }
            tracked[trackedCount].id = r->id;
            tracked[trackedCount].span = (uint16_t)span;
            tracked[trackedCount].hotFreq = hotFreq;
            tracked[trackedCount].pad = 0U;
            tracked[trackedCount].liveBytes = liveBytes;
            trackedCount++;
            totalTrackedRegions += span;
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
    const uint64_t totalHeapBytes =
        (uint64_t)regionCount * (uint64_t)regionSize;
    const size_t groupLiveCap =
        (totalHeapBytes >= (2ULL << 30) && maxGroups >= 4U)
            ? HELIX_OLD_GROUP_MAX_LIVE_BYTES
            : SIZE_MAX;

    // Lines 10-37: Partition tracked regions into collection groups.
    uint32_t cursor = 0;
    uint32_t remRegionCount = totalTrackedRegions;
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
                uint32_t eSpan = hasAnySuper ? entry.span : 1U;
                if (group->count > 0 &&
                    (entry.liveBytes > groupLiveCap ||
                     group->totalLiveBytes > groupLiveCap - entry.liveBytes)) {
                    break;
                }
                int64_t nextFree = remainingFree - (int64_t)entry.liveBytes;
                if (nextFree < 0) {
                    // If even the lightest region exceeds remainingFree and
                    // group is still empty, include it if it fits in available
                    // free regions so we still reclaim garbage.
                    size_t unitCap =
                        (eSpan == 1U) ? regionSize
                                      : (regionSize * HELIX_MEDIUM_SUPER_SPAN);
                    if (group->count == 0 && entry.liveBytes <= unitCap &&
                        input->freeRegionCount >= eSpan) {
                        HelixGroup_AddRange(group, entry.id, eSpan,
                                            entry.liveBytes);
                        HelixGroup_AssignGroupId(input->regions, entry.id,
                                                 eSpan, 0);
                        cursor++;
                        remRegionCount -= eSpan;
                        remainingFree = 0;
                    }
                    break;
                }
                remainingFree = nextFree;
                HelixGroup_AddRange(group, entry.id, eSpan, entry.liveBytes);
                HelixGroup_AssignGroupId(input->regions, entry.id, eSpan, 0);
                cursor++;
                remRegionCount -= eSpan;
            }
            groupSize = group->count;
            if (groupSize == 0) {
                break;
            }
            simulatedFreeBytes =
                remainingFree + (int64_t)group->count * (int64_t)regionSize;
        } else {
            // Unified hand-over-hand group construction: dynamically recompute
            // `targetCount` from remaining tracked constituent regions and
            // `groupsLeft` while respecting `targetCount`,
            // `simulatedFreeBytes`, and `groupLiveCap`. Avoids
            // fixed-`groupSize` under-selection on bimodal sparse+dense heaps
            // and enforces `groupLiveCap` on every group through the final
            // group.
            uint32_t groupsLeft = maxGroups - plan->groupCount;
            uint32_t targetCount =
                (remRegionCount + groupsLeft - 1U) / groupsLeft;
            if (targetCount < groupSize)
                targetCount = groupSize;
            int64_t remainingFree = simulatedFreeBytes;
            while (group->count < targetCount && cursor < trackedCount) {
                TrackedRegionEntry entry = tracked[cursor];
                uint32_t eSpan = hasAnySuper ? entry.span : 1U;
                if (group->count > 0 &&
                    (group->count + eSpan > targetCount ||
                     remainingFree < (int64_t)entry.liveBytes ||
                     entry.liveBytes > groupLiveCap ||
                     group->totalLiveBytes > groupLiveCap - entry.liveBytes)) {
                    break;
                }
                remainingFree -= (int64_t)entry.liveBytes;
                if (remainingFree < 0)
                    remainingFree = 0;
                HelixGroup_AddRange(group, entry.id, eSpan, entry.liveBytes);
                HelixGroup_AssignGroupId(input->regions, entry.id, eSpan,
                                         (int8_t)plan->groupCount);
                cursor++;
                remRegionCount -= eSpan;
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

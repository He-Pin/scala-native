#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixGrouping.h"
#include "HelixFootprint.h"
#include "HelixFreqSketch.h"
#include "HelixSimd.h"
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
    // hot-mutating Old regions (`hotFreq` in 0..15 -> `tier` in 0..3). Computed
    // in 64-bit shift-add so 32-bit ILP32 / Playdate targets avoid 64-bit
    // multiply helpers and never overflow, preserving a strict weak ordering
    // (with deterministic region-ID tie-break) while leaving exact `liveBytes`
    // untouched.
    uint64_t live = (uint64_t)r->liveBytes;
    uint64_t units = live >> 4;
    uint64_t tier = (uint64_t)((r->hotFreq & 0x0FU) >> 2);
    uint64_t penalty =
        ((tier & 1ULL) ? units : 0ULL) + ((tier & 2ULL) ? (units << 1) : 0ULL);
    return live + penalty;
}

static inline int compareTrackedEntriesInline(const TrackedRegionEntry *ra,
                                              const TrackedRegionEntry *rb) {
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

static int compareTrackedRegionByLiveBytes(const void *a, const void *b) {
    return compareTrackedEntriesInline((const TrackedRegionEntry *)a,
                                       (const TrackedRegionEntry *)b);
}

static inline void insertionSortTrackedRange(TrackedRegionEntry *arr,
                                             uint32_t lo, uint32_t hi) {
    for (uint32_t i = lo + 1U; i < hi; i++) {
        TrackedRegionEntry key = arr[i];
        uint32_t j = i;
        while (j > lo && compareTrackedEntriesInline(&arr[j - 1U], &key) > 0) {
            arr[j] = arr[j - 1U];
            j--;
        }
        arr[j] = key;
    }
}

// Raw `liveBytes` upper bound (`2^61 - 1` > 2.3 EiB/region) guaranteeing BOTH
// zero 64-bit wraparound in `score = live + (live >> 4) * tier` (max `19/16 *
// live < 2^62`) AND zero overflow in `score << 2` for `trackedRegionSortKey`.
#define HELIX_TRACKED_SORT_MAX_LIVE_GUARD ((1ULL << 61) - 1ULL)

// Pack `(score, liveBytes)` lexicographic order into a single 64-bit unsigned
// key (`id` tie-break is preserved automatically by stable radix sorting over
// ascending-`id` input):
//   - Within any fixed `tier = (hotFreq & 0xF) >> 2` in `0..3`, `live +
//     (live >> 4) * tier` is strictly increasing in `live` for all
//     `live <= HELIX_TRACKED_SORT_MAX_LIVE_GUARD`.
//   - When `(live >> 4) == 0` (`live < 16`), `tier` contributes 0 (`score ==
//     live`), so `effTier = 0` gives identical keys across tiers and falls
//     through to ascending `id`.
//   - When `(live >> 4) >= 1` and `score_A == score_B`, `live_A < live_B` holds
//     iff `tier_A > tier_B` (`(3 - effTier_A) < (3 - effTier_B)`).
static inline uint64_t trackedRegionSortKey(const TrackedRegionEntry *r) {
    uint64_t live = (uint64_t)r->liveBytes;
    uint64_t units = live >> 4;
    uint64_t tier = (uint64_t)((r->hotFreq & 0x0FU) >> 2);
    uint64_t effTier = (units != 0ULL) ? tier : 0ULL;
    uint64_t penalty = ((effTier & 1ULL) ? units : 0ULL) +
                       ((effTier & 2ULL) ? (units << 1) : 0ULL);
    uint64_t score = live + penalty;
    return (score << 2) | (3ULL - effTier);
}

#if defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(TARGET_PLAYDATE)
#define HELIX_GROUPING_INLINE_SORT_CAP 64U
#else
#define HELIX_GROUPING_INLINE_SORT_CAP 32U
#endif

// Exact O(N) byte-skipping 256-bucket LSD radix sort over ascending-`id`
// `TrackedRegionEntry[0..n-1]`:
//   - Skips all constant byte slices via 64B SIMD `HelixSimd_XorDiffOr64` and
//     single-bucket `counts[b] == n` checks (typically 2-3 passes).
//   - Allocates only a single 1 KiB `uint32_t counts[256]` histogram per pass
//     (and zero heap/stack histogram on NO_MMU / Playdate `n <= 64`).
//   - Mathematically 100% element-for-element identical to `qsort` with
//     `compareTrackedRegionByLiveBytes`.
static void sortTrackedRegionsRadix(TrackedRegionEntry *tracked, uint32_t n) {
    const size_t perElemScratch =
        sizeof(TrackedRegionEntry) + 2U * sizeof(uint64_t);
    if (n <= HELIX_GROUPING_INLINE_SORT_CAP) {
        insertionSortTrackedRange(tracked, 0U, n);
        return;
    }
    if ((size_t)n > (SIZE_MAX / perElemScratch)) {
        qsort(tracked, n, sizeof(TrackedRegionEntry),
              compareTrackedRegionByLiveBytes);
        return;
    }

    uint64_t maxLiveGuard = 0ULL;
    for (uint32_t g = 0U; g < n; g++) {
        maxLiveGuard |= (uint64_t)tracked[g].liveBytes;
    }
    if (UNLIKELY(maxLiveGuard > HELIX_TRACKED_SORT_MAX_LIVE_GUARD)) {
        qsort(tracked, n, sizeof(TrackedRegionEntry),
              compareTrackedRegionByLiveBytes);
        return;
    }

    const size_t entryBytes = (size_t)n * sizeof(TrackedRegionEntry);
    const size_t keyBytes = (size_t)n * 2U * sizeof(uint64_t);
    void *scratch = HelixFootprint_Malloc(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                                          entryBytes + keyBytes);
    if (UNLIKELY(scratch == NULL)) {
        qsort(tracked, n, sizeof(TrackedRegionEntry),
              compareTrackedRegionByLiveBytes);
        return;
    }
    TrackedRegionEntry *aux = (TrackedRegionEntry *)scratch;
    uint64_t *keysA = (uint64_t *)((uint8_t *)scratch + entryBytes);
    uint64_t *keysB = keysA + n;

    uint32_t i = 0U;
    for (; i + 4U <= n; i += 4U) {
        keysA[i + 0U] = trackedRegionSortKey(&tracked[i + 0U]);
        keysA[i + 1U] = trackedRegionSortKey(&tracked[i + 1U]);
        keysA[i + 2U] = trackedRegionSortKey(&tracked[i + 2U]);
        keysA[i + 3U] = trackedRegionSortKey(&tracked[i + 3U]);
    }
    for (; i < n; i++) {
        keysA[i] = trackedRegionSortKey(&tracked[i]);
    }

    uint64_t diffBits = HelixSimd_XorDiffOr64(keysA, n);
    TrackedRegionEntry *srcE = tracked;
    TrackedRegionEntry *dstE = aux;
    uint64_t *srcK = keysA;
    uint64_t *dstK = keysB;

    if (diffBits != 0ULL) {
        for (uint32_t shift = 0U; shift < 64U; shift += 8U) {
            if (((diffBits >> shift) & 0xFFULL) == 0ULL) {
                continue;
            }
            uint32_t counts[256];
            memset(counts, 0, sizeof(counts));
            uint32_t k = 0U;
            for (; k + 4U <= n; k += 4U) {
                counts[(srcK[k + 0U] >> shift) & 0xFFULL]++;
                counts[(srcK[k + 1U] >> shift) & 0xFFULL]++;
                counts[(srcK[k + 2U] >> shift) & 0xFFULL]++;
                counts[(srcK[k + 3U] >> shift) & 0xFFULL]++;
            }
            for (; k < n; k++) {
                counts[(srcK[k] >> shift) & 0xFFULL]++;
            }
            uint32_t firstBucket = (uint32_t)((srcK[0] >> shift) & 0xFFULL);
            if (counts[firstBucket] == n) {
                continue;
            }
            uint32_t sum = 0U;
            for (uint32_t b = 0U; b < 256U; b++) {
                uint32_t c = counts[b];
                counts[b] = sum;
                sum += c;
            }
            for (uint32_t idx = 0U; idx < n; idx++) {
                if (idx + 16U < n) {
                    HelixSwar_PrefetchReadL1(&srcE[idx + 16U]);
                }
                uint64_t kv = srcK[idx];
                uint32_t pos = counts[(kv >> shift) & 0xFFULL]++;
                dstE[pos] = srcE[idx];
                dstK[pos] = kv;
            }
            TrackedRegionEntry *tmpE = srcE;
            srcE = dstE;
            dstE = tmpE;
            uint64_t *tmpK = srcK;
            srcK = dstK;
            dstK = tmpK;
        }
        if (srcE != tracked) {
            memcpy(tracked, srcE, entryBytes);
        }
    }

    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, scratch,
                        entryBytes + keyBytes);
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
        HelixFootprint_Free(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, plan->groups[i].regionIds,
            (size_t)plan->groups[i].capacity * sizeof(uint32_t));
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
        uint32_t *buf = (uint32_t *)HelixFootprint_Realloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, group->regionIds,
            (size_t)group->capacity * sizeof(uint32_t),
            (size_t)newCap * sizeof(uint32_t));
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
        // Cap promotion deduction to 50% of currently available free space so
        // multi-GB/s direct-Old allocation bursts with abundant free regions
        // never collapse Group 0 to a single region and shatter evacuation
        // into 20-32 tiny groups (a self-reinforcing cycle-time spiral).
        double maxDeduct = freeSpace * 0.50;
        if (promoBytes > maxDeduct) {
            promoBytes = maxDeduct;
        }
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

    const size_t trackedBytes =
        (size_t)regionCount * sizeof(TrackedRegionEntry);
    TrackedRegionEntry *tracked = (TrackedRegionEntry *)HelixFootprint_Malloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, trackedBytes);
    if (tracked == NULL) {
        abort();
    }
    uint32_t trackedCount = 0;
    uint32_t totalTrackedRegions = 0;
    bool hasAnySuper = false;
    bool alreadySorted = true;
    uint64_t activeCopyBloom = 0ULL;
    if (input->activeCopyRegionIds != NULL &&
        input->activeCopyRegionCount > 0U) {
        for (uint32_t ac = 0U; ac < input->activeCopyRegionCount; ac++) {
            activeCopyBloom |= 1ULL << (input->activeCopyRegionIds[ac] & 63U);
        }
    }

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
        if (preTamsLive == 0U &&
            (activeCopyBloom & (1ULL << (i & 63U))) != 0ULL) {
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
            if (alreadySorted && trackedCount > 0U &&
                compareTrackedEntriesInline(&tracked[trackedCount - 1U],
                                            &tracked[trackedCount]) > 0) {
                alreadySorted = false;
            }
            trackedCount++;
            totalTrackedRegions += span;
        }
    }

    if (trackedCount == 0) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, tracked,
                            trackedBytes);
        return;
    }

    // Line 8: Sort tracked list ascending by penalized survival score, exact
    // liveBytes, and regionId in O(N) via SIMD byte-skipping 256-radix sort
    // (or zero-malloc inline insertion sort when <= inline cap).
    if (!alreadySorted) {
        if (regionCount <= HELIX_GROUPING_INLINE_SORT_CAP ||
            trackedCount <= HELIX_GROUPING_INLINE_SORT_CAP) {
            insertionSortTrackedRange(tracked, 0U, trackedCount);
        } else {
            sortTrackedRegionsRadix(tracked, trackedCount);
        }
    }

    // Line 9: Estimate free bytes available for the first group's evacuation.
    size_t estimatedFreeBytes = HelixGrouping_EstimateFreeSpace(input);
    plan->estimatedFreeBytes = estimatedFreeBytes;
    if (estimatedFreeBytes == 0) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, tracked,
                            trackedBytes);
        return;
    }

    // Continuous per-group live-byte cap (12.5% of heap, floored at
    // `regionSize` and capped at `HELIX_OLD_GROUP_MAX_LIVE_BYTES` = 256 MiB,
    // exact continuity at 2 GiB): strictly enforced on EVERY group
    // (0..maxGroups-1) when `maxGroups >= 4` so bimodal sparse+dense heaps on
    // both `< 2 GiB` and `>= 2 GiB` heaps can never absorb ~30% of heap live
    // data into a single subsequent group after a sparse Group 0, while
    // preserving tight-heap hand-over-hand snowballing and existing `>= 2 GiB`
    // behavior. Forward progress is always guaranteed when `group->count == 0`
    // even if a single region exceeds `groupLiveCap`.
    const uint64_t totalHeapBytes =
        (uint64_t)regionCount * (uint64_t)regionSize;
    uint64_t propCap = totalHeapBytes >> 3;
    if (propCap < (uint64_t)regionSize) {
        propCap = (uint64_t)regionSize;
    }
    if (propCap > (uint64_t)HELIX_OLD_GROUP_MAX_LIVE_BYTES) {
        propCap = (uint64_t)HELIX_OLD_GROUP_MAX_LIVE_BYTES;
    }
    const size_t groupLiveCap = (maxGroups >= 4U) ? (size_t)propCap : SIZE_MAX;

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

    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, tracked, trackedBytes);
}

#endif // SCALANATIVE_GC_HELIX

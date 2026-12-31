#ifndef HELIX_HEAP_INTERNAL_H
#define HELIX_HEAP_INTERNAL_H

#include "HelixHeap.h"
#include "shared/Time.h"
#include <assert.h>
#include <string.h>

// =============================================================================
// Internal Shared Helpers Across HelixHeap.c, HelixAlloc.c, and HelixDecay.c
// =============================================================================

static inline uint64_t helixMonotonicNowNs(void) {
    long long raw = Time_current_nanos();
    return (raw > 0LL) ? (uint64_t)raw : 0ULL;
}

// Compute scale-invariant TinyLFU decay grace ticks (2 cold / 4 warm / 8 hot)
// strictly under `heap->regionLock`.
static inline uint8_t helixDecayGraceTicksLocked(const HelixHeap *heap,
                                                 uint32_t committed,
                                                 uint32_t id) {
    uint32_t avgChurnFreq =
        (committed > 0U)
            ? (HelixFreqSketch_Size(&heap->decayChurnSketch) / committed)
            : 0U;
    if (avgChurnFreq > HELIX_FREQ_SKETCH_MAX_FREQ) {
        avgChurnFreq = HELIX_FREQ_SKETCH_MAX_FREQ;
    }
    uint32_t warmThresh = (avgChurnFreq + 3U > 4U) ? (avgChurnFreq + 3U) : 4U;
    uint32_t hotThresh = (avgChurnFreq + 6U > 8U) ? (avgChurnFreq + 6U) : 8U;
    uint32_t churnFreq = HelixFreqSketch_Frequency(&heap->decayChurnSketch, id);
    if (churnFreq >= hotThresh) {
        return 8U;
    }
    if (churnFreq >= warmThresh) {
        return 4U;
    }
    return 2U;
}

static inline void helixFreeCountAdjustMuzzyLocked(HelixHeap *heap,
                                                   int32_t delta) {
    if (delta == 0) {
        return;
    }
    uint32_t cur =
        atomic_load_explicit(&heap->freeMuzzyRegionCount, memory_order_relaxed);
    if (delta > 0) {
        atomic_store_explicit(&heap->freeMuzzyRegionCount,
                              cur + (uint32_t)delta, memory_order_release);
    } else {
        uint32_t sub = (uint32_t)(-delta);
        assert(cur >= sub && "freeMuzzyRegionCount underflow");
        atomic_store_explicit(&heap->freeMuzzyRegionCount,
                              (cur >= sub) ? (cur - sub) : 0U,
                              memory_order_release);
    }
}

static inline void helixFreeCountAdjustCleanLocked(HelixHeap *heap,
                                                   int32_t delta) {
    if (delta == 0) {
        return;
    }
    uint32_t cur =
        atomic_load_explicit(&heap->freeCleanRegionCount, memory_order_relaxed);
    if (delta > 0) {
        atomic_store_explicit(&heap->freeCleanRegionCount,
                              cur + (uint32_t)delta, memory_order_release);
    } else {
        uint32_t sub = (uint32_t)(-delta);
        assert(cur >= sub && "freeCleanRegionCount underflow");
        atomic_store_explicit(&heap->freeCleanRegionCount,
                              (cur >= sub) ? (cur - sub) : 0U,
                              memory_order_release);
    }
}

static inline void helixFreeBitmapAddLocked(HelixHeap *heap, uint32_t id) {
    uint32_t w = id >> 6;
    uint64_t bit = 1ULL << (id & 63U);
    bool wasMuzzy = (heap->freeMuzzyBitmap[w] & bit) != 0ULL;
    bool wasClean =
        ((heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w]) & bit) != 0ULL;
    bool isMuzzy = false;
    bool isClean = false;
    if (heap->regions[id].decayState == HELIX_REGION_DECAY_DIRTY) {
        heap->freeHotBitmap[w] |= bit;
        heap->freeMuzzyBitmap[w] &= ~bit;
        heap->freeColdBitmap[w] &= ~bit;
        if (heap->decayWheel.nodes != NULL) {
            uint32_t committed = atomic_load_explicit(&heap->committedRegions,
                                                      memory_order_relaxed);
            uint8_t ticks = helixDecayGraceTicksLocked(heap, committed, id);
            uint64_t nowNs = helixMonotonicNowNs();
            uint64_t baseNs = (nowNs > heap->decayWheel.currentNs)
                                  ? nowNs
                                  : heap->decayWheel.currentNs;
            if (heap->decayWheel.scheduledCount == 0U &&
                baseNs > heap->decayWheel.currentNs) {
                heap->decayWheel.currentNs = baseNs;
            }
            uint64_t delayNs = (uint64_t)ticks * HELIX_IDLE_DECAY_INTERVAL_NS;
            uint64_t expireNs = (delayNs > UINT64_MAX - baseNs)
                                    ? UINT64_MAX
                                    : (baseNs + delayNs);
            HelixDecayWheel_Schedule(&heap->decayWheel, id, expireNs,
                                     ticks > 2U);
        }
    } else {
        heap->freeColdBitmap[w] |= bit;
        if (heap->regions[id].decayState == HELIX_REGION_DECAY_MUZZY) {
            heap->freeMuzzyBitmap[w] |= bit;
            isMuzzy = true;
        } else {
            heap->freeMuzzyBitmap[w] &= ~bit;
            isClean = true;
        }
        heap->freeHotBitmap[w] &= ~bit;
        if (heap->decayWheel.nodes != NULL) {
            HelixDecayWheel_Deschedule(&heap->decayWheel, id);
        }
    }
    if (wasMuzzy != isMuzzy) {
        helixFreeCountAdjustMuzzyLocked(heap, isMuzzy ? 1 : -1);
    }
    if (wasClean != isClean) {
        helixFreeCountAdjustCleanLocked(heap, isClean ? 1 : -1);
    }
}

static inline uint32_t helixFreeBitmapRemoveRangeLocked(HelixHeap *heap,
                                                        uint32_t startId,
                                                        uint32_t span) {
    uint32_t removed = 0U;
    uint32_t removedMuzzy = 0U;
    uint32_t removedClean = 0U;
    uint32_t pos = startId;
    uint32_t rem = span;
    bool hasWheel = (heap->decayWheel.nodes != NULL);
    while (rem > 0U) {
        uint32_t w = pos >> 6;
        uint32_t bit = pos & 63U;
        uint32_t take = 64U - bit;
        if (take > rem)
            take = rem;
        uint64_t mask =
            (take == 64U) ? ~0ULL : (((1ULL << take) - 1ULL) << bit);
        uint64_t hotBits = heap->freeHotBitmap[w] & mask;
        uint64_t muzzyBits = heap->freeMuzzyBitmap[w] & mask;
        uint64_t coldBits = heap->freeColdBitmap[w] & mask;
        assert((hotBits & coldBits) == 0ULL);
        removed += (uint32_t)__builtin_popcountll(hotBits | coldBits);
        removedMuzzy += (uint32_t)__builtin_popcountll(muzzyBits);
        removedClean += (uint32_t)__builtin_popcountll(coldBits & ~muzzyBits);
        heap->freeHotBitmap[w] &= ~mask;
        heap->freeMuzzyBitmap[w] &= ~mask;
        heap->freeColdBitmap[w] &= ~mask;
        if (hasWheel && hotBits != 0ULL) {
            uint64_t b = hotBits;
            while (b != 0ULL) {
                uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(b);
                b = HelixSwar_ClearLowestBit64(b);
                HelixDecayWheel_Deschedule(&heap->decayWheel,
                                           (w << 6) + bitIdx);
            }
        }
        pos += take;
        rem -= take;
    }
    assert(removed == span);
    if (removedMuzzy > 0U) {
        helixFreeCountAdjustMuzzyLocked(heap, -(int32_t)removedMuzzy);
    }
    if (removedClean > 0U) {
        helixFreeCountAdjustCleanLocked(heap, -(int32_t)removedClean);
    }
    atomic_fetch_sub_explicit(&heap->freeRegionCount, removed,
                              memory_order_relaxed);
    return removed;
}

static inline void helixRegionRaiseDirtyLimit(HelixRegion *r, uintptr_t limit) {
    uintptr_t cur = atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
    while (limit > cur) {
        if (atomic_compare_exchange_weak_explicit(&r->dirtyLimit, &cur, limit,
                                                  memory_order_release,
                                                  memory_order_relaxed)) {
            break;
        }
    }
}

static inline void helixZeroClaimedRange(uintptr_t start, uintptr_t end,
                                         uintptr_t dirtyLimit) {
    if (start < dirtyLimit) {
        uintptr_t zeroEnd = end < dirtyLimit ? end : dirtyLimit;
        memset((void *)start, 0, (size_t)(zeroEnd - start));
    }
}

static inline void helixUpdateRegionBitmaps(HelixHeap *heap, uint32_t id,
                                            HelixRegionState st,
                                            uint32_t regionFlags) {
    if (UNLIKELY(heap->scannableRegionBitmap == NULL ||
                 heap->youngRegionBitmap == NULL)) {
        return;
    }
    uint32_t w = id >> 6;
    uint64_t bit = 1ULL << (id & 63U);
    bool isYoung =
        (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR);
    bool isScannable = (isYoung || st == HELIX_REGION_OLD ||
                        st == HELIX_REGION_HUMONGOUS_START ||
                        st == HELIX_REGION_HUMONGOUS_CONT) &&
                       ((regionFlags & HELIX_REGION_FLAG_LEAF) == 0U);
    if (isScannable) {
        atomic_fetch_or_explicit(&heap->scannableRegionBitmap[w], bit,
                                 memory_order_acq_rel);
    } else {
        atomic_fetch_and_explicit(&heap->scannableRegionBitmap[w], ~bit,
                                  memory_order_acq_rel);
    }
    if (isYoung) {
        atomic_fetch_or_explicit(&heap->youngRegionBitmap[w], bit,
                                 memory_order_acq_rel);
    } else {
        atomic_fetch_and_explicit(&heap->youngRegionBitmap[w], ~bit,
                                  memory_order_acq_rel);
    }
    if (LIKELY(heap->oldRegionBitmap != NULL)) {
        if (st == HELIX_REGION_OLD) {
            atomic_fetch_or_explicit(&heap->oldRegionBitmap[w], bit,
                                     memory_order_acq_rel);
        } else {
            atomic_fetch_and_explicit(&heap->oldRegionBitmap[w], ~bit,
                                      memory_order_acq_rel);
        }
    }
    if (LIKELY(heap->rawPtrRegionBitmap != NULL)) {
        bool isRawPtr = !HelixRegion_IsInactiveState(st) &&
                        (regionFlags & HELIX_REGION_FLAG_RAW_PTR) != 0U;
        if (isRawPtr) {
            atomic_fetch_or_explicit(&heap->rawPtrRegionBitmap[w], bit,
                                     memory_order_acq_rel);
        } else {
            atomic_fetch_and_explicit(&heap->rawPtrRegionBitmap[w], ~bit,
                                      memory_order_acq_rel);
        }
    }
    if (LIKELY(heap->youngEagerLeafBitmap != NULL)) {
        bool isYoungEager = !HelixRegion_IsInactiveState(st) &&
                            (regionFlags & HELIX_REGION_FLAG_YOUNG_EAGER) != 0U;
        if (isYoungEager) {
            atomic_fetch_or_explicit(&heap->youngEagerLeafBitmap[w], bit,
                                     memory_order_acq_rel);
        } else {
            atomic_fetch_and_explicit(&heap->youngEagerLeafBitmap[w], ~bit,
                                      memory_order_acq_rel);
        }
    }
}

static inline void helixMarkRawPtrRegionBitmap(HelixHeap *heap, uint32_t id) {
    if (LIKELY(heap->rawPtrRegionBitmap != NULL)) {
        atomic_fetch_or_explicit(&heap->rawPtrRegionBitmap[id >> 6],
                                 1ULL << (id & 63U), memory_order_acq_rel);
    }
}

// 1-cycle 64-region Fast Gear leap over non-scannable (FREE / RECLAIMING /
// OLD_LEAF) regions using `scannableRegionBitmap` (and optionally masking out
// Young/Survivor regions via `youngRegionBitmap` for Old Phase 3 RSet build).
static inline uint32_t helixFindNextScannableRegion(const HelixHeap *heap,
                                                    uint32_t startR,
                                                    uint32_t committed,
                                                    bool excludeYoung) {
    if (startR >= committed) {
        return committed;
    }
    if (UNLIKELY(heap->scannableRegionBitmap == NULL ||
                 (excludeYoung && heap->youngRegionBitmap == NULL))) {
        return startR;
    }
    uint32_t w = startR >> 6;
    uint32_t bitOff = startR & 63U;
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint64_t mask = ~0ULL << bitOff;
    for (; w < wordLimit; w++) {
        uint64_t bits = atomic_load_explicit(&heap->scannableRegionBitmap[w],
                                             memory_order_acquire);
        if (excludeYoung) {
            bits &= ~atomic_load_explicit(&heap->youngRegionBitmap[w],
                                          memory_order_acquire);
        }
        bits &= mask;
        if (bits != 0ULL) {
            uint32_t found = (w << 6) + (uint32_t)HelixSwar_Ctz64(bits);
            return found < committed ? found : committed;
        }
        mask = ~0ULL;
    }
    return committed;
}

static inline bool helixIsRegionEligibleForPoolEx(const HelixHeap *heap,
                                                  uint32_t regionId,
                                                  HelixRegionState targetState,
                                                  uint8_t targetAge,
                                                  bool requireLeaf) {
    if (regionId == UINT32_MAX || regionId >= HelixHeap_CommittedRegions(heap))
        return false;
    const HelixRegion *r = &heap->regions[regionId];
    if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            (int)targetState ||
        atomic_load_explicit(&r->age, memory_order_relaxed) != targetAge ||
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                             memory_order_acquire) != HELIX_CSET_NONE) {
        return false;
    }
    if (targetState == HELIX_REGION_YOUNG) {
        return atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
                   HELIX_BM_ANCHORS_ONLY &&
               HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF) == requireLeaf &&
               !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR);
    }
    if (targetState == HELIX_REGION_OLD &&
        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF) != requireLeaf) {
        return false;
    }
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    return atomic_load_explicit(&r->groupId, memory_order_acquire) < 0 &&
           atomic_load_explicit(&r->tams, memory_order_acquire) == base;
}

static inline bool helixIsRegionEligibleForPool(const HelixHeap *heap,
                                                uint32_t regionId,
                                                HelixRegionState targetState,
                                                uint8_t targetAge) {
    return helixIsRegionEligibleForPoolEx(heap, regionId, targetState,
                                          targetAge, false);
}

// Reserve access policy for region allocation under `regionLock`:
// - HELIX_RESERVE_NONE: normal mutator allocation; enforce
//   `HelixHeap_EffectiveMutatorMinFree(heap)`.
// - HELIX_RESERVE_MUTATOR_DIP: post-2x-Full-STW mutator last-resort dip;
//   re-checks `!youngGcActive && !oldGroupEvacActive` under `regionLock`.
//   Because Init-Young and Init-Group STW pause all managed mutators before
//   reading `freeRegionCount` and building the CSet (and publish active flags
//   before resuming mutators), any dip either observes the active flag and
//   refuses or finishes strictly before STW snapshots `freeRegionCount`.
// - HELIX_RESERVE_GC: generic GC / direct test allocation; allowed to consume
//   evacuation reserve regions without decrementing domain To-Space counters.
// - HELIX_RESERVE_GC_YOUNG: Young evacuation To-Space copy allocation; allowed
//   to consume reserve regions and decrements `activeYoungToSpaceReserve`
//   strictly AFTER `freeRegionCount` is decremented (exact conservation).
// - HELIX_RESERVE_GC_OLD: Old Phase-4 Group evacuation To-Space copy
//   allocation; allowed to consume reserve regions and decrements
//   `activeOldGroupToSpaceReserve` strictly AFTER `freeRegionCount` is
//   decremented (exact conservation).
typedef enum {
    HELIX_RESERVE_NONE = 0,
    HELIX_RESERVE_MUTATOR_DIP = 1,
    HELIX_RESERVE_GC = 2,
    HELIX_RESERVE_GC_YOUNG = 3,
    HELIX_RESERVE_GC_OLD = 4
} HelixReserveMode;

static inline bool helixReserveModeIsGc(HelixReserveMode mode) {
    return mode == HELIX_RESERVE_GC || mode == HELIX_RESERVE_GC_YOUNG ||
           mode == HELIX_RESERVE_GC_OLD;
}

static inline void
helixConsumeToSpaceReserveCounter(_Atomic(uint32_t) *reserveCounter,
                                  uint32_t regions) {
    if (UNLIKELY(regions == 0U)) {
        return;
    }
    uint32_t cur = atomic_load_explicit(reserveCounter, memory_order_relaxed);
    while (cur > 0U) {
        uint32_t next = (cur > regions) ? (cur - regions) : 0U;
        if (atomic_compare_exchange_weak_explicit(reserveCounter, &cur, next,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed)) {
            return;
        }
    }
}

// PITFALL: MUST be called strictly AFTER `heap->freeRegionCount` has already
// been decremented (and after any fallible commit/return path cannot give the
// regions back to `freeRegionCount`), so a concurrent mutator inspecting
// `(freeRegionCount, activeYoungToSpaceReserve + activeOldGroupToSpaceReserve)`
// never observes transiently over-optimistic free headroom.
static inline void helixConsumeGcToSpaceReserve(HelixHeap *heap,
                                                HelixReserveMode mode,
                                                uint32_t regions) {
    if (mode == HELIX_RESERVE_GC_YOUNG) {
        helixConsumeToSpaceReserveCounter(&heap->activeYoungToSpaceReserve,
                                          regions);
    } else if (mode == HELIX_RESERVE_GC_OLD) {
        helixConsumeToSpaceReserveCounter(&heap->activeOldGroupToSpaceReserve,
                                          regions);
    }
}

static inline bool helixReserveModeAllowedLocked(const HelixHeap *heap,
                                                 HelixReserveMode mode) {
    if (helixReserveModeIsGc(mode)) {
        return true;
    }
    if (mode == HELIX_RESERVE_MUTATOR_DIP) {
        return !atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire) &&
               !atomic_load_explicit(&heap->oldGroupEvacActive,
                                     memory_order_acquire);
    }
    return false;
}

// Region pool allocation helpers (HelixHeap.c). Renamed with `*Mode` suffix so
// legacy `bool allowReserve` call sites cannot silently convert `true` to
// `HELIX_RESERVE_MUTATOR_DIP`.
HELIX_INTERNAL HelixRegion *helix_allocRegionForPoolModeEx(
    HelixHeap *heap, HelixActiveRegionPool *pool, uint32_t stripeIdx,
    HelixRegionState newState, uint8_t age, size_t minAvailBytes,
    HelixReserveMode reserveMode, bool allowGrow, bool isLeaf);
static inline HelixRegion *
helix_allocRegionForPoolMode(HelixHeap *heap, HelixActiveRegionPool *pool,
                             uint32_t stripeIdx, HelixRegionState newState,
                             uint8_t age, size_t minAvailBytes,
                             HelixReserveMode reserveMode, bool allowGrow) {
    return helix_allocRegionForPoolModeEx(heap, pool, stripeIdx, newState, age,
                                          minAvailBytes, reserveMode, allowGrow,
                                          false);
}
HELIX_INTERNAL HelixRegion *
helix_allocRegionModeEx(HelixHeap *heap, HelixRegionState newState, uint8_t age,
                        HelixReserveMode reserveMode, bool allowGrow,
                        bool isLeaf);
HELIX_INTERNAL HelixRegion *
helix_allocRegionMode(HelixHeap *heap, HelixRegionState newState, uint8_t age,
                      HelixReserveMode reserveMode, bool allowGrow);
HELIX_INTERNAL HelixRegion *
helix_allocHumongousRegionsModeEx(HelixHeap *heap, uint32_t span,
                                  HelixReserveMode reserveMode, bool isLeaf);
HELIX_INTERNAL HelixRegion *
helix_allocHumongousRegionsMode(HelixHeap *heap, uint32_t span,
                                HelixReserveMode reserveMode);
HELIX_INTERNAL void *helix_allocMediumObjectMode(HelixHeap *heap,
                                                 size_t alignedSize,
                                                 bool isLeaf,
                                                 HelixReserveMode reserveMode);
HELIX_INTERNAL void *helix_allocCopyMode(HelixHeap *heap,
                                         HelixAllocBuffer *plab,
                                         HelixRegionState targetState,
                                         uint8_t targetAge, size_t alignedSize,
                                         HelixReserveMode reserveMode,
                                         bool isLeaf);
HELIX_INTERNAL void *helix_allocMediumCopyMode(HelixHeap *heap,
                                               size_t alignedSize, bool isLeaf,
                                               HelixReserveMode reserveMode);

HELIX_INTERNAL bool helix_ensureCleanSpanCommitted(HelixHeap *heap,
                                                   uint32_t startId,
                                                   uint32_t span);
HELIX_INTERNAL bool helix_holdFreeRegionSTW(HelixHeap *heap, uint32_t regionId);
HELIX_INTERNAL void helix_releaseHeldFreeRegionSTW(HelixHeap *heap,
                                                   uint32_t regionId);

// Allocation stall backoff helpers (HelixAlloc.c).
HELIX_INTERNAL void helix_waitBgProgressSlice(HelixHeap *heap, uint64_t waitNs);
HELIX_INTERNAL void helix_waitBgProgressSliceForSpan(HelixHeap *heap,
                                                     uint64_t waitNs,
                                                     uint32_t minRegionsNeeded);

// Strict 64-bit unsigned integer env parser (HelixHeap.c).
HELIX_INTERNAL uint64_t helix_parseUint64EnvOrDefault(const char *envName,
                                                      uint64_t defaultVal);

#endif // HELIX_HEAP_INTERNAL_H

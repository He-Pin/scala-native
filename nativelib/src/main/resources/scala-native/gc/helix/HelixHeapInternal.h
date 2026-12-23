#ifndef HELIX_HEAP_INTERNAL_H
#define HELIX_HEAP_INTERNAL_H

#include "HelixHeap.h"
#include <assert.h>
#include <string.h>

// =============================================================================
// Internal Shared Helpers Across HelixHeap.c, HelixAlloc.c, and HelixDecay.c
// =============================================================================

static inline void helixFreeBitmapAddLocked(HelixHeap *heap, uint32_t id) {
    uint32_t w = id >> 6;
    uint64_t bit = 1ULL << (id & 63U);
    if (heap->regions[id].decayState == HELIX_REGION_DECAY_DIRTY) {
        heap->freeHotBitmap[w] |= bit;
        heap->freeColdBitmap[w] &= ~bit;
    } else {
        heap->freeColdBitmap[w] |= bit;
        heap->freeHotBitmap[w] &= ~bit;
    }
}

static inline uint32_t helixFreeBitmapRemoveRangeLocked(HelixHeap *heap,
                                                        uint32_t startId,
                                                        uint32_t span) {
    uint32_t removed = 0U;
    uint32_t pos = startId;
    uint32_t rem = span;
    while (rem > 0U) {
        uint32_t w = pos >> 6;
        uint32_t bit = pos & 63U;
        uint32_t take = 64U - bit;
        if (take > rem)
            take = rem;
        uint64_t mask =
            (take == 64U) ? ~0ULL : (((1ULL << take) - 1ULL) << bit);
        uint64_t hotBits = heap->freeHotBitmap[w] & mask;
        uint64_t coldBits = heap->freeColdBitmap[w] & mask;
        assert((hotBits & coldBits) == 0ULL);
        removed += (uint32_t)__builtin_popcountll(hotBits | coldBits);
        heap->freeHotBitmap[w] &= ~mask;
        heap->freeColdBitmap[w] &= ~mask;
        pos += take;
        rem -= take;
    }
    assert(removed == span);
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

static inline bool helixIsRegionEligibleForPool(const HelixHeap *heap,
                                                uint32_t regionId,
                                                HelixRegionState targetState,
                                                uint8_t targetAge) {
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
               HELIX_BM_ANCHORS_ONLY;
    }
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    return atomic_load_explicit(&r->groupId, memory_order_acquire) < 0 &&
           atomic_load_explicit(&r->tams, memory_order_acquire) == base;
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
// - HELIX_RESERVE_GC: GC evacuation copy / direct test allocation; allowed to
//   consume evacuation reserve regions unconditionally.
typedef enum {
    HELIX_RESERVE_NONE = 0,
    HELIX_RESERVE_MUTATOR_DIP = 1,
    HELIX_RESERVE_GC = 2
} HelixReserveMode;

static inline bool helixReserveModeAllowedLocked(const HelixHeap *heap,
                                                 HelixReserveMode mode) {
    if (mode == HELIX_RESERVE_GC) {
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
HELIX_INTERNAL HelixRegion *
helix_allocRegionForPoolMode(HelixHeap *heap, HelixActiveRegionPool *pool,
                             uint32_t stripeIdx, HelixRegionState newState,
                             uint8_t age, size_t minAvailBytes,
                             HelixReserveMode reserveMode, bool allowGrow);
HELIX_INTERNAL HelixRegion *
helix_allocRegionMode(HelixHeap *heap, HelixRegionState newState, uint8_t age,
                      HelixReserveMode reserveMode, bool allowGrow);
HELIX_INTERNAL HelixRegion *
helix_allocHumongousRegionsMode(HelixHeap *heap, uint32_t span,
                                HelixReserveMode reserveMode);

// Allocation stall backoff helper (HelixAlloc.c).
HELIX_INTERNAL void helix_waitBgProgressSlice(HelixHeap *heap, uint64_t waitNs);

#endif // HELIX_HEAP_INTERNAL_H

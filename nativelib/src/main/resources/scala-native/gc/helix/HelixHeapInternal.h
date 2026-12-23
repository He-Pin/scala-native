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

// Region pool allocation helpers (HelixHeap.c).
HELIX_INTERNAL HelixRegion *
helix_allocRegionForPoolImpl(HelixHeap *heap, HelixActiveRegionPool *pool,
                             uint32_t stripeIdx, HelixRegionState newState,
                             uint8_t age, size_t minAvailBytes,
                             bool allowReserve, bool allowGrow);
HELIX_INTERNAL HelixRegion *
helix_allocRegionImpl(HelixHeap *heap, HelixRegionState newState, uint8_t age,
                      bool allowReserve, bool allowGrow);

// Allocation stall backoff helper (HelixAlloc.c).
HELIX_INTERNAL void helix_waitBgProgressSlice(HelixHeap *heap, uint64_t waitNs);

#endif // HELIX_HEAP_INTERNAL_H

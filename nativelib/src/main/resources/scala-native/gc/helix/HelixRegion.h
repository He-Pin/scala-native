#ifndef HELIX_REGION_H
#define HELIX_REGION_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"

typedef enum HelixRegionState {
    HELIX_REGION_FREE = 0,
    HELIX_REGION_YOUNG = 1,
    HELIX_REGION_YOUNG_SURVIVOR = 2,
    HELIX_REGION_OLD = 3,
    HELIX_REGION_HUMONGOUS_START = 4,
    HELIX_REGION_HUMONGOUS_CONT = 5,
    // Pre-reserved emergency region for recoverable OutOfMemoryError throwing.
    HELIX_REGION_RESERVED = 6,
    // Unreachable evacuated/empty region whose metadata slices are being
    // cleared concurrently outside STW before returning to HELIX_REGION_FREE.
    HELIX_REGION_RECLAIMING = 7
} HelixRegionState;

static inline bool HelixRegion_IsInactiveState(HelixRegionState st) {
    return st == HELIX_REGION_FREE || st == HELIX_REGION_RESERVED ||
           st == HELIX_REGION_RECLAIMING;
}

typedef enum HelixRegionBitmapState {
    HELIX_BM_ANCHORS_ONLY = 0,
    HELIX_BM_MATERIALIZING = 1,
    HELIX_BM_FULL = 2
} HelixRegionBitmapState;

// 64-byte aligned region descriptor: enables shift-based indexing and prevents
// cross-region false sharing on hot atomic `top` and `liveBytes` fields.
typedef struct HelixRegion {
    _Alignas(64) uint32_t id;
    _Atomic(int) state;

    // Allocation bump pointer within [base, end].
    _Atomic(uintptr_t) top;
    // Top-At-Mark-Start: objects allocated at or above TAMS during concurrent
    // old marking are implicitly live (allocate-black).
    _Atomic(uintptr_t) tams;

    // Live bytes recorded during concurrent old marking (for grouping).
    _Atomic(size_t) liveBytes;

    // Pinning counters:
    // - permanentPinCount: objects pinned via GC.pin (identityHashCode,
    // Array.at,
    //   monitors, BlobArray, ObjectTracer, etc.). While > 0, region cannot be
    //   placed in a collection set.
    // - cyclePinned: conservatively referenced from stacks/registers/roots at
    // the
    //   start of the current evacuation cycle; cleared once the cycle finishes.
    _Atomic(uint32_t) permanentPinCount;
    _Atomic(uint8_t) cyclePinned;

    // Generational age (for young survivor regions), group assignment (-1 or
    // 0..15), and idle Old-GC survival counter for physical page decay.
    _Atomic(uint8_t) age;
    _Atomic(int8_t) groupId;
    uint8_t idleCycles;

    // Number of regions spanned (1 for normal regions, >= 1 for humongous
    // start).
    uint32_t humongousSpan;

    // Reserved 32-bit slot (preserves exact 64-byte HelixRegion layout now that
    // free regions are tracked via flat lowest-address bitmaps in HelixHeap).
    uint32_t reserved0;

    // High-water mark of potentially dirty bytes [base, dirtyLimit) from prior
    // lifecycles. Bytes in [dirtyLimit, end) are guaranteed OS-zeroed; mutator
    // TLAB/humongous allocations lazily zero [cur, min(end, dirtyLimit))
    // outside STW so Finish-Young / Finish-Group pauses never memset pages.
    _Atomic(uintptr_t) dirtyLimit;

    // On-demand allocBitmap materialization state for HELIX_REGION_YOUNG:
    // 0 = 512B TLAB-slice anchor bits only (zero-bitmap alloc_small),
    // 1 = single GC/LVB thread materializing per-object bits,
    // 2 = full per-object allocBitmap populated.
    _Atomic(uint8_t) bitmapState;

    // Physical page decay state (protected by heap->regionLock while FREE in
    // freeHotBitmap/freeColdBitmap): HELIX_REGION_DECAY_{DIRTY,MUZZY,CLEAN}.
    uint8_t decayState;
} HelixRegion;

_Static_assert(
    sizeof(HelixRegion) == 64,
    "HelixRegion descriptor must fit in a single 64-byte cache line");

static inline bool HelixRegion_IsPinned(const HelixRegion *r) {
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
               0 ||
           atomic_load_explicit(&r->cyclePinned, memory_order_acquire) !=
               HELIX_CYCLE_PIN_NONE;
}

static inline bool HelixRegion_IsPinnedForDomain(const HelixRegion *r,
                                                 uint8_t domainMask) {
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
               0 ||
           (atomic_load_explicit(&r->cyclePinned, memory_order_acquire) &
            domainMask) != 0U;
}

static inline void HelixRegion_AddPermanentPin(HelixRegion *r) {
    atomic_fetch_add_explicit(&r->permanentPinCount, 1, memory_order_acq_rel);
}

static inline void HelixRegion_SetCyclePinMask(HelixRegion *r, uint8_t mask) {
    atomic_fetch_or_explicit(&r->cyclePinned, mask, memory_order_acq_rel);
}

static inline void HelixRegion_ClearCyclePinMask(HelixRegion *r, uint8_t mask) {
    atomic_fetch_and_explicit(&r->cyclePinned, (uint8_t)~mask,
                              memory_order_acq_rel);
}

static inline void HelixRegion_SetCyclePinned(HelixRegion *r, bool pinned) {
    atomic_store_explicit(
        &r->cyclePinned,
        pinned ? (HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP)
               : HELIX_CYCLE_PIN_NONE,
        memory_order_release);
}

static inline uintptr_t HelixRegion_Base(uintptr_t heapBase,
                                         uint32_t regionShift, uint32_t id) {
    return heapBase + ((uintptr_t)id << regionShift);
}

static inline uintptr_t HelixRegion_End(uintptr_t heapBase,
                                        uint32_t regionShift, uint32_t id) {
    return heapBase + (((uintptr_t)id + 1U) << regionShift);
}

static inline size_t HelixRegion_UsedBytes(const HelixRegion *r,
                                           uintptr_t heapBase,
                                           uint32_t regionShift) {
    uintptr_t base = HelixRegion_Base(heapBase, regionShift, r->id);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    return (top >= base) ? (size_t)(top - base) : 0;
}

#endif // HELIX_REGION_H

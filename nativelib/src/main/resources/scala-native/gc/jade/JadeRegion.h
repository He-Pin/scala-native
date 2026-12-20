#ifndef JADE_REGION_H
#define JADE_REGION_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "JadeConstants.h"

typedef enum JadeRegionState {
    JADE_REGION_FREE = 0,
    JADE_REGION_YOUNG = 1,
    JADE_REGION_YOUNG_SURVIVOR = 2,
    JADE_REGION_OLD = 3,
    JADE_REGION_HUMONGOUS_START = 4,
    JADE_REGION_HUMONGOUS_CONT = 5,
    // Pre-reserved emergency region for recoverable OutOfMemoryError throwing.
    JADE_REGION_RESERVED = 6
} JadeRegionState;

typedef enum JadeRegionBitmapState {
    JADE_BM_ANCHORS_ONLY = 0,
    JADE_BM_MATERIALIZING = 1,
    JADE_BM_FULL = 2
} JadeRegionBitmapState;

// 64-byte aligned region descriptor: enables shift-based indexing and prevents
// cross-region false sharing on hot atomic `top` and `liveBytes` fields.
typedef struct JadeRegion {
    _Alignas(64) uint32_t id;
    _Atomic(int) state;

    // Allocation bump pointer within [base, end].
    _Atomic(uintptr_t) top;
    // Top-At-Mark-Start: objects allocated at or above TAMS during concurrent
    // old marking are implicitly live (allocate-black).
    _Atomic(uintptr_t) tams;

    // Live bytes recorded during concurrent old marking (for Algorithm 1).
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

    // Intrusive free-list next index (UINT32_MAX = none).
    uint32_t nextFree;

    // High-water mark of potentially dirty bytes [base, dirtyLimit) from prior
    // lifecycles. Bytes in [dirtyLimit, end) are guaranteed OS-zeroed; mutator
    // TLAB/humongous allocations lazily zero [cur, min(end, dirtyLimit))
    // outside STW so Finish-Young / Finish-Group pauses never memset pages.
    _Atomic(uintptr_t) dirtyLimit;

    // On-demand allocBitmap materialization state for JADE_REGION_YOUNG:
    // 0 = 512B TLAB-slice anchor bits only (zero-bitmap alloc_small),
    // 1 = single GC/LVB thread materializing per-object bits,
    // 2 = full per-object allocBitmap populated.
    _Atomic(uint8_t) bitmapState;
    // Sparse evacuation-verification counter: after 8 hits in an unmaterialized
    // Young CSet region, switch from per-slice walk to one-time whole-region
    // bitmap materialization.
    _Atomic(uint8_t) evacVerifyHits;
} JadeRegion;

_Static_assert(sizeof(JadeRegion) == 64,
               "JadeRegion descriptor must fit in a single 64-byte cache line");

static inline bool JadeRegion_IsPinned(const JadeRegion *r) {
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
               0 ||
           atomic_load_explicit(&r->cyclePinned, memory_order_acquire) != 0;
}

static inline void JadeRegion_AddPermanentPin(JadeRegion *r) {
    atomic_fetch_add_explicit(&r->permanentPinCount, 1, memory_order_acq_rel);
}

static inline void JadeRegion_SetCyclePinned(JadeRegion *r, bool pinned) {
    atomic_store_explicit(&r->cyclePinned, pinned ? 1 : 0,
                          memory_order_release);
}

static inline uintptr_t JadeRegion_Base(uintptr_t heapBase,
                                        uint32_t regionShift, uint32_t id) {
    return heapBase + ((uintptr_t)id << regionShift);
}

static inline uintptr_t JadeRegion_End(uintptr_t heapBase, uint32_t regionShift,
                                       uint32_t id) {
    return heapBase + (((uintptr_t)id + 1U) << regionShift);
}

static inline size_t JadeRegion_UsedBytes(const JadeRegion *r,
                                          uintptr_t heapBase,
                                          uint32_t regionShift) {
    uintptr_t base = JadeRegion_Base(heapBase, regionShift, r->id);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    return (top >= base) ? (size_t)(top - base) : 0;
}

#endif // JADE_REGION_H

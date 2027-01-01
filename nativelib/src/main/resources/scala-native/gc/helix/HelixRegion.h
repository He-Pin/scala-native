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

// Per-region atomic bitmask flags packed inside the existing 32-bit slot of
// `HelixRegion` (preserves exact 64-byte single-cache-line ABI):
// - LEAF:            Chez-style `space-data` OLD region holding exclusively
//                    pointer-free leaf objects (`HelixObject_IsPointerFree`).
//                    Zero outgoing pointers => skipped in all 4 card/CRDT scan
//                    phases and zero-deref marked in Phase 1 Old/Full Mark.
// - PIN_BITMAP_DIRTY: sticky bit set whenever any `pinBitmap` granule bit is
//                    set in this region; `HelixHeap_ClearRegionMetadata` skips
//                    clearing `pinBitmap` unless set (0 zero-page RSS faults).
// - PURE:            reserved for future immutable pointer-bearing Old space.
// - LEAF_HIT:        sticky bit set during Old/Full Mark when any pre-TAMS
//                    object in an `OLD_LEAF` region is marked live, guarding
//                    Final-Mark empty reclamation until parallel
//                    `HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES` fills `r->liveBytes`.
// - HAS_FORWARDED:   sticky bit set whenever any object in this CSet region
//                    wins `TryInstallForwarding`, letting Finish-Young /
//                    Finish-Group scrub skip unforwarded pinned regions in
//                    O(1).
// - RESCUE_SCANNED:  ephemeral STW-only bit set and cleared strictly inside
//                    `helix_rescuePinnedCSetRegionsSTW` for allocation-free
//                    fixpoint convergence even under native malloc OOM.
// - PRETOUCHED:      physical page-residency flag set on a FREE/CLEAN region
//                    whose OS zero pages were faulted in lazily by
//                    `HelixMemoryControl_PretouchStep`; preserved across
//                    allocation/reclamation lifecycle resets (just like
//                    `dirtyLimit` and `decayState`) and cleared ONLY by
//                    `helixReleaseRegionPages` upon successful OS page release.
// - SUPER_HEAD:      head region `h` of a 4x Logical Medium Super-Region
//                    `[h..h+3]` (all 4 regions in `HELIX_REGION_OLD`,
//                    `h->humongousSpan == 4`) packing `(regionSize/2,
//                    2*regionSize]` medium objects at ~80-94% density.
// - SUPER_CONT:      continuation region `h+k` (`k in 1..3`,
//                    `r->humongousSpan == k` for O(1) head lookup) of a 4x
//                    Logical Medium Super-Region; grouped, pinned, evacuated,
//                    and reclaimed atomically with its `SUPER_HEAD`.
// - RAW_PTR:         dedicated non-mixing Young region (`activeRawPtrPool`,
//                    `HELIX_BM_FULL`) holding boxed conservative raw-pointer
//                    owners (`BoxedPtr`) so dead transient `BoxedPtr`s never
//                    self-pin their own region and surviving copies register
//                    with O(1) region-flag detection during Young evacuation.
// - YOUNG_FULL_SCAN: ephemeral per-Young-GC flag set in O(1) inside Init-Young
//                    STW on pinned or partial-CSet overflow Young regions
//                    (incl. regions tenured in-place to OLD during Init-Young
//                    STW) so parallel card-scan workers sweep all populated
//                    cards without single-threaded O(regionSize / 512) STW
//                    `memset` writes to `cardTable`; cleared outside STW across
//                    all recorded IDs immediately after
//                    `HelixHeap_RunYoungEvacTask` joins (and before releasing
//                    STW on `csetCount == 0` skip).
// - YOUNG_VT_PIN:    ephemeral Init-Young STW-only flag stamped when a dormant
//                    cacheable ObjectTracer suspended stack pins a non-RAW_PTR
//                    Young/Survivor region, and immediately cleared inside the
//                    same Init-Young STW loop before STW release so only
//                    suspended-stack pins use the bounded 3-cycle tenuring cap
//                    while live OS-thread stack pins retain full dynamic
//                    `tenuringThreshold`.
#define HELIX_REGION_FLAG_NONE ((uint32_t)0U)
#define HELIX_REGION_FLAG_LEAF ((uint32_t)(1U << 0))
#define HELIX_REGION_FLAG_PIN_BITMAP_DIRTY ((uint32_t)(1U << 1))
// Reserved for Helix 2.0 `space-pure` immutable Old segregation (not yet
// wired).
#define HELIX_REGION_FLAG_PURE ((uint32_t)(1U << 2))
#define HELIX_REGION_FLAG_LEAF_HIT ((uint32_t)(1U << 3))
#define HELIX_REGION_FLAG_HAS_FORWARDED ((uint32_t)(1U << 4))
#define HELIX_REGION_FLAG_RESCUE_SCANNED ((uint32_t)(1U << 5))
#define HELIX_REGION_FLAG_PRETOUCHED ((uint32_t)(1U << 6))
#define HELIX_REGION_FLAG_SUPER_HEAD ((uint32_t)(1U << 7))
#define HELIX_REGION_FLAG_SUPER_CONT ((uint32_t)(1U << 8))
#define HELIX_REGION_FLAG_RAW_PTR ((uint32_t)(1U << 9))
#define HELIX_REGION_FLAG_YOUNG_FULL_SCAN ((uint32_t)(1U << 10))
#define HELIX_REGION_FLAG_YOUNG_VT_PIN ((uint32_t)(1U << 11))
// VMA mempolicy state flag set when a large multi-region Humongous span is
// interleaved across active NUMA nodes via SYS_mbind(MPOL_INTERLEAVE) and
// cleared when HelixHeap_ClearRegionMetadata restores home MPOL_PREFERRED.
#define HELIX_REGION_FLAG_NUMA_INTERLEAVED ((uint32_t)(1U << 12))
// Physical page-residency flag stamped when background Linux 6.1+
// `MADV_COLLAPSE` successfully promotes this region's 2 MiB aligned block into
// a huge page; preserved across lifecycle resets while pages stay resident and
// cleared exclusively when OS pages are advised back in `HelixDecay.c`.
#define HELIX_REGION_FLAG_THP_COLLAPSED ((uint32_t)(1U << 13))
// Generational eager Young-reclaim flag stamped on newly mutator-allocated
// pointer-free (`HELIX_REGION_FLAG_LEAF`) large spans — both 4x Medium
// Super-Regions (`HELIX_REGION_OLD | SUPER_HEAD/CONT | LEAF`) and Humongous
// spans (`HELIX_REGION_HUMONGOUS_START/CONT | LEAF`) — when `!oldGcActive`.
// Allows Young GC to probe liveness in-place via `HELIX_CSET_YOUNG_EAGER_LEAF`
// + span-head `HELIX_REGION_FLAG_LEAF_HIT` and immediately reclaim dead spans
// directly in Young GC with zero copying, zero Old GC triggers, and zero extra
// granule-bitmap RAM; cleanly cleared on tenure (`age >= effTenure`),
// Init-Old-Mark STW, Full-STW, or region reclamation.
#define HELIX_REGION_FLAG_YOUNG_EAGER ((uint32_t)(1U << 14))
// Ephemeral Init-Young STW-only flag stamped by
// `helixReplayCachedYoungPinSlotSTW` when a dormant cached virtual thread
// replays a pinned non-leaf Young region without scanning its stack words.
// Immediately cleared inside the same Init-Young STW CSet loop so replayed
// regions fall back safely to `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` instead of
// exact root-word tracing.
#define HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN ((uint32_t)(1U << 15))
// Ephemeral Young-GC cycle flag stamped in Init-Young STW on an exact-traced
// non-leaf `HELIX_CSET_YOUNG_PINNED` region scheduled to tenure in-place to
// `HELIX_REGION_OLD` at Finish-Young STW. Instructs Step 2 object tracing to
// dirty `cardTable` strictly for live objects' cross-gen slots (leaving dead
// sibling objects' Old cards CLEAN so tenured pinned regions do not keep dead
// `YOUNG_LEAF` buffers falsely alive on subsequent Young GCs). Cleared inside
// Finish-Young STW (and `ResetAfterForkChild`).
#define HELIX_REGION_FLAG_YOUNG_PIN_TENURING ((uint32_t)(1U << 16))
// Survivor provenance flag stamped when an uncompacted Eden
// (`HELIX_REGION_YOUNG`) region transitions in-place to
// `HELIX_REGION_YOUNG_SURVIVOR` due to pinning (so `usedBytes` still reflects
// uncompacted Eden garbage rather than a dense copied Survivor cohort).
// Excluded from `csetSurvInputAgeBytes` / `csetSurvInputBytes` /
// `unpinnedSurvAgeBytes`, and objects evacuated out of it land at `age = 1`
// (not `age + 1`) so per-age Survivor retention measurements stay strictly
// unbiased while pinned in-place tenuring still ages `r->age` normally. Cleared
// on region reclamation, in-place tenuring, and Full GC reset.
#define HELIX_REGION_FLAG_UNCOMPACTED_SURV ((uint32_t)(1U << 17))
// Dirty-bitmap hint for `heap->youngPinLiveBitmap`: stamped when Init-Young
// STW arms a region in `HELIX_CSET_YOUNG_PINNED` and cleared once Finish-Young
// STW (uncontended Phase F2a / LEAF probe sweep),
// `HelixHeap_ClearRegionMetadata`, or `HelixHeap_AfterForkChild` zeroes every
// written word in `[base, top)`. Lets Init-Young STW skip redundant
// 256 KiB/region `memset`s on 32 MiB+ regions while preserving zero-stale-bit
// soundness even across racing Unmanaged/FFI pins.
#define HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY ((uint32_t)(1U << 18))

#define HELIX_MEDIUM_SUPER_SPAN 4U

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

    // Atomic per-region property/tracking flags (`HELIX_REGION_FLAG_*`;
    // preserves exact 64-byte HelixRegion single-cache-line layout).
    _Atomic(uint32_t) regionFlags;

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

    // Scoped transient FFI pin count (`scalanative_GC_pin_scoped` /
    // `scalanative_GC_unpin_scoped`): occupies the 4-byte tail padding so
    // `sizeof(HelixRegion) == 64` is preserved with zero struct growth on both
    // 64-bit and 32-bit targets. Unlike `permanentPinCount`, does not dirty
    // `pinBitmap`, does not force immediate Young->Old tenuring, and allows the
    // region to resume normal evacuation as soon as the count returns to 0.
    _Atomic(uint32_t) transientPinCount;
} HelixRegion;

_Static_assert(
    sizeof(HelixRegion) == 64,
    "HelixRegion descriptor must fit in a single 64-byte cache line");

static inline bool HelixRegion_HasTransientPin(const HelixRegion *r) {
    return atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
           0U;
}

static inline bool HelixRegion_IsExplicitlyPinned(const HelixRegion *r) {
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
               0U ||
           atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
               0U;
}

static inline bool HelixRegion_IsPinned(const HelixRegion *r) {
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
               0U ||
           atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
               0U ||
           atomic_load_explicit(&r->cyclePinned, memory_order_acquire) !=
               HELIX_CYCLE_PIN_NONE;
}

static inline bool HelixRegion_HasFlag(const HelixRegion *r, uint32_t flag) {
    return (atomic_load_explicit(&r->regionFlags, memory_order_acquire) &
            flag) != 0U;
}

// Whether a Young region stays where it is with all it holds, whatever else a
// Young root scan finds. Other pins do not promise that: a thread outside the
// managed heap can drop the one for a call during the pause, and a leaf region
// with a permanent pin goes once no object in it turns out to be alive.
static inline bool HelixRegion_StaysInYoungGc(const HelixRegion *r) {
    return (atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) &
            HELIX_CYCLE_PIN_YOUNG) != 0U ||
           (atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) >
                0U &&
            !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF));
}

// The same for a region of the old group about to be moved: only a pin of this
// cycle or a permanent one still holds when the group is armed. The one for a
// call may be gone by then, so a scan that meets it has to add its own.
static inline bool HelixRegion_StaysInOldGroup(const HelixRegion *r) {
    return (atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) &
            HELIX_CYCLE_PIN_OLD_GROUP) != 0U ||
           atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) >
               0U;
}

// Whether a region is already guaranteed to stay in place across every domain
// (`HELIX_ROOT_FILTER_ALL`) without needing additional cycle-pin bits.
// Transient call pins may drop concurrently, half-masked cycle pins leave the
// other domain unpinned, and permanently-pinned LEAF regions can still be
// reclaimed by Young Pin-Probe unless cycle-pinned.
static inline bool HelixRegion_StaysInAllGc(const HelixRegion *r) {
    const uint8_t allCycleMask =
        (uint8_t)(HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    return (atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) &
            allCycleMask) == allCycleMask ||
           (atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) >
                0U &&
            !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF));
}

static inline bool HelixRegion_HasFlagRelaxed(const HelixRegion *r,
                                              uint32_t flag) {
    return (atomic_load_explicit(&r->regionFlags, memory_order_relaxed) &
            flag) != 0U;
}

static inline bool HelixRegion_IsSuperHead(const HelixRegion *r) {
    return HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD);
}

static inline bool HelixRegion_IsSuperCont(const HelixRegion *r) {
    return HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT);
}

static inline bool HelixRegion_IsSuperRegion(const HelixRegion *r) {
    return (atomic_load_explicit(&r->regionFlags, memory_order_acquire) &
            (HELIX_REGION_FLAG_SUPER_HEAD | HELIX_REGION_FLAG_SUPER_CONT)) !=
           0U;
}

static inline void HelixRegion_SetFlag(HelixRegion *r, uint32_t flag) {
    if (UNLIKELY((atomic_load_explicit(&r->regionFlags, memory_order_relaxed) &
                  flag) == 0U)) {
        atomic_fetch_or_explicit(&r->regionFlags, flag, memory_order_release);
    }
}

static inline void HelixRegion_ClearFlag(HelixRegion *r, uint32_t flag) {
    if (UNLIKELY((atomic_load_explicit(&r->regionFlags, memory_order_relaxed) &
                  flag) != 0U)) {
        atomic_fetch_and_explicit(&r->regionFlags, ~flag, memory_order_release);
    }
}

// Reset per-allocation lifecycle flags while preserving physical page-residency
// flags (`HELIX_REGION_FLAG_PRETOUCHED`, `HELIX_REGION_FLAG_THP_COLLAPSED`) and
// VMA mempolicy flags (`HELIX_REGION_FLAG_NUMA_INTERLEAVED`), which are cleared
// exclusively by `HelixDecay.c` / `helixNumaRestoreRegionPreferred`.
// PITFALL: Use a CAS loop instead of non-atomic load+store so concurrent
// `HelixMemoryControl_IdleCollapseOldStep` stamping `THP_COLLAPSED` outside
// `gcCycleLock` cannot race with region metadata clearing under TSan.
static inline void HelixRegion_ResetLifecycleFlags(HelixRegion *r,
                                                   uint32_t initFlags,
                                                   memory_order order) {
    const uint32_t preserveMask = HELIX_REGION_FLAG_PRETOUCHED |
                                  HELIX_REGION_FLAG_NUMA_INTERLEAVED |
                                  HELIX_REGION_FLAG_THP_COLLAPSED;
    uint32_t cur = atomic_load_explicit(&r->regionFlags, memory_order_relaxed);
    for (;;) {
        uint32_t next = (cur & preserveMask) | initFlags;
        if (atomic_compare_exchange_weak_explicit(
                &r->regionFlags, &cur, next, order, memory_order_relaxed)) {
            break;
        }
    }
}

static inline bool HelixRegion_IsPinnedForDomain(const HelixRegion *r,
                                                 uint8_t domainMask) {
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
               0U ||
           atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
               0U ||
           (atomic_load_explicit(&r->cyclePinned, memory_order_acquire) &
            domainMask) != 0U;
}

static inline bool HelixRegion_IsTransientOrCyclePinned(const HelixRegion *r,
                                                        uint8_t domainMask) {
    return atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
               0U ||
           (atomic_load_explicit(&r->cyclePinned, memory_order_acquire) &
            domainMask) != 0U;
}

static inline uint32_t HelixRegion_AddPermanentPinReturnPrev(HelixRegion *r) {
    return atomic_fetch_add_explicit(&r->permanentPinCount, 1U,
                                     memory_order_acq_rel);
}

static inline void HelixRegion_AddPermanentPin(HelixRegion *r) {
    (void)HelixRegion_AddPermanentPinReturnPrev(r);
}

static inline void HelixRegion_AddTransientPin(HelixRegion *r) {
    atomic_fetch_add_explicit(&r->transientPinCount, 1U, memory_order_seq_cst);
}

static inline bool HelixRegion_ReleaseTransientPin(HelixRegion *r) {
    uint32_t cur =
        atomic_load_explicit(&r->transientPinCount, memory_order_acquire);
    for (;;) {
        if (UNLIKELY(cur == 0U)) {
            return false;
        }
        if (atomic_compare_exchange_weak_explicit(
                &r->transientPinCount, &cur, cur - 1U, memory_order_release,
                memory_order_acquire)) {
            return true;
        }
    }
}

static inline void HelixRegion_SetCyclePinMask(HelixRegion *r, uint8_t mask) {
    if (UNLIKELY((atomic_load_explicit(&r->cyclePinned, memory_order_acquire) &
                  mask) != mask)) {
        atomic_fetch_or_explicit(&r->cyclePinned, mask, memory_order_acq_rel);
    }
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

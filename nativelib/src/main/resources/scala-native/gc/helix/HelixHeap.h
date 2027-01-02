#ifndef HELIX_HEAP_H
#define HELIX_HEAP_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/ThreadUtil.h"
#include "shared/GCHooks.h"
#include "objectHeader.h"
#include "HelixConstants.h"
#include "HelixSyncPrimitives.h"
#include "HelixBitmap.h"
#include "HelixCRDT.h"
#include "HelixRegion.h"
#include "HelixGrouping.h"
#include "HelixFreqSketch.h"
#include "HelixDecayWheel.h"
#include "HelixMemoryControl.h"
#include "HelixBackingStore.h"
#include "HelixFootprint.h"
#include "HelixPlatformPolicy.h"
#include "HelixFramePacing.h"
#include "HelixPolicy.h"
#include "HelixWorkQueue.h"
#include "HelixForkJoin.h"
#include "HelixMutator.h"
#include "HelixStableRef.h"

// Custom roots (compatible with scalanative_GC_add_roots / remove_roots).
#define HELIX_ROOT_FLAG_ZONE_ARENA 1U

typedef struct HelixRootNode {
    void *low;
    void *high;
    uint32_t flags;
    struct HelixRootNode *next;
} HelixRootNode;

typedef struct HelixCustomRoots {
    mutex_t lock;
    HelixRootNode *head;
} HelixCustomRoots;

// Starts to load what the object tracer is going to read for these handles, the
// first fields of owners whose scan is due.
typedef void HelixPrefetchHandlesFn(void *const *handles, size_t count);

// The tables of HelixDeferredRoots.h. A run of notes in the arena: the arena
// index of the owner's next run (0 for none), the addresses of the noted
// referents, then 0.
typedef struct HelixDeferredOwner {
    _Atomic(uintptr_t) addr;
    _Atomic(uintptr_t) firstRun;
} HelixDeferredOwner;

typedef struct HelixDeferredRoots {
    // NULL outside of an Old mark, and when the tables could not be mapped.
    HelixDeferredOwner *owners;
    uintptr_t *arena;
    size_t ownerCap;       // Power of two
    size_t arenaCap;       // In words
    size_t arenaCommitted; // In words, committed before the pause
    void *mapping;
    size_t mappingBytes;
    // How much of the arena the last cycle used: the part to fault in before
    // the pause.
    size_t lastArenaUsed;
    // Notes of the current cycle that fell back to a plain root.
    _Atomic(uint64_t) fallbacks;
    // First free word of the arena, claimed in chunks by the scanning workers.
    _Atomic(size_t) arenaTop;
} HelixDeferredRoots;

#define HELIX_SPECIAL_OLD_PIN_CACHE_CAP 6U
// Sentinel `youngCleanHandle` value for `inOldPrefix` immutable raw-pointer
// owners (e.g. `scala.scalanative.unsafe.Ptr`) confirmed to hold zero Young or
// `YOUNG_EAGER` / `RAW_PTR` references during Init-Young STW. Distinct from any
// valid aligned heap/mmap `SuspendedStacks` handle pointer (`>= 8B` aligned).
#define HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN ((void *)(uintptr_t)1U)

// Entry in `heap->specialObjects` (BlobArrays & ObjectTracer owners such as
// one-shot virtual-thread SuspendedStacks). Pairing `obj` with its cached
// `youngCleanHandle`, `oldMarkScannedHandle`, `oldPinHandle`, up to 2 cached
// Young/Survivor pinned region IDs, and up to 6 cached Old/Young pinned region
// IDs keeps single-realloc accounting and exact 64B cache-line alignment on
// 64-bit (1 entry per hardware cache line, zero cross-line splits).
typedef struct HelixSpecialEntry {
    Object *obj;
    // Cached non-NULL `obj->fields[0]` handle observed when Init-Young STW
    // confirmed an immutable one-shot ObjectTracer owner either held zero
    // non-tenuring Young/Survivor references (`youngPinR0 == UINT32_MAX &&
    // youngPinR1 == UINT32_MAX`) or pinned at most 2 non-RawPtr Young/Survivor
    // regions (`youngPinR0`, optional `youngPinR1`), enabling O(1) skip or
    // O(1) pin-replay on subsequent Young GCs while sleeping. Cleared via
    // `HelixSpecialEntry_ClearYoungCache` on resume/handle change,
    // re-registration, Full STW, and AfterForkChild.
    void *youngCleanHandle;
    // Cached non-NULL `obj->fields[0]` handle observed when Init-Old-Mark STW
    // captured this owner's t=0 SATB root snapshot. If unchanged at Final-Mark
    // STW, Final-Mark stamps `delimcc_oneshot` `markedIn` via a zero-byte
    // no-op scan callback without re-walking the dormant stack. Cleared at the
    // end of Final-Mark STW, on resume/re-registration, Full STW, and fork.
    void *oldMarkScannedHandle;
    // Cached non-NULL `obj->fields[0]` handle observed when Init-Old-Mark STW
    // recorded all distinct non-RawPtr Old/Young/Survivor region IDs touched by
    // this immutable suspended stack in `oldPinR[0..5]`. Enables O(1) group-pin
    // replay in subsequent Init-Group-g STWs without reading cold suspended
    // stacks. Cleared on resume/handle change, overflow (>6 regions or
    // RAW_PTR), re-registration, Full STW, and AfterForkChild.
    void *oldPinHandle;
    // Cached non-RawPtr Young/Survivor region IDs pinned by `youngCleanHandle`
    // (`UINT32_MAX` = unused or already tenured in-place to OLD).
    uint32_t youngPinR0;
    uint32_t youngPinR1;
    // Cached non-RawPtr active region IDs touched by `oldPinHandle` at
    // Init-Old-Mark (`UINT32_MAX` = sentinel end of list).
    uint32_t oldPinR[HELIX_SPECIAL_OLD_PIN_CACHE_CAP];
} HelixSpecialEntry;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(
    sizeof(HelixSpecialEntry) == 64U,
    "HelixSpecialEntry must stay exact 64B (1 cache line on 64-bit)");
#endif

static inline void HelixSpecialEntry_ClearYoungCache(HelixSpecialEntry *entry) {
    entry->youngCleanHandle = NULL;
    entry->youngPinR0 = UINT32_MAX;
    entry->youngPinR1 = UINT32_MAX;
}

static inline void
HelixSpecialEntry_ClearOldPinCache(HelixSpecialEntry *entry) {
    entry->oldPinHandle = NULL;
    for (uint32_t k = 0U; k < HELIX_SPECIAL_OLD_PIN_CACHE_CAP; k++) {
        entry->oldPinR[k] = UINT32_MAX;
    }
}

static inline void HelixSpecialEntry_ClearAllCaches(HelixSpecialEntry *entry) {
    HelixSpecialEntry_ClearYoungCache(entry);
    entry->oldMarkScannedHandle = NULL;
    HelixSpecialEntry_ClearOldPinCache(entry);
}

// Clear mutable per-entry caches on duplicate re-registration while preserving
// `HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN` + `youngPinR0/R1` (valid for the
// lifetime of a live single-immutable-raw-ptr object because dead entries are
// always pruned before region reclamation).
static inline void
HelixSpecialEntry_ClearMutableCaches(HelixSpecialEntry *entry) {
    if (entry->youngCleanHandle != HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN) {
        HelixSpecialEntry_ClearYoungCache(entry);
    }
    entry->oldMarkScannedHandle = NULL;
    HelixSpecialEntry_ClearOldPinCache(entry);
}

// WeakSlots regions registered outside the heap (e.g. GC.WeakSlots).
typedef struct HelixWeakSlotRegion {
    void **slots;
    size_t count;
} HelixWeakSlotRegion;

// Side-table intrusive reclaim queue sentinels & batch sizing (kept outside
// `HelixRegion` so `sizeof(HelixRegion) == 64` is strictly preserved).
#define HELIX_RECLAIM_NOT_QUEUED UINT32_MAX
#define HELIX_RECLAIM_LIST_END (UINT32_MAX - 1U)
#define HELIX_RECLAIM_POP_NONE UINT32_MAX
#define HELIX_RECLAIM_STREAM_BATCH 16U
#if defined(SCALANATIVE_GC_HELIX_NO_MMU) || (UINTPTR_MAX == UINT32_MAX)
#define HELIX_RECLAIM_PARALLEL_BATCH 64U
#else
#define HELIX_RECLAIM_PARALLEL_BATCH 256U
#endif
// Strict TTSP latency cap (~1-2 us metadata memset) for Managed mutator
// on-demand single-region reclaim steals.
#define HELIX_RECLAIM_STEAL_MAX_YOUNG_REGION_SIZE (1024U * 1024U)
#define HELIX_RECLAIM_STEAL_MAX_OLD_REGION_SIZE (256U * 1024U)

// GC phase state machine.
typedef enum HelixGCPhase {
    HELIX_PHASE_IDLE = 0,
    HELIX_PHASE_YOUNG_EVAC = 1,
    HELIX_PHASE_OLD_MARK = 2,
    HELIX_PHASE_OLD_BUILD_RSET = 3,
    HELIX_PHASE_OLD_EVAC_GROUP = 4,
    HELIX_PHASE_FULL_STW = 5
} HelixGCPhase;

// Parallel worker task kind dispatched to the Helix GC worker pool.
typedef enum HelixWorkerTask {
    HELIX_TASK_NONE = 0,
    HELIX_TASK_YOUNG_EVAC = 1,
    HELIX_TASK_OLD_MARK = 2,
    HELIX_TASK_OLD_BUILD_RSET = 3,
    HELIX_TASK_OLD_EVAC_GROUP = 4,
    HELIX_TASK_OLD_UPDATE_REFS = 5,
    HELIX_TASK_FULL_MARK = 6,
    HELIX_TASK_YOUNG_WEAK_PROC = 7,
    HELIX_TASK_OLD_WEAK_PROC = 8,
    HELIX_TASK_OLD_DRAIN_LVB_COPIES = 9,
    HELIX_TASK_RECLAIM_REGIONS = 10,
    HELIX_TASK_OLD_MERGE_CARDS = 11,
    HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS = 12,
    HELIX_TASK_STW_SCAN_ROOTS = 13,
    HELIX_TASK_STW_TRACE_VT_STACKS = 14,
    HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES = 15,
    HELIX_TASK_STW_FINAL_MARK = 16,
    HELIX_TASK_STW_RESCUE_PINNED = 17,
    HELIX_TASK_STW_SCRUB_PINNED = 18,
    HELIX_TASK_OLD_PRECLEAR_METADATA = 19,
    HELIX_TASK_STW_PRUNE_SPECIALS = 20,
    HELIX_TASK_STW_FINAL_MARK_REGIONS = 21,
    HELIX_TASK_STW_YOUNG_DRAIN = 22,
    HELIX_TASK_STW_OLD_DRAIN_LVB = 23,
    HELIX_TASK_STW_PRUNE_PINNED_F2A = 24,
    HELIX_TASK_COUNT = 25
} HelixWorkerTask;

// Concurrent WeakReference processing bitmask flags.
// 2-bit independent flags ensure Young and Old weak processing never clobber
// each other and allow scalanative_GC_helix_weak_ref_get / refers_to to prevent
// resurrection of unmarked/unforwarded dying referents outside STW.
#define HELIX_WEAK_PROC_NONE ((uint8_t)0)
#define HELIX_WEAK_PROC_YOUNG ((uint8_t)1)
#define HELIX_WEAK_PROC_OLD ((uint8_t)2)

// Bounded Init-Young STW root-word capture buffer capacity for exact
// live-object tracing of conservatively cycle-pinned non-leaf Young regions
// (16 KiB on 64-bit / 8 KiB on 32-bit, lazily allocated alongside
// `youngPinLiveBitmap`; overflows gracefully to
// `HELIX_REGION_FLAG_YOUNG_FULL_SCAN`).
#define HELIX_YOUNG_PINNED_ROOT_CAP 2048U

// Per-region young evacuation state flag in cset_table:
// 0 = not in CSet
// 1 = in Young CSet (evacuate to Survivor or promote to Old)
// 2 = in Old Group CSet (evacuate to Old)
// 3 = in Young Pin-Probe / Exact-Trace set (never move; mark live in
//     `youngPinLiveBitmap` via Roots/Card-Scan/Young-Evac/LVB. For `LEAF`
//     regions: Finish-Young STW prunes dead pins and reclaims zero-live
//     `YOUNG_LEAF` regions directly in Young. For non-`LEAF` cycle-pinned
//     regions: live objects discovered from `youngPinnedRootWords`, Old cards,
//     Young evac, and LVB are traced transitively via `youngWorkQueue` without
//     `YOUNG_FULL_SCAN`, eliminating dead-sibling nepotism and dead Old card
//     re-dirtying on in-place tenuring)
// 4 = in Young Eager-LEAF span probe set (4x Medium LEAF Super-Region or
//     Humongous LEAF span; never move; mark live via span-head
//     `HELIX_REGION_FLAG_LEAF_HIT` so Finish-Young STW reclaims zero-hit spans
//     directly in Young GC without Old GC or granule-bitmap overhead)
// 5 = monotonically latched variant of `HELIX_CSET_YOUNG_PINNED` transitioned
//     exclusively via `CAS(3 -> 5)` by a racing Unmanaged/FFI pin or Weak/
//     Special preservation check, and atomically disarmed via
//     `atomic_exchange(NONE, seq_cst)` inside Finish-Young / skip STW so a
//     preempted FFI thread waking up after disarm (or after in-place Old
//     tenuring / Full STW) fails its CAS harmlessly with zero mutation to
//     `r->cyclePinned` or `csetTable[i]`.
#define HELIX_CSET_NONE ((uint8_t)0)
#define HELIX_CSET_YOUNG ((uint8_t)1)
#define HELIX_CSET_OLD ((uint8_t)2)
#define HELIX_CSET_YOUNG_PINNED ((uint8_t)3)
#define HELIX_CSET_YOUNG_EAGER_LEAF ((uint8_t)4)
#define HELIX_CSET_YOUNG_PINNED_LATCHED ((uint8_t)5)

static inline bool HelixHeap_IsYoungPinnedCSet(uint8_t cset) {
    return cset == HELIX_CSET_YOUNG_PINNED ||
           cset == HELIX_CSET_YOUNG_PINNED_LATCHED;
}

struct HelixHeap;

// Sentinel workerIds:
// - HELIX_WORKER_ID_FALLBACK (-1): lockless single-threaded fallback/STW paths
//   not holding `taskDispatchLock` (never touches shared `workerMetrics[]`).
// - HELIX_WORKER_ID_COORDINATOR (HELIX_MAX_GC_THREADS): dedicated slot for the
//   dispatching thread, disjoint from background helper IDs `0..MAX-1` even if
//   `HelixHeap_EnterChasingMode` spawns new workers mid-task.
#define HELIX_WORKER_ID_FALLBACK (-1)
#define HELIX_WORKER_ID_COORDINATOR HELIX_MAX_GC_THREADS

typedef struct HelixWorkerSlot {
    struct HelixHeap *heap;
    int id;
} HelixWorkerSlot;

// Cache-line isolated per-worker runtime skew counters written ONCE at worker
// phase exit (zero atomic overhead or false sharing in hot loops) and
// aggregated at `helix_dispatchTaskLocked` rendezvous join.
typedef struct HelixWorkerMetrics {
    _Alignas(HELIX_CACHE_LINE_SIZE) uint64_t workUnits;
    uint64_t bytesProcessed;
    uint64_t stallSpins;
} HelixWorkerMetrics;

_Static_assert(
    (sizeof(HelixWorkerMetrics) % HELIX_CACHE_LINE_SIZE) == 0U,
    "HelixWorkerMetrics must be cache-line padded to prevent false sharing");

// Aggregated per-phase work-span imbalance report published after every
// dispatched parallel task (`IF_permille = P * max(W_i) * 1000 / sum(W_i)`).
typedef struct HelixTaskSkewReport {
    atomic_uint_fast64_t lastWorkTotal;
    atomic_uint_fast64_t lastBytesTotal;
    atomic_uint_fast64_t lastStallSpins;
    atomic_uint_fast32_t lastWorkImbalancePermille;
    atomic_uint_fast32_t lastBytesImbalancePermille;
    atomic_uint_fast32_t lastWorkerCount;
} HelixTaskSkewReport;

#define HELIX_EVAC_COPIER_STRIPES 64U
#define HELIX_EVAC_NORMAL 0U
#define HELIX_EVAC_ABORTING 1U
#define HELIX_EVAC_QUIESCED 2U

typedef struct HelixEvacCopierStripe {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int_fast32_t count;
} HelixEvacCopierStripe;

#define HELIX_POOL_CLASS_MUTATOR_YOUNG 0U
#define HELIX_POOL_CLASS_GC_COPY 1U
#define HELIX_POOL_CLASS_RAW_PTR 2U
#define HELIX_POOL_CLASS_PINNED 3U

// Contention-adaptive striped active region pool (Netty MagazineGroup +
// jemalloc shard-selection hybrid):
// - Starts at stripeCount = 1 (zero fragmentation on ultra-small embedded
//   heaps, single-core targets, or low-concurrency workloads).
// - Mutator Young pool scales 1 -> 2 -> 4 -> 8 -> 16 with heap size under CAS
//   contention; GC Copy pools stay compact (1 stripe < 512 MiB, 2 < 4 GiB,
//   4 < 16 GiB, 8 >= 16 GiB) so small heaps never fragment across half-empty
//   Survivor/Old/Old-Leaf regions.
typedef struct HelixActiveRegionPool {
    // Read-mostly active stripe IDs & stripe count (on 128B/256B CPUs, both
    // `slots[]` and `stripeCount` load in 1 cache line on TLAB/PLAB refills;
    // on 64B CPUs, `slots[]` fills line 0 and `stripeCount` sits on line 1).
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t)
        slots[HELIX_ACTIVE_REGION_STRIPES];
    _Atomic(uint32_t) stripeCount;
    uint32_t poolClass;
    // Write-hot refill try-lock & contention-adaptation state isolated onto
    // its own hardware cache line so region rollovers (`stripeRefillMask`) and
    // `HelixActivePool_NoteContention` writes never invalidate concurrent
    // readers of `slots[]` or `stripeCount` on 32B/64B/128B/256B CPUs.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) stripeRefillMask;
    _Atomic(uint32_t) contentionCounter;
    // Bidirectional MIMD stripe-contraction state: zero-RFO TTAS contention
    // epoch bit (marked even at `maxAllowed` to prevent sawtooth contraction)
    // and consecutive zero-contention idle tick counter.
    _Atomic(uint32_t) contentionActive;
    _Atomic(uint32_t) idleQuietTicks;
} HelixActiveRegionPool;

_Static_assert(
    (sizeof(HelixActiveRegionPool) % HELIX_CACHE_LINE_SIZE) == 0U &&
        sizeof(HelixActiveRegionPool) <= 4U * HELIX_CACHE_LINE_SIZE,
    "HelixActiveRegionPool must stay cache-line padded and bounded <= 4 lines");
_Static_assert(
    (offsetof(HelixActiveRegionPool, stripeRefillMask) %
     HELIX_CACHE_LINE_SIZE) == 0U &&
        (offsetof(HelixActiveRegionPool, stripeRefillMask) /
         HELIX_CACHE_LINE_SIZE) >
            (offsetof(HelixActiveRegionPool, stripeCount) /
             HELIX_CACHE_LINE_SIZE) &&
        (offsetof(HelixActiveRegionPool, stripeRefillMask) /
         HELIX_CACHE_LINE_SIZE) >
            ((offsetof(HelixActiveRegionPool, slots) +
              sizeof(((HelixActiveRegionPool *)0)->slots) - 1U) /
             HELIX_CACHE_LINE_SIZE),
    "HelixActiveRegionPool write-hot control line must stay disjoint from "
    "read-mostly slots[] and stripeCount");

// Bounded lock-free `PBUF_RING`-style hot DIRTY free-region supply ring
// (`HELIX_HOT_FREE_MAG_CAP` = 64):
//   - Producer (`regionLock`-serialized: direct reclaim-batch supply in
//     `HelixHeap_ReleaseFreeRegionsBatchLocked`, completed idle pre-zeroed
//     regions, or slow-path `freeHotBitmap` refill) writes `K` `FREE+DIRTY`
//     region IDs into `slots[(tail + i) & MASK]` (`release`), advances `tail`
//     (`release`), and publishes ONE single batch doorbell `count += K`
//     (`release`), eliminating post-GC mutator `regionLock` contention.
//   - Consumers (lock-free, no `regionLock`): bracket with the strict C11
//     `seq_cst` Dekker `activePoppers`/`draining` barrier, claim 1 `count`
//     ticket (`CAS`), reserve 1 `freeRegionCount` (`CAS`, refunding `count`
//     on failure), and on single-NUMA (`numaNodeCount <= 1`) execute a
//     wait-free O(1) `pos = fetch_add(&head, 1, acq_rel) & MASK` +
//     `exchange(slots[pos], UINT32_MAX, acq_rel)` (multi-NUMA keeps
//     NUMA-local CAS preference scan).
//   - Physically partitioned into 3 disjoint cache-line zones (`slots[]`,
//     consumer `head`/`count`/`activePoppers`/`popHits`, and producer
//     `tail`/`draining`/`refillBatches`/`directSupplyCount`).
#define HELIX_HOT_FREE_MAG_CAP 64U
#define HELIX_HOT_FREE_MAG_MASK (HELIX_HOT_FREE_MAG_CAP - 1U)
#define HELIX_HOT_FREE_MAG_REFILL_BATCH 16U
_Static_assert((HELIX_HOT_FREE_MAG_CAP & (HELIX_HOT_FREE_MAG_CAP - 1U)) == 0U,
               "HELIX_HOT_FREE_MAG_CAP must be a power of two");

typedef struct HelixHotFreeMag {
    _Alignas(
        HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) slots[HELIX_HOT_FREE_MAG_CAP];
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) head;
    _Atomic(uint32_t) count;
    _Atomic(uint32_t) activePoppers;
    atomic_uint_fast64_t popHits;
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) tail;
    _Atomic(uint32_t) draining;
    atomic_uint_fast64_t refillBatches;
    atomic_uint_fast64_t directSupplyCount;
} HelixHotFreeMag;

_Static_assert(
    (sizeof(HelixHotFreeMag) % HELIX_CACHE_LINE_SIZE) == 0U,
    "HelixHotFreeMag must be cache-line padded to prevent false sharing");
_Static_assert(
    (offsetof(HelixHotFreeMag, head) / HELIX_CACHE_LINE_SIZE) >
            ((offsetof(HelixHotFreeMag, slots) +
              sizeof(((HelixHotFreeMag *)0)->slots) - 1U) /
             HELIX_CACHE_LINE_SIZE) &&
        (offsetof(HelixHotFreeMag, tail) / HELIX_CACHE_LINE_SIZE) >
            (offsetof(HelixHotFreeMag, head) / HELIX_CACHE_LINE_SIZE),
    "HelixHotFreeMag slots[], consumer head, and producer tail must sit on "
    "disjoint cache lines");

// Multi-slot best-fit cache for 4x Logical Medium Super-Regions (`[h..h+3]`,
// all `HELIX_REGION_OLD`). Managed bumps hold `lock` for ~20 ns with zero
// safepoints and advance constituent `r->top` monotonically within
// `[base_k, end_k]`. `HelixMediumFill` says who zeroes the memory.
// Keeping 4 open slots scanned best-fit (extent tail packing + multi-slot
// medium super-region cache) prevents bimodal medium sizes (e.g. 140 KiB + 400
// KiB) from stranding usable tails on a single oversized request.
#define HELIX_MEDIUM_POOL_SLOTS 4U
// Heaps whose largest medium object is at most this large zero primitive
// arrays one by one, by the allocating thread in Managed state: the limit
// bounds what a safepoint may have to wait for.
#define HELIX_MEDIUM_LAZY_ZERO_MAX ((size_t)2U << 20)

// Who writes the bytes that a medium object covers. An allocation may bump into
// a super-region that was opened with the same or a smaller value.
typedef enum HelixMediumFill {
    // The whole super-region is zeroed when it is opened.
    HELIX_MEDIUM_FILL_PREZERO = 0,
    // The caller zeroes its own object below `dirtyLimit`.
    HELIX_MEDIUM_FILL_LAZY_ZERO = 1,
    // The caller overwrites the whole object with a copy. The super-regions
    // that copies open belong to the evacuation reserve: mutators stay out.
    HELIX_MEDIUM_FILL_COPY = 2
} HelixMediumFill;

typedef struct HelixMediumSuperSlot {
    _Atomic(uint32_t) headId;
    uintptr_t cursor;
    uintptr_t limit;
    HelixMediumFill fill;
} HelixMediumSuperSlot;

typedef struct HelixMediumSuperPool {
    _Alignas(HELIX_CACHE_LINE_SIZE) mutex_t lock;
    _Atomic(uint32_t) activeMask;
    HelixMediumSuperSlot slots[HELIX_MEDIUM_POOL_SLOTS];
} HelixMediumSuperPool;

_Static_assert((sizeof(HelixMediumSuperPool) % HELIX_CACHE_LINE_SIZE) == 0U,
               "HelixMediumSuperPool must be cache-line padded");

#define HELIX_QUARANTINE_MAX_CAP 16U
_Static_assert(HELIX_QUARANTINE_MAX_CAP <= 32U,
               "HelixHeap.quarantineProtMask is a 32-bit bitmask");

// Fixed zero-malloc open-addressed FNV-1a table capacity for
// `GC_HELIX_STRESS=unique_stack` (16,384 x 8B = 128 KiB, lazily allocated
// only when unique-stack stress mode is armed).
#define HELIX_STRESS_UNIQUE_CAP 16384U
#define HELIX_STRESS_UNIQUE_MAX_PROBE 32U
_Static_assert((HELIX_STRESS_UNIQUE_CAP & (HELIX_STRESS_UNIQUE_CAP - 1U)) == 0U,
               "HELIX_STRESS_UNIQUE_CAP must be a power of two");

// Immix-style 512B-aligned zeroed free gap inside a swept pinned Young region
// (populated only during Full STW under pin-fragmented low-free conditions;
// cleared at every GC cycle start and fork; protected by `regionLock`).
struct HelixRecycledGap {
    uint32_t regionId;
    uintptr_t cursor;
    uintptr_t end;
};

typedef enum HelixNumaPolicyMode {
    HELIX_NUMA_MODE_OFF = 0,
    HELIX_NUMA_MODE_PREFERRED = 1,
    HELIX_NUMA_MODE_INTERLEAVE = 2,
    HELIX_NUMA_MODE_SIMULATED = 3
} HelixNumaPolicyMode;

typedef struct HelixHeap {
    // -------------------------------------------------------------------------
    // Startup-immutable geometry & fast-path barrier/lookup tables
    // -------------------------------------------------------------------------
    uintptr_t heapBase;
    size_t heapMaxBytes;
    uintptr_t staticBase;
    size_t staticSize;
    uint32_t regionShift;
    size_t regionSize;
    size_t tlabRefillSize;
    size_t tlabMinRefillSize;
    size_t tlabMaxRefillSize;
    size_t leafTlabMaxRefillSize;
    uint32_t maxRegions;
    size_t granuleCount;
    size_t cardCount;
    size_t spanCount;
    // Clean-room multi-socket NUMA topology & periodic 64-region home masks
    // (startup-immutable after HelixHeap_Init; zero external userspace NUMA
    // library).
    uint32_t numaNodeCount;
    uint32_t numaBlockShift;
    uint8_t numaPolicyMode;
    uint8_t numaConfigMode;
    uint8_t numaHumongousInterleave;
    atomic_bool numaMbindSupported;
    uint16_t numaPhysNodeIds[HELIX_NUMA_MAX_NODES];
    int8_t numaCpuToSlot[HELIX_NUMA_MAX_CPUS];
    uint8_t numaCpuLocalRank[HELIX_NUMA_MAX_CPUS];
    uint64_t numaWordMasks[HELIX_NUMA_MAX_NODES][HELIX_NUMA_MAX_NODES];

    HelixRegion *regions;
    // Fast-path CSet byte table indexed by region ID (exported to LLVM LVB).
    uint8_t *csetTable;
    // Fast-path 512B dirty card table (exported to LLVM post-write barrier).
    // Doubles as old-to-young RSet and incremental cross-group write tracker.
    uint8_t *cardTable;
    // Object-start bitmap: 1 bit per 8-byte granule (1.56% of heap).
    // Set on every published object; enables exact interior pointer resolution,
    // exact card object iteration, and zero-garbage CAS-loss rollback.
    HelixBitmap allocBitmap;
    // Permanent object pin bitmap: 1 bit per 8-byte granule.
    HelixBitmap pinBitmap;

    // Configuration parameters (from GarbageCollectorConfig & env vars).
    size_t minHeapSize;
    size_t maxHeapSize;
    double liveThreshold;
    double youngRatio;
    double oldTriggerRatio;
    double youngTriggerRatio;
    double minYoungRatio;
    double maxYoungRatio;
    bool youngTriggerExplicit;
    bool maxYoungRatioExplicit;
    bool thpEnabled;
    bool thpCoalesceEnabled;
    bool thpExplicitOff;
    bool diagYcAll;
    // Maximum cumulative wall-clock wait per slow-path allocation before
    // shedding with a recoverable stall-timeout OutOfMemoryError
    // (`GC_HELIX_MAX_ALLOC_STALL_MS` / `GarbageCollectorConfig.maxAllocStall`;
    // `0` = unbounded wait by default).
    _Atomic(uint64_t) maxAllocStallNs;
    uint32_t maxGroups;
    uint8_t maxPromotionAge;
    _Atomic(uint8_t) tenuringThreshold;

    // Lazily mapped GC-only auxiliary tables (deferred out of
    // scalanative_GC_init so short-lived / young-only workloads avoid
    // unnecessary mmaps and faults).
    mutex_t metadataLock;
    // Highest region count whose Windows metadata ranges have been committed
    // under `metadataLock` (closes any grow-vs-lazy-table commit race).
    uint32_t metadataCommittedRegions;
    atomic_bool youngMetadataReady;
    atomic_bool youngPermPinSeen;
    atomic_bool youngPinnedNonLeafSeen;
    atomic_bool youngLeafSegregationActive;
    atomic_bool youngPinProbeReady;
    atomic_bool oldMetadataReady;
    _Atomic(uint32_t) groupRSetReadyMask;
    // Lazily mapped Young-only granule bitmap exclusively owned by Young GC
    // (`HELIX_CSET_YOUNG_PINNED` liveness probe & non-leaf exact tracing;
    // completely disjoint from Old GC `liveBitmap` & `oldPreclear`). Zero
    // VA/RSS until a Young region is permanently pinned or conservatively
    // cycle-pinned (`youngPermPinSeen || youngPinnedNonLeafSeen`).
    HelixBitmap youngPinLiveBitmap;
    // Fixed-capacity (`HELIX_YOUNG_PINNED_ROOT_CAP`) lock-free root-word buffer
    // populated during Init-Young STW (`youngPinnedRootCaptureActive == true`)
    // for parallel Phase-0 resolution of conservatively cycle-pinned non-leaf
    // `HELIX_CSET_YOUNG_PINNED` objects outside STW. Overflows safely to
    // `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` when `youngPinnedRootOverflow` trips.
    uintptr_t *youngPinnedRootWords;
    bool youngPinnedRootCaptureActive;
    _Atomic(uint32_t) youngPinnedRootCount;
    _Atomic(uint32_t) youngPinnedRootCursor;
    atomic_bool youngPinnedRootOverflow;
    // Snapshot of dirty cards taken at Young GC start for concurrent scanning.
    uint8_t *cardSnapshot;
    // Accumulated incremental dirty cards during multi-round old evacuation
    // (captures mutator/Young-GC writes occurring between old mark end and
    // group g, swapped O(1) with `oldGroupDeltaSnap` at Init-Group-g STW so
    // Group g demotes each delta card once into future `groupRSets[dstG]`).
    uint8_t *oldDeltaCards;
    // Frozen per-group delta snapshot swapped from `oldDeltaCards` inside
    // Init-Group-g STW (read-only across all Old/Humongous regions during
    // Phase 4.2/4.3 — preemptive Young GC ClearRegionMetadata only touches
    // disjoint reclaimed Young CSet regions; cleared in parallel by
    // `helix_workerOldMergeCards`; zero-invariant outside active Group g).
    uint8_t *oldGroupDeltaSnap;
    // Hierarchical 64-card (32 KiB heap = 1 bit, 512x compression: 784 KiB vs
    // 392 MiB @ 196 GiB) conservative delta bundle summaries swapped in O(1)
    // alongside `oldDeltaCards <-> oldGroupDeltaSnap` inside Init-Group-g STW.
    // Eliminates cold `oldGroupDeltaSnap` DRAM scans on clean 32 KiB slices in
    // `workerOldUpdateRefs` and `workerOldMergeCards` with zero change to the
    // 2-insn inline mutator card write barrier.
    HelixBitmap oldDeltaBundle;
    HelixBitmap oldGroupDeltaBundleSnap;
    // Swappable dirty-card drain buffer for concurrent Phase 4 pre-drain
    // before Finish-Group-g STW (zero-invariant outside active pre-drain).
    uint8_t *oldGroupDrainCards;
    // Dedicated Old Group-g card snapshot swapped from active cardTable at
    // Init-Group-g STW so preemptive Young GCs keep owning `cardSnapshot`
    // independently while union-scanning `cardSnapshot | oldGroupCardSnapshot`.
    uint8_t *oldGroupCardSnapshot;
    // Immutable reservation base pointers for the 6 swappable card-table
    // buffers (published once on Init / EnsureYoungMetadata /
    // EnsureOldMetadata). Used by `HelixHeap_TryShrinkTail` to advise shrunk
    // tail pages outside `gcCycleLock` without racing STW pointer swaps.
    uint8_t *cardBackingInit;
    uint8_t *cardBackingYoung;
    uint8_t *cardBackingOld[4];
    // Per-region byte offset snapshot `[0, regionSize]` captured for active
    // YOUNG / YOUNG_SURVIVOR regions inside Init-Group-g STW for Phase 4.3
    // `workerOldUpdateRefs` (`scanLimit = base + oldPhase4YoungLimitOff[r]`),
    // keeping `r->tams` strictly pure as the Mark-Epoch Top-At-Mark-Start so
    // `oldLiveBitmapValid` never skips post-Mark-Start live Young objects.
    // Lazily mapped in `HelixHeap_EnsureOldMetadata` (4B/region = 0.0015%).
    _Atomic(uint32_t) *oldPhase4YoungLimitOff;
    // Live bitmap for Old/Full marking: 1 bit per 8-byte granule (1.56%).
    HelixBitmap liveBitmap;
    // Scanned bitmap for Green Tea page-centric Old marking: 1 bit per 8-byte
    // granule (1.56%), lazily mapped when Old GC runs. Paired with liveBitmap
    // (seen) so workers compute 8 KiB span diffs via NEON/AVX2/SSE2.
    HelixBitmap scannedBitmap;
    // Per-8KiB-span packed Green Tea state (IDLE / SINGLE|repOffset / MULTI;
    // 0.024% of heap), lazily mapped when Old GC runs.
    _Atomic(uint16_t) *spanQueueState;
    // Group-wise remembered sets: HELIX_MAX_GROUPS x (1 bit per 512B card =
    // 0.39%), lazily mapped per active group in Old GC Phase 3.
    HelixBitmap groupRSets[HELIX_MAX_GROUPS];
    // Global Cross-Region Discover Table: 4 bytes per 512B card = 0.78%.
    HelixCRDT crdt;
    // Exact count of unique cards transitioning to `HELIX_CRDT_OVERFLOW` during
    // the current Old Phase 1 Mark cycle (reset at Init-Old-Mark STW; consumed
    // by `OLD_BUILD_RSET` thread sizing and initial claim throttling).
    atomic_uint_fast64_t crdtOverflowCards;
    // Per-Old-GC Phase 3 `OLD_BUILD_RSET` card-bucket accumulators flushed once
    // per worker on phase exit for opt-in `GC_STATS_FILE` / `GC_HELIX_DIAG_*`
    // telemetry (zero hot-path overhead when stats/diag are disabled).
    atomic_uint_fast64_t lastOldCrdtActiveCards;
    atomic_uint_fast64_t lastOldCrdt12Cards;
    atomic_uint_fast64_t lastOldCrdtOverflowCards;

    // -------------------------------------------------------------------------
    // Cache-line isolated region pool, free list & emergency OOM reserve
    // -------------------------------------------------------------------------
    // Read-mostly committed geometry & Fast-Gear summary bitmap pointers
    // (kept strictly isolated from `regionLock` so lock acquisitions never
    // invalidate Fast-Gear bitmap readers or `HelixHeap_CommittedRegions`).
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(size_t) heapCommittedBytes;
    _Atomic(uint32_t) committedRegions;
    // Compact 1-bit-per-region Fast Gear bitmaps over [0..maxRegions)
    // (256 B @ 16 GiB, 2 KiB @ 128 GiB; zero mutator write-barrier tax):
    // - scannableRegionBitmap: 1 for non-leaf YOUNG/SURVIVOR/OLD/HUMONGOUS;
    //                          0 for FREE, RESERVED, RECLAIMING, and all LEAF
    //                          regions (YOUNG_LEAF, OLD_LEAF, HUMONGOUS_LEAF).
    // - youngRegionBitmap:     1 for YOUNG and SURVIVOR; 0 otherwise.
    // - oldRegionBitmap:       1 for OLD (both pointer-bearing and OLD_LEAF);
    //                          0 otherwise. Isolates 512 regions per 64B line
    //                          from per-region `liveBytes`/`top` updates so
    //                          Old Mark short-circuits duplicate `liveBitmap`
    //                          hits without touching 64B `HelixRegion` lines.
    _Atomic(uint64_t) *scannableRegionBitmap;
    _Atomic(uint64_t) *youngRegionBitmap;
    _Atomic(uint64_t) *oldRegionBitmap;
    // 1 for active YOUNG/SURVIVOR/OLD regions carrying
    // HELIX_REGION_FLAG_RAW_PTR so STW Young root bitmaps build in O(active
    // Young + RAW_PTR words) across all committed <= maxRegions (up to 65,534
    // regions / 8 TiB).
    _Atomic(uint64_t) *rawPtrRegionBitmap;
    // 1 for active `HELIX_REGION_FLAG_YOUNG_EAGER` constituent regions
    // (4x Medium LEAF Super-Regions and Humongous LEAF spans eligible for
    // zero-copy Young-GC eager reclamation; strictly empty while oldGcActive).
    _Atomic(uint64_t) *youngEagerLeafBitmap;
    uint64_t *stwYoungRootBitmap;
    uint32_t freeBitmapWords;

    // Region-pool lock & lock-owned free bitmaps (isolated on their own cache
    // line from read-mostly pointers above and atomic counters below).
    _Alignas(HELIX_CACHE_LINE_SIZE) mutex_t regionLock;
    // Highest committedRegions ever reached (protected by regionLock) so
    // re-growing tail-shrunk regions preserves their dirtyLimit & decayState.
    uint32_t highWaterCommitted;
    uint32_t numaBoundHighWater;
    // Lowest-address first-fit flat bitmaps over [0..maxRegions) (protected by
    // regionLock; 3-tier dirty->muzzy->clean priority):
    // - freeHotBitmap:   FREE regions in HELIX_REGION_DECAY_DIRTY (allocated
    //                    first by lowest region ID for TLB/cache warmth).
    // - freeMuzzyBitmap: FREE regions in HELIX_REGION_DECAY_MUZZY (subset of
    //                    freeColdBitmap; rescued second at zero page-fault cost
    //                    before touching unmapped CLEAN regions).
    // - freeColdBitmap:  FREE regions in MUZZY | CLEAN (superset for 1-OR
    //                    humongous run search; `freeCold & ~freeMuzzy` =
    //                    CLEAN).
    uint64_t *freeHotBitmap;
    uint64_t *freeMuzzyBitmap;
    uint64_t *freeColdBitmap;

    // Cache-line isolated hot region counters (prevent false sharing across
    // 16-64 cores between lock-free hot magazine pops, mutator Young refills,
    // Old evacuation copy refills, and trigger checks).
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) freeRegionCount;
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) youngRegionCount;
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) oldRegionCount;
    _Atomic(uint32_t) humongousRegionCount;
    // Exact count of regions currently carrying `HELIX_REGION_FLAG_YOUNG_EAGER`
    // (subset of `oldRegionCount + humongousRegionCount`, accounted toward
    // Young demand rather than Old trigger until tenured).
    _Atomic(uint32_t) youngEagerLeafRegionCount;
    _Atomic(uint32_t) emergencyRegionId;
    atomic_bool emergencyClaimed;
    // Lock-free hot DIRTY free-region magazine eliminating global `regionLock`
    // serialization on 16-64 core TLAB/PLAB region refills.
    HelixHotFreeMag hotFreeMag;
    // Shared active Young region pool for mutator TLAB slice packing so N
    // threads pack densely via lock-free 512B-aligned CAS refills on 1 stripe
    // (small heaps) or auto-fission to 2..4 stripes under multi-core CAS
    // contention (eliminating Orphaned Region Race via lock-serialized
    // install).
    HelixActiveRegionPool activeYoungPool;
    // Dedicated Young `LEAF` pool (`HELIX_REGION_YOUNG` +
    // `HELIX_REGION_FLAG_LEAF`) for pointer-free primitive arrays
    // `[HELIX_YOUNG_LEAF_MIN_BYTES .. regionSize / 2]`: keeps FFI/I/O/codec
    // buffers segregated from mixed object TLABs so pinning a buffer never
    // forces `YOUNG_FULL_SCAN` card walks or mixed Old evacuations.
    HelixActiveRegionPool activeYoungLeafPool;
    // Shared active To-Space copy region pools reused across GC cycles &
    // workers so small promotions pack densely without multi-core CAS hotspots.
    HelixActiveRegionPool activeOldCopyPool;
    // Chez-style `space-data` Old copy pool exclusively for pointer-free leaf
    // objects (`HelixObject_IsPointerFree`: byte[]/primitive arrays/value
    // classes), stamped with `HELIX_REGION_FLAG_LEAF` before publication.
    HelixActiveRegionPool activeOldLeafCopyPool;
    HelixActiveRegionPool activeSurvivorCopyPool;
    // Shared To-Space Survivor regions for ages 2..HELIX_MAX_PROMOTION_AGE-1
    // when dynamic tenuring raises tenuringThreshold above HELIX_PROMOTION_AGE.
    _Atomic(uint32_t) activeSurvivorByAge[HELIX_MAX_PROMOTION_AGE];
    // Shared active Old region pool for intrinsically pinned objects
    // (BlobArrays / immortal module singletons): stays at 1 stripe on <= 32 MiB
    // heaps so small pinned buffers pack densely without fragmenting tight
    // heaps, and expands lazily 1 -> 2 -> 4 under concurrent CAS contention.
    HelixActiveRegionPool activePinnedPool;
    // Dedicated non-mixing Young region pool (`HELIX_BM_FULL`,
    // `HELIX_REGION_FLAG_RAW_PTR`) for non-array objects carrying conservative
    // raw-pointer fields (`BoxedPtr`): isolates boxed `unsafe.Ptr` instances
    // from regular Young TLAB regions so dead transient in-heap `Ptr`s never
    // self-pin target-array regions, while Caffeine StripedBuffer-style
    // contention-adaptive striping (1 -> 2 -> 4 -> 8) eliminates multi-core
    // CAS / allocBitmap / cache-line contention under heavy concurrent BoxedPtr
    // allocation without wasting regions on small/single-threaded heaps.
    HelixActiveRegionPool activeRawPtrPool;
    // Active 4x Logical Medium Super-Region pools for `(regionSize/2,
    // 2*regionSize]` medium objects: `activeMediumPool` (pointer-bearing
    // `Object[]`/structs) and `activeMediumLeafPool` (`OLD_LEAF` byte[]/int[]
    // frames with zero card scanning and zero deref marking).
    HelixMediumSuperPool activeMediumPool;
    HelixMediumSuperPool activeMediumLeafPool;
    // Init-Young STW cursor watermark per `activeMediumLeafPool` slot so
    // actively filling 4x Medium LEAF super-regions keep packing to ~92-96%
    // density while idle/tight/explicit-GC slots retire for immediate Young
    // eager reclamation (stored outside `HelixMediumSuperPool` to preserve its
    // exact cache-line-aligned size across 64B and 128B line architectures).
    uintptr_t activeMediumLeafLastCursor[HELIX_MEDIUM_POOL_SLOTS];
    // Free gaps inside swept pinned Young regions (protected by `regionLock`
    // with lock-free hint/bytes for zero fast-path overhead).
    struct HelixRecycledGap *recycledGaps;
    uint32_t recycledGapCount;
    uint32_t recycledGapCapacity;
    _Atomic(uint32_t) recycledGapHint;
    _Atomic(size_t) recycledGapBytes;
    _Atomic(uint32_t) recycledGapMisses;
    // Hardware-SIMD 4-bit TinyLFU region-reuse frequency sketch (protected
    // strictly by `regionLock`): shields hot working-set free regions from
    // premature non-aggressive `madvise` hard-page-fault thrashing while
    // allowing one-shot cold bursts and truly idle regions to decay cleanly.
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixFreqSketch decayChurnSketch;
    // Hierarchical O(1) hardware-bitmask decay timing wheel (protected strictly
    // by `regionLock`; node storage allocated lazily on first decay when OS
    // page release is supported, 0 bytes on Playdate / NO_MMU / 0-decay CLIs).
    HelixDecayWheel decayWheel;

    // -------------------------------------------------------------------------
    // Cache-line isolated active GC phase & concurrency controls
    // -------------------------------------------------------------------------
    _Alignas(HELIX_CACHE_LINE_SIZE) mutex_t gcCycleLock;
    // Read-mostly GC phase & preemption flags (isolated from `gcCycleLock` and
    // cycle telemetry counters below).
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int phase;
    atomic_bool youngGcActive;
    atomic_bool oldGcActive;
    atomic_bool oldMarkingActive;
    // True while an Old Group-g CSet is armed or merging cards after
    // Finish-Group-g (oldGroupCardSnapshot is live).
    atomic_bool oldGroupEvacActive;
    // Pure 3-state 1C+ anti-snowball protocol (proven in HelixDeltaDemotion):
    // - `oldGroupSnapYoungConsumed`: reset false at Init-Group-g STW; set true
    //   strictly inside Finish-Young STW (`csetCount > 0`) once preemptive
    //   Young GC #1 has union-scanned `oldGroupCardSnapshot` and re-dirtied
    //   all surviving Old->Young edges into active `cardTable`. Subsequent
    //   preemptive Young GCs #2..K skip `oldGroupCardSnapshot`, Phase 4.2
    //   copies dual-mark `cardTable` via `CAS(0 -> 2)`, and
    //   `workerOldMergeCards` zeroes `oldGroupCardSnapshot` without merging it
    //   into `cardTable`.
    // - `oldGroupPhase43Started`: set true after Phase 4.2 joins and before
    //   Phase 4.3 begins so Phase 4.3 late copies mark ONLY `cardTable` via
    //   `CAS(0 -> 2)`, giving Phase 4.3 workers single-writer ownership to
    //   prune pure-Old cards (`!sawYoungTarget`) from `oldGroupCardSnapshot`.
    atomic_bool oldGroupSnapYoungConsumed;
    atomic_bool oldGroupPhase43Started;
    atomic_bool explicitGcActive;
    bool explicitGcStw;
    // Admission gate blocking new Young GCs during STW transition boundaries
    // and active Phase 4 worker slices (opened between slices on preemption).
    atomic_bool youngGcBlocked;
    // True while Old Phase 1 concurrent marking can yield its worker pool at
    // object/span boundaries so co-running Young GC runs full-core parallel
    // instead of degrading to single-threaded fallback.
    atomic_bool oldMarkPreemptible;
    atomic_bool oldMarkPreemptRequested;
    // True while Old Group Phase 4.2/4.3/4.3b can yield at chunk boundaries
    // for a full-core preemptive Young GC.
    atomic_bool oldPhase4Preemptible;
    atomic_bool oldPhase4PreemptRequested;
    // Set strictly by a worker that actually yields on a preemption request
    // during the current `helix_dispatchTaskLocked` slice (reset at dispatch
    // entry) so skew reporting never races with global preemption flags.
    atomic_bool taskSlicePreempted;
    atomic_bool chasingMode;
    atomic_int currentOldGroup;
    // Cycle counters & delta/decay telemetry (isolated from hot phase/preempt
    // flags above).
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t youngGcCount;
    atomic_uint_fast64_t oldGcCount;
    atomic_uint_fast64_t fullGcCount;
    // Consecutive `csetCount == 0` Young GC skips (prevents spin storms when
    // all Young regions are pinned and free headroom is tight) plus the Old GC
    // count at which Old escalation last fired (bounds escalation to at most
    // one unproductive Old cycle on all-live pinned heaps).
    _Atomic(uint32_t) consecutiveYoungSkips;
    // Consecutive completed Old GCs that reclaimed zero regions. Reset to 0
    // under `regionLock`/`gcCycleLock` whenever Old GC reclaims >= 1 region,
    // heap grows (`add > 0`), Full-STW reclaims or compacts, or Young GC
    // restores headroom well above the mutator reserve. On the Old GC
    // completion path, published with release ordering BEFORE atomically
    // incrementing `oldGcCount` so OOM escalation readers acquiring
    // `oldGcCount` never observe a stale increment; threshold of 2 allows 1
    // retry to reclaim Yuasa SATB floating garbage while bounding 100%-live OOM
    // cleanly.
    _Atomic(uint32_t) consecutiveZeroReclaimOldGcs;
    // Consecutive tight-heap Old GCs whose evacuation netted zero free-region
    // reduction (used to escalate liveThreshold past 85% and suppress futile
    // copy-pool ping-pong loops).
    _Atomic(uint32_t) consecutiveLowGainOldGcs;
    // Closed-loop empirical survival feedback & exponential cooldown for
    // `YOUNG_EAGER_LEAF` large pointer-free spans (updated once per Young/Old
    // cycle, zero hot-path false sharing).
    _Atomic(uint32_t) youngEagerLeafSurvPermille;
    _Atomic(uint32_t) youngEagerLeafBackoff;
    _Atomic(uint32_t) youngEagerLeafCooldownOldGcs;
    atomic_uint_fast64_t youngEagerLeafCooldownArmedNs;
    atomic_uint_fast64_t lastOldGcCountOnYoungSkip;
    atomic_uint_fast64_t coRunYoungDuringOldMarkCount;
    atomic_uint_fast64_t preemptYoungDuringOldPhase4Count;
    atomic_uint_fast64_t oldGroupSnapYoungSkips;
    atomic_uint_fast64_t oldGroupSnapPrunedCards;
    // Telemetry for Phase 4 Delta-to-RSet Demotion: delta-dirty cards scanned
    // per group in the most recent Old GC cycle and total future-group edges
    // demoted from delta/snapshot cards into `groupRSets[dstG]`.
    atomic_uint_fast64_t lastOldGroupDeltaScans[HELIX_MAX_GROUPS];
    atomic_uint_fast64_t lastOldGroupDemotedEdges;
    // Count of madvise/VirtualAlloc syscalls elided by coalescing contiguous
    // FREE regions during decay and tail-shrinking (observability & testing).
    atomic_uint_fast64_t coalescedDecaySyscallsSaved;
    // Count of non-aggressive decay ticks skipped because `decayChurnSketch`
    // identified a hot working-set free region (observability & testing).
    atomic_uint_fast64_t decaySketchProtectedSkips;
    // Count of redundant background idle-decay wakeups coalesced by
    // `idleDecayPacer` (observability & Eco battery telemetry).
    atomic_uint_fast64_t pacerCoalescedWakeups;
    // Opportunistic idle-cycle warm-region pre-zeroing & clock-aligned sleep
    // telemetry (updated strictly by idle background thread / tests).
    atomic_uint_fast64_t idlePrezeroedRegions;
    atomic_uint_fast64_t idlePrezeroAborts;
    atomic_uint_fast64_t clockAlignedWaits;
    // Telemetry for 4x Logical Medium Super-Regions (`(regionSize/2,
    // 2*regionSize]`): object allocations packed, 4x super-regions opened,
    // and fragmented-heap fallbacks to standard Humongous, plus concurrent
    // mutator stall counter (cache-line isolated from read-mostly phase/flag
    // lines above and monotonic lifecycle booleans below).
    _Alignas(HELIX_CACHE_LINE_SIZE)
        atomic_uint_fast64_t mediumSuperRegionAllocs;
    atomic_uint_fast64_t mediumSuperRegionsOpened;
    atomic_uint_fast64_t mediumSuperFallbackHumongous;
    atomic_uint_fast64_t youngEagerLeafReclaimedRegions;
    atomic_uint_fast64_t youngEagerLeafReclaimedSpans;
    atomic_uint_fast64_t stalledMutators;
    // Cumulative mutator allocation-stall telemetry (updated strictly on the
    // slow allocation-stall path in `handleAllocationStall`; zero fast-path or
    // region-refill cost). Separates thread on-CPU work (`allocStallTotalCpuNs`
    // / `allocStallAssistNs`) from off-CPU GC wait (`allocStallYoungWaitNs` /
    // `allocStallOldWaitNs`) and OS/hypervisor scheduler preemption.
    atomic_uint_fast64_t allocStallCount;
    atomic_uint_fast64_t allocStallTotalNs;
    atomic_uint_fast64_t allocStallMaxNs;
    atomic_uint_fast64_t allocStallTotalCpuNs;
    atomic_uint_fast64_t allocStallYoungWaitNs;
    atomic_uint_fast64_t allocStallOldWaitNs;
    atomic_uint_fast64_t allocStallAssistNs;
    atomic_uint_fast64_t allocStallTimeoutCount;
    atomic_uint_fast64_t numaLocalRegionPops;
    atomic_uint_fast64_t numaFallbackRegionPops;
    atomic_uint_fast64_t numaMbindCalls;
    // Monotonically flips false -> true on the first region free/recycle.
    // While false (e.g. Young GC #1), zero stale recycled-region pointers can
    // exist anywhere in the heap.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_bool hasRecycledRegions;
    // Monotonically flips false -> true on the first Old/Humongous region free,
    // Full-STW dead-object sweep/recycle, `oldLiveBitmapValid = true` enable
    // (which lets Young GC skip dead pre-TAMS Old objects whose stale Young
    // slots could later point into recycled Young regions), or Young emergency
    // pin rescue. While false, no dead Old/pinned object can retain a stale
    // pointer to a region later recycled into Young CSet.
    atomic_bool oldReclaimedEver;
    // True whenever `liveBitmap` accurately marks all live pre-TAMS objects in
    // every HELIX_REGION_OLD region (valid from Final-Mark / Full STW until
    // the next Old/Full GC clears `liveBitmap` while Young GCs are blocked).
    atomic_bool oldLiveBitmapValid;
    // Per-Young-GC snapshot of `oldLiveBitmapValid && HasOldMetadata` captured
    // inside Init-Young STW and release-published before parallel worker
    // dispatch. Safety rests on the `seq_cst` Dekker pair in the same
    // `helix_collectYoungImpl` coordinator thread (`CAS(youngGcActive,
    // false->true, seq_cst)` in program order before `load(oldLiveBitmapValid,
    // seq_cst)`) vs Old preclear's `exchange(oldLiveBitmapValid, false,
    // seq_cst)` + `load(youngGcActive, seq_cst)` + `helix_waitYoungGcIdle`.
    // Drives BOTH pre-TAMS dead-corpse filtering (`filterLiveOld`) and
    // verified-start card evacuation (`cardVerified`) from a single immutable
    // boolean with zero TOCTOU race and zero per-card `oldLiveBitmapValid`
    // loads.
    atomic_bool youngOldLiveValid;

    // -------------------------------------------------------------------------
    // Cache-line isolated parallel work queues (PR #5792: prevent cross-queue
    // false sharing when Young GC, Old Marking, and mutator SATB flushes
    // co-run)
    // -------------------------------------------------------------------------
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue youngWorkQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue oldMarkQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue oldMarkYoungQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue oldMarkRawYoungRoots;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue satbQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue youngWeakRefQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue oldWeakRefQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixWorkQueue oldLvbCopyQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixArraySliceQueue oldMarkArraySliceQueue;
    _Alignas(HELIX_CACHE_LINE_SIZE)
        HelixArraySliceQueue youngEvacArraySliceQueue;
    // Dynamic busy-region ForkJoin splitter pool for non-preemptible parallel
    // card/CRDT sweep phases (`workerYoungEvac` Step 1 & `workerOldBuildRSet`).
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixFjPool fjPool;
    // Lazily allocated NUMA-aware chunk-level Chase-Lev lock-free work-stealing
    // deque pools and lock-free Green Tea per-worker SPMC span ring pool
    // (0 bytes for 0-GC CLIs; created on first Young/Old GC).
    HelixChunkDequePool *youngWorkDeque;
    HelixChunkDequePool *oldMarkDeque;
    HelixSpanRingPool *oldSpanRing;

    // -------------------------------------------------------------------------
    // Cache-line isolated evacuation byte counters, mutator alloc counters,
    // and read-mostly pacing/trigger thresholds (prevents GC worker PLAB
    // flushes and mutator alloc-rate updates from invalidating read-mostly
    // trigger/reserve cache lines on other cores).
    // -------------------------------------------------------------------------
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t youngPromotedBytes;
    atomic_uint_fast64_t youngEvacCopiedBytes;
    atomic_uint_fast64_t totalPromotedBytes;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t directOldAllocBytes;
    atomic_uint_fast64_t lastDirectOldSampleNs;
    atomic_uint_fast64_t directOldBurstStartNs;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t youngAllocatedRegions;
    atomic_uint_fast64_t lastYoungAllocatedRegions;
    _Atomic(uint32_t) lastYoungPostRegions;
    atomic_uint_fast64_t youngBurstStartNs;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t promotionRateBps;
    atomic_uint_fast64_t estimatedOldGcNs;
    // End of the last Old GC (0 before the first one), and the time at which
    // the old-GC coordinator releases the free regions that this cycle kept
    // resident (0: nothing is pending). See `HelixHeap_DecayAfterOldGC`.
    atomic_uint_fast64_t lastOldGcEndNs;
    atomic_uint_fast64_t oldDecayDueNs;
    uint64_t lastYoungGcTimeNs;
    _Atomic(uint32_t) oldTriggerMinRegions;
    // Adaptive Young GC pacing statistics (atomic, lock-free reads from
    // CheckTriggers): survival EWMA/peak in permille (0..1000), allocation
    // velocity (bytes/sec), and recent Young GC cycle duration (ns).
    atomic_uint_fast64_t youngSurvivalPermille;
    atomic_uint_fast64_t youngSurvivalPeakPermille;
    atomic_uint_fast64_t youngSurvRetentionPermille;
    atomic_uint_fast64_t youngSurvRetentionPeakPermille;
    atomic_uint_fast64_t youngAllocRateBps;
    atomic_uint_fast64_t estimatedYoungGcNs;
    atomic_uint_fast64_t maxRecentYoungGcNs;
    atomic_uint_fast64_t oldScanRateBps;
    atomic_uint_fast64_t reclaimProgressEpoch;
    _Atomic(uint32_t) youngCleanLowSurvStreak;
    // Caffeine WindowClimber-inspired fixed-point Young-ratio hill climber:
    // `youngClimber` is mutated exclusively inside Finish-Young STW (and reset
    // in Init/Shutdown/AfterForkChild); its bounded [-150, +150] permille
    // offset is published atomically for lock-free trigger reads.
    HelixWindowClimber youngClimber;
    _Atomic(int32_t) youngClimberOffsetPermille;
    // Per-age Survivor retention guard (age 1 -> 2 and age 2+ -> 3+/Old),
    // mutated exclusively in Finish-Young STW (and reset in Init/Shutdown/
    // AfterForkChild/FullGC compact reset); `age1CappedToOne` is read inside
    // Init-Young & Finish-Young STW so large pointer-free arrays keep normal
    // eager-leaf tenure ages when age-1 retention drops threshold to 1.
    HelixTenuringAgeGuard tenuringAgeGuard;
    // Optional idle periodic GC interval (`GC_HELIX_PERIODIC_GC_SEC`, 0 = off):
    // when non-zero, `oldBgThread` wakes after `periodicGcIntervalNs` since
    // `lastAnyGcEndNs` to run an idle collection and aggressively return excess
    // physical pages to the OS without any polling tick thread.
    atomic_uint_fast64_t periodicGcIntervalNs;
    atomic_uint_fast64_t lastAnyGcEndNs;
    atomic_bool periodicGcRunning;
    // Allocation-watermark quiescence guard for periodic idle GC: after a
    // periodic sweep reclaims Young + half-full Old regions and decays free
    // pages, subsequent idle ticks with zero allocation activity skip redundant
    // collections until any mutator allocates or the interval is reconfigured.
    atomic_uint_fast64_t periodicCleanAllocFingerprint;
    atomic_bool periodicIdleClean;
    atomic_uint_fast64_t periodicGcIdleSkipped;
    // Fingerprint-latched Redline quiescent relief guard: if an application
    // stops allocating while parked in Redline (`>= 900` permille, e.g. under
    // `GCDiagnostics.isMemoryRedline()` admission shedding), run one bounded
    // background Young+Old sweep after 250 ms of quiescence to reclaim dead
    // burst objects and latch until new allocations occur (zero idle spin).
    atomic_uint_fast64_t redlineReliefAllocFingerprint;
    atomic_bool redlineReliefLatched;
    // Count of pinned Young/Survivor regions retained across the previous
    // Young GC (prevents csetCount=0/1 proactive spin loops; reset on heap
    // growth outside Young GC so mid-cycle unpins re-probe promptly), plus
    // whether Survivor AllocCopy fell back to Old during the active Young GC.
    _Atomic(uint32_t) lastYoungPinnedRegions;
    // Count of 0-byte Young/Survivor regions observed on a `csetCount == 0`
    // Init-Young pass (kept separate from `lastYoungPinnedRegions` so PauseInfo
    // and card-scan worker sizing never confuse empty regions with true pinned
    // regions while `evacY` trigger/preemption heuristics exclude both).
    _Atomic(uint32_t) lastYoungEmptyRegions;
    // Count of regions carrying active permanent pins observed at the previous
    // Final-Mark STW (plus a relaxed hint stamped on `scalanative_GC_helix_pin`
    // so Cycle 1 sees explicit pins immediately). Used strictly to choose the
    // Roofline parallel threshold for `HELIX_TASK_STW_FINAL_MARK_REGIONS`.
    _Atomic(uint32_t) lastFinalMarkPinnedRegions;
    // Monotonic count of newly permanently-pinned OLD regions created since the
    // last authoritative Final-Mark / Full-STW pin recomputation (incremented
    // on in-place pinned Young -> OLD tenuring and on 0 -> 1 permanent-pin
    // transitions of already-OLD regions; reset to 0 right after Final-Mark /
    // Full-STW recomputes every region's `permanentPinCount`). Tracking only
    // new growth since the last major mark eliminates distributed decrement
    // drift and guarantees truly live pinned regions never re-trigger Old GC.
    _Atomic(uint32_t) permPinOldNewSinceMajorGc;
    // Off-heap / direct native buffer memory pressure feedback (for pooled
    // direct buffer allocators and cleaner-backed off-heap buffers). Cache-line
    // isolated so mutator pressure updates never false-share with Young/Old
    // trigger flags.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t externalMemoryBytes;
    atomic_uint_fast64_t externalMemoryBaselineBytes;
    atomic_uint_fast64_t externalMemoryReleaseEpoch;
    _Atomic(uint32_t) consecutiveZeroExtOldGcs;
    // Dynamic To-Space region reserves published inside Init-Young / Init-Group
    // STWs (on fixed-cap / at-max heaps) and cleared at Finish-Young /
    // Finish-Group / Full STW so concurrent mutators cannot steal committed
    // To-Space headroom and trigger evacuation aborts / rescue STWs.
    _Atomic(uint32_t) activeYoungToSpaceReserve;
    _Atomic(uint32_t) activeOldGroupToSpaceReserve;
    atomic_bool youngFallbackPromoted;
    // Bounded microsecond mutator assist phase gates, in-flight counters, &
    // CPU leaky bucket (implemented in HelixAssist.c; closed & drained
    // strictly before STW / cursor-reset transitions).
    atomic_bool youngAssistOpen;
    atomic_bool oldMarkAssistOpen;
    atomic_bool oldEvacAssistOpen;
    // Cache-line isolated mutable concurrent assist atomics (prevent false
    // sharing with read-mostly reserves / `*AssistOpen` gates above and
    // `specialObjectsLock` below).
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int youngAssistInFlight;
    atomic_int oldMarkAssistInFlight;
    atomic_int oldEvacAssistInFlight;
    // Packed 10 ms sliding-window CPU leaky-bucket state:
    // high 32 bits = window epoch (`nowNs / 10_000_000`),
    // low 32 bits  = accumulated assist time in 100 ns ticks (single-CAS
    // rollover eliminates cross-window clobber races).
    atomic_uint_fast64_t assistWindowState;
    atomic_uint_fast64_t assistSliceCount;

    // Conservative/unbarriered objects list (BlobArrays, ObjectTracer owners,
    // and surviving RawPtr boxes) tracked so minor cycles always scan old blob
    // arrays / tracers. Lock-free MPSC `specialPendingHead` + 3-state atomic
    // `specialDrainStatus` (`IDLE -> PROCESSING <-> PROCESSING_MORE`)
    // Drain-by-Winner flat-combining eliminates multi-core lock convoys during
    // parallel Young GC evacuation and mutator `specialBuf` overflow.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(struct HelixSpecialChunk *)
        specialPendingHead;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int specialDrainStatus;
    _Alignas(HELIX_CACHE_LINE_SIZE) helix_mutex_t specialObjectsLock;
    HelixSpecialEntry *specialObjects;
    size_t specialObjectCount;
    size_t specialObjectCap;
    // Open-addressed (idx + 1) hash index for O(1) special-object dedup
    // (0 = empty, UINT32_MAX = tombstone), plus generational Old prefix
    // `[0..specialOldPrefix)` guaranteed non-Young for O(Young) Finish-Young.
    uint32_t *specialObjectHash;
    size_t specialObjectHashCap;
    size_t specialObjectHashTombstones;
    size_t specialObjectHashSynced;
    atomic_bool specialObjectHashNeedsRebuild;
    size_t specialOldPrefix;
    size_t stwInitYoungSpecialOldPrefix;
    atomic_size_t specialObjectCountHint;
    // Latched `true` once any cacheable ObjectTracer owner (e.g. one-shot
    // virtual-thread `SuspendedStacks`) is registered or observed in
    // `specialObjects`. Gates the Stage-2 VT-handle prefetch in
    // `helix_workerStwScanRoots` so non-VT programs avoid redundant synchronous
    // `allocBitmap`/`header`/`rtti` DRAM reads 4 entries ahead.
    atomic_bool hasCacheableTracerSpecials;
    atomic_uint_fast64_t specialMpscSubmissions;
    atomic_size_t stwResumedSpecials;
    atomic_size_t stwResumedOldPrefixSpecials;
    // Referents of special objects found by Init-Old-Mark and marked only once
    // the marker reaches the special object (see HelixDeferredRoots.h).
    HelixDeferredRoots deferredRoots;
    // Zero-allocation post-fork chain of vanished parent MutatorThreads that
    // still held buffered `specialBuf` entries at fork(); drained outside
    // `afterForkChild()` by `HelixHeap_FlushAllMutatorSpecialBufsSTW`.
    struct HelixMutatorThread *forkPendingSpecialThreads;
    // Ephemeral STW parallel root-stealing / VT-tracing / rescue state pointers
    // (set strictly inside STW around `HelixHeap_RunStwParallelTask`, NULL
    // idle).
    _Atomic(void *) stwRootScanState;
    _Atomic(void *) stwRescueState;
    bool stwFinalMarkAllowTracer;
    bool stwFinalMarkRecordCrdt;
    HelixWorkChunk *stwOldLvbSingleChunk;
    atomic_size_t stwOldLvbCursor;
    atomic_uint_fast64_t lastStwSpecialYoungSkipped;
    atomic_uint_fast64_t lastStwSpecialOldGroupSkipped;
    atomic_uint_fast64_t lastOldFinalMarkVtSkipped;
    atomic_uint_fast32_t lastStwRootWorkers;
    atomic_uint_fast32_t lastOldInitMarkStwWorkers;
    atomic_uint_fast64_t lastStwJoinWaitNs;
    // Self-calibrating STW root-scan feedback (updated strictly inside STW
    // whenever scanSpecials == true; reset on Full STW and AfterForkChild).
    atomic_size_t lastStwRootScanBytes;
    atomic_size_t lastStwSpecialCount;
    atomic_size_t lastStwMutatorCount;
    // Diagnostic-only breakdown of the last STW root scan (populated strictly
    // when GC_HELIX_DIAG_STW_US > 0; zero overhead in production).
    atomic_uint_fast64_t lastStwDiagStackBytes;
    atomic_uint_fast64_t lastStwDiagCustomBytes;
    atomic_uint_fast64_t lastStwDiagSpecialBytes;
    atomic_uint_fast64_t lastStwDiagDynBytes;
    atomic_uint_fast64_t lastStwDiagDynNs;

    // Grouping plan for current Old GC cycle & hardware-SIMD 4-bit TinyLFU
    // Old-region dirty-card mutation sketch (owned strictly by Old GC Phase 2
    // under `gcCycleLock`).
    HelixGroupPlan groupPlan;
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixFreqSketch oldCardHotSketch;

    // -------------------------------------------------------------------------
    // Lazy worker pool (normal concurrency + on-demand chasing mode core burst)
    // -------------------------------------------------------------------------
    _Alignas(HELIX_CACHE_LINE_SIZE) int envGcThreads;
    int envNprocsCap;
    // Live bidirectional container CPU-budget ceilings (atomic for TSan-clean
    // scale-up / scale-down updates from `RefreshCpuCapacity` without locks);
    // `hostPerfCoreCount` stays immutable after initial resolution so a pod
    // starting at 0.25c recovers true P-core topology upon vertical scale-up.
    atomic_int resolvedNprocs;
    atomic_int normalGcThreads;
    atomic_int chasingGcThreads;
    atomic_int perfCoreCount;
    int hostPerfCoreCount;
    // Immutable after HelixHeap_Init (written before any GC/mutator threads
    // exist); platform strategy table governs per-OS mobile/desktop/embedded
    // scheduling, QoS, spin-park, and decay parameters; runtime Eco<->
    // Interactive transitions mutate atomic `ecoInteractiveUntilNs` only.
    const HelixPlatformStrategy *platform;
    uint8_t powerMode;
    atomic_uint_fast64_t ecoInteractiveUntilNs;
    // Opt-in real-time game/UI frame-boundary VSync-slack hint state (Wave
    // 2B.4). Zero-initialized and untouched by apps that never call
    // `scalanative_GC_frame_hint`.
    atomic_uint_fast64_t lastFrameHintNs;
    atomic_uint_fast64_t frameLoopActiveUntilNs;
    atomic_uint_fast64_t frameHintCount;
    atomic_uint_fast64_t frameHintAssistSlices;
    atomic_bool threadCountsResolved;
    mutex_t workerSpawnLock;
    atomic_bool workerSpawnFailed;
    atomic_uint_fast64_t workerSpawnRetryAfterNs;
    int spawnedWorkerCount;
    atomic_int totalWorkerCount;
    atomic_bool workersShutdown;
    mutex_t taskDispatchLock;
    helix_mutex_t workerLock;
    helix_cond_t workerWakeCond;
    helix_cond_t workerDoneCond;
    int activeTask;
    uint64_t taskEpoch;
    int targetWorkersForTask;
    int maxTargetWorkersForTask;
    int runningWorkersForTask;
    int completedWorkersForTask;
    atomic_bool taskHasHelpers;
    // Cache-line isolated OWST spin-park wake signal & active-worker hint:
    // workers briefly spin on `workerSignalEpoch` between consecutive GC phases
    // (~50 us) to wake in ~0.5 us instead of ~200 us OS condvar latency, while
    // dropping to 0% CPU on idle via `workerWakeCond`. Keep
    // `runningWorkersHint` on a separate cache line so early-waking workers
    // updating `runningWorkersHint` never invalidate `workerSignalEpoch` for
    // spinning siblings.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t workerSignalEpoch;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int runningWorkersHint;
    _Alignas(HELIX_CACHE_LINE_SIZE)
        HelixWorkerSlot workerSlots[HELIX_MAX_GC_THREADS];
    thread_t workerThreads[HELIX_MAX_GC_THREADS];
    // Dual-domain cache-line-striped TryInstallForwarding presence counters
    // and emergency evacuation abort handshakes (`copyMem == NULL`), isolated
    // between YOUNG (0) and OLD (1) CSet domains so an abort on one side never
    // pollutes the other domain's forwarding state machine.
    HelixEvacCopierStripe evacCopierStripes[HELIX_EVAC_DOMAIN_COUNT]
                                           [HELIX_EVAC_COPIER_STRIPES];
    _Alignas(HELIX_CACHE_LINE_SIZE)
        atomic_uint_fast8_t evacAbortState[HELIX_EVAC_DOMAIN_COUNT];
    mutex_t evacAbortLock[HELIX_EVAC_DOMAIN_COUNT];
    // Writer-biased reader/writer exclusion gate serializing Full STW
    // compaction against concurrent Unmanaged FFI `pin` / `pin_raw_ptr` /
    // `pin_scoped` calls. Bit 31 = `HELIX_FULL_STW_PIN_GATE_WRITER` (held by
    // `collectFullSTWLocked`); bits 0..30 = active Unmanaged pinners inside
    // the short non-blocking pin entry path. Managed callers never touch this
    // field (zero fast-path overhead).
#define HELIX_FULL_STW_PIN_GATE_WRITER ((uint32_t)0x80000000U)
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) fullStwPinGate;
    // Count of Unmanaged / foreign threads currently inside a Step-1 CSet
    // evacuation (`scalanative_GC_helix_pin_raw_ptr` /
    // `scalanative_GC_pin_scoped`). Paired via an RC11/ARMv8 `seq_cst` Dekker
    // handshake with `HelixSynchronizer_stopThreads = true` in Finish-Young
    // and Finish-Group STW so From-Space is never drained or freed while an
    // Unmanaged thread is between `TryInstallForwarding` and global queue push.
    // Co-located on `fullStwPinGate`'s cold cache line (zero Managed overhead).
    _Atomic(uint32_t) unmanagedEvacInFlight;

    // Cooperative pause handshake for concurrent Old Phase 1 marking workers
    // so co-running Young GC can safely rewrite and
    // prune oldMarkQueue / satbQueue / oldWeakRefQueue at Finish-Young STW
    // before reclaiming Young CSet regions.
    helix_mutex_t oldMarkPauseLock;
    helix_cond_t oldMarkPauseCond;
    atomic_bool oldMarkPauseRequested;
    int oldMarkActiveWorkers;
    int oldMarkPausedWorkers;
    // Active worker rendezvous counters for parallel Old/Full marking and
    // parallel Young evacuation so sibling workers stay alive while initial
    // root objects fan out spans / shared half-chunks.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int oldMarkWorkingWorkers;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int youngEvacWorkingWorkers;

    // Cache-line isolated 64-bit parallel work cursors (supporting multi-TB
    // card counts without 32-bit overflow), plus dedicated Young card-scan
    // cursor so Young GC can co-run while Old GC holds taskDispatchLock.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t taskCursor;
    size_t taskLimit;
    // Persistent cursor for cursor-resumable preemptive Old Phase 4.2/4.3
    // slices (survives preemption for full-core Young GC).
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t oldPhase4Cursor;
    // Persistent cursor & limit for preemptible parallel Old metadata
    // pre-clear executed before raising `youngGcBlocked = true`.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t oldPreclearCursor;
    atomic_uint_fast32_t oldPreclearLimit;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t youngCardCursor;
    size_t youngCardLimit;
    uint32_t youngEvacWorkUnits;
    int lastTaskWorkerCount;
    // Runtime Work-Span Skew Diagnostic Gate: per-worker dirty card counters
    // written once at worker exit and aggregated after Young card sweep to
    // detect multi-core stragglers (`IF = P * max(W_i) / sum(W_i)`).
    _Alignas(HELIX_CACHE_LINE_SIZE)
        atomic_size_t youngWorkerCardsScanned[HELIX_MAX_GC_THREADS + 1];
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t lastYoungCardTotalScanned;
    atomic_uint_fast32_t lastYoungCardImbalancePermille;
    // Current-cycle Young card count updated on BOTH parallel dispatch and
    // `HELIX_WORKER_ID_FALLBACK` (consumed by `[HELIX_DIAG_YC]` without
    // breaking `sum(youngWorkerCardsScanned[]) == lastYoungCardTotalScanned`).
    atomic_size_t lastYoungCycleCardsScanned;
    // Last completed Young GC copied bytes, bailout cooldown, and telemetry
    // counters governing the work-bounded single-STW micro-Young fast path.
    atomic_uint_fast64_t lastYoungCopiedBytes;
    _Atomic(uint32_t) youngMicroStwCooldown;
    _Atomic(uint32_t) youngMicroStwBailStreak;
    atomic_uint_fast64_t youngMicroStwCompletedCount;
    atomic_uint_fast64_t youngMicroStwBailoutCount;
    // Full-phase zero-contention worker skew oracle: cache-line-padded slots
    // written once per worker at phase exit (synchronized via `workerLock`
    // rendezvous) and summarized per `HelixWorkerTask`.
    HelixWorkerMetrics workerMetrics[HELIX_MAX_GC_THREADS + 1];
    HelixTaskSkewReport taskSkewReports[HELIX_TASK_COUNT];
    // Scratch lists, side-table intrusive reclaim queues (preserving
    // `sizeof(HelixRegion) == 64`), and parallel dispatch state for O(1)-STW
    // streaming + on-demand single-region reclamation outside STW.
    uint32_t *youngReclaimIds;
    uint32_t *oldReclaimIds;
    uint32_t *reclaimNext;
    uint32_t reclaimYoungHead;
    uint32_t reclaimOldHead;
    uint32_t reclaimYoungQueuedCount;
    uint32_t reclaimOldQueuedCount;
    atomic_uint_fast32_t reclaimStealsInFlight;
    atomic_uint_fast32_t reclaimDrainsInFlight;
    const uint32_t *activeReclaimIds;
    uint32_t activeReclaimCount;
    bool activeReclaimClearOld;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t reclaimOnDemandSteals;
    atomic_uint_fast64_t reclaimStreamBatches;
    // FUGC-inspired deterministic ragged-safepoint SATB soft handshake:
    // keep read-mostly `satbHandshakeEpoch` on its own cache line isolated from
    // mutator-incremented `satbRaggedMutatorFlushes` telemetry so slow-path
    // epoch polling never experiences cross-core false-sharing invalidations.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) satbHandshakeEpoch;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t satbRaggedHandshakes;
    atomic_uint_fast64_t satbRaggedPreDrainsSaved;
    atomic_uint_fast64_t satbRaggedMutatorFlushes;
    atomic_uint_fast64_t satbRaggedMonotonicConverged;
    atomic_uint_fast64_t satbRaggedFallbacks;

    // Bitmap-segmented movable indirect GC root handles (`StableRef[T]`).
    HelixStableRefRegistry stableRefs;

    // -------------------------------------------------------------------------
    // Lazy background coordinator threads for asynchronous concurrent GC cycles
    // (bgThread = Young coordinator, oldBgThread = lazily spawned Old
    // coordinator so proactive Young GCs keep co-running during Old Phase 1-3)
    // -------------------------------------------------------------------------
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast8_t bgInitState;
    atomic_uint_fast8_t oldBgInitState;
    bool bgThreadStarted;
    bool oldBgThreadStarted;
    atomic_bool bgShutdown;
    atomic_bool bgRequestYoung;
    atomic_bool bgRequestOld;
    atomic_bool bgYoungRunning;
    atomic_bool bgOldRunning;
    helix_mutex_t bgLock;
    helix_cond_t bgWakeCond;
    helix_cond_t oldBgWakeCond;
    helix_cond_t bgDoneCond;
    // Caffeine-inspired wake coalescer protecting `oldBgWakeCond` against idle
    // decay wakeup storms (guarded strictly by `bgLock`; urgent Old GC,
    // shutdown, and periodic-GC updates bypass & cancel the pacer).
    HelixPacer idleDecayPacer;
    thread_t bgThread;
    thread_t oldBgThread;

    // Custom roots & weak slots & object tracer hook.
    HelixCustomRoots customRoots;
    atomic_flag weakSlotsLock;
    HelixWeakSlotRegion *weakSlotRegions;
    size_t weakSlotRegionCount;
    size_t weakSlotRegionCap;
    _Atomic(GC_ObjectTracerFn *) objectTracer;
    _Atomic(HelixPrefetchHandlesFn *) handlePrefetcher; // NULL for none
    _Atomic(HelixPrefetchHandlesFn *) slotPrefetcher;   // NULL for none

    // Cold off-heap compressed-reference 2-level radix intern table (1024
    // chunks x 1024 entries = 1M slots; lazily allocated on first off-heap ref
    // so normal programs pay zero memory, and lock-free O(1) on decode).
    mutex_t offheapRefLock;
    _Atomic(_Atomic(uintptr_t *) *) offheapRefChunks;
    _Atomic(uint32_t) offheapRefCount;
    uintptr_t *offheapHashKeys;
    uint32_t *offheapHashVals;
    uint32_t offheapHashCap;

    // Weak reference collected callback and async idle-period wakeup state.
    // Background GC threads cannot invoke managed Scala callbacks directly, so
    // clearing weak referents bumps `weakRefWakeEpoch` and signals
    // `weakRefWakeCond` to wake ReferenceRegistry's `@blocking` daemon thread
    // immediately even when all application mutators are idle.
    // `weakRefWakeUsers` packs READY in bit 31 and active lock-users in
    // bits 0..30 so `HelixHeap_Shutdown` closes entry first and never destroys
    // `weakRefWakeLock`/`weakRefWakeCond` while a waiter or signaler is inside.
#define HELIX_WEAK_WAKE_READY_BIT ((uint32_t)0x80000000U)
#define HELIX_WEAK_WAKE_USERS_MASK ((uint32_t)0x7FFFFFFFU)
    _Atomic(WeakReferencesCollectedCallback) weakRefCallback;
    atomic_bool weakRefsCollectedPending;
    atomic_bool clearSoftReferences;
    _Atomic(uint32_t) weakRefWakeUsers;
    atomic_uint_fast64_t weakRefWakeEpoch;
    _Atomic(uint32_t) weakRefWaiters;
    helix_mutex_t weakRefWakeLock;
    helix_cond_t weakRefWakeCond;
    atomic_bool weakRefWakeShutdown;

    // Opt-in runtime verification, FIFO region quarantine ring, stress-evac
    // pacing, micro-chaos race jitter, zero-extra-RAM Final-Mark shadow
    // checkmark verifier, per-class RTTI heap histogram, and clean-room
    // chaos/unique-stack stress mode (`HelixVerify.*`; zero hot-path overhead
    // when disabled). Isolated on a fresh cache line so hot
    // `scalanative_GC_yield` loads never false-share with mutable weak-ref
    // wakeup state above or `racePointsHit` / `quarantinePoisonedCount` below.
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_bool verifyEnabled;
    atomic_bool checkmarkEnabled;
    atomic_bool stressEvacEnabled;
    atomic_bool raceJitterEnabled;
    atomic_bool nocacheEnabled;
    atomic_bool quarantineProtNone;
    atomic_bool oomHprofDumpTaken;
    _Atomic(uint8_t) stressMode;
    _Atomic(uint32_t) quarantineCap;
    _Atomic(uint32_t) histogramTopN;
    _Atomic(uint32_t) explainRegionId;
    uint32_t quarantineHead;
    uint32_t quarantineCount;
    uint32_t quarantineProtMask;
    uint32_t quarantineRing[HELIX_QUARANTINE_MAX_CAP];
    // Exact RECLAIMING region accounting (protected by `regionLock`, or
    // single-threaded shutdown / post-fork child recovery) so
    // `HelixVerify_CheckSTW` catches orphaned RECLAIMING regions with zero
    // false positives during concurrent bg decay/shrink/pretouch/zeroing:
    // - `reclaimingDeferredCount`: regions transitioned to RECLAIMING by
    //   `HelixHeap_DeferFreeRegionSTW` awaiting
    //   `HelixVerify_ReleaseOrQuarantineBatch` (MUST be 0 at Full STW).
    // - `reclaimingTransientCount`: regions temporarily held in RECLAIMING
    //   across bounded lock-unlock-relock OS/zeroing/quarantine-evict windows.
    uint32_t reclaimingDeferredCount;
    uint32_t reclaimingTransientCount;
    // Active callers in `HelixHeap_RefillEmergencyReserve` between
    // `AllocRegion(RESERVED)` and `emergencyRegionId` install/return.
    _Atomic(uint32_t) reservedRefillInFlight;
    atomic_uint_fast64_t verifyPasses;
    atomic_uint_fast64_t checkmarkPasses;
    atomic_uint_fast64_t histogramPrints;
    atomic_uint_fast64_t quarantinePoisonedCount;
    atomic_uint_fast64_t racePointsHit;
    atomic_uint_fast64_t nocacheSlowAllocs;
    atomic_uint_fast64_t stressUniqueTriggers;
    atomic_uint_fast64_t stressUniqueSkipped;
    atomic_uint_fast32_t stressUniqueOccupied;
    atomic_uintptr_t stressUniqueTable;
    // Independent Init-Old-Mark t=0 root snapshot buffer (allocated & populated
    // ONLY when `GC_HELIX_CHECKMARK=1` is enabled; zero overhead when off).
    uintptr_t *checkmarkInitRoots;
    size_t checkmarkInitRootCount;
    size_t checkmarkInitRootCap;

    // Adaptive memory controller, cgroup v1/v2 awareness, lazy background
    // pre-touch, and GC_HELIX_MODE=none Epsilon state (`HelixMemoryControl.c`).
    HelixMemoryController memCtrl;

    // Pluggable memory backing store (default OS VM or Playdate/MCU No-MMU
    // SRAM/realloc backend) and active mapping registry released cleanly in
    // `HelixHeap_Shutdown` (eliminating 32-bit VA & No-MMU SRAM leaks).
    const HelixBackingStore *backingStore;
    HelixBackingMapping backingMappings[HELIX_MAX_BACKING_MAPPINGS];
    uint32_t backingMappingCount;
    bool oldSpanRingFromBacking;
    // Cold O(1) lock-free footprint ledgers:
    // - freeMuzzyRegionCount / freeCleanRegionCount mirror popcount of
    //   `freeMuzzyBitmap` and `freeColdBitmap & ~freeMuzzyBitmap` (maintained
    //   strictly under `regionLock`; read atomically by snapshots without
    //   lock).
    // - backingCategoryBytes sums mapped bytes per HelixBackingCategory
    //   (maintained on reserve/unmap; read atomically by snapshots).
    _Atomic(uint32_t) freeMuzzyRegionCount;
    _Atomic(uint32_t) freeCleanRegionCount;
    _Atomic(uint64_t) backingCategoryBytes[HELIX_BACKING_CAT_COUNT];

    bool initialized;
} HelixHeap;

extern HelixHeap helixHeap;

// Single cache-line barrier state exported to LLVM-generated fast paths
// (defined in HelixBarrier.c). Packing all barrier globals into one struct
// reduces per-function ARM64/x86_64 global address materialization from 7
// adrp/LEA instructions to 1 base pointer.
// Field layout MUST match `HelixBarriers.GCHelixStateStructTy`.
typedef struct HelixBarrierState {
    uint8_t evacActive;         // field 0: 1 while Young/Old evac CSet armed
    uint8_t markingActive;      // field 1: 1 while concurrent Old SATB active
    uint8_t weakProcFlags;      // field 2: HELIX_WEAK_PROC_{YOUNG,OLD} bitmask
    uint8_t regionShift;        // field 3: startup-immutable log2(regionSize)
    uintptr_t heapBase;         // field 4: startup-immutable heap base
    size_t heapSize;            // field 5: startup-immutable heap bytes
    uintptr_t heapDecodeBase;   // field 6: heapBase - (HEAP_MIN_ENC << shift)
    uintptr_t staticDecodeBase; // field 7: staticBase - (STATIC_TAG << shift)
    uint8_t *csetTable;         // field 8: startup-immutable CSet byte table
    uint8_t *cardTable;         // field 9: STW-swappable 512B dirty card table
    uint8_t *cardTableBias;     // field 10: cardTable - (heapBase >> 9)
} HelixBarrierState;

_Static_assert(sizeof(HelixBarrierState) <= 64,
               "HelixBarrierState must fit inside one 64-byte cache line");
_Static_assert(
    _Alignof(HelixBarrierState) >= 4,
    "HelixBarrierState must be >=4B aligned for LE packed 32-bit flag load");
_Static_assert(offsetof(HelixBarrierState, evacActive) == 0 &&
                   offsetof(HelixBarrierState, markingActive) == 1 &&
                   offsetof(HelixBarrierState, weakProcFlags) == 2 &&
                   offsetof(HelixBarrierState, regionShift) == 3,
               "HelixBarrierState leading flag byte offsets must match "
               "HelixLowering packed masks");
_Static_assert(offsetof(HelixBarrierState, heapBase) == sizeof(uintptr_t),
               "HelixBarrierState layout must match NIR StructValue ABI");

// Hidden, so that the load barriers in assembly can address it directly.
extern HELIX_INTERNAL HelixBarrierState scalanative_GC_helix_state;

#define scalanative_GC_helix_evac_active (scalanative_GC_helix_state.evacActive)
#define scalanative_GC_helix_marking_active                                    \
    (scalanative_GC_helix_state.markingActive)
#define scalanative_GC_helix_weak_proc_flags                                   \
    (scalanative_GC_helix_state.weakProcFlags)
#define scalanative_GC_helix_region_shift                                      \
    (scalanative_GC_helix_state.regionShift)
#define scalanative_GC_helix_heap_base (scalanative_GC_helix_state.heapBase)
#define scalanative_GC_helix_heap_size (scalanative_GC_helix_state.heapSize)
#define scalanative_GC_helix_heap_decode_base                                  \
    (scalanative_GC_helix_state.heapDecodeBase)
#define scalanative_GC_helix_static_decode_base                                \
    (scalanative_GC_helix_state.staticDecodeBase)
#define scalanative_GC_helix_cset_table (scalanative_GC_helix_state.csetTable)
#define scalanative_GC_helix_card_table (scalanative_GC_helix_state.cardTable)
#define scalanative_GC_helix_card_table_bias                                   \
    (scalanative_GC_helix_state.cardTableBias)

#include "HelixCompressedRefs.h"

// Inline address helpers.
static inline bool HelixHeap_ContainsAddr(const HelixHeap *heap,
                                          uintptr_t addr) {
    return (addr - heap->heapBase) < heap->heapMaxBytes;
}

static inline bool HelixHeap_ContainsPtr(const HelixHeap *heap,
                                         const void *ptr) {
    return HelixHeap_ContainsAddr(heap, (uintptr_t)ptr);
}

static inline uint32_t HelixHeap_RegionIndex(const HelixHeap *heap,
                                             uintptr_t addr) {
    return (uint32_t)((addr - heap->heapBase) >> heap->regionShift);
}

static inline HelixRegion *HelixHeap_RegionForAddr(HelixHeap *heap,
                                                   uintptr_t addr) {
    return &heap->regions[HelixHeap_RegionIndex(heap, addr)];
}

static inline size_t HelixHeap_GranuleIndex(const HelixHeap *heap,
                                            uintptr_t addr) {
    return (size_t)((addr - heap->heapBase) >> HELIX_BITMAP_GRANULARITY_SHIFT);
}

static inline size_t HelixHeap_CardIndex(const HelixHeap *heap,
                                         uintptr_t addr) {
    return (size_t)((addr - heap->heapBase) >> HELIX_CARD_SHIFT);
}

static inline uint32_t HelixHeap_SpanIndex(const HelixHeap *heap,
                                           uintptr_t addr) {
    return (uint32_t)((addr - heap->heapBase) >> HELIX_SPAN_SHIFT);
}

static inline uintptr_t HelixHeap_AddrForSpan(const HelixHeap *heap,
                                              uint32_t spanIdx) {
    return heap->heapBase + (((uintptr_t)spanIdx) << HELIX_SPAN_SHIFT);
}

static inline uintptr_t HelixHeap_AddrForGranule(const HelixHeap *heap,
                                                 size_t granule) {
    return heap->heapBase + (granule << HELIX_BITMAP_GRANULARITY_SHIFT);
}

static inline uintptr_t HelixHeap_AddrForCard(const HelixHeap *heap,
                                              size_t cardIdx) {
    return heap->heapBase + (cardIdx << HELIX_CARD_SHIFT);
}

static inline uint32_t HelixHeap_CommittedRegions(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->committedRegions, memory_order_acquire);
}

static inline void HelixHotFreeMag_Init(HelixHotFreeMag *mag) {
    for (uint32_t i = 0U; i < HELIX_HOT_FREE_MAG_CAP; i++) {
        atomic_init(&mag->slots[i], UINT32_MAX);
    }
    atomic_init(&mag->head, 0U);
    atomic_init(&mag->count, 0U);
    atomic_init(&mag->activePoppers, 0U);
    atomic_init(&mag->popHits, 0ULL);
    atomic_init(&mag->tail, 0U);
    atomic_init(&mag->draining, 0U);
    atomic_init(&mag->refillBatches, 0ULL);
    atomic_init(&mag->directSupplyCount, 0ULL);
}

static inline void HelixHotFreeMag_ResetAfterFork(HelixHotFreeMag *mag) {
    for (uint32_t i = 0U; i < HELIX_HOT_FREE_MAG_CAP; i++) {
        atomic_store_explicit(&mag->slots[i], UINT32_MAX, memory_order_relaxed);
    }
    atomic_store_explicit(&mag->head, 0U, memory_order_relaxed);
    atomic_store_explicit(&mag->count, 0U, memory_order_relaxed);
    atomic_store_explicit(&mag->activePoppers, 0U, memory_order_relaxed);
    atomic_store_explicit(&mag->popHits, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mag->tail, 0U, memory_order_relaxed);
    atomic_store_explicit(&mag->draining, 0U, memory_order_relaxed);
    atomic_store_explicit(&mag->refillBatches, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mag->directSupplyCount, 0ULL, memory_order_relaxed);
}

static inline void HelixActivePool_Init(HelixActiveRegionPool *pool) {
    for (uint32_t i = 0; i < HELIX_ACTIVE_REGION_STRIPES; i++) {
        atomic_init(&pool->slots[i], UINT32_MAX);
    }
    atomic_init(&pool->stripeCount, 1U);
    atomic_init(&pool->contentionCounter, 0U);
    pool->poolClass = HELIX_POOL_CLASS_MUTATOR_YOUNG;
    atomic_init(&pool->stripeRefillMask, 0U);
    atomic_init(&pool->contentionActive, 0U);
    atomic_init(&pool->idleQuietTicks, 0U);
}

static inline void HelixActivePool_InitCopy(HelixActiveRegionPool *pool) {
    HelixActivePool_Init(pool);
    pool->poolClass = HELIX_POOL_CLASS_GC_COPY;
}

static inline void HelixActivePool_InitRawPtr(HelixActiveRegionPool *pool) {
    HelixActivePool_Init(pool);
    pool->poolClass = HELIX_POOL_CLASS_RAW_PTR;
}

static inline void HelixActivePool_InitPinned(HelixActiveRegionPool *pool) {
    HelixActivePool_Init(pool);
    pool->poolClass = HELIX_POOL_CLASS_PINNED;
}

static inline void HelixActivePool_ResetSlots(HelixActiveRegionPool *pool) {
    for (uint32_t i = 0; i < HELIX_ACTIVE_REGION_STRIPES; i++) {
        atomic_store_explicit(&pool->slots[i], UINT32_MAX,
                              memory_order_release);
    }
}

static inline void HelixActivePool_ResetAll(HelixActiveRegionPool *pool) {
    HelixActivePool_ResetSlots(pool);
    atomic_store_explicit(&pool->stripeCount, 1U, memory_order_release);
    atomic_store_explicit(&pool->contentionCounter, 0U, memory_order_relaxed);
    atomic_store_explicit(&pool->stripeRefillMask, 0U, memory_order_release);
    atomic_store_explicit(&pool->contentionActive, 0U, memory_order_relaxed);
    atomic_store_explicit(&pool->idleQuietTicks, 0U, memory_order_relaxed);
}

static inline void HelixActivePool_ClearRegion(HelixActiveRegionPool *pool,
                                               uint32_t regionId) {
    for (uint32_t i = 0; i < HELIX_ACTIVE_REGION_STRIPES; i++) {
        if (LIKELY(atomic_load_explicit(&pool->slots[i],
                                        memory_order_acquire) != regionId)) {
            continue;
        }
        uint32_t expected = regionId;
        atomic_compare_exchange_strong_explicit(
            &pool->slots[i], &expected, UINT32_MAX, memory_order_acq_rel,
            memory_order_relaxed);
    }
}

static inline void HelixActivePool_PruneUnpinnedSlotsSTW(
    HelixActiveRegionPool *pool, const HelixHeap *heap, uint32_t committed) {
    uint32_t occupied = 0U;
    uint32_t lastSlot = 0U;
    uint32_t lastId = UINT32_MAX;
    for (uint32_t i = 0U; i < HELIX_ACTIVE_REGION_STRIPES; i++) {
        uint32_t pinId =
            atomic_load_explicit(&pool->slots[i], memory_order_relaxed);
        if (pinId != UINT32_MAX &&
            (pinId >= committed ||
             atomic_load_explicit(&heap->regions[pinId].permanentPinCount,
                                  memory_order_relaxed) == 0U)) {
            atomic_store_explicit(&pool->slots[i], UINT32_MAX,
                                  memory_order_release);
        } else if (pinId != UINT32_MAX) {
            occupied++;
            lastSlot = i;
            lastId = pinId;
        }
    }
    // Collapse pinned pool back to 1 stripe once at most 1 stripe remains
    // pinned (migrating a lone non-zero survivor into stripe 0) so transient
    // multi-threaded BlobArray spikes never permanently widen pinned stripes.
    if (occupied <= 1U) {
        if (occupied == 1U && lastSlot > 0U) {
            atomic_store_explicit(&pool->slots[0], lastId,
                                  memory_order_release);
            atomic_store_explicit(&pool->slots[lastSlot], UINT32_MAX,
                                  memory_order_release);
        }
        if (atomic_load_explicit(&pool->stripeCount, memory_order_relaxed) >
            1U) {
            atomic_store_explicit(&pool->stripeCount, 1U, memory_order_release);
            atomic_store_explicit(&pool->contentionCounter, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&pool->contentionActive, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&pool->idleQuietTicks, 0U,
                                  memory_order_relaxed);
        }
    }
}

// Increment a region's `permanentPinCount` and, on its 0 -> 1 transition while
// already in `HELIX_REGION_OLD`, record a newly permanently-pinned Old region
// for early Old-Mark triggering (`permPinOldNewSinceMajorGc`). Regions pinned
// while in `YOUNG`/`YOUNG_SURVIVOR` are accounted exactly once when Init-Young
// STW tenures them in-place to `HELIX_REGION_OLD`.
static inline void HelixHeap_RecordPermanentPin(HelixHeap *heap, HelixRegion *r,
                                                bool updateFinalMarkHint) {
    uint32_t prevPins = HelixRegion_AddPermanentPinReturnPrev(r);
    if (prevPins == 0U) {
        HelixRegionState rSt = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_acquire);
        if (rSt == HELIX_REGION_OLD) {
            atomic_fetch_add_explicit(&heap->permPinOldNewSinceMajorGc, 1U,
                                      memory_order_release);
        } else if (rSt == HELIX_REGION_YOUNG ||
                   rSt == HELIX_REGION_YOUNG_SURVIVOR) {
            if (!atomic_load_explicit(&heap->youngPermPinSeen,
                                      memory_order_relaxed)) {
                atomic_store_explicit(&heap->youngPermPinSeen, true,
                                      memory_order_release);
            }
            if (!atomic_load_explicit(&heap->youngLeafSegregationActive,
                                      memory_order_relaxed)) {
                atomic_store_explicit(&heap->youngLeafSegregationActive, true,
                                      memory_order_release);
            }
        }
    }
    if (updateFinalMarkHint &&
        atomic_load_explicit(&heap->lastFinalMarkPinnedRegions,
                             memory_order_relaxed) < 65536U) {
        atomic_fetch_add_explicit(&heap->lastFinalMarkPinnedRegions, 1U,
                                  memory_order_release);
    }
}

// Lock-free monotonic ratchet-down of `externalMemoryBaselineBytes` when
// off-heap direct buffers are freed (`deltaBytes < 0`), preventing stale
// post-GC baseline snapshots from sticking above live external bytes.
static inline void HelixHeap_RatchetExternalBaselineDown(HelixHeap *heap,
                                                         uint64_t capBytes) {
    uint64_t curBase = atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                            memory_order_seq_cst);
    while (curBase > capBytes) {
        if (atomic_compare_exchange_weak_explicit(
                &heap->externalMemoryBaselineBytes, &curBase, capBytes,
                memory_order_seq_cst, memory_order_seq_cst)) {
            break;
        }
    }
}

// Reconcile off-heap external memory baseline and exponential anti-thrashing
// backoff at the end of an Old GC or Full STW cycle. Pairs via `seq_cst`
// Dekker handshake on `(externalMemoryBaselineBytes,
// externalMemoryReleaseEpoch)` with concurrent
// `scalanative_GC_add_memory_pressure` releases so a cleaner thread freeing
// buffers right after Final-Mark STW is never clobbered by a stale baseline
// store.
static inline void HelixHeap_CompleteExternalMemoryGcCycle(
    HelixHeap *heap, uint64_t preMarkExtBytes, uint64_t preMarkRelEpoch) {
    uint64_t curRelEpoch = atomic_load_explicit(
        &heap->externalMemoryReleaseEpoch, memory_order_acquire);
    uint64_t curExt =
        atomic_load_explicit(&heap->externalMemoryBytes, memory_order_acquire);
    if (curRelEpoch != preMarkRelEpoch || curExt < preMarkExtBytes) {
        atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, 0U,
                              memory_order_release);
        HelixHeap_RatchetExternalBaselineDown(heap, curExt);
        return;
    }
    if (curExt == 0ULL) {
        atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, 0U,
                              memory_order_release);
        HelixHeap_RatchetExternalBaselineDown(heap, 0ULL);
        return;
    }
    uint64_t prevBase = atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                             memory_order_acquire);
    if (curExt <= prevBase) {
        // Live direct buffer pool stayed at or below its already-anchored
        // baseline across an unrelated managed-heap Old GC: preserve current
        // backoff sensitivity without spurious desensitization.
        return;
    }
    uint32_t prevZero = atomic_load_explicit(&heap->consecutiveZeroExtOldGcs,
                                             memory_order_relaxed);
    uint32_t nextZero = (prevZero < HELIX_EXTERNAL_MEM_MAX_BACKOFF_SHIFT)
                            ? (prevZero + 1U)
                            : HELIX_EXTERNAL_MEM_MAX_BACKOFF_SHIFT;
    atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, nextZero,
                          memory_order_seq_cst);
    atomic_store_explicit(&heap->externalMemoryBaselineBytes, curExt,
                          memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&heap->externalMemoryReleaseEpoch,
                                      memory_order_seq_cst) != curRelEpoch)) {
        uint64_t latestExt = atomic_load_explicit(&heap->externalMemoryBytes,
                                                  memory_order_acquire);
        atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, 0U,
                              memory_order_release);
        HelixHeap_RatchetExternalBaselineDown(heap, latestExt);
    }
}

static inline void HelixHeap_ResetSurvivorAgeSlots(HelixHeap *heap) {
    for (uint32_t a = 0; a < HELIX_MAX_PROMOTION_AGE; a++) {
        atomic_store_explicit(&heap->activeSurvivorByAge[a], UINT32_MAX,
                              memory_order_release);
    }
}

static inline void HelixHeap_ClearSurvivorAgeRegion(HelixHeap *heap,
                                                    uint32_t regionId) {
    for (uint32_t a = 0; a < HELIX_MAX_PROMOTION_AGE; a++) {
        if (LIKELY(atomic_load_explicit(&heap->activeSurvivorByAge[a],
                                        memory_order_acquire) != regionId)) {
            continue;
        }
        uint32_t expected = regionId;
        atomic_compare_exchange_strong_explicit(
            &heap->activeSurvivorByAge[a], &expected, UINT32_MAX,
            memory_order_acq_rel, memory_order_relaxed);
    }
}

int HelixHeap_CurrentCpuId(void);

// Pure cache-local stripe selector shared by HelixActivePool_PreferredStripe
// and unit tests: uses Linux sched_getcpu() (vDSO fast path on modern kernels)
// when available (`cpuId >= 0`) so carrier threads and GC workers pack into
// CPU-local active regions (matching hardware concurrency and keeping
// alternating even/odd NUMA nodes disjoint), falling back to a 64-bit
// golden-ratio mix of `fallbackSalt` elsewhere.
static inline uint32_t HelixHeap_SelectStripe(int cpuId, uintptr_t fallbackSalt,
                                              uint32_t stripeCount) {
    if (LIKELY(stripeCount <= 1U)) {
        return 0U;
    }
    uint32_t idx;
    if (cpuId >= 0) {
        idx = (uint32_t)cpuId;
    } else {
        uint64_t x = (uint64_t)(fallbackSalt >> 6);
        x ^= x >> 11;
        idx = (uint32_t)((x * 11400714819323198485ULL) >> 58);
    }
    if (LIKELY((stripeCount & (stripeCount - 1U)) == 0U)) {
        return idx & (stripeCount - 1U);
    }
    return idx % stripeCount;
}

// SplitMix64 / Caffeine StripedBuffer.mix64 avalanche mixer.
static inline uint64_t HelixHeap_Mix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// Marsaglia xorshift32 probe advancement (bijection on non-zero uint32_t).
static inline uint32_t HelixHeap_Xorshift32(uint32_t p) {
    if (UNLIKELY(p == 0U)) {
        p = 0x9e3779b9U;
    }
    p ^= p << 13;
    p ^= p >> 17;
    p ^= p << 5;
    return p;
}

static inline uint32_t HelixHeap_SeedPoolProbe(uintptr_t salt, uint32_t seq) {
    uint64_t seed = (uint64_t)salt ^ ((uint64_t)seq * 0x9e3779b97f4a7c15ULL);
    uint64_t z = HelixHeap_Mix64(seed);
    uint32_t p = (uint32_t)z ^ (uint32_t)(z >> 32);
    return (p != 0U) ? p : 0x9e3779b9U;
}

// Pure stripe selector combining hardware CPU locality (`cpuId >= 0` on Linux)
// with Caffeine StripedBuffer/Striped64 collision-rehash probes:
// - When `cpuId >= 0` and `probe == 0` (uncollided), returns `cpuId % stripes`
//   preserving NUMA/core-local packing.
// - Once a genuine CAS collision advances `probe != 0`, mixes `(cpuId ^ probe)`
//   so colliding threads immediately separate onto disjoint stripes.
// - When `cpuId < 0` (macOS/iOS/Windows), uses `probe` directly when seeded,
//   or falls back to `HelixHeap_Mix64(fallbackSalt)`.
static inline uint32_t HelixHeap_SelectStripeWithProbe(int cpuId,
                                                       uint32_t probe,
                                                       uintptr_t fallbackSalt,
                                                       uint32_t stripeCount) {
    if (LIKELY(stripeCount <= 1U)) {
        return 0U;
    }
    uint32_t idx;
    if (cpuId >= 0) {
        idx = (uint32_t)cpuId ^ probe;
    } else if (probe != 0U) {
        idx = probe;
    } else {
        uint64_t z = HelixHeap_Mix64((uint64_t)fallbackSalt);
        idx = (uint32_t)z ^ (uint32_t)(z >> 32);
    }
    if (LIKELY((stripeCount & (stripeCount - 1U)) == 0U)) {
        return idx & (stripeCount - 1U);
    }
    return idx % stripeCount;
}

// Advance `*probe` on genuine CAS collision, guaranteeing that when
// `stripeCount >= 2` the newly selected stripe differs from the colliding
// stripe on the very next retry (avoiding 25-50% same-stripe repeats on 2/4
// stripe pools).
static inline void HelixHeap_RehashPoolProbe(uint32_t *probe, int cpuId,
                                             uintptr_t salt, uint32_t seq,
                                             uint32_t stripeCount) {
    if (UNLIKELY(probe == NULL || stripeCount <= 1U)) {
        return;
    }
    uint32_t cur = *probe;
    uint32_t oldIdx =
        HelixHeap_SelectStripeWithProbe(cpuId, cur, salt, stripeCount);
    uint32_t next = (cur == 0U) ? HelixHeap_SeedPoolProbe(salt, seq)
                                : HelixHeap_Xorshift32(cur);
    uint32_t newIdx =
        HelixHeap_SelectStripeWithProbe(cpuId, next, salt, stripeCount);
    if (newIdx == oldIdx) {
        next ^= 1U;
        if (UNLIKELY(next == 0U)) {
            next = 0x9e3779b8U;
            if (HelixHeap_SelectStripeWithProbe(cpuId, next, salt,
                                                stripeCount) == oldIdx) {
                next = 0x9e3779b9U;
            }
        }
    }
    *probe = next;
}

// Fast zero-TLS/zero-vDSO stripe hash for per-object evacuation copier
// counters (`evacCopierStripes[domain][64]`): folds bit 23 (8 MiB Linux
// pthread stack stride) into the multiplicative mix so 16-64 threads at
// identical call depth spread cleanly instead of collapsing onto 1-2 stripes.
static inline uint32_t HelixHeap_SelectEvacStripe(uintptr_t stackAddr) {
    uint64_t x = (uint64_t)(stackAddr >> 12);
    x ^= x >> 11;
    return (uint32_t)((x * 11400714819323198485ULL) >> 58) &
           (HELIX_EVAC_COPIER_STRIPES - 1U);
}

// Atomically record a dirty card in `oldDeltaCards` and its 64-card (32 KiB)
// `oldDeltaBundle` summary bit (`oldDeltaCards[c] != 0 => bundle[c >> 6] ==
// 1`).
static inline void HelixHeap_MarkOldDeltaCard(HelixHeap *heap, size_t cardIdx) {
    if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[cardIdx],
                             memory_order_relaxed) == HELIX_CARD_CLEAN) {
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[cardIdx],
                              HELIX_CARD_DIRTY, memory_order_release);
    }
    if (LIKELY(heap->oldDeltaBundle.words != NULL)) {
        size_t bundleIdx = cardIdx >> 6;
        if (!HelixBitmap_TestRelaxed(&heap->oldDeltaBundle, bundleIdx)) {
            HelixBitmap_SetAtomic(&heap->oldDeltaBundle, bundleIdx);
        }
    }
}

static inline void HelixHeap_MarkOldDeltaCardMask64(HelixHeap *heap,
                                                    size_t alignedBaseCard,
                                                    uint64_t dirtyMask) {
    if (dirtyMask == 0ULL || heap->oldDeltaCards == NULL) {
        return;
    }
    uint64_t m = dirtyMask;
    while (m != 0ULL) {
        unsigned k = HelixSwar_Ctz64(m);
        m = HelixSwar_ClearLowestBit64(m);
        size_t c = alignedBaseCard + (size_t)k;
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                 memory_order_relaxed) == HELIX_CARD_CLEAN) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                  HELIX_CARD_DIRTY, memory_order_release);
        }
    }
    if (LIKELY(heap->oldDeltaBundle.words != NULL)) {
        size_t bundleIdx = alignedBaseCard >> 6;
        if (!HelixBitmap_TestRelaxed(&heap->oldDeltaBundle, bundleIdx)) {
            HelixBitmap_SetAtomic(&heap->oldDeltaBundle, bundleIdx);
        }
    }
}

static inline void HelixHeap_MarkOldDeltaCardRange(HelixHeap *heap,
                                                   size_t startCard,
                                                   size_t cardCount) {
    if (cardCount == 0U || heap->oldDeltaCards == NULL) {
        return;
    }
    memset(&heap->oldDeltaCards[startCard], HELIX_CARD_DIRTY, cardCount);
    if (LIKELY(heap->oldDeltaBundle.words != NULL)) {
        size_t firstB = startCard >> 6;
        size_t lastB = (startCard + cardCount - 1U) >> 6;
        for (size_t b = firstB; b <= lastB; b++) {
            if (!HelixBitmap_TestRelaxed(&heap->oldDeltaBundle, b)) {
                HelixBitmap_SetAtomic(&heap->oldDeltaBundle, b);
            }
        }
    }
}

static inline void HelixHeap_ResolveNumaThreadLocality(const HelixHeap *heap,
                                                       int cpuId,
                                                       uintptr_t fallbackSalt,
                                                       int *outNumaSlot,
                                                       uint32_t *outLocalRank) {
    if (heap == NULL || heap->numaNodeCount <= 1U) {
        *outNumaSlot = -1;
        *outLocalRank = (cpuId >= 0) ? (uint32_t)cpuId : 0U;
        return;
    }
    if (cpuId >= 0) {
        uint32_t uCpu = (uint32_t)cpuId;
        if (LIKELY(uCpu < HELIX_NUMA_MAX_CPUS)) {
            int8_t mapped = heap->numaCpuToSlot[uCpu];
            if (LIKELY(mapped >= 0)) {
                *outNumaSlot = (int)mapped;
                *outLocalRank = (uint32_t)heap->numaCpuLocalRank[uCpu];
                return;
            }
        }
        *outNumaSlot = (int)(uCpu % heap->numaNodeCount);
        *outLocalRank = uCpu / heap->numaNodeCount;
        return;
    }
    if (heap->numaPolicyMode == HELIX_NUMA_MODE_SIMULATED) {
        uint64_t z = HelixHeap_Mix64((uint64_t)fallbackSalt);
        *outNumaSlot = (int)((uint32_t)z % heap->numaNodeCount);
        *outLocalRank = (uint32_t)(z >> 32);
        return;
    }
    *outNumaSlot = -1;
    *outLocalRank = 0U;
}

static inline int HelixHeap_CurrentNumaSlot(const HelixHeap *heap,
                                            uintptr_t fallbackSalt) {
    int slot = -1;
    uint32_t rank = 0U;
    HelixHeap_ResolveNumaThreadLocality(heap, HelixHeap_CurrentCpuId(),
                                        fallbackSalt, &slot, &rank);
    return slot;
}

static inline uint32_t
HelixHeap_SelectStripeForHeapWithProbe(const HelixHeap *heap, int cpuId,
                                       uint32_t probe, uintptr_t fallbackSalt,
                                       uint32_t stripeCount) {
    if (LIKELY(stripeCount <= 1U)) {
        return 0U;
    }
    if (heap != NULL && heap->numaNodeCount > 1U) {
        int numaSlot = -1;
        uint32_t localRank = 0U;
        HelixHeap_ResolveNumaThreadLocality(heap, cpuId, fallbackSalt,
                                            &numaSlot, &localRank);
        if (numaSlot >= 0) {
            uint32_t s = HelixPolicy_SelectNumaStripe(
                numaSlot, localRank, probe, stripeCount, heap->numaNodeCount);
            if (s != UINT32_MAX) {
                return s;
            }
        }
    }
    return HelixHeap_SelectStripeWithProbe(cpuId, probe, fallbackSalt,
                                           stripeCount);
}

static inline void HelixHeap_RehashPoolProbeForHeap(const HelixHeap *heap,
                                                    uint32_t *probe, int cpuId,
                                                    uintptr_t salt,
                                                    uint32_t seq,
                                                    uint32_t stripeCount) {
    if (UNLIKELY(probe == NULL || stripeCount <= 1U)) {
        return;
    }
    uint32_t cur = *probe;
    uint32_t oldIdx = HelixHeap_SelectStripeForHeapWithProbe(heap, cpuId, cur,
                                                             salt, stripeCount);
    uint32_t next = (cur == 0U) ? HelixHeap_SeedPoolProbe(salt, seq)
                                : HelixHeap_Xorshift32(cur);
    uint32_t newIdx = HelixHeap_SelectStripeForHeapWithProbe(heap, cpuId, next,
                                                             salt, stripeCount);
    if (newIdx == oldIdx) {
        next ^= 1U;
        if (UNLIKELY(next == 0U)) {
            next = 0x9e3779b8U;
            if (HelixHeap_SelectStripeForHeapWithProbe(heap, cpuId, next, salt,
                                                       stripeCount) == oldIdx) {
                next = 0x9e3779b9U;
            }
        }
    }
    *probe = next;
}

void HelixHeap_ConfigureSyntheticNumaForTestEx(HelixHeap *heap,
                                               uint32_t nodeCount,
                                               uint32_t cpusPerSocketBlock,
                                               uint8_t configMode);

void HelixHeap_ConfigureSyntheticNumaForTest(HelixHeap *heap,
                                             uint32_t nodeCount,
                                             uint32_t cpusPerSocketBlock);

static inline uint32_t
HelixActivePool_PreferredStripe(const HelixActiveRegionPool *pool,
                                uintptr_t threadSalt) {
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (LIKELY(stripes <= 1U)) {
        return 0U;
    }
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES)) {
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    }
    return HelixHeap_SelectStripe(HelixHeap_CurrentCpuId(), threadSalt,
                                  stripes);
}

static inline uint32_t
HelixActivePool_MaxStripesFor(const HelixHeap *heap,
                              const HelixActiveRegionPool *pool,
                              uint32_t committed) {
    uint64_t commBytes = (uint64_t)committed << heap->regionShift;
    // Adaptive multi-tier busy-region stripe ceiling:
    // - Mutator Young pool scales up to 16 stripes for high-core-count
    // carriers;
    // - GC Copy pools (Survivor / Old / Old-Leaf) stay compact on < 512 MiB
    //   heaps (1 stripe) to eliminate small-heap fragmentation across copy
    //   pools;
    // - RawPtr pool stays at 1 stripe on <= 32 MiB and expands lazily
    //   1->2->4->8;
    // - Pinned pool stays at 1 stripe on <= 32 MiB and expands lazily 1->2
    //   (> 32 MiB, >= 32 regions) -> 4 (>= 128 MiB, >= 128 regions) under
    //   sustained BlobArray contention, collapsing back to 1 when unpinned.
    uint32_t maxAllowed = 1U;
    if (pool->poolClass == HELIX_POOL_CLASS_GC_COPY) {
        if (commBytes >= (16ULL << 30) && committed >= 1024U) {
            maxAllowed = (heap != NULL && heap->numaNodeCount > 8U) ? 16U : 8U;
        } else if (commBytes >= (4ULL << 30) && committed >= 512U) {
            maxAllowed = 4U;
        } else if (commBytes >= (512ULL << 20) && committed >= 256U) {
            maxAllowed = 2U;
        }
    } else if (pool->poolClass == HELIX_POOL_CLASS_RAW_PTR) {
        if (commBytes >= (512ULL << 20) && committed >= 512U) {
            maxAllowed = 8U;
        } else if (commBytes >= (64ULL << 20) && committed >= 128U) {
            maxAllowed = 4U;
        } else if (commBytes > (32ULL << 20) && committed >= 32U) {
            maxAllowed = 2U;
        }
    } else if (pool->poolClass == HELIX_POOL_CLASS_PINNED) {
        if (commBytes >= (128ULL << 20) && committed >= 128U) {
            maxAllowed = 4U;
        } else if (commBytes > (32ULL << 20) && committed >= 32U) {
            maxAllowed = 2U;
        }
    } else {
        if (commBytes >= (4ULL << 30) && committed >= 512U) {
            maxAllowed = 16U;
        } else if (commBytes >= (1ULL << 30) && committed >= 256U) {
            maxAllowed = 8U;
        } else if (commBytes >= (128ULL << 20) && committed >= 128U) {
            maxAllowed = 4U;
        } else if (commBytes > (32ULL << 20) && committed >= 32U) {
            maxAllowed = 2U;
        }
    }
    if (maxAllowed > HELIX_ACTIVE_REGION_STRIPES) {
        maxAllowed = HELIX_ACTIVE_REGION_STRIPES;
    }
    // Law 6 (Active Pool Physical Concurrency Coupling):
    // Once host/container CPU capacity is resolved, cap active pool stripes to
    // physical parallel CAS actors (e.g. 1 stripe on 0.25c..1.0c containers,
    // eliminating 4-8x active-region tail fragmentation), while never dropping
    // below the active NUMA socket floor (`numaNodeCount`).
    if (heap != NULL && atomic_load_explicit(&heap->threadCountsResolved,
                                             memory_order_acquire)) {
        uint32_t cpuCap = HelixPolicy_ComputeCpuStripeCap(
            HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl),
            pool->poolClass == HELIX_POOL_CLASS_GC_COPY);
        uint32_t numaFloor =
            heap->numaNodeCount > 1U ? heap->numaNodeCount : 1U;
        if (cpuCap < numaFloor) {
            cpuCap = numaFloor;
        }
        if (maxAllowed > cpuCap) {
            maxAllowed = cpuCap;
        }
    }
    return maxAllowed;
}

static inline uint32_t
HelixActivePool_MinStripesFor(const HelixHeap *heap,
                              const HelixActiveRegionPool *pool,
                              uint32_t committed) {
    if (heap == NULL || pool == NULL || heap->numaNodeCount <= 1U) {
        return 1U;
    }
    if (pool->poolClass != HELIX_POOL_CLASS_MUTATOR_YOUNG &&
        pool->poolClass != HELIX_POOL_CLASS_GC_COPY) {
        return 1U;
    }
    uint32_t maxAllowed = HelixActivePool_MaxStripesFor(heap, pool, committed);
    return HelixPolicy_MinimumActiveStripes(maxAllowed, heap->numaNodeCount);
}

static inline void HelixActivePool_NoteContention(const HelixHeap *heap,
                                                  HelixActiveRegionPool *pool,
                                                  uint32_t retries) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    bool directBumpPool = (pool->poolClass == HELIX_POOL_CLASS_RAW_PTR ||
                           pool->poolClass == HELIX_POOL_CLASS_PINNED);
    if (retries == 0U || (!directBumpPool && retries < 2U))
        return;
    // Zero-RFO TTAS contention epoch mark placed strictly BEFORE max-stripe
    // early returns so active pools saturated at `maxAllowed` never sawtooth-
    // contract during sustained multi-core load. Also reset any accumulated
    // quiet ticks with a zero-RFO TTAS guard.
    if (atomic_load_explicit(&pool->contentionActive, memory_order_relaxed) ==
        0U) {
        atomic_store_explicit(&pool->contentionActive, 1U,
                              memory_order_relaxed);
    }
    if (atomic_load_explicit(&pool->idleQuietTicks, memory_order_relaxed) !=
        0U) {
        atomic_store_explicit(&pool->idleQuietTicks, 0U, memory_order_relaxed);
    }
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (stripes >= HELIX_ACTIVE_REGION_STRIPES)
        return;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t maxAllowed = HelixActivePool_MaxStripesFor(heap, pool, committed);
    uint32_t threshold =
        (pool->poolClass == HELIX_POOL_CLASS_RAW_PTR)
            ? 8U
            : ((pool->poolClass == HELIX_POOL_CLASS_PINNED) ? 32U : 16U);
    if (stripes >= maxAllowed)
        return;
    uint32_t total = atomic_fetch_add_explicit(&pool->contentionCounter,
                                               retries, memory_order_relaxed) +
                     retries;
    if (total >= threshold) {
        uint32_t nextStripes = stripes << 1;
        if (nextStripes > maxAllowed)
            nextStripes = maxAllowed;
        if (atomic_compare_exchange_strong_explicit(
                &pool->stripeCount, &stripes, nextStripes, memory_order_acq_rel,
                memory_order_relaxed)) {
            atomic_store_explicit(&pool->contentionCounter, 0U,
                                  memory_order_relaxed);
        }
    }
#else
    (void)heap;
    (void)pool;
    (void)retries;
#endif
}

// Pure bidirectional MIMD idle-contraction state step (shared by runtime
// background idle maintenance, unit tests, and formal checkers):
// halves `stripeCount` after `requiredQuietTicks` consecutive zero-contention
// idle ticks (default 2 ticks = 3.0 s) while keeping sustained contention
// completely oscillation-free.
static inline uint32_t HelixActivePool_ComputeNextIdleStripesEx(
    uint32_t curStripes, uint32_t wasContended, uint32_t prevQuietTicks,
    uint32_t requiredQuietTicks, uint32_t *outNextQuietTicks) {
    if (requiredQuietTicks == 0U) {
        requiredQuietTicks = 1U;
    }
    uint32_t clamped = curStripes;
    if (clamped < 1U) {
        clamped = 1U;
    } else if (clamped > HELIX_ACTIVE_REGION_STRIPES) {
        clamped = HELIX_ACTIVE_REGION_STRIPES;
    }
    if (clamped <= 1U || wasContended != 0U) {
        if (outNextQuietTicks != NULL) {
            *outNextQuietTicks = 0U;
        }
        return clamped;
    }
    uint32_t q = prevQuietTicks + 1U;
    if (q >= requiredQuietTicks) {
        if (outNextQuietTicks != NULL) {
            *outNextQuietTicks = 0U;
        }
        uint32_t next = clamped >> 1;
        return next >= 1U ? next : 1U;
    }
    if (outNextQuietTicks != NULL) {
        *outNextQuietTicks = q;
    }
    return clamped;
}

static inline uint32_t HelixActivePool_ComputeNextIdleStripes(
    uint32_t curStripes, uint32_t wasContended, uint32_t prevQuietTicks,
    uint32_t *outNextQuietTicks) {
    return HelixActivePool_ComputeNextIdleStripesEx(
        curStripes, wasContended, prevQuietTicks, 2U, outNextQuietTicks);
}

static inline bool
HelixActivePool_HasContractibleStripes(const HelixActiveRegionPool *pool) {
    if (pool == NULL || pool->poolClass == HELIX_POOL_CLASS_PINNED) {
        return false;
    }
    return atomic_load_explicit(&pool->stripeCount, memory_order_acquire) > 1U;
}

// Lock-free sweep of retired upper hint slots `[activeStripes,
// HELIX_ACTIVE_REGION_STRIPES)` for non-pinned pools: skips already-empty
// slots with zero RMWs and acquires the per-stripe `stripeRefillMask` try-lock
// bit (`acq_rel` / `release`) before clearing `slots[i]` so retired-slot clears
// establish strict RC11 happens-before with any concurrent slow-path refiller.
static inline bool
HelixActivePool_SweepRetiredSlots(HelixActiveRegionPool *pool,
                                  uint32_t activeStripes) {
    if (pool == NULL || pool->poolClass == HELIX_POOL_CLASS_PINNED) {
        return false;
    }
    if (activeStripes < 1U) {
        activeStripes = 1U;
    } else if (activeStripes >= HELIX_ACTIVE_REGION_STRIPES) {
        return false;
    }
    bool clearedAny = false;
    for (uint32_t i = activeStripes; i < HELIX_ACTIVE_REGION_STRIPES; i++) {
        if (atomic_load_explicit(&pool->slots[i], memory_order_acquire) ==
            UINT32_MAX) {
            continue;
        }
        uint32_t bit = 1U << i;
        if ((atomic_fetch_or_explicit(&pool->stripeRefillMask, bit,
                                      memory_order_acq_rel) &
             bit) != 0U) {
            continue;
        }
        uint32_t rId =
            atomic_load_explicit(&pool->slots[i], memory_order_acquire);
        if (rId != UINT32_MAX) {
            if (atomic_compare_exchange_strong_explicit(
                    &pool->slots[i], &rId, UINT32_MAX, memory_order_acq_rel,
                    memory_order_relaxed)) {
                clearedAny = true;
            }
        }
        atomic_fetch_and_explicit(&pool->stripeRefillMask, ~bit,
                                  memory_order_release);
    }
    return clearedAny;
}

// Lock-free idle stripe contraction for non-pinned active pools: halves
// `stripeCount` after `requiredQuiescentTicks` consecutive quiet idle ticks
// (zero `contentionActive`, zero `contentionCounter`, zero active
// `stripeRefillMask`) and CAS-clears retired upper hint slots `[activeStripes,
// HELIX_ACTIVE_REGION_STRIPES)`. Retired regions remain registered in
// `youngRegionBitmap` / `scannableRegionBitmap` for normal GC reclamation.
static inline bool
HelixActivePool_ContractOnIdleFloorEx(HelixActiveRegionPool *pool,
                                      uint32_t requiredQuiescentTicks,
                                      uint32_t minStripes) {
    if (pool == NULL || pool->poolClass == HELIX_POOL_CLASS_PINNED) {
        return false;
    }
    if (requiredQuiescentTicks == 0U) {
        requiredQuiescentTicks = 1U;
    }
    if (minStripes < 1U) {
        minStripes = 1U;
    } else if (minStripes > HELIX_ACTIVE_REGION_STRIPES) {
        minStripes = HELIX_ACTIVE_REGION_STRIPES;
    }
    uint32_t cur =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (cur <= minStripes) {
        if (atomic_load_explicit(&pool->contentionActive,
                                 memory_order_relaxed) != 0U) {
            atomic_store_explicit(&pool->contentionActive, 0U,
                                  memory_order_relaxed);
        }
        if (atomic_load_explicit(&pool->contentionCounter,
                                 memory_order_relaxed) != 0U) {
            atomic_store_explicit(&pool->contentionCounter, 0U,
                                  memory_order_relaxed);
        }
        if (atomic_load_explicit(&pool->idleQuietTicks, memory_order_relaxed) !=
            0U) {
            atomic_store_explicit(&pool->idleQuietTicks, 0U,
                                  memory_order_relaxed);
        }
        (void)HelixActivePool_SweepRetiredSlots(pool, cur < 1U ? 1U : cur);
        return false;
    }
    uint32_t wasActive = atomic_exchange_explicit(&pool->contentionActive, 0U,
                                                  memory_order_acq_rel);
    uint32_t recentCounter = atomic_exchange_explicit(&pool->contentionCounter,
                                                      0U, memory_order_acq_rel);
    uint32_t refillMask =
        atomic_load_explicit(&pool->stripeRefillMask, memory_order_acquire);
    uint32_t contended =
        (wasActive != 0U || recentCounter != 0U || refillMask != 0U) ? 1U : 0U;
    uint32_t prevQ =
        atomic_load_explicit(&pool->idleQuietTicks, memory_order_relaxed);
    uint32_t nextQ = 0U;
    uint32_t nextStripes = HelixActivePool_ComputeNextIdleStripesEx(
        cur, contended, prevQ, requiredQuiescentTicks, &nextQ);
    if (nextStripes < minStripes) {
        nextStripes = minStripes;
    }
    atomic_store_explicit(&pool->idleQuietTicks, nextQ, memory_order_relaxed);

    bool contracted = false;
    uint32_t activeStripes = cur;
    if (activeStripes > HELIX_ACTIVE_REGION_STRIPES) {
        activeStripes = HELIX_ACTIVE_REGION_STRIPES;
    }
    if (nextStripes < cur) {
        uint32_t expected = cur;
        if (atomic_compare_exchange_strong_explicit(
                &pool->stripeCount, &expected, nextStripes,
                memory_order_acq_rel, memory_order_relaxed)) {
            atomic_store_explicit(&pool->contentionCounter, 0U,
                                  memory_order_relaxed);
            activeStripes = nextStripes;
            contracted = true;
        }
    }

    (void)HelixActivePool_SweepRetiredSlots(pool, activeStripes);
    return contracted;
}

static inline bool
HelixActivePool_ContractOnIdleEx(HelixActiveRegionPool *pool,
                                 uint32_t requiredQuiescentTicks) {
    return HelixActivePool_ContractOnIdleFloorEx(pool, requiredQuiescentTicks,
                                                 1U);
}

static inline bool HelixActivePool_ContractOnIdle(HelixActiveRegionPool *pool) {
    return HelixActivePool_ContractOnIdleFloorEx(pool, 2U, 1U);
}

static inline size_t
HelixActivePool_TotalRemainingBytes(const HelixHeap *heap,
                                    const HelixActiveRegionPool *pool) {
    size_t total = 0U;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (stripes < 1U) {
        stripes = 1U;
    } else if (stripes > HELIX_ACTIVE_REGION_STRIPES) {
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    }
    uint32_t seen[HELIX_ACTIVE_REGION_STRIPES];
    uint32_t seenCount = 0U;
    for (uint32_t i = 0; i < stripes; i++) {
        uint32_t rId =
            atomic_load_explicit(&pool->slots[i], memory_order_relaxed);
        if (rId == UINT32_MAX || rId >= committed)
            continue;
        bool dup = false;
        for (uint32_t k = 0; k < seenCount; k++) {
            if (seen[k] == rId) {
                dup = true;
                break;
            }
        }
        if (dup)
            continue;
        seen[seenCount++] = rId;
        uintptr_t cEnd =
            HelixRegion_End(heap->heapBase, heap->regionShift, rId);
        uintptr_t cTop =
            atomic_load_explicit(&heap->regions[rId].top, memory_order_relaxed);
        if (cEnd > cTop) {
            total += (size_t)(cEnd - cTop);
        }
    }
    return total;
}

// Single authoritative effective heap ceiling (`min(softMaxCeiling,
// maxRegions)`, where `softMaxCeiling` is clamped >= `minRegions` on update)
// shared by Redline pacing, Young GC CSet/growable budgeting, and evacuation
// reserve sizing so allocator and collector never disagree on remaining growth
// headroom.
static inline uint32_t HelixHeap_EffectiveMaxRegions(const HelixHeap *heap) {
    uint32_t maxR = heap->maxRegions;
    uint32_t softCeil = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl);
    if (softCeil > 0U && softCeil < maxR) {
        maxR = softCeil;
    }
    return maxR;
}

// Dynamic evacuation reserve: 6.25% of committed regions (minimum 2 regions)
// when committed heap cannot grow further toward `EffectiveMaxRegions`, or
// minimum 2 regions while heap still has growth headroom, ensuring concurrent
// Young / Old Group evacuation always has To-Space headroom before mutators
// stall.
static inline uint32_t
HelixHeap_MinFreeReserveForCommitted(const HelixHeap *heap,
                                     uint32_t committed) {
    return HelixPolicy_MinFreeReserveForCommitted(
        committed, HelixHeap_EffectiveMaxRegions(heap));
}

static inline uint32_t HelixHeap_MinFreeReserveRegions(const HelixHeap *heap) {
    return HelixHeap_MinFreeReserveForCommitted(
        heap, HelixHeap_CommittedRegions(heap));
}

static inline uint32_t
HelixHeap_EffectiveMutatorMinFree(const HelixHeap *heap) {
    uint32_t base = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t youngRes = atomic_load_explicit(&heap->activeYoungToSpaceReserve,
                                             memory_order_acquire);
    uint32_t oldRes = atomic_load_explicit(&heap->activeOldGroupToSpaceReserve,
                                           memory_order_acquire);
    uint32_t activeRes = youngRes + oldRes;
    return activeRes > base ? activeRes : base;
}

static inline uint32_t
HelixHeap_LastNonEvacuableYoungRegions(const HelixHeap *heap) {
    uint32_t yPin = atomic_load_explicit(&heap->lastYoungPinnedRegions,
                                         memory_order_acquire);
    uint32_t yEmpty = atomic_load_explicit(&heap->lastYoungEmptyRegions,
                                           memory_order_acquire);
    uint64_t sum = (uint64_t)yPin + (uint64_t)yEmpty;
    return sum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)sum;
}

// Returns true when at least one unreserved free or growable region exists
// outside Old Phase 4's protected To-Space reserve so preempting Old Phase 4
// for a Young GC can evacuate `csetCount > 0` instead of spinning a no-op STW.
static inline bool HelixHeap_HasUnreservedYoungRoom(const HelixHeap *heap) {
    uint32_t freeNow =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t oldRes = atomic_load_explicit(&heap->activeOldGroupToSpaceReserve,
                                           memory_order_acquire);
    return (freeNow > oldRes) ||
           (HelixHeap_CommittedRegions(heap) < heap->maxRegions);
}

static inline size_t HelixHeap_CommittedCards(const HelixHeap *heap) {
    return ((size_t)HelixHeap_CommittedRegions(heap))
           << (heap->regionShift - HELIX_CARD_SHIFT);
}

static inline size_t HelixHeap_CommittedGranules(const HelixHeap *heap) {
    return ((size_t)HelixHeap_CommittedRegions(heap))
           << (heap->regionShift - HELIX_BITMAP_GRANULARITY_SHIFT);
}

static inline size_t HelixHeap_CommittedSpans(const HelixHeap *heap) {
    return ((size_t)HelixHeap_CommittedRegions(heap))
           << (heap->regionShift - HELIX_SPAN_SHIFT);
}

// Effective Phase 4.2 evacuation chunk shift: 64 KiB
// (`HELIX_OLD_EVAC_CHUNK_SHIFT`) on standard regions (>= 64 KiB), or
// `heap->regionShift` on 16-32 KiB micro-regions so `chunksPerRegion =
// regionSize >> chunkShift >= 1`.
static inline uint32_t HelixHeap_OldEvacChunkShift(const HelixHeap *heap) {
    return heap->regionShift < HELIX_OLD_EVAC_CHUNK_SHIFT
               ? heap->regionShift
               : HELIX_OLD_EVAC_CHUNK_SHIFT;
}

// O(1) head-region lookup for a 4x Logical Medium Super-Region:
// `SUPER_CONT` regions store their offset `k in {1, 2, 3}` in `humongousSpan`
// BEFORE publishing `HELIX_REGION_FLAG_SUPER_CONT` via `memory_order_release`;
// readers acquire-load `regionFlags` via `HelixRegion_HasFlag`.
static inline uint32_t HelixHeap_SuperHeadId(const HelixHeap *heap,
                                             uint32_t rIdx) {
    const HelixRegion *r = &heap->regions[rIdx];
    if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT))) {
        uint32_t off = r->humongousSpan;
#ifdef GC_ASSERTIONS
        assert(off > 0U && off < HELIX_MEDIUM_SUPER_SPAN && off <= rIdx);
#endif
        if (off > 0U && off < HELIX_MEDIUM_SUPER_SPAN && off <= rIdx) {
            return rIdx - off;
        }
    }
    return rIdx;
}

static inline bool HelixHeap_IsMediumSuperEligibleSize(const HelixHeap *heap,
                                                       size_t alignedSize) {
    return heap->maxRegions >= (HELIX_MEDIUM_SUPER_SPAN * 4U) &&
           alignedSize > (heap->regionSize >> 1) &&
           alignedSize <= (heap->regionSize * 2U);
}

static inline void HelixMediumPool_Init(HelixMediumSuperPool *pool) {
    mutex_init(&pool->lock);
    atomic_init(&pool->activeMask, 0U);
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS; i++) {
        pool->slots[i].cursor = 0U;
        pool->slots[i].limit = 0U;
        pool->slots[i].fill = HELIX_MEDIUM_FILL_COPY;
        atomic_init(&pool->slots[i].headId, UINT32_MAX);
    }
}

static inline void HelixMediumPool_AfterForkChild(HelixMediumSuperPool *pool) {
    mutex_init(&pool->lock);
    atomic_store_explicit(&pool->activeMask, 0U, memory_order_relaxed);
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS; i++) {
        pool->slots[i].cursor = 0U;
        pool->slots[i].limit = 0U;
        pool->slots[i].fill = HELIX_MEDIUM_FILL_COPY;
        atomic_store_explicit(&pool->slots[i].headId, UINT32_MAX,
                              memory_order_relaxed);
    }
}

static inline void HelixMediumPool_Reset(HelixMediumSuperPool *pool) {
    if (atomic_load_explicit(&pool->activeMask, memory_order_acquire) == 0U) {
        return;
    }
    mutex_lock(&pool->lock);
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS; i++) {
        pool->slots[i].cursor = 0U;
        pool->slots[i].limit = 0U;
        pool->slots[i].fill = HELIX_MEDIUM_FILL_COPY;
        atomic_store_explicit(&pool->slots[i].headId, UINT32_MAX,
                              memory_order_release);
    }
    atomic_store_explicit(&pool->activeMask, 0U, memory_order_release);
    mutex_unlock(&pool->lock);
}

static inline void HelixMediumPool_ClearRegion(HelixMediumSuperPool *pool,
                                               uint32_t regionId) {
    if (atomic_load_explicit(&pool->activeMask, memory_order_acquire) == 0U) {
        return;
    }
    bool maybeHit = false;
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS; i++) {
        uint32_t cur =
            atomic_load_explicit(&pool->slots[i].headId, memory_order_acquire);
        if (cur != UINT32_MAX && regionId >= cur &&
            regionId < cur + HELIX_MEDIUM_SUPER_SPAN) {
            maybeHit = true;
            break;
        }
    }
    if (!maybeHit) {
        return;
    }
    mutex_lock(&pool->lock);
    uint32_t mask = 0U;
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS; i++) {
        uint32_t curLocked =
            atomic_load_explicit(&pool->slots[i].headId, memory_order_relaxed);
        if (curLocked != UINT32_MAX && regionId >= curLocked &&
            regionId < curLocked + HELIX_MEDIUM_SUPER_SPAN) {
            pool->slots[i].cursor = 0U;
            pool->slots[i].limit = 0U;
            pool->slots[i].fill = HELIX_MEDIUM_FILL_COPY;
            atomic_store_explicit(&pool->slots[i].headId, UINT32_MAX,
                                  memory_order_release);
        } else if (curLocked != UINT32_MAX) {
            mask |= (1U << i);
        }
    }
    atomic_store_explicit(&pool->activeMask, mask, memory_order_release);
    mutex_unlock(&pool->lock);
}

static inline size_t
HelixMediumPool_MaxSlotRemainingBytes(HelixMediumSuperPool *pool) {
    if (atomic_load_explicit(&pool->activeMask, memory_order_acquire) == 0U) {
        return 0U;
    }
    mutex_lock(&pool->lock);
    size_t maxRem = 0U;
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS; i++) {
        if (atomic_load_explicit(&pool->slots[i].headId,
                                 memory_order_relaxed) != UINT32_MAX &&
            pool->slots[i].limit > pool->slots[i].cursor) {
            size_t rem = (size_t)(pool->slots[i].limit - pool->slots[i].cursor);
            if (rem > maxRem) {
                maxRem = rem;
            }
        }
    }
    mutex_unlock(&pool->lock);
    return maxRem;
}

static inline uint32_t
HelixMediumPool_CollectActiveHeads(const HelixMediumSuperPool *pool,
                                   uint32_t *outIds, uint32_t maxOut) {
    if (atomic_load_explicit(&pool->activeMask, memory_order_acquire) == 0U) {
        return 0U;
    }
    uint32_t n = 0U;
    for (uint32_t i = 0U; i < HELIX_MEDIUM_POOL_SLOTS && n < maxOut; i++) {
        uint32_t h =
            atomic_load_explicit(&pool->slots[i].headId, memory_order_acquire);
        if (h != UINT32_MAX) {
            outIds[n++] = h;
        }
    }
    return n;
}

#define HELIX_ECO_BURST_INTERVAL_NS                                            \
    50000000ULL // < 50 ms between GCs => active UI burst
#define HELIX_ECO_BOOST_HYSTERESIS_NS                                          \
    500000000ULL // 500 ms low-latency interactive hold

// Resolve effective Helix power profile from optional runtime env override
// (`GC_HELIX_POWER_MODE=auto|performance|eco`) and compile-time default
// (`SCALANATIVE_GC_CONFIG_POWER_MODE`). Never returns AUTO.
HelixPowerMode HelixHeap_ResolvePowerMode(const char *envVal,
                                          int compileDefault);

// Activity-hysteresis governor for Eco mode: stays ultra-low-power during
// idle/standby/background work and shifts instantly into low-latency
// interactive mode for the active platform's hysteresis window whenever an
// allocation burst or stall arrives.
static inline void HelixHeap_NoteEcoActivity(HelixHeap *heap, uint64_t nowNs,
                                             uint64_t gcIntervalNs,
                                             bool forceBoost) {
    if (LIKELY(heap->powerMode != HELIX_POWER_MODE_ECO)) {
        return;
    }
    const HelixPlatformStrategy *strat = heap->platform;
    uint64_t burstThreshNs = strat != NULL
                                 ? strat->ecoInteractiveBurstThresholdNs
                                 : HELIX_ECO_BURST_INTERVAL_NS;
    uint64_t holdNs = strat != NULL ? strat->ecoInteractiveHysteresisNs
                                    : HELIX_ECO_BOOST_HYSTERESIS_NS;
    if (forceBoost || gcIntervalNs < burstThreshNs) {
        uint64_t until =
            (nowNs <= UINT64_MAX - holdNs) ? (nowNs + holdNs) : UINT64_MAX;
        uint64_t cur = atomic_load_explicit(&heap->ecoInteractiveUntilNs,
                                            memory_order_relaxed);
        while (until > cur && !atomic_compare_exchange_weak_explicit(
                                  &heap->ecoInteractiveUntilNs, &cur, until,
                                  memory_order_relaxed, memory_order_relaxed)) {
        }
    }
}

static inline bool HelixHeap_IsEcoInteractiveBoostActive(const HelixHeap *heap,
                                                         uint64_t nowNs) {
    if (LIKELY(heap->powerMode != HELIX_POWER_MODE_ECO)) {
        return false;
    }
    uint64_t until = atomic_load_explicit(&heap->ecoInteractiveUntilNs,
                                          memory_order_relaxed);
    return until > 0ULL && nowNs < until;
}

// Heap lifecycle & region management (implemented in HelixHeap.c).
uint32_t HelixHeap_ChooseRegionShift(size_t minHeapBytes, size_t maxHeapBytes,
                                     size_t configuredRegionSize);

#define HELIX_THP_PAGE_SIZE ((size_t)2U << 20)

// Pure THP policy & metadata mapping geometry helpers (used directly by
// HelixHeap_Init and mapAlignedOrExit, and unit-tested across small/large
// heap and sub-2 MiB tail cases on all platforms).
bool HelixHeap_ShouldEnableThp(size_t maxHeapSize, size_t regionSize,
                               long thpEnvValue);
bool HelixHeap_ShouldEnableSubRegionThpCoalesce(size_t maxHeapSize,
                                                size_t regionSize,
                                                long thpEnvValue);
bool HelixHeap_LinuxThpDefragIsSync(const char *buf, size_t len);

static inline bool HelixHeap_ResolveThpMapping(size_t size, size_t alignment,
                                               size_t pageSize, bool thpEnabled,
                                               size_t *outRounded,
                                               size_t *outAlignment,
                                               size_t *outThpPrefixLen) {
    if (pageSize == 0U) {
        pageSize = 4096U;
    }
    size_t rawSize = size > 0U ? size : 1U;
    size_t rounded = Helix_AlignUp(rawSize, pageSize);
    if (rounded < rawSize) {
        return false;
    }
    size_t effAlign = alignment;
    if (thpEnabled && rounded >= HELIX_THP_PAGE_SIZE &&
        pageSize <= HELIX_THP_PAGE_SIZE && effAlign < HELIX_THP_PAGE_SIZE) {
        effAlign = HELIX_THP_PAGE_SIZE;
    }
    size_t thpLen = 0U;
    if (thpEnabled && rounded >= HELIX_THP_PAGE_SIZE &&
        effAlign >= HELIX_THP_PAGE_SIZE &&
        (effAlign & (HELIX_THP_PAGE_SIZE - 1U)) == 0U) {
        thpLen = rounded & ~(HELIX_THP_PAGE_SIZE - 1U);
    }
    *outRounded = rounded;
    *outAlignment = effAlign;
    *outThpPrefixLen = thpLen;
    return true;
}
HELIX_COLD void HelixHeap_Init(HelixHeap *heap, size_t minHeapSize,
                               size_t maxHeapSize);
HELIX_COLD void HelixHeap_Shutdown(HelixHeap *heap);
void HelixHeap_FlushDiagnosticsOnExit(void);
HELIX_COLD void HelixHeap_AfterForkChild(HelixHeap *heap);
void HelixHeap_EnsureYoungMetadata(HelixHeap *heap);
void HelixHeap_EnsureOldMetadata(HelixHeap *heap);
bool HelixHeap_EnsureGroupRSet(HelixHeap *heap, uint32_t groupIdx);

// Write-once lazy metadata publication guards: `HelixHeap_EnsureYoungMetadata`
// and `HelixHeap_EnsureOldMetadata` reserve full `maxRegions`-sized metadata
// slices once under `metadataLock`, commit any initial Windows pages, and
// publish `*MetadataReady = true` with `memory_order_release` (pointers are
// never reallocated/rewritten during heap growth; only cleared on quiesced
// `HelixHeap_Shutdown`). Concurrent readers outside `metadataLock` must acquire
// these predicates before reading any lazily mapped table pointer.
static inline bool HelixHeap_HasYoungMetadata(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->youngMetadataReady,
                                memory_order_acquire);
}

static inline bool HelixHeap_HasYoungPinProbeBitmap(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->youngPinProbeReady,
                                memory_order_acquire);
}

// True iff an Init-Young STW conservative root word pointing into
// Young/Survivor region `r` must be captured into `youngPinnedRootWords`
// (rather than skipping after the first `HELIX_CYCLE_PIN_YOUNG` stamp) so `r`
// can use exact live-object tracing instead of
// `HELIX_REGION_FLAG_YOUNG_FULL_SCAN`.
static inline bool
HelixHeap_ShouldCaptureYoungPinnedRootSTW(const HelixHeap *heap,
                                          const HelixRegion *r) {
    // Do NOT gate capture on mutable `transientPinCount`: an Unmanaged FFI
    // thread can call `unpin_scoped` (1 -> 0) between Init-Young STW root scan
    // and the CSet arming loop; capturing conservative root words regardless
    // avoids lost roots while `permanentPinCount` and region flags stay
    // monotone across Init-Young STW.
    return heap->youngPinnedRootCaptureActive &&
           heap->youngPinnedRootWords != NULL &&
           !atomic_load_explicit(&heap->youngPinnedRootOverflow,
                                 memory_order_relaxed) &&
           !HelixRegion_HasFlagRelaxed(
               r, HELIX_REGION_FLAG_LEAF | HELIX_REGION_FLAG_RAW_PTR |
                      HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN) &&
           atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) ==
               0U;
}

static inline void HelixHeap_RecordYoungPinnedRootWordSTW(HelixHeap *heap,
                                                          uintptr_t word) {
    if (UNLIKELY(atomic_load_explicit(&heap->youngPinnedRootOverflow,
                                      memory_order_relaxed))) {
        return;
    }
    uint32_t idx = atomic_fetch_add_explicit(&heap->youngPinnedRootCount, 1U,
                                             memory_order_relaxed);
    if (LIKELY(idx < HELIX_YOUNG_PINNED_ROOT_CAP)) {
        heap->youngPinnedRootWords[idx] = word;
    } else {
        atomic_store_explicit(&heap->youngPinnedRootOverflow, true,
                              memory_order_relaxed);
    }
}

// Atomically latch an armed `HELIX_CSET_YOUNG_PINNED` region into
// `HELIX_CSET_YOUNG_PINNED_LATCHED` via `CAS(3 -> 5)`. Because the latch lives
// in the same byte that Finish-Young STW disarms with
// `atomic_exchange(NONE, seq_cst)`, a preempted Unmanaged/FFI thread waking up
// after disarm (or after in-place tenuring to `OLD` / Full STW) fails the CAS
// harmlessly with zero mutation to `r->cyclePinned` or `csetTable[rIdx]`.
static inline void HelixHeap_LatchYoungPinnedCSet(HelixHeap *heap,
                                                  uint32_t rIdx) {
    uint8_t expected = HELIX_CSET_YOUNG_PINNED;
    (void)atomic_compare_exchange_strong_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[rIdx], &expected,
        HELIX_CSET_YOUNG_PINNED_LATCHED, memory_order_seq_cst,
        memory_order_acquire);
}

// Weak/special preservation check for BOTH `LEAF` and non-`LEAF`
// `HELIX_CSET_YOUNG_PINNED` regions. Whenever a region is preserved due to a
// transient FFI pin (`transientPinCount > 0`), monotonically latches
// `csetTable[rIdx]` (`3 -> 5`) via CAS so Finish-Young STW unconditionally
// preserves/rescues the region even if the racing FFI thread observes
// `csetTable == NONE` and drops `transientPinCount` back to 0 before Finish-
// Young reads it (verified by GenMC Kernels #40 & #42).
static inline bool HelixHeap_IsYoungPinnedPreservedAndLatch(HelixHeap *heap,
                                                            uint32_t rIdx) {
    uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_acquire);
    if (cset == HELIX_CSET_YOUNG_PINNED_LATCHED) {
        return true;
    }
    HelixRegion *r = &heap->regions[rIdx];
    if ((atomic_load_explicit(&r->cyclePinned, memory_order_acquire) &
         HELIX_CYCLE_PIN_YOUNG) != 0U) {
        return true;
    }
    if (atomic_load_explicit(&r->transientPinCount, memory_order_acquire) >
        0U) {
        HelixHeap_LatchYoungPinnedCSet(heap, rIdx);
        return true;
    }
    return false;
}

static inline bool HelixHeap_HasOldMetadata(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->oldMetadataReady, memory_order_acquire);
}

void HelixHeap_EnsureYoungPinProbeBitmap(HelixHeap *heap);
typedef enum HelixOomReason {
    HELIX_OOM_HEAP_SPACE = 0,
    HELIX_OOM_STALL_TIMEOUT = 1
} HelixOomReason;

void HelixHeap_RefillEmergencyReserve(HelixHeap *heap);
__attribute__((noreturn)) void HelixHeap_ThrowOutOfMemory(HelixHeap *heap);
__attribute__((noreturn)) void
HelixHeap_ThrowOutOfMemoryReason(HelixHeap *heap, HelixOomReason reason);
HelixRegion *HelixHeap_AllocRegion(HelixHeap *heap, HelixRegionState newState,
                                   uint8_t age, bool allowReserve);
HelixRegion *HelixHeap_AllocHumongousRegions(HelixHeap *heap, uint32_t span);
HelixRegion *HelixHeap_AllocHumongousRegionsEx(HelixHeap *heap, uint32_t span,
                                               bool allowReserve);
bool HelixHeap_HasContiguousFreeRun(HelixHeap *heap, uint32_t span);
bool HelixHeap_HasContiguousFreeRunEx(HelixHeap *heap, uint32_t span,
                                      bool allowReserve);
uint32_t HelixHeap_CountDisjointFreeRunsEx(HelixHeap *heap, uint32_t span,
                                           bool allowReserve);
void HelixHeap_FreeRegion(HelixHeap *heap, uint32_t regionId);
void HelixHeap_FreeHumongous(HelixHeap *heap, uint32_t startRegionId);
void HelixHeap_DeferFreeRegionSTW(HelixHeap *heap, uint32_t regionId);
void HelixHeap_DeferFreeYoungBatchSTW(HelixHeap *heap,
                                      const uint32_t *regionIds, uint32_t count,
                                      bool clearOldTables);
void HelixHeap_DeferFreeOldBatchSTW(HelixHeap *heap, const uint32_t *regionIds,
                                    uint32_t count);
void HelixHeap_TenureAllYoungEagerLeafSTW(HelixHeap *heap);

static inline uint32_t HelixHeap_YoungEagerLeafRegions(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->youngEagerLeafRegionCount,
                                memory_order_relaxed);
}

static inline uint32_t HelixHeap_SpanHeadId(const HelixHeap *heap,
                                            uint32_t rIdx) {
    const HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (st == HELIX_REGION_HUMONGOUS_CONT || HelixRegion_IsSuperCont(r)) {
        uint32_t off = r->humongousSpan;
        if (LIKELY(off > 0U && off <= rIdx)) {
            return rIdx - off;
        }
    }
    return rIdx;
}

static inline uint32_t HelixHeap_SpanLength(const HelixHeap *heap,
                                            uint32_t headId) {
    const HelixRegion *r = &heap->regions[headId];
    if (HelixRegion_IsSuperHead(r)) {
        return HELIX_MEDIUM_SUPER_SPAN;
    }
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (st == HELIX_REGION_HUMONGOUS_START) {
        uint32_t sp = r->humongousSpan;
        return sp > 0U ? sp : 1U;
    }
    return 1U;
}

static inline bool HelixHeap_IsYoungEagerSpanPinned(const HelixHeap *heap,
                                                    uint32_t headId,
                                                    uint32_t span,
                                                    memory_order order) {
    uint32_t comm = HelixHeap_CommittedRegions(heap);
    if (span == 0U || headId >= comm || span > comm - headId) {
        return true;
    }
    for (uint32_t k = 0U; k < span; k++) {
        const HelixRegion *rk = &heap->regions[headId + k];
        if (atomic_load_explicit(&rk->transientPinCount, order) > 0U ||
            atomic_load_explicit(&rk->permanentPinCount, order) > 0U ||
            (atomic_load_explicit(&rk->cyclePinned, memory_order_acquire) &
             HELIX_CYCLE_PIN_YOUNG) != 0U) {
            return true;
        }
    }
    return false;
}

static inline bool HelixHeap_IsYoungEagerSpanAlive(HelixHeap *heap,
                                                   uint32_t headId,
                                                   uint32_t span,
                                                   memory_order pinOrder) {
    // Check every constituent region's pin counters STRICTLY BEFORE span-head
    // `HELIX_REGION_FLAG_LEAF_HIT` (`acquire`), pairing with a concurrent
    // Unmanaged/FFI pinner (`transientPin++ (sc) -> load cset (sc) ->
    // LEAF_HIT=1 (acq_rel) -> transientPin-- (rel)`). When a WeakRef/WeakSlot
    // check preserves the span due to an active pin, monotonically latch
    // `HELIX_REGION_FLAG_LEAF_HIT` on `headId` so Finish-Young cannot reclaim
    // the span if the FFI pinner observes `cset == NONE` and unpins before
    // Finish-Young inspects `transientPinCount`.
    if (HelixHeap_IsYoungEagerSpanPinned(heap, headId, span, pinOrder)) {
        HelixRegion_SetFlag(&heap->regions[headId], HELIX_REGION_FLAG_LEAF_HIT);
        return true;
    }
    return HelixRegion_HasFlag(&heap->regions[headId],
                               HELIX_REGION_FLAG_LEAF_HIT);
}
void HelixHeap_DrainHotFreeMagLocked(HelixHeap *heap);
void HelixHeap_ReleaseFreeRegionsBatchLocked(HelixHeap *heap,
                                             const uint32_t *ids,
                                             uint32_t count,
                                             bool allowDirectSupply);

// Quiesce any in-flight Unmanaged/foreign Step-1 CSet evacuations inside
// Finish-Young / Reclaim-Young / Finish-Group STW (strictly after
// `HelixSynchronizer_AcquireBlocking` has `seq_cst`-published
// `HelixSynchronizer_stopThreads = true`) before draining global queues and
// reclaiming From-Space regions.
static inline void HelixHeap_WaitUnmanagedEvacQuiesceSTW(HelixHeap *heap) {
    while (UNLIKELY(atomic_load_explicit(&heap->unmanagedEvacInFlight,
                                         memory_order_seq_cst) != 0U)) {
        Helix_CpuPause();
    }
}
void HelixHeap_ClearRegionMetadata(HelixHeap *heap, uint32_t regionId,
                                   bool clearOldTables);
void HelixHeap_DrainQueuedReclaim(HelixHeap *heap, bool clearOldTables);
void HelixHeap_FinishDeferredReclaim(HelixHeap *heap, const uint32_t *regionIds,
                                     uint32_t count, bool clearOldTables);
void HelixHeap_WorkerReclaimRegions(HelixHeap *heap, int workerId);

static inline void HelixHeap_RecordWorkerMetrics(HelixHeap *heap, int workerId,
                                                 uint64_t workUnits,
                                                 uint64_t bytesProcessed,
                                                 uint64_t stallSpins) {
    if (workerId >= 0 && workerId <= HELIX_MAX_GC_THREADS) {
        heap->workerMetrics[workerId].workUnits = workUnits;
        heap->workerMetrics[workerId].bytesProcessed = bytesProcessed;
        heap->workerMetrics[workerId].stallSpins = stallSpins;
    }
}
bool HelixHeap_TryGrow(HelixHeap *heap, uint32_t additionalRegions);
void HelixHeap_AccountRegionStateChange(HelixHeap *heap,
                                        HelixRegionState oldState,
                                        HelixRegionState newState);
void HelixHeap_DecayFreeRegions(HelixHeap *heap);
void HelixHeap_DecayFreeRegionsMode(HelixHeap *heap, bool aggressive);
// Release the free regions after an Old GC that started at `startNs` and ended
// at `endNs`. A background cycle that follows the last one closely only
// schedules the release: a program that allocates in Old steadily writes these
// regions again before the next cycle.
void HelixHeap_DecayAfterOldGC(HelixHeap *heap, bool callerIsMutator,
                               uint64_t startNs, uint64_t endNs);
// Service a scheduled `oldDecayDueNs` tick using non-aggressive decay (honoring
// fixed-cap `warmFloor` and soft MUZZY timing-wheel decay instead of immediate
// `MADV_DONTNEED` page-fault storms) and clear `oldDecayDueNs` if not deferred.
void HelixHeap_DecayScheduledSoft(HelixHeap *heap);
bool HelixHeap_HasDecayableFreeRegions(HelixHeap *heap);
uint64_t HelixHeap_NextDecayDelayNs(HelixHeap *heap, uint64_t nowNs);
bool HelixHeap_HasWarmDirtyPrezeroWork(HelixHeap *heap);
uint32_t HelixHeap_IdlePrezeroWarmStep(HelixHeap *heap,
                                       uint32_t maxRegionsPerStep);
uint32_t HelixHeap_TryShrinkTail(HelixHeap *heap);
void HelixHeap_ShrinkSpecialObjectsLocked(HelixHeap *heap);
void HelixHeap_NotifyGcProgress(HelixHeap *heap);
void HelixHeap_RunYoungEvacTaskEx(HelixHeap *heap, size_t snapshotCards,
                                  uint32_t csetCount, uint32_t pinnedYoungCount,
                                  bool resumeCursors, size_t preScannedCards);
void HelixHeap_RunYoungEvacTask(HelixHeap *heap, size_t snapshotCards,
                                uint32_t csetCount, uint32_t pinnedYoungCount);
void HelixHeap_RunYoungWeakProcTask(HelixHeap *heap);

// Object allocation APIs.
HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocSmallSlow(Rtti *rtti, size_t alignedSize);
HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocSmallArraySlow(Rtti *rtti, size_t alignedSize, size_t length,
                              size_t stride);
HELIX_ALLOC_SLOW_PATH NOINLINE void *HelixHeap_AllocSlow(Rtti *rtti,
                                                         size_t alignedSize);
HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocArraySlow(Rtti *rtti, size_t length, size_t stride);
HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_CopyOfRefsSlow(Rtti *arrcls, void *srcObj, size_t srcPos,
                         size_t copyLen, size_t newLen);
HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_CopyOfPrimSlow(Rtti *arrcls, void *srcObj, size_t srcPos,
                         size_t copyLen, size_t newLen, size_t stride);
void *HelixHeap_AllocSmall(HelixHeap *heap, Rtti *rtti, size_t alignedSize);
void *HelixHeap_AllocImmortal(HelixHeap *heap, Rtti *rtti, size_t alignedSize);
void *HelixHeap_AllocPinned(HelixHeap *heap, Rtti *rtti, size_t alignedSize);
void *HelixHeap_AllocRawPtrBox(HelixHeap *heap, Rtti *rtti, size_t alignedSize);
void *HelixHeap_AllocLarge(HelixHeap *heap, Rtti *rtti, size_t alignedSize);
void *HelixHeap_AllocArray(HelixHeap *heap, Rtti *rtti, size_t length,
                           size_t stride, size_t alignedSize);
void *HelixHeap_AllocCopyEx(HelixHeap *heap, HelixAllocBuffer *plab,
                            HelixRegionState targetState, uint8_t targetAge,
                            size_t alignedSize, bool allowReserve, bool isLeaf);
void *HelixHeap_AllocMediumCopy(HelixHeap *heap, size_t alignedSize,
                                bool isLeaf, bool allowReserve);
static inline void *HelixHeap_AllocCopy(HelixHeap *heap, HelixAllocBuffer *plab,
                                        HelixRegionState targetState,
                                        uint8_t targetAge, size_t alignedSize,
                                        bool allowReserve) {
    return HelixHeap_AllocCopyEx(heap, plab, targetState, targetAge,
                                 alignedSize, allowReserve, false);
}
void HelixHeap_UndoCopy(HelixHeap *heap, HelixAllocBuffer *plab, void *copy,
                        size_t alignedSize);
void HelixHeap_RetirePlab(HelixHeap *heap, HelixAllocBuffer *plab);

// Each 64-bit allocBitmap word covers 64 x 8B granules = 512 bytes.
// Aligning TLAB/PLAB/recycled-gap slices to 512B guarantees every slice owns
// disjoint allocBitmap words and card boundaries.
#define HELIX_ALLOC_BITMAP_WORD_BYTES                                          \
    ((size_t)64U << HELIX_BITMAP_GRANULARITY_SHIFT)

void HelixHeap_ClearRecycledGaps(HelixHeap *heap);
bool HelixHeap_PushRecycledGapSTW(HelixHeap *heap, uint32_t regionId,
                                  uintptr_t start, uintptr_t end);

// True while pin-swept recycled gaps provide usable free headroom for the
// active allocation stream. After 4 consecutive size-mismatched/Humongous
// misses (unfit residuals), stops suppressing proactive GC triggers so the
// heap never grows unnecessarily or stalls waiting for OOM.
static inline bool
HelixHeap_HasUsableRecycledGapHeadroom(const HelixHeap *heap) {
    return HelixPolicy_HasUsableRecycledGapHeadroom(
        atomic_load_explicit(&heap->recycledGapBytes, memory_order_acquire),
        heap->tlabMinRefillSize,
        atomic_load_explicit(&heap->recycledGapMisses, memory_order_acquire));
}

// Exact object lookup via allocBitmap (supports interior pointers).
Object *HelixHeap_FindObjectContainingEx(HelixHeap *heap, uintptr_t addr,
                                         bool allowAnchorBackfill);
static inline Object *HelixHeap_FindObjectContaining(HelixHeap *heap,
                                                     uintptr_t addr) {
    return HelixHeap_FindObjectContainingEx(heap, addr, false);
}
static inline Object *HelixHeap_FindObjectContainingSTW(HelixHeap *heap,
                                                        uintptr_t addr) {
    return HelixHeap_FindObjectContainingEx(heap, addr, true);
}
void HelixHeap_EnsureRegionBitmapMaterialized(HelixHeap *heap,
                                              uint32_t regionId);
// Non-blocking variant for parallel GC workers: returns true if the region's
// allocBitmap is now HELIX_BM_FULL (either already full or materialized by this
// thread), or false if another worker is currently materializing it so the
// caller can defer this region's cards and do other work instead of spinning.
bool HelixHeap_TryEnsureRegionBitmapMaterialized(HelixHeap *heap,
                                                 uint32_t regionId);
bool HelixHeap_VerifyObjectStartInSlice(HelixHeap *heap, uint32_t regionId,
                                        const Object *obj);
bool HelixHeap_VerifyAndMaterializeObjectStartInSlice(HelixHeap *heap,
                                                      uint32_t regionId,
                                                      const Object *obj);
#define HELIX_SPECIAL_CHUNK_CAP 254U
#define HELIX_SPECIAL_CHUNK_FLAG_DROP_RESUMED 1U
_Static_assert(HELIX_SPECIAL_CHUNK_CAP <= UINT16_MAX,
               "HELIX_SPECIAL_CHUNK_CAP must fit inside uint16_t count");

typedef struct HelixSpecialChunk {
    Object *items[HELIX_SPECIAL_CHUNK_CAP];
    uint16_t count;
    uint16_t flags;
    struct HelixSpecialChunk *next;
} HelixSpecialChunk;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(HelixSpecialChunk) == 2048U,
               "HelixSpecialChunk must fit exact 2048-byte power-of-2 class");
#else
_Static_assert(sizeof(HelixSpecialChunk) == 1024U,
               "HelixSpecialChunk must fit exact 1024-byte power-of-2 class");
#endif

#define HELIX_SPECIAL_BATCH_CAP HELIX_SPECIAL_CHUNK_CAP

// Caffeine-inspired 3-state lock-free drain-owner coordination
// (`BoundedLocalCache.java` flat-combining adapted for C11 RC11/ARMv8):
//   IDLE (0) -> PROCESSING (1) <-> PROCESSING_MORE (2) -> IDLE (0)
// Guarantees at most one async worker acquires `specialObjectsLock` while
// non-winning producers return in ~2 ns after a lock-free MPSC push.
#define HELIX_SPECIAL_DRAIN_IDLE 0
#define HELIX_SPECIAL_DRAIN_PROCESSING 1
#define HELIX_SPECIAL_DRAIN_PROCESSING_MORE 2

// Worker-local staging handle for lock-free MPSC submission to
// `heap->specialPendingHead`. Occupies 1 pointer on stack when idle; lazily
// allocates a 254-slot `HelixSpecialChunk` on first RAW_PTR survivor.
// Contract: owner MUST flush via `HelixSpecialBatch_Flush` before any STW
// park/yield and before exiting the task.
typedef struct HelixSpecialBatchBuf {
    HelixSpecialChunk *chunk;
} HelixSpecialBatchBuf;

bool HelixHeap_RegisterSpecialObject(HelixHeap *heap, Object *obj);
bool HelixHeap_RegisterSpecialObjectUnique(HelixHeap *heap, Object *obj);
bool HelixHeap_RegisterSpecialObjectBatch(HelixHeap *heap, Object **objs,
                                          size_t count, bool dropResumed);
void HelixHeap_DrainPendingSpecialChunks(HelixHeap *heap);
void HelixHeap_PushSpecialBatchSlow(HelixHeap *heap,
                                    HelixSpecialBatchBuf *batch, Object *obj);
void HelixHeap_FlushSpecialBatch(HelixHeap *heap, HelixSpecialBatchBuf *batch);
static inline void HelixSpecialBatch_Flush(HelixHeap *heap,
                                           HelixSpecialBatchBuf *batch) {
    if (UNLIKELY(batch != NULL && batch->chunk != NULL)) {
        HelixHeap_FlushSpecialBatch(heap, batch);
    }
}
static inline void HelixSpecialBatch_Push(HelixHeap *heap,
                                          HelixSpecialBatchBuf *batch,
                                          Object *obj) {
    HelixSpecialChunk *c = batch->chunk;
    if (LIKELY(c != NULL)) {
        if (c->count > 0U && c->items[c->count - 1U] == obj) {
            return;
        }
        if (LIKELY(c->count < HELIX_SPECIAL_CHUNK_CAP)) {
            c->items[c->count++] = obj;
            return;
        }
    }
    HelixHeap_PushSpecialBatchSlow(heap, batch, obj);
}
void HelixHeap_RegisterSpecialObjectFast(HelixHeap *heap,
                                         struct HelixMutatorThread *self,
                                         Object *obj);
void HelixHeap_RegisterRawPtrOwnerIfMovableEx(HelixHeap *heap, Object *obj,
                                              bool alwaysRegisterOld,
                                              bool useMutatorBuf,
                                              bool allocBitAlreadySet,
                                              HelixSpecialBatchBuf *batchBuf);
void HelixHeap_RegisterRawPtrOwnerIfMovable(HelixHeap *heap, Object *obj,
                                            bool alwaysRegisterOld,
                                            bool useMutatorBuf);
void HelixHeap_RegisterRawPtrOwnerForOldMark(HelixHeap *heap, Object *obj);
size_t HelixHeap_FlushAllMutatorSpecialBufsSTW(HelixHeap *heap);
size_t HelixHeap_FlushAllMutatorSpecialBufsSTWEx(HelixHeap *heap,
                                                 bool deferHashRebuild);
void HelixHeap_RebuildSpecialHashLocked(HelixHeap *heap);
void HelixHeap_RebuildSpecialHashIfNeeded(HelixHeap *heap);
void HelixHeap_SpecialHashDeleteLocked(HelixHeap *heap, Object *obj);
bool HelixHeap_SpecialHashInsertIfAbsentNoRehashLocked(HelixHeap *heap,
                                                       Object *obj, size_t idx);

// Returns true if `obj` is a valid published object start.
// Old, Survivor, and Humongous regions maintain full per-object allocBitmap
// coverage; retired Young regions materialize per-object bits on first demand.
static inline bool HelixHeap_IsValidObjectStart(HelixHeap *heap,
                                                const Object *obj) {
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1)) != 0 ||
        !HelixHeap_ContainsAddr(heap, addr)) {
        return false;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= HelixHeap_CommittedRegions(heap)) {
        return false;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_HUMONGOUS_CONT) {
        return false;
    }
    if (UNLIKELY(atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                 HELIX_BM_FULL)) {
        return HelixHeap_VerifyObjectStartInSlice(heap, rIdx, obj);
    }
    return HelixBitmap_Test(&heap->allocBitmap,
                            HelixHeap_GranuleIndex(heap, addr));
}

// Fast O(1)-amortized object-start check strictly for retired regions whose
// slice layout below `addr` is frozen (`addr < r->tams` after Init-Old-Mark
// STW, or `csetTable[rIdx] != HELIX_CSET_NONE` after Init-Young/Init-Group
// STW): materializes the local 8 KiB window on first miss instead of repeating
// O(64 KiB) linear TLAB slice walks on every reference.
static inline bool HelixHeap_IsValidRetiredObjectStart(HelixHeap *heap,
                                                       uint32_t rIdx,
                                                       const Object *obj) {
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return false;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_HUMONGOUS_CONT) {
        return false;
    }
    if (UNLIKELY(atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                 HELIX_BM_FULL)) {
        return HelixHeap_VerifyAndMaterializeObjectStartInSlice(heap, rIdx,
                                                                obj);
    }
    return HelixBitmap_Test(&heap->allocBitmap,
                            HelixHeap_GranuleIndex(heap, addr));
}

// Custom roots & weak slots.
bool HelixHeap_AddCustomRoots(HelixHeap *heap, void *low, void *high);
bool HelixHeap_AddCustomRootsWithFlags(HelixHeap *heap, void *low, void *high,
                                       uint32_t flags);
void HelixHeap_RemoveCustomRoots(HelixHeap *heap, void *low, void *high);
bool HelixHeap_RegisterWeakSlots(HelixHeap *heap, void **slots, size_t count);
void HelixHeap_UnregisterWeakSlots(HelixHeap *heap, void **slots);

// Parallel worker dispatch (supports lazy init & chasing mode dynamic burst).
static inline int HelixHeap_LiveResolvedNprocs(const HelixHeap *heap) {
    if (heap == NULL) {
        return 1;
    }
    int v = atomic_load_explicit(&heap->resolvedNprocs, memory_order_acquire);
    return v > 0 ? v : 1;
}
static inline int HelixHeap_LiveNormalGcThreads(const HelixHeap *heap) {
    if (heap == NULL) {
        return 1;
    }
    int v = atomic_load_explicit(&heap->normalGcThreads, memory_order_acquire);
    return v > 0 ? v : 1;
}
static inline int HelixHeap_LiveChasingGcThreads(const HelixHeap *heap) {
    if (heap == NULL) {
        return 1;
    }
    int v = atomic_load_explicit(&heap->chasingGcThreads, memory_order_acquire);
    return v > 0 ? v : 1;
}
static inline int HelixHeap_LivePerfCoreCount(const HelixHeap *heap) {
    if (heap == NULL) {
        return 1;
    }
    int v = atomic_load_explicit(&heap->perfCoreCount, memory_order_acquire);
    return v > 0 ? v : 1;
}

int HelixHeap_ComputeDefaultNormalThreads(int nprocs);
int HelixHeap_ComputeNormalThreadsForTopology(int nprocs, int perfProcs,
                                              bool isEco);
void HelixHeap_EnsureThreadCountsResolved(HelixHeap *heap);
int HelixWorkers_ProbeLiveAffinityProcs(void);
bool HelixWorkers_SyncLiveThreadBudgetLocked(HelixHeap *heap,
                                             uint32_t quotaCpuMilli,
                                             uint32_t *ioScaleUpStreak);
bool HelixMemoryControl_ApplySyntheticCpuQuotaForTest(HelixHeap *heap,
                                                      uint32_t quotaCpuMilli);
int HelixWorkers_ComputeOldBuildRSetThreadsForTest(HelixHeap *heap,
                                                   size_t workUnits);
void HelixHeap_SetPeriodicGcIntervalNs(HelixHeap *heap, uint64_t intervalNs);
bool HelixHeap_EnsureBgCoordinator(HelixHeap *heap);
void HelixHeap_EnsureWorkersForTask(HelixHeap *heap, bool useChasingThreads);
// Run a parallel worker task strictly inside STW using ONLY already-spawned
// helper workers via non-blocking `mutex_tryLock(&heap->taskDispatchLock)`
// (never calls pthread_create/sysconf/malloc inside STW; falls back cleanly to
// the calling coordinator when helpers are unspawned or taskDispatchLock is
// held by a co-running Old GC).
void HelixHeap_RunStwParallelTask(HelixHeap *heap, HelixWorkerTask task,
                                  size_t workUnits, bool useChasingThreads);

// Invalidate all cached `youngCleanHandle`, `youngPinR0/R1`,
// `oldMarkScannedHandle`, and `oldPinHandle`/`oldPinR[]` entries in
// `specialObjects` (must hold `specialObjectsLock` or run exclusively in STW /
// single-threaded child). Also resets skipped/resumed STW feedback counters so
// the next Init-Young / Init-Group-g bursts properly after cache wipe.
static inline void
HelixHeap_ResetSpecialYoungCleanHandlesLocked(HelixHeap *heap) {
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        HelixSpecialEntry_ClearAllCaches(&heap->specialObjects[i]);
    }
    atomic_store_explicit(&heap->lastStwSpecialYoungSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwSpecialOldGroupSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->stwResumedSpecials, 0U, memory_order_relaxed);
}

void scalanative_helix_set_handle_prefetcher(HelixPrefetchHandlesFn *prefetch);
void scalanative_helix_set_slot_prefetcher(HelixPrefetchHandlesFn *prefetch);

void HelixHeap_RunParallelTask(HelixHeap *heap, HelixWorkerTask task,
                               size_t workUnits, bool useChasingThreads);
void HelixHeap_RunParallelTaskResumable(HelixHeap *heap, HelixWorkerTask task,
                                        size_t workUnits, size_t remainingUnits,
                                        bool useChasingThreads);
void HelixHeap_EnterChasingMode(HelixHeap *heap);
void HelixHeap_LeaveChasingMode(HelixHeap *heap);
void HelixHeap_RequestAsyncGC(HelixHeap *heap, bool needYoung, bool needOld);
void HelixHeap_GetUsage(HelixHeap *heap, size_t *outTotal, size_t *outFree);

enum { HELIX_BG_UNINIT = 0, HELIX_BG_RUNNING = 1, HELIX_BG_FAILED = 2 };

#ifdef __linux__
HELIX_INTERNAL void helix_saveStartupAffinity(void);
#endif

typedef struct HelixTaskSkewWarn {
    bool pending;
    bool midTaskChasingBoost;
    HelixWorkerTask task;
    uint32_t workIF;
    uint32_t bytesIF;
    int workers;
    uint64_t totalWork;
    uint64_t totalBytes;
    uint64_t totalStalls;
} HelixTaskSkewWarn;

HELIX_INTERNAL void helix_dispatchTaskLocked(HelixHeap *heap,
                                             HelixWorkerTask task,
                                             size_t workUnits,
                                             bool useChasingThreads,
                                             HelixTaskSkewWarn *outWarn);
HELIX_INTERNAL void helix_emitTaskSkewWarnSafe(const HelixTaskSkewWarn *warn);

#endif // HELIX_HEAP_H

#ifndef HELIX_COLLECTOR_INTERNAL_H
#define HELIX_COLLECTOR_INTERNAL_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixHeapInternal.h"
#include "HelixObject.h"
#include "HelixDeferredRoots.h"
#include "HelixRoots.h"
#include "HelixSimd.h"
#include "HelixSynchronizer.h"
#include "shared/GCHooks.h"
#include "shared/Log.h"
#include "shared/MemoryPools.h"
#include "shared/Time.h"
#include "shared/jmx.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// =============================================================================
// Card-Table & Phase Ownership Contract
// =============================================================================
// cardTable (active mutator write-barrier target):
//   - Written concurrently by mutators (HelixBarrier_MarkCardsRange) whenever
//     a reference store updates a card in an Old / Humongous / Survivor region.
//   - Swapped in O(1) strictly inside STW:
//       * Init-Young STW swaps cardTable <-> cardSnapshot
//       (helixSwapCardTablesSTW).
//       * Phase 4.3->4.4 STW swaps cardTable <-> oldGroupDrainCards
//         (helixSwapCardTableWithDrainSTW).
//   - Cleared on reclaimed regions by HelixHeap_ClearRegionMetadata.
//
// cardSnapshot (idle Young-GC scan buffer):
//   - Zero-invariant between Young GC cycles (cleared by helix_workerYoungEvac
//     as cards are consumed and unconditionally cleared per reclaimed region).
//   - Owned exclusively by Young GC workers outside STW during Young evac.
//
// oldGroupCardSnapshot (idle Old-Group-g scan buffer, 3-state 1C+ protocol):
//   - Zero-invariant outside active Old Group-g evacuation (swapped from
//     cardTable at Init-Group-g STW via
//     helixSwapCardTableWithOldGroupSnapshotSTW, cleared by
//     helix_workerOldMergeCards after Finish-Group-g STW, and cleared per
//     reclaimed region in HelixHeap_ClearRegionMetadata).
//   - Receives To-Space copy card marks during Old Phase 4.2 worker evac
//     (and if `oldGroupSnapYoungConsumed` is already true, Phase 4.2 copies
//     dual-mark active `cardTable` via `CAS(0 -> 2)`). Once Phase 4.3 starts
//     (`oldGroupPhase43Started == true`), late copies mark ONLY `cardTable`
//     via `CAS(0 -> 2)`, giving Phase 4.3 workers single-writer ownership to
//     prune pure-Old (`!sawYoungTarget`) cards back to `CLEAN` when
//     `!oldGroupSnapYoungConsumed`.
//   - Read-only union-scanned AT MOST ONCE per Group `g` by the first
//     preemptive Young GC (`csetCount > 0`, which sets
//     `oldGroupSnapYoungConsumed = true` inside Finish-Young STW); subsequent
//     preemptive Young GCs #2..K skip `oldGroupCardSnapshot`, and
//     `workerOldMergeCards` zeroes `oldGroupCardSnapshot` without merging it
//     into `cardTable` whenever `oldGroupSnapYoungConsumed == true`.
//
// oldDeltaCards & oldGroupDeltaSnap (double-buffered Old GC delta card tables):
//   - `oldDeltaCards` receives unrouted Old-to-Old delta marks from mutators
//     (`HelixBarrier_MarkCardsRange`), Young GC `cardSnapshot == DIRTY`
//     propagation, `workerOldMergeCards` (`oldGroupDrainCards == DIRTY`), and
//     rescued pinned Group-g regions at Finish-Group-g STW. Reset to all-zero
//     at the start of every Old GC cycle and inside Full STW.
//   - At Init-Group-g STW, `helixSwapOldDeltaCardsSTW` swaps `oldDeltaCards`
//     with zero-invariant `oldGroupDeltaSnap` in O(1): Group g's Phase 4.3
//     reads `oldGroupDeltaSnap` (strictly read-only on Old/Humongous regions;
//     preemptive Young GC `ClearRegionMetadata` only zeroes disjoint reclaimed
//     Young CSet regions) & `oldGroupCardSnapshot == DIRTY`, demotes every
//     future-group slot (`dstG > g`) into `groupRSets[dstG]`, and
//     `workerOldMergeCards` zeroes `oldGroupDeltaSnap` and merges carried-over
//     Old->Young cards into `cardTable` via `CAS(CLEAN -> YOUNG_ONLY)` so
//     subsequent groups skip already-demoted cards (`O(|DeltaCards|)` total).
//   - Unconditionally cleared per reclaimed region in
//     HelixHeap_ClearRegionMetadata.
//
// oldGroupDrainCards (Phase 4.3->4.4 concurrent pre-drain buffer):
//   - Zero-invariant while idle; swapped into cardTable strictly inside STW
//     so helix_workerOldMergeCards can scan & merge mutator-dirtied cards
//     outside STW.
//   - Unconditionally cleared per reclaimed region in
//   HelixHeap_ClearRegionMetadata.
//
// Key Invariants:
//   - oldGcActive: set with release before Old Phase 1, read with acquire by
//     mutators in HelixBarrier_MarkCardsRange; governs oldDeltaCards marking.
//   - tams (Top-At-Mark-Start): snapshotted per region at Init-Old-Mark STW;
//     Phase 3 RSet build guards region state & tams before HelixCRDT_Load.
//   - cyclePinned: set at Init-Young / Init-Old STW; prevents evacuation of
//     conservatively referenced regions. Pinned Young regions stay in place
//     with populated cards dirtied for parallel helix_workerYoungEvac scanning.
// =============================================================================

// Low-bit verified-live source tag for items queued in `heap->youngWorkQueue`
// (sole consumer: `helix_workerYoungEvac` Step 2). Bit 0 is always free on
// aligned managed objects (`HELIX_ALLOC_ALIGNMENT >= 16`).
#define HELIX_YOUNG_ITEM_VERIFIED_TAG ((uintptr_t)1U)
_Static_assert(HELIX_ALLOC_ALIGNMENT >= 2U,
               "HELIX_YOUNG_ITEM_VERIFIED_TAG requires >= 2B object alignment");

typedef struct HelixYoungWorkerStats {
    uint64_t copiedBytes;
    uint64_t promotedBytes;
} HelixYoungWorkerStats;

// Thread-local direct-mapped liveBytes batching cache with a 64-bit sparse
// dirtyMask (`Init` = 1 store, `Flush` = O(popcount) via `ctz64`).
// Sized to 8 slots (72B stack frame) on Playdate / NO_MMU / 32-bit ILP32 MCUs
// and 64 slots (520B stack frame) on 64-bit multi-core hosts.
#if defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(TARGET_PLAYDATE) ||        \
    (UINTPTR_MAX == UINT32_MAX)
#define HELIX_LIVE_BYTES_CACHE_SHIFT 3U
#define HELIX_LIVE_BYTES_CACHE_SLOTS 8U
#else
#define HELIX_LIVE_BYTES_CACHE_SHIFT 6U
#define HELIX_LIVE_BYTES_CACHE_SLOTS 64U
#endif

typedef struct HelixLiveBytesSlot {
    uint32_t regionId;
    uint32_t bytes;
} HelixLiveBytesSlot;

typedef struct HelixLiveBytesCache {
    uint64_t dirtyMask;
    HelixLiveBytesSlot slots[HELIX_LIVE_BYTES_CACHE_SLOTS];
} HelixLiveBytesCache;

static inline void HelixLiveBytesCache_Init(HelixLiveBytesCache *cache) {
    cache->dirtyMask = 0ULL;
}

static inline void HelixLiveBytesCache_Flush(HelixHeap *heap,
                                             HelixLiveBytesCache *cache) {
    if (cache == NULL) {
        return;
    }
    uint64_t mask = cache->dirtyMask;
    if (mask == 0ULL) {
        return;
    }
    while (mask != 0ULL) {
        unsigned idx = HelixSwar_Ctz64(mask);
        mask = HelixSwar_ClearLowestBit64(mask);
        HelixLiveBytesSlot s = cache->slots[idx];
        if (s.bytes > 0U) {
            atomic_fetch_add_explicit(&heap->regions[s.regionId].liveBytes,
                                      (size_t)s.bytes, memory_order_relaxed);
        }
    }
    cache->dirtyMask = 0ULL;
}

static inline void HelixLiveBytesCache_Add(HelixHeap *heap,
                                           HelixLiveBytesCache *cache,
                                           uint32_t rIdx, size_t sz) {
    if (UNLIKELY(sz == 0U)) {
        return;
    }
    if (UNLIKELY(cache == NULL || sz > (size_t)UINT32_MAX)) {
        atomic_fetch_add_explicit(&heap->regions[rIdx].liveBytes, sz,
                                  memory_order_relaxed);
        return;
    }
    uint32_t idx = (uint32_t)((rIdx * 2654435761U) >>
                              (32U - HELIX_LIVE_BYTES_CACHE_SHIFT));
    uint64_t bit = 1ULL << idx;
    if ((cache->dirtyMask & bit) == 0ULL) {
        cache->dirtyMask |= bit;
        cache->slots[idx].regionId = rIdx;
        cache->slots[idx].bytes = (uint32_t)sz;
        return;
    }
    HelixLiveBytesSlot *slot = &cache->slots[idx];
    if (LIKELY(slot->regionId == rIdx &&
               sz <= (size_t)(UINT32_MAX - slot->bytes))) {
        slot->bytes += (uint32_t)sz;
        return;
    }
    if (slot->bytes > 0U) {
        atomic_fetch_add_explicit(&heap->regions[slot->regionId].liveBytes,
                                  (size_t)slot->bytes, memory_order_relaxed);
    }
    slot->regionId = rIdx;
    slot->bytes = (uint32_t)sz;
}

typedef struct HelixYoungEdgeQueue HelixYoungEdgeQueue;

typedef struct YoungSlotCtx {
    bool keepCardDirty;
    bool keepOldDeltaDirty;
    bool markSlotCardDirectly;
    bool verifiedObjectStart;
    size_t lastDirtyCard;
    bool oldGcActive;
    bool oldGroupEvacActive;
    bool oldMarkingActive;
    bool fromEvacuatedCopy;
    bool promote; // to the Old generation, whatever the age of the object
    HelixLocalStack *youngStack;
    HelixLocalStack *youngWeakStack;
    HelixYoungWorkerStats *stats;
    HelixLocalStack *oldMarkStack;
    HelixLocalStack *oldMarkYoungStack;
    HelixLocalStack *oldWeakStack;
    HelixSpanLocal *oldSpanQueue;
    HelixLiveBytesCache *oldLiveCache;
    HelixYoungPlabSet *youngPlabs;
    HelixAllocBuffer *oldPlab;
    HelixAllocBuffer *oldLeafPlab;
    HelixSpecialBatchBuf *specialBatch;
    HelixYoungEdgeQueue *edges; // NULL: evacuate the target at once
} YoungSlotCtx;

// Distance ahead of an evacuated copy at which to-space is fetched.
#define HELIX_COPY_PREFETCH_BYTES 192U

// A slot of a Young GC worker whose target in the collection set is evacuated
// later, so that the header of the target has time to arrive in the cache.
typedef struct HelixYoungEdge {
    void *slot;
    uintptr_t val;
    bool isWide;
    bool verifiedObjectStart;
    bool fromEvacuatedCopy;
    bool markSlotCardDirectly;
} HelixYoungEdge;

#define HELIX_YOUNG_EDGE_CAPACITY 16U // a power of two
// Evacuations for which a worker keeps its copier stripe entered.
#define HELIX_YOUNG_STRIPE_BATCH 32U

// Private to one Young GC worker. Empty, and its stripe left, whenever the
// worker may stop for a pause.
struct HelixYoungEdgeQueue {
    HelixYoungEdge edges[HELIX_YOUNG_EDGE_CAPACITY];
    uint32_t head;
    uint32_t count;
    atomic_int_fast32_t *heldStripe; // of the Young domain, or NULL
    uint32_t heldLeft;
    YoungSlotCtx ctx; // `promote` stays false: an edge does not carry it
};

// An aborting thread waits until every stripe is left: a worker leaves its own
// before it starts or awaits an abort.
static inline INLINE void
HelixYoungEdgeQueue_LeaveStripe(HelixYoungEdgeQueue *q) {
    if (q->heldStripe != NULL) {
        atomic_fetch_sub_explicit(q->heldStripe, 1, memory_order_release);
        q->heldStripe = NULL;
    }
}

// Defense-in-depth post-CAS pin propagation: if a concurrent pin stamped
// `srcRegion` between the pre-copy check and the forwarding CAS, propagate the
// permanent pin bit to the copy (zero cost on unpinned regions; `srcRegion` is
// already hot in L1).
static inline INLINE void helix_propagateRacingPin(HelixHeap *heap,
                                                   HelixRegion *srcRegion,
                                                   size_t srcGranule,
                                                   size_t copyGranule) {
    if (UNLIKELY(HelixRegion_HasFlag(srcRegion,
                                     HELIX_REGION_FLAG_PIN_BITMAP_DIRTY) &&
                 HelixBitmap_Test(&heap->pinBitmap, srcGranule))) {
        HelixRegion *dstRegion =
            &heap->regions[copyGranule >> (heap->regionShift -
                                           HELIX_BITMAP_GRANULARITY_SHIFT)];
        HelixRegion_SetFlag(dstRegion, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
        if (HelixBitmap_SetAtomic(&heap->pinBitmap, copyGranule)) {
            HelixHeap_RecordPermanentPin(heap, dstRegion, false);
        }
    }
}

// Enters the calling worker's stripe for a batch of evacuations, unless an
// abort was announced.
void HelixYoungEdgeQueue_EnterStripe(HelixHeap *heap, HelixYoungEdgeQueue *q);

// O(1) Double Card Table swap strictly inside STW:
// exchanges the active mutator `cardTable` with the idle, zero-invariant
// `cardSnapshot` and refreshes the shared barrier state cache line in O(1)
// instead of performing an O(committedCards) copy+zero inside STW.
static inline void helixPublishActiveCardTableSTW(HelixHeap *heap,
                                                  uint8_t *nextActive) {
    atomic_store_explicit((_Atomic(uint8_t *) *)&heap->cardTable, nextActive,
                          memory_order_release);
    scalanative_GC_helix_card_table = nextActive;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)nextActive -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
}

static inline void helixSwapCardTablesSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    uint8_t *nextActive = heap->cardSnapshot;
    atomic_store_explicit((_Atomic(uint8_t *) *)&heap->cardSnapshot, prevActive,
                          memory_order_release);
    helixPublishActiveCardTableSTW(heap, nextActive);
}

// O(1) swap of the active mutator `cardTable` with the zero-invariant
// `oldGroupCardSnapshot` buffer strictly inside Init-Group-g STW so preemptive
// Young GCs keep owning `cardSnapshot` independently.
static inline void helixSwapCardTableWithOldGroupSnapshotSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    uint8_t *nextActive = heap->oldGroupCardSnapshot;
    atomic_store_explicit((_Atomic(uint8_t *) *)&heap->oldGroupCardSnapshot,
                          prevActive, memory_order_release);
    helixPublishActiveCardTableSTW(heap, nextActive);
}

// O(1) swap of `oldDeltaCards` with the zero-invariant `oldGroupDeltaSnap`
// buffer strictly inside Init-Group-g STW so Group g consumes & demotes its
// delta snapshot once while concurrent mutators / preemptive Young GCs record
// new delta marks cleanly into the fresh `oldDeltaCards` for Group g+1.
static inline void helixSwapOldDeltaCardsSTW(HelixHeap *heap) {
    uint8_t *prevDelta = heap->oldDeltaCards;
    uint8_t *nextDelta = heap->oldGroupDeltaSnap;
    atomic_store_explicit((_Atomic(uint8_t *) *)&heap->oldGroupDeltaSnap,
                          prevDelta, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t *) *)&heap->oldDeltaCards, nextDelta,
                          memory_order_release);
    _Atomic(uint64_t) *prevBundle = heap->oldDeltaBundle.words;
    _Atomic(uint64_t) *nextBundle = heap->oldGroupDeltaBundleSnap.words;
    heap->oldGroupDeltaBundleSnap.words = prevBundle;
    heap->oldDeltaBundle.words = nextBundle;
}

// O(1) swap of the active mutator `cardTable` with the zero-invariant
// `oldGroupDrainCards` buffer strictly inside STW so Phase 4.3->4.4 concurrent
// pre-drain workers can scan and merge mutator-dirtied cards outside STW.
static inline void helixSwapCardTableWithDrainSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    uint8_t *nextActive = heap->oldGroupDrainCards;
    atomic_store_explicit((_Atomic(uint8_t *) *)&heap->oldGroupDrainCards,
                          prevActive, memory_order_release);
    helixPublishActiveCardTableSTW(heap, nextActive);
}

static inline void markCardsInByteTable(HelixHeap *heap, uint8_t *table,
                                        uintptr_t startAddr, size_t sizeBytes) {
    if (sizeBytes == 0 || !HelixHeap_ContainsAddr(heap, startAddr))
        return;
    uintptr_t endAddr = startAddr + sizeBytes - 1U;
    if (endAddr >= heap->heapBase + heap->heapMaxBytes) {
        endAddr = heap->heapBase + heap->heapMaxBytes - 1U;
    }
    size_t firstCard = HelixHeap_CardIndex(heap, startAddr);
    size_t lastCard = HelixHeap_CardIndex(heap, endAddr);
    for (size_t c = firstCard; c <= lastCard; c++) {
        atomic_store_explicit((_Atomic(uint8_t) *)&table[c], 1,
                              memory_order_release);
    }
}

static inline void markCardsYoungOnlyInByteTable(HelixHeap *heap,
                                                 uint8_t *table,
                                                 uintptr_t startAddr,
                                                 size_t sizeBytes) {
    if (sizeBytes == 0 || !HelixHeap_ContainsAddr(heap, startAddr))
        return;
    uintptr_t endAddr = startAddr + sizeBytes - 1U;
    if (endAddr >= heap->heapBase + heap->heapMaxBytes) {
        endAddr = heap->heapBase + heap->heapMaxBytes - 1U;
    }
    size_t firstCard = HelixHeap_CardIndex(heap, startAddr);
    size_t lastCard = HelixHeap_CardIndex(heap, endAddr);
    for (size_t c = firstCard; c <= lastCard; c++) {
        HelixBarrier_MarkCardYoungOnly(table, c);
    }
}

// =============================================================================
// Precise Field Iteration Helpers (for whole object or 512B card slice)
// =============================================================================
typedef void (*HelixSlotVisitor)(HelixHeap *heap, void *slot, bool isWide,
                                 Object *owner, void *ctx);

typedef enum HelixSlotVisitMode {
    HELIX_VISIT_STRONG = 0,
    // Precondition: `ctx` MUST be NULL or point to a `YoungSlotCtx`.
    // Callers with any other context type MUST use `HELIX_VISIT_STRONG`
    // or `HELIX_VISIT_ALL_REFS_FOR_UPDATE`.
    HELIX_VISIT_YOUNG_CARD = 1,
    HELIX_VISIT_ALL_REFS_FOR_UPDATE = 2
} HelixSlotVisitMode;

// Precondition: `h` is a non-zero, non-forwarded object header word already
// acquire-loaded from `obj` (eliminating a duplicate acquire load + forwarding
// check when callers already decoded `obj`'s size or RTTI flags).
static inline void visitObjectPreciseSlotsRangeWithHeader(
    HelixHeap *heap, Object *obj, uintptr_t h, uintptr_t rangeStart,
    uintptr_t rangeEnd, bool includeSoftReferent, HelixSlotVisitMode mode,
    HelixSlotVisitor visitor, void *ctx) {
    Rtti *rtti = HelixObject_RttiFromHeader(h);

    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            uintptr_t elemsStart = (uintptr_t)(ah + 1);
            uintptr_t elemsEnd =
                elemsStart + (size_t)ah->length * sizeof(HelixRef_t);
            uintptr_t lo = elemsStart > rangeStart ? elemsStart : rangeStart;
            uintptr_t hi = elemsEnd < rangeEnd ? elemsEnd : rangeEnd;
            if (lo < hi) {
                size_t firstIdx = (lo - elemsStart) / sizeof(HelixRef_t);
                size_t lastIdx = (hi - elemsStart + sizeof(HelixRef_t) - 1) /
                                 sizeof(HelixRef_t);
                if (lastIdx > (size_t)ah->length)
                    lastIdx = (size_t)ah->length;
                HelixAtomicRef_t *elems = (HelixAtomicRef_t *)elemsStart;
                size_t i = firstIdx;
#if defined(SCALANATIVE_HELIX_COMPRESSED_REFS) && !defined(HELIX_SIMD_TSAN)
                for (; i + 16U <= lastIdx; i += 16U) {
                    uint32_t encs[16];
                    for (size_t k = 0U; k < 16U; k++) {
                        encs[k] = atomic_load_explicit(&elems[i + k],
                                                       memory_order_relaxed);
                    }
                    uint32_t mask = HelixSimd_InHeapMask16Compressed(encs);
                    if (mask != 0U) {
                        atomic_thread_fence(memory_order_acquire);
                        while (mask != 0U) {
                            unsigned lane = HelixSwar_Ctz32(mask);
                            mask = HelixSwar_ClearLowestBit32(mask);
                            visitor(heap, (void *)&elems[i + lane], false, obj,
                                    ctx);
                        }
                    }
                }
#elif !defined(HELIX_SIMD_TSAN)
                const uintptr_t heapBase = heap->heapBase;
                const size_t heapSpan = heap->heapMaxBytes;
                for (; i + 8U <= lastIdx; i += 8U) {
                    uintptr_t vals[8];
                    for (size_t k = 0U; k < 8U; k++) {
                        vals[k] = atomic_load_explicit(&elems[i + k],
                                                       memory_order_relaxed);
                    }
                    uint32_t mask =
                        HelixSimd_InHeapMask8(vals, heapBase, heapSpan);
                    if (mask != 0U) {
                        atomic_thread_fence(memory_order_acquire);
                        while (mask != 0U) {
                            unsigned lane = HelixSwar_Ctz32(mask);
                            mask = HelixSwar_ClearLowestBit32(mask);
                            visitor(heap, (void *)&elems[i + lane], false, obj,
                                    ctx);
                        }
                    }
                }
#endif
                for (; i < lastIdx; i++) {
                    visitor(heap, (void *)&elems[i], false, obj, ctx);
                }
            }
        }
        return;
    }

    int32_t flags = rtti->rt.flags;
    if (LIKELY(HelixRtti_HasInlineRefMap(flags))) {
        uint32_t mask = HelixRtti_InlineRefSlotMask(flags);
        uintptr_t base = (uintptr_t)obj + sizeof(ObjectHeader);
#if !defined(HELIX_SIMD_TSAN)
        if ((mask & 0x0FU) == 0x0FU && base >= rangeStart && base < rangeEnd &&
            (rangeEnd - base) > 3U * sizeof(HelixRef_t)) {
            assert((size_t)rtti->size >=
                   sizeof(ObjectHeader) + 4U * sizeof(HelixRef_t));
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
            const _Atomic(uint32_t) *slots = (const _Atomic(uint32_t) *)base;
            uint32_t encs[4];
            encs[0] = atomic_load_explicit(&slots[0], memory_order_relaxed);
            encs[1] = atomic_load_explicit(&slots[1], memory_order_relaxed);
            encs[2] = atomic_load_explicit(&slots[2], memory_order_relaxed);
            encs[3] = atomic_load_explicit(&slots[3], memory_order_relaxed);
            uint32_t hit = HelixSimd_InHeapMask4Compressed(encs);
            bool hit4 = false;
            if ((mask & 0x10U) != 0U &&
                (rangeEnd - base) > 4U * sizeof(HelixRef_t)) {
                assert((size_t)rtti->size >=
                       sizeof(ObjectHeader) + 5U * sizeof(HelixRef_t));
                uint32_t enc4 =
                    atomic_load_explicit(&slots[4], memory_order_relaxed);
                hit4 = HelixCompressed_IsHeapEnc(enc4);
            }
            if ((hit != 0U) || hit4) {
                atomic_thread_fence(memory_order_acquire);
                while (hit != 0U) {
                    unsigned k = HelixSwar_Ctz32(hit);
                    hit = HelixSwar_ClearLowestBit32(hit);
                    visitor(heap, (void *)&slots[k], false, obj, ctx);
                }
                if (hit4) {
                    visitor(heap, (void *)&slots[4], false, obj, ctx);
                }
            }
#else
            const _Atomic(uintptr_t) *slots = (const _Atomic(uintptr_t) *)base;
            uintptr_t vals[4];
            vals[0] = atomic_load_explicit(&slots[0], memory_order_relaxed);
            vals[1] = atomic_load_explicit(&slots[1], memory_order_relaxed);
            vals[2] = atomic_load_explicit(&slots[2], memory_order_relaxed);
            vals[3] = atomic_load_explicit(&slots[3], memory_order_relaxed);
            uint32_t hit =
                HelixSimd_InHeapMask4(vals, heap->heapBase, heap->heapMaxBytes);
            bool hit4 = false;
            if ((mask & 0x10U) != 0U &&
                (rangeEnd - base) > 4U * sizeof(HelixRef_t)) {
                assert((size_t)rtti->size >=
                       sizeof(ObjectHeader) + 5U * sizeof(HelixRef_t));
                uintptr_t val4 =
                    atomic_load_explicit(&slots[4], memory_order_relaxed);
                hit4 = HelixHeap_ContainsAddr(heap, val4);
            }
            if ((hit != 0U) || hit4) {
                atomic_thread_fence(memory_order_acquire);
                while (hit != 0U) {
                    unsigned k = HelixSwar_Ctz32(hit);
                    hit = HelixSwar_ClearLowestBit32(hit);
                    visitor(heap, (void *)&slots[k], false, obj, ctx);
                }
                if (hit4) {
                    visitor(heap, (void *)&slots[4], false, obj, ctx);
                }
            }
#endif
        } else
#endif
        {
            while (mask != 0U) {
                unsigned k = HelixSwar_Ctz32(mask);
                mask &= mask - 1U;
                uintptr_t slotAddr = base + (size_t)k * sizeof(HelixRef_t);
                if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
                    visitor(heap, (void *)slotAddr, false, obj, ctx);
                }
            }
        }
    } else {
        int32_t *offsets = rtti->refFieldOffsets;
        for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
            int32_t rawOff = offsets[i];
            bool isWide = (rawOff & HELIX_REF_OFFSET_WIDE_BIT) != 0;
            size_t byteOff = (size_t)(rawOff & ~HELIX_REF_OFFSET_WIDE_BIT);
            uintptr_t slotAddr = (uintptr_t)obj + byteOff;
            if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
                visitor(heap, (void *)slotAddr, isWide, obj, ctx);
            }
        }
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    if (refKind != 0) {
        uintptr_t slotAddr = (uintptr_t)HelixObject_ReferentSlot(obj);
        if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
            if (mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE ||
                (refKind == RTTI_REFERENCE_KIND_SOFT && includeSoftReferent)) {
                visitor(heap, (void *)slotAddr, false, obj, ctx);
            } else if (mode == HELIX_VISIT_YOUNG_CARD) {
                // Old/pinned Reference pointing into Young CSet must be
                // updated (if referent survives) or cleared (if dead) at STW.
                uintptr_t val = HelixSlot_Load((void *)slotAddr, false,
                                               memory_order_acquire);
                if (val != 0 && HelixHeap_ContainsAddr(heap, val)) {
                    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
                    uint8_t targetCSet = atomic_load_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[targetR],
                        memory_order_acquire);
                    if (targetCSet == HELIX_CSET_YOUNG ||
                        HelixHeap_IsYoungPinnedCSet(targetCSet) ||
                        targetCSet == HELIX_CSET_YOUNG_EAGER_LEAF) {
                        YoungSlotCtx *yctx = (YoungSlotCtx *)ctx;
                        if (yctx != NULL && yctx->youngWeakStack != NULL) {
                            HelixLocalStack_Push(yctx->youngWeakStack,
                                                 (void *)obj);
                        } else {
                            void *item = (void *)obj;
                            HelixWorkQueue_PushItems(&heap->youngWeakRefQueue,
                                                     &item, 1);
                        }
                    } else {
                        // Even when targetR is excluded from Young CSet (e.g.
                        // cycle-pinned Young/Survivor or active YOUNG_EAGER),
                        // keep the card dirty so a later Young GC still
                        // discovers this cross-gen Reference once the target is
                        // unpinned/probed.
                        HelixRegionState targetSt =
                            (HelixRegionState)atomic_load_explicit(
                                &heap->regions[targetR].state,
                                memory_order_acquire);
                        if (targetSt == HELIX_REGION_YOUNG ||
                            targetSt == HELIX_REGION_YOUNG_SURVIVOR ||
                            UNLIKELY(HelixRegion_HasFlag(
                                &heap->regions[targetR],
                                HELIX_REGION_FLAG_YOUNG_EAGER))) {
                            YoungSlotCtx *yctx = (YoungSlotCtx *)ctx;
                            if (yctx != NULL) {
                                if (yctx->markSlotCardDirectly) {
                                    size_t slotCard =
                                        HelixHeap_CardIndex(heap, slotAddr);
                                    if (UNLIKELY(atomic_load_explicit(
                                            &heap->oldGcActive,
                                            memory_order_relaxed))) {
                                        HelixBarrier_MarkCardYoungOnly(
                                            heap->cardTable, slotCard);
                                    } else {
                                        atomic_store_explicit(
                                            (_Atomic(uint8_t) *)&heap
                                                ->cardTable[slotCard],
                                            HELIX_CARD_DIRTY,
                                            memory_order_release);
                                    }
                                } else {
                                    yctx->keepCardDirty = true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

static inline void
visitObjectPreciseSlotsRange(HelixHeap *heap, Object *obj, uintptr_t rangeStart,
                             uintptr_t rangeEnd, bool includeSoftReferent,
                             HelixSlotVisitMode mode, HelixSlotVisitor visitor,
                             void *ctx) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    visitObjectPreciseSlotsRangeWithHeader(heap, obj, h, rangeStart, rangeEnd,
                                           includeSoftReferent, mode, visitor,
                                           ctx);
}

static inline void visitObjectPreciseSlots(HelixHeap *heap, Object *obj,
                                           bool includeSoftReferent,
                                           HelixSlotVisitor visitor,
                                           void *ctx) {
    visitObjectPreciseSlotsRange(heap, obj, 0, UINTPTR_MAX, includeSoftReferent,
                                 HELIX_VISIT_STRONG, visitor, ctx);
}

// Linear O(N) scan of Young TLAB-slice objects overlapping [rangeStart,
// rangeEnd) inside a HELIX_REGION_YOUNG region (whose allocBitmap stores
// 512B-aligned TLAB-slice anchor bits rather than per-object bits).
// `oldLiveValid` passes the pre-snapshotted `oldLiveBitmapValid` boolean so
// Young card scans never split `filterLivePreTams` from `verifiedObjectStart`.
HELIX_INTERNAL void helix_scanYoungRangePreciseSlotsEx(
    HelixHeap *heap, uint32_t rIdx, uintptr_t rangeStart, uintptr_t rangeEnd,
    uintptr_t scanLimit, bool includeSoftReferent, HelixSlotVisitMode mode,
    bool oldLiveValid, HelixSlotVisitor visitor, void *ctx);

HELIX_INTERNAL void helix_scanYoungRangePreciseSlots(
    HelixHeap *heap, uint32_t rIdx, uintptr_t rangeStart, uintptr_t rangeEnd,
    uintptr_t scanLimit, bool includeSoftReferent, HelixSlotVisitMode mode,
    HelixSlotVisitor visitor, void *ctx);

// Preemptive Young GC card scan hitting an armed HELIX_CSET_OLD region:
// if `srcObj` is already a forwarded shell in Old From-Space, redirect the
// card's relative byte interval [loOff, hiOff) onto the canonical Old To-Space
// copy `copy` and dirty `copy`'s own card on surviving Young refs (covers both
// normal objects and cross-card reference arrays without leaking stale refs).
static inline NOINLINE void
visitCardObjectInOldCSetForYoung(HelixHeap *heap, Object *srcObj,
                                 uintptr_t cardStart, uintptr_t cardEnd,
                                 bool checkOverlap, bool includeSoftReferent,
                                 HelixSlotVisitor visitor, YoungSlotCtx *yctx) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(srcObj);
    if (UNLIKELY(h == 0))
        return;
    if (HelixObject_IsForwardedWord(h)) {
        Object *first = HelixObject_ForwardedAddr(h);
        if (UNLIKELY(!HelixHeap_ContainsPtr(heap, first)))
            return;
        Object *copy = HelixObject_ResolveForwarded(first);
        if (UNLIKELY(!HelixHeap_ContainsPtr(heap, copy)))
            return;
        uintptr_t ch = HelixObject_LoadHeaderAcquire(copy);
        if (UNLIKELY(ch == 0 || HelixObject_IsForwardedWord(ch)))
            return;
        size_t sz = HelixObject_SizeFromHeader(copy, ch);
        uintptr_t srcAddr = (uintptr_t)srcObj;
        if (checkOverlap && srcAddr + sz <= cardStart)
            return;
        size_t loOff =
            (cardStart > srcAddr) ? (size_t)(cardStart - srcAddr) : 0U;
        size_t hiOff = (cardEnd > srcAddr) ? (size_t)(cardEnd - srcAddr) : 0U;
        if (hiOff > sz)
            hiOff = sz;
        if (loOff >= hiOff)
            return;
        bool savedDirect = false;
        size_t savedLastCard = SIZE_MAX;
        if (yctx != NULL) {
            savedDirect = yctx->markSlotCardDirectly;
            savedLastCard = yctx->lastDirtyCard;
            yctx->markSlotCardDirectly = true;
            yctx->lastDirtyCard = SIZE_MAX;
        }
        uintptr_t copyAddr = (uintptr_t)copy;
        visitObjectPreciseSlotsRangeWithHeader(
            heap, copy, ch, copyAddr + loOff, copyAddr + hiOff,
            includeSoftReferent, HELIX_VISIT_YOUNG_CARD, visitor, (void *)yctx);
        if (yctx != NULL) {
            yctx->markSlotCardDirectly = savedDirect;
            yctx->lastDirtyCard = savedLastCard;
        }
        return;
    }
    if (checkOverlap) {
        size_t sz = HelixObject_SizeFromHeader(srcObj, h);
        if ((uintptr_t)srcObj + sz <= cardStart)
            return;
    }
    visitObjectPreciseSlotsRangeWithHeader(
        heap, srcObj, h, cardStart, cardEnd, includeSoftReferent,
        HELIX_VISIT_YOUNG_CARD, visitor, (void *)yctx);
}

// Iterate every valid published object overlapping 512B card `cardIdx`,
// invoking `visitor` on all precise reference slots falling inside that card.
// When `scanLimit != 0`, stop scanning at `scanLimit` (e.g. snapshotted `tams`
// for concurrent Phase 3/4b scanning so active mutator TLABs are never read).
static inline void
scanCardPreciseSlotsEx(HelixHeap *heap, size_t cardIdx, uintptr_t scanLimit,
                       bool includeSoftReferent, HelixSlotVisitMode mode,
                       bool oldLiveValid, HelixSlotVisitor visitor, void *ctx) {
    uintptr_t cardStart = HelixHeap_AddrForCard(heap, cardIdx);
    uintptr_t cardEnd = cardStart + HELIX_CARD_SIZE;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, cardStart);
    if (rIdx >= HelixHeap_CommittedRegions(heap))
        return;

    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (HelixRegion_IsInactiveState(st))
        return;

    if (st == HELIX_REGION_HUMONGOUS_START ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        Object *hum = HelixHeap_FindObjectContaining(heap, cardStart);
        if (hum != NULL) {
            visitObjectPreciseSlotsRange(heap, hum, cardStart, cardEnd,
                                         includeSoftReferent, mode, visitor,
                                         ctx);
        }
        return;
    }

    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
        HELIX_BM_FULL) {
        helix_scanYoungRangePreciseSlotsEx(heap, rIdx, cardStart, cardEnd,
                                           scanLimit, includeSoftReferent, mode,
                                           oldLiveValid, visitor, ctx);
        return;
    }

    uintptr_t regionBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t regionTop =
        scanLimit != 0 ? scanLimit
                       : atomic_load_explicit(&r->top, memory_order_acquire);
    if (cardStart >= regionTop)
        return;
    if (cardEnd > regionTop)
        cardEnd = regionTop;

    bool isOldCSetForYoung =
        (mode == HELIX_VISIT_YOUNG_CARD && st == HELIX_REGION_OLD &&
         atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                              memory_order_relaxed) == HELIX_CSET_OLD);
    bool oldLiveValidForFilter =
        (st == HELIX_REGION_OLD || st == HELIX_REGION_YOUNG ||
         st == HELIX_REGION_YOUNG_SURVIVOR) &&
        oldLiveValid && HelixHeap_HasOldMetadata(heap) &&
        heap->liveBitmap.words != NULL;
    bool filterLiveOld =
        ((st == HELIX_REGION_OLD) &&
         (mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE || isOldCSetForYoung)) ||
        ((mode == HELIX_VISIT_YOUNG_CARD ||
          mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE) &&
         oldLiveValidForFilter);
    uintptr_t oldTams =
        filterLiveOld ? atomic_load_explicit(&r->tams, memory_order_acquire)
                      : 0;

    // 1. Check if an object starting before cardStart spans into this card.
    // For a 4x Logical Medium Super-Region (`SUPER_CONT`), extend the backward
    // object-start search to `SUPER_HEAD`'s base so medium objects crossing
    // base-region boundaries are discovered in O(1), and check `tams` against
    // the actual region where `prevObj` begins.
    uint32_t minRegionId = HelixHeap_SuperHeadId(heap, rIdx);
    uintptr_t minBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, minRegionId);
    size_t minGranule = HelixHeap_GranuleIndex(heap, minBase);
    size_t cardStartGranule = HelixHeap_GranuleIndex(heap, cardStart);
    if (cardStartGranule > minGranule) {
        size_t prevGranule = 0;
        if (HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule,
                                    cardStartGranule - 1, &prevGranule)) {
            Object *prevObj =
                (Object *)HelixHeap_AddrForGranule(heap, prevGranule);
            uintptr_t prevTams = oldTams;
            if (filterLiveOld && (uintptr_t)prevObj < regionBase) {
                uint32_t prevRIdx =
                    HelixHeap_RegionIndex(heap, (uintptr_t)prevObj);
                prevTams = atomic_load_explicit(&heap->regions[prevRIdx].tams,
                                                memory_order_acquire);
            }
            if (!filterLiveOld || (uintptr_t)prevObj >= prevTams ||
                HelixBitmap_Test(&heap->liveBitmap, prevGranule)) {
                if (UNLIKELY(isOldCSetForYoung)) {
                    visitCardObjectInOldCSetForYoung(
                        heap, prevObj, cardStart, cardEnd, true,
                        includeSoftReferent, visitor, (YoungSlotCtx *)ctx);
                } else {
                    uintptr_t h = HelixObject_LoadHeaderAcquire(prevObj);
                    if (LIKELY(h != 0) && !HelixObject_IsForwardedWord(h)) {
                        size_t sz = HelixObject_SizeFromHeader(prevObj, h);
                        if ((uintptr_t)prevObj + sz > cardStart) {
                            visitObjectPreciseSlotsRangeWithHeader(
                                heap, prevObj, h, cardStart, cardEnd,
                                includeSoftReferent, mode, visitor, ctx);
                        }
                    }
                }
            }
        }
    }

    // 2. Visit all objects starting inside [cardStart, cardEnd).
    // During Old Phase 3/4 (and preemptive Young scans of HELIX_CSET_OLD),
    // skip dead pre-TAMS Old objects directly via liveBitmap so dead Old slots
    // never scan or resurrect dead Group-g graphs.
    size_t curGranule = cardStartGranule;
    size_t endGranule = HelixHeap_GranuleIndex(heap, cardEnd);
    size_t found = 0;
    if (filterLiveOld && cardStart < oldTams) {
        uintptr_t splitAddr = cardEnd < oldTams ? cardEnd : oldTams;
        size_t splitGranule = HelixHeap_GranuleIndex(heap, splitAddr);
        while (HelixBitmap_FindNextSet(&heap->liveBitmap, curGranule,
                                       splitGranule, &found)) {
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
            if (UNLIKELY(isOldCSetForYoung)) {
                visitCardObjectInOldCSetForYoung(heap, obj, cardStart, cardEnd,
                                                 false, includeSoftReferent,
                                                 visitor, (YoungSlotCtx *)ctx);
            } else {
                visitObjectPreciseSlotsRange(heap, obj, cardStart, cardEnd,
                                             includeSoftReferent, mode, visitor,
                                             ctx);
            }
            curGranule = found + 1;
        }
        curGranule = splitGranule;
    }
    while (HelixBitmap_FindNextSet(&heap->allocBitmap, curGranule, endGranule,
                                   &found)) {
        Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
        if (UNLIKELY(isOldCSetForYoung)) {
            visitCardObjectInOldCSetForYoung(heap, obj, cardStart, cardEnd,
                                             false, includeSoftReferent,
                                             visitor, (YoungSlotCtx *)ctx);
        } else {
            visitObjectPreciseSlotsRange(heap, obj, cardStart, cardEnd,
                                         includeSoftReferent, mode, visitor,
                                         ctx);
        }
        curGranule = found + 1;
    }
}

static inline void scanCardPreciseSlots(HelixHeap *heap, size_t cardIdx,
                                        uintptr_t scanLimit,
                                        bool includeSoftReferent,
                                        HelixSlotVisitMode mode,
                                        HelixSlotVisitor visitor, void *ctx) {
    bool oldLiveValid =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire);
    scanCardPreciseSlotsEx(heap, cardIdx, scanLimit, includeSoftReferent, mode,
                           oldLiveValid, visitor, ctx);
}

// =============================================================================
// Conservative Root Scanning & STW Parallel Root Stealing
// =============================================================================
#define HELIX_YOUNG_BITSET_MAX_REGIONS 4096u
#define HELIX_YOUNG_BITSET_WORDS (HELIX_YOUNG_BITSET_MAX_REGIONS / 64u)

#if defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(TARGET_PLAYDATE) ||        \
    (UINTPTR_MAX == UINT32_MAX)
#define HELIX_STW_OLD_MARK_SEEN_SLOTS 32U
#else
#define HELIX_STW_OLD_MARK_SEEN_SLOTS 256U
#endif

typedef struct HelixRootScanCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool pinRegions;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onRoot;
    void *userCtx;
    HelixLocalStack *rawYoungStack;
    bool useYoungBits;
    // Strictly read-only L1 snapshot across parallel STW workers (zero MESI
    // cache-line invalidation or data races). Holds unpinned Young/RAW_PTR
    // bits for `HELIX_ROOT_FILTER_YOUNG_ONLY`, or unpinned Group-g/RAW_PTR
    // bits for `HELIX_ROOT_FILTER_OLD_GROUP`.
    const uint64_t *youngBits;
    bool deferAllOldMarkRoots;
    uintptr_t *seenWords;
    uint64_t scannedBytes;
    bool bdYoung;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixPreciseRootList *preciseOut;
    size_t spPreciseDeferred;
    size_t spPrecisePinned;
#endif
    // Young regions this scan was the first to pin.
    size_t youngPins;
} HelixRootScanCtx;

// =============================================================================
// Special Objects (BlobArrays & ObjectTracer owners) Conservative Scanning
// =============================================================================
typedef struct SpecialScanCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool pinRegions;
    bool skipAboveTams;
    bool deferAllOldMarkRoots;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onObj;
    void *userCtx;
    HelixLocalStack *rawYoungStack;
    // Active per-owner deferred-roots writer during Init-Old-Mark STW for raw
    // pre-TAMS Old/Humongous word capture (NULL outside deferred Old owners or
    // when shadow checkmark verification requires eager resolution).
    HelixDeferredRootsWriter *deferredOldWriter;
    // Read-only L1 bitmap of unpinned Group-g + RAW_PTR regions during
    // `HELIX_ROOT_FILTER_OLD_GROUP` (NULL for other filters).
    const uint64_t *groupBits;
    uintptr_t *seenWords;
    bool scannedAnyRange;
    bool hitYoungGen;
    bool youngPinOverflow;
    bool recordOldPins;
    bool oldPinOverflow;
    uint8_t oldPinCount;
    uint8_t rawPtrFollowDepth;
    uint8_t pinnedTenureAge;
    uint32_t youngPinR0;
    uint32_t youngPinR1;
    uint32_t oldPinR[HELIX_SPECIAL_OLD_PIN_CACHE_CAP];
    Object *ownerObj;
    Object *lastRawBp;
    uint64_t scannedBytes;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixPreciseRootList *preciseOut;
#endif
} SpecialScanCtx;

// A stack holds a young reference that this pause may move. The regions kept
// for the next pauses are those of objects that stay where they are, so the
// owner must be scanned again.
static inline void HelixSpecialScan_NoteMovingYoung(SpecialScanCtx *ctx) {
    ctx->hitYoungGen = true;
    ctx->youngPinOverflow = true;
}

// Chunk size for splitting deep mutator stacks & large custom root ranges
// (> 32 KiB) into parallel stealable STW work units (zero malloc inside STW).
#define HELIX_STW_RANGE_CHUNK_BYTES ((size_t)32768U)
#define HELIX_STW_MAX_RANGE_CHUNKS 128U

typedef struct HelixStwRangeChunk {
    void *low;
    void *high;
#ifdef SN_ASAN
    void *asanFakeStack;
#endif
    bool isCustomRoot;
} HelixStwRangeChunk;

// Ephemeral stack-allocated work-stealing descriptor for STW parallel root
// scanning (`HELIX_TASK_STW_SCAN_ROOTS`, zero malloc inside STW).
// Read-only inputs, each contended work-stealing cursor, and end-of-phase
// aggregation counters are isolated across hardware cache lines so STW workers
// never invalidate sibling cursors or read-only scan parameters.
typedef struct HelixStwRootScanState {
    _Alignas(HELIX_CACHE_LINE_SIZE) uint32_t committed;
    bool pinRegions;
    bool scanSpecials;
    bool isOldMarkMode;
    bool diagBreakdown;
    bool useYoungBits;
    bool deferAllOldMarkRoots;
    uint8_t pinnedTenureAge;
    HelixRootFilter filter;
    int32_t filterGroupId;
    const uint64_t *youngBits;
    HelixSpecialEntry *specialEntries;
    size_t specialCount;
    size_t specialOldPrefix;
    size_t rangeChunkCount;
    HelixStwRangeChunk rangeChunks[HELIX_STW_MAX_RANGE_CHUNKS];

    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uintptr_t mutatorCursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uintptr_t customRootCursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t specialCursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t rangeChunkCursor;

    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t specialYoungSkipped;
    atomic_uint_fast64_t oldPinPopulated;
    atomic_uint_fast64_t totalScannedBytes;
    atomic_uint_fast64_t dynamicTracerCount;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_flag preciseLock;
    HelixPreciseRootList *preciseOut;
#endif
    atomic_uint_fast64_t stackScannedBytes;
    atomic_uint_fast64_t customScannedBytes;
    atomic_uint_fast64_t specialScannedBytes;
    atomic_uint_fast64_t dynScannedBytes;
    atomic_uint_fast64_t dynRootNs;
} HelixStwRootScanState;

// Ephemeral stack-allocated work-stealing descriptors for parallel STW
// emergency rescue (`HELIX_TASK_STW_RESCUE_PINNED`), forwarded-shell scrub
// (`HELIX_TASK_STW_SCRUB_PINNED`), and lock-free `specialObjects` pre-filter
// (`HELIX_TASK_STW_PRUNE_SPECIALS`).
typedef struct HelixStwRescueState {
    _Alignas(HELIX_CACHE_LINE_SIZE) const uint32_t *regionIds;
    uint32_t regionCount;
    uint8_t csetTag;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t cursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_bool pinnedNewRegion;
} HelixStwRescueState;

typedef struct HelixStwScrubState {
    _Alignas(HELIX_CACHE_LINE_SIZE) const uint32_t *regionIds;
    uint32_t regionCount;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t cursor;
} HelixStwScrubState;

#define HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG ((uintptr_t)1U)
#define HELIX_STW_PRUNE_SPECIALS_MIN 512U
#define HELIX_STW_PRUNE_SPECIALS_BATCH 64U

typedef struct HelixStwPruneSpecialsState {
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixSpecialEntry *entries;
    size_t endIdx;
    uint8_t csetTag;
    uint8_t pinDomainMask;
    bool pruneUnforwarded;
    bool isOldMarkPrune;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t cursor;
} HelixStwPruneSpecialsState;

#if defined(SCALANATIVE_HELIX_STATEPOINT)
// Ephemeral stack-allocated work-stealing descriptor for updating the exact
// stack slots of moved objects (`HELIX_TASK_STW_RELOCATE_ROOTS`).
typedef struct HelixStwRelocateState {
    HelixPreciseRootList *roots;
    bool inOldPhase4EvacWorker;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t cursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t forwarded;
} HelixStwRelocateState;
#endif

// Ephemeral stack-allocated work-stealing descriptor for Final-Mark STW
// parallel suspended virtual-thread stack tracing
// (`HELIX_TASK_STW_TRACE_VT_STACKS`).
typedef struct HelixStwTraceVtState {
    _Alignas(HELIX_CACHE_LINE_SIZE) GC_ObjectTracerFn *trace;
    HelixSpecialEntry *specialEntries;
    size_t specialCount;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t specialCursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t vtSkipped;
} HelixStwTraceVtState;

// Ephemeral stack-allocated work-stealing descriptor for Final-Mark STW
// parallel permanent-pin recomputation + empty Old/Humongous/4x-Medium
// classification (`HELIX_TASK_STW_FINAL_MARK_REGIONS`).
#define HELIX_STW_FINAL_MARK_REGIONS_MIN 256U
#define HELIX_STW_FINAL_MARK_REGIONS_BATCH 32U

typedef struct HelixStwFinalMarkRegionsState {
    _Alignas(HELIX_CACHE_LINE_SIZE) uint32_t committed;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t cursor;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast32_t reclaimCount;
    atomic_uint_fast32_t emptyReclaimed;
    atomic_uint_fast32_t leafHitRegions;
    atomic_uint_fast32_t pinnedRegions;
    atomic_uint_fast32_t uncheckedPermPinRegions;
} HelixStwFinalMarkRegionsState;

static inline void helix_lockWeakSlots(HelixHeap *heap) {
    while (atomic_flag_test_and_set_explicit(&heap->weakSlotsLock,
                                             memory_order_acquire)) {
        Helix_CpuPause();
    }
}

static inline void helix_unlockWeakSlots(HelixHeap *heap) {
    atomic_flag_clear_explicit(&heap->weakSlotsLock, memory_order_release);
}

// Atomic CAS update for registered external `weakSlotRegions` entries: avoids
// TSan data races and prevents STW forwarding/clearing from clobbering a
// concurrent Unmanaged thread's newer store into the same weak slot.
static inline bool helixWeakSlotCasUpdate(void **slot, uintptr_t expectedVal,
                                          void *newVal) {
    void *expected = (void *)expectedVal;
    return __atomic_compare_exchange_n(slot, &expected, newVal, false,
                                       __ATOMIC_RELEASE, __ATOMIC_RELAXED);
}

static inline bool helixRootFilterSkipRegion(HelixRegion *r,
                                             HelixRootFilter filter,
                                             int32_t filterGroupId,
                                             bool pinRegions, bool hasOnObj) {
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        bool isEager = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER);
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR &&
            !isEager) {
            return true;
        }
        return pinRegions && !hasOnObj && !isEager &&
               HelixRegion_StaysInYoungGc(r);
    }
    if (filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_OLD ||
            atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                filterGroupId) {
            return true;
        }
        return pinRegions && !hasOnObj && HelixRegion_StaysInOldGroup(r);
    }
    return pinRegions && !hasOnObj && HelixRegion_StaysInAllGc(r);
}

static inline INLINE bool isYoungRegionState(HelixRegionState st) {
    return st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR;
}

// Eligible for O(1) Young-clean handle caching & resumed-owner pruning iff the
// object has an ObjectTracer (`RTTI_FLAG_HAS_OBJECT_TRACER`, e.g. one-shot
// SuspendedStacks), is not an array / intrinsically pinned BlobArray, and has
// no mutable raw pointer fields outside `fields[0]`.
static inline bool helixIsCacheableObjectTracerOwner(const Rtti *rtti) {
    return HelixObject_IsCacheableTracerOwner(rtti);
}

static inline bool helixIsResumedObjectTracerOwner(const Object *obj) {
    return HelixObject_IsResumedTracerOwner(obj);
}

typedef enum HelixMutatorGcOp {
    HELIX_GC_OP_YOUNG = 0,
    HELIX_GC_OP_OLD = 1,
    HELIX_GC_OP_FULL = 2,
    HELIX_GC_OP_FULL_OOM = 3
} HelixMutatorGcOp;

// Shared per-worker PLAB helpers (TLS owned by HelixCollector.c).
HELIX_INTERNAL HelixYoungPlabSet *helixWorkerYoungPlabs(void);
HELIX_INTERNAL HelixAllocBuffer *helixWorkerOldPlab(void);
HELIX_INTERNAL HelixAllocBuffer *helixWorkerOldLeafPlab(void);
HELIX_INTERNAL void helix_resetWorkerPlabs(HelixHeap *heap);
HELIX_INTERNAL bool helix_shouldDeferReferenceKind(HelixHeap *heap,
                                                   int32_t refKind);

// Shared core evacuation & cycle coordination helpers (HelixCollector.c).
HELIX_INTERNAL Object *helix_evacuateObjectImpl(
    HelixHeap *heap, Object *obj, HelixYoungPlabSet *youngPlabs,
    HelixAllocBuffer *oldPlab, HelixAllocBuffer *oldLeafPlab,
    YoungSlotCtx *youngCtx, bool inOldPhase4EvacWorker,
    bool verifiedObjectStart, bool *outWonCopy);
HELIX_INTERNAL void helix_acquireGcCycleLock(HelixHeap *heap,
                                             bool callerIsMutator);
HELIX_INTERNAL void helix_waitYoungGcIdle(HelixHeap *heap, bool callerIsMutator)
    HELIX_EXCLUDES(heap->bgLock);
HELIX_INTERNAL void helix_waitBgProgressSlice(HelixHeap *heap, uint64_t waitNs);
HELIX_INTERNAL bool helix_recomputeRegionPermanentPinsSTWEx(HelixHeap *heap,
                                                            HelixRegion *r);
HELIX_INTERNAL void helix_recomputeRegionPermanentPinsSTW(HelixHeap *heap,
                                                          HelixRegion *r);
HELIX_INTERNAL void helix_rescuePinnedCSetRegionsSTW(HelixHeap *heap,
                                                     uint8_t csetTag,
                                                     const uint32_t *regionIds,
                                                     uint32_t regionCount);
HELIX_INTERNAL void helix_rescueExplicitYoungRegionsAndFixpointSTW(
    HelixHeap *heap, const uint32_t *regionIds, uint32_t regionCount,
    uint32_t committedEnd);
HELIX_INTERNAL void helix_workerStwRescuePinned(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_scrubForwardedShellsInPinnedRegionSTW(HelixHeap *heap,
                                                                uint32_t rIdx);
HELIX_INTERNAL void helix_scrubPinnedCSetRegionsSTW(HelixHeap *heap,
                                                    const uint32_t *regionIds,
                                                    uint32_t regionCount);
HELIX_INTERNAL void helix_workerStwScrubPinned(HelixHeap *heap, int workerId);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
HELIX_INTERNAL void helix_workerStwRelocateRoots(HelixHeap *heap);
#endif

// Conservative stack/range/TLS root primitives (HelixRoots.c).
HELIX_INTERNAL NO_SANITIZE void
HelixRoots_ScanConservativeRange(HelixRootScanCtx *ctx, word_t **from,
                                 size_t wordsLength, size_t stride);
HELIX_INTERNAL void *HelixRoots_EffectiveCustomRootEnd(void *low, void *high);
HELIX_INTERNAL NO_SANITIZE void
HelixRoots_ScanCustomRootRange(HelixRootScanCtx *ctx, void *low, void *high);
HELIX_INTERNAL NO_SANITIZE void
HelixRoots_DynamicRootScanAdapter(void *rawCtx, void *low, void *high);
#ifdef SN_ASAN
HELIX_INTERNAL NOINLINE NO_SANITIZE void
HelixRoots_ScanAsanFakeFrames(HelixRootScanCtx *ctx, void *low, void *high,
                              void *asanFakeStack);
#else
static inline void HelixRoots_ScanAsanFakeFrames(HelixRootScanCtx *ctx,
                                                 void *low, void *high,
                                                 void *asanFakeStack) {
    (void)ctx;
    (void)low;
    (void)high;
    (void)asanFakeStack;
}
#endif
HELIX_INTERNAL NO_SANITIZE void
HelixRoots_ScanThreadStack(HelixRootScanCtx *ctx, MutatorThread *thread);
HELIX_INTERNAL NO_SANITIZE void HelixRoots_ScanThreadStackWithChunking(
    HelixRootScanCtx *ctx, MutatorThread *thread, bool skipLargeRanges);
HELIX_INTERNAL size_t HelixRoots_CollectLargeThreadStackChunks(
    MutatorThread *thread, HelixStwRangeChunk *outChunks, size_t maxChunks,
    size_t *outAddedBytes, size_t *outTotalStackBytes);
HELIX_INTERNAL void HelixRoots_BuildReadOnlyYoungBits(HelixHeap *heap,
                                                      uint32_t committed,
                                                      uint64_t *youngBits);
HELIX_INTERNAL bool HelixRoots_BuildReadOnlyOldGroupBits(HelixHeap *heap,
                                                         uint32_t committed,
                                                         int32_t filterGroupId,
                                                         uint64_t *groupBits);
HELIX_INTERNAL void HelixRoots_PrimeStackGuardCache(void);

// Parallel STW root stealing & special-object/VT-stack scanning
// (HelixStwRoots.c).
HELIX_INTERNAL void helix_scanSpecialEntrySTW(
    HelixHeap *heap, HelixSpecialEntry *entry, bool inOldPrefix,
    uint32_t committed, bool pinRegions, bool isOldMarkMode,
    bool deferAllOldMarkRoots, HelixRootFilter filter, int32_t filterGroupId,
    uint8_t pinnedTenureAge, const uint64_t *groupBits, uintptr_t *seenWords,
    HelixRootObjectCallback onObj, void *userCtx,
    HelixLocalStack *rawYoungStack, uint64_t *outYoungSkipped,
    uint64_t *outOldPinPopulated, uint64_t *outScannedBytes,
    uint64_t *outDynamicTracers, HelixDeferredRootsWriter *deferred
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    ,
    HelixPreciseRootList *preciseOut
#endif
);
HELIX_INTERNAL void helix_workerStwScanRoots(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_workerStwPruneSpecials(HelixHeap *heap, int workerId);
HELIX_INTERNAL void
helix_updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                      bool pruneUnforwarded,
                                      uint8_t pinDomainMask);
HELIX_INTERNAL NO_SANITIZE void
helix_scanSpecialConservativeRange(void *rawCtx, void *low, void *high);
HELIX_INTERNAL void helix_scanObjectConservativeFields(
    HelixHeap *heap, Object *obj, bool pinRegions, bool allowObjectTracer,
    bool skipAboveTams, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx);
HELIX_INTERNAL void helix_scanObjectConservativeFieldsForOldMark(
    HelixHeap *heap, Object *obj, bool pinRegions, bool allowObjectTracer,
    bool skipAboveTams, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx);

// Fallback Stop-The-World Full GC domain (HelixFullGC.c).
HELIX_INTERNAL bool helix_collectFullSTWImpl(HelixHeap *heap,
                                             bool callerIsMutator,
                                             bool clearSoftRefs);
HELIX_INTERNAL bool helix_collectFullSTWOnOOMImpl(HelixHeap *heap,
                                                  uint64_t expectedFullGcCount,
                                                  uint32_t minRegionsNeeded);

// Switch a Managed mutator caller into Unmanaged around concurrent non-STW
// GC phases (`RunYoungEvacTask`, `OLD_BUILD_RSET`, `FinishDeferredReclaim`,
// etc.) so a co-running STW handshake never stalls waiting on this thread.
static inline bool helix_enterUnmanagedForGcWork(bool callerIsMutator) {
    if (callerIsMutator && currentMutatorThread != NULL &&
        atomic_load_explicit(&currentMutatorThread->state,
                             memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        HelixMutatorThread_PreFlushSatb(currentMutatorThread);
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        return true;
    }
    return false;
}

static inline void helix_leaveUnmanagedForGcWork(bool switched) {
    if (switched && currentMutatorThread != NULL) {
        HelixMutatorThread_Admit(currentMutatorThread);
    }
}

// Young GC domain (HelixYoungGC.c).
HELIX_INTERNAL void helix_workerYoungWeakProc(HelixHeap *heap);
HELIX_INTERNAL void helix_processYoungWeakSlotsSTW(HelixHeap *heap);
HELIX_INTERNAL void helix_workerYoungEvac(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_workerStwYoungDrain(HelixHeap *heap, int workerId);
HELIX_INTERNAL bool helix_assistYoungWorkChunk(HelixHeap *heap);
HELIX_INTERNAL bool helix_collectYoungImpl(HelixHeap *heap,
                                           bool callerIsMutator,
                                           uint64_t expectedFullGcCount,
                                           bool deduplicateStall);
HELIX_INTERNAL bool helix_shouldTriggerYoungGC(const HelixHeap *heap,
                                               uint32_t committed,
                                               uint32_t youngR, uint32_t freeR);
HELIX_INTERNAL void helix_servicePendingYoungDuringOld(HelixHeap *heap,
                                                       bool callerIsMutator);

// Old Mark & RSet build domain (HelixOldMark.c).
HELIX_INTERNAL void helix_pauseOldMarkWorkers(HelixHeap *heap);
HELIX_INTERNAL void helix_resumeOldMarkWorkers(HelixHeap *heap);
HELIX_INTERNAL void
helix_markObjectLive(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                     HelixLocalStack *youngStack, HelixLocalStack *oldWeakStack,
                     HelixSpanLocal *localSpans, HelixLiveBytesCache *liveCache,
                     bool verifiedObjectStart);
HELIX_INTERNAL void helix_workerOldResolveYoungRoots(HelixHeap *heap);
typedef struct OldMarkRootCtx {
    HelixLocalStack *stack;
    HelixLocalStack *youngStack;
    HelixSpanLocal *spans;
    HelixLiveBytesCache *liveCache;
} OldMarkRootCtx;
HELIX_INTERNAL void helix_oldMarkRootCallback(HelixHeap *heap, Object *obj,
                                              void *ctx);
HELIX_INTERNAL void helix_workerOldMark(HelixHeap *heap, int workerId,
                                        bool recordCRDT, bool allowObjectTracer,
                                        bool pinConservative, bool isConcurrent,
                                        bool isParallel);
HELIX_INTERNAL bool helix_assistOldMarkOneUnit(HelixHeap *heap);
HELIX_INTERNAL void helix_workerStwTraceVtStacks(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_traceLiveVirtualThreadStacksSTW(HelixHeap *heap,
                                                          bool recordCRDT);
HELIX_INTERNAL void helix_workerOldBuildRSet(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_workerOldAccountLeafBytes(HelixHeap *heap,
                                                    int workerId);

// Old Group Evac & Ref-Update domain (HelixOldEvac.c).
HELIX_INTERNAL void
helix_updateWeakRefsAfterGroupEvacSTW(HelixHeap *heap, uint8_t pinDomainMask);
HELIX_INTERNAL void helix_workerOldWeakProc(HelixHeap *heap);
HELIX_INTERNAL void helix_processOldWeakSlotsAndSpecialsSTW(HelixHeap *heap);
HELIX_INTERNAL void helix_updateOldTriggerAfterMajorGC(HelixHeap *heap,
                                                       bool forOldGcCompletion);
HELIX_INTERNAL void helix_workerOldEvacGroup(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_workerOldUpdateRefs(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_workerOldDrainLvbCopies(HelixHeap *heap, int workerId,
                                                  bool isConcurrent);
HELIX_INTERNAL void helix_workerOldMergeCards(HelixHeap *heap, int workerId);
HELIX_INTERNAL void helix_workerOldPreclearMetadata(HelixHeap *heap,
                                                    int workerId);
HELIX_INTERNAL void helix_workerStwFinalMarkRegions(HelixHeap *heap,
                                                    int workerId);
HELIX_INTERNAL bool helix_collectOldImpl(HelixHeap *heap, bool callerIsMutator,
                                         uint64_t expectedFullGcCount,
                                         bool deduplicateStall);

#endif // defined(SCALANATIVE_GC_HELIX)
#endif // HELIX_COLLECTOR_INTERNAL_H

#ifndef HELIX_COLLECTOR_INTERNAL_H
#define HELIX_COLLECTOR_INTERNAL_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixObject.h"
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
//       * Init-Young STW swaps cardTable <-> cardSnapshot (helixSwapCardTablesSTW).
//       * Phase 4.3->4.4 STW swaps cardTable <-> oldGroupDrainCards
//         (helixSwapCardTableWithDrainSTW).
//   - Cleared on reclaimed regions by HelixHeap_ClearRegionMetadata.
//
// cardSnapshot (idle Young-GC scan buffer):
//   - Zero-invariant between Young GC cycles (cleared by workerYoungEvac as
//     cards are consumed and unconditionally cleared per reclaimed region).
//   - Owned exclusively by Young GC workers outside STW during Young evac.
//   - Also receives To-Space copy card marks during Old Phase 4.2 worker evac
//     so post-Group Old-to-Young refs are preserved without forcing STW rescan.
//
// oldDeltaCards (Old GC concurrent delta card table):
//   - Dirtied by mutators when oldGcActive == true (acquired load in
//     HelixBarrier_MarkCardsRange) and by Old Phase 4.2 worker copies.
//   - Consumed/cleared by Old Group ref-update and card-merge phases.
//   - Unconditionally cleared per reclaimed region in HelixHeap_ClearRegionMetadata
//     because concurrent Young GCs pass clearOldTables=false.
//
// oldGroupDrainCards (Phase 4.3->4.4 concurrent pre-drain buffer):
//   - Zero-invariant while idle; swapped into cardTable strictly inside STW
//     so workerOldMergeCards can scan & merge mutator-dirtied cards outside STW.
//   - Unconditionally cleared per reclaimed region in HelixHeap_ClearRegionMetadata.
//
// Key Invariants:
//   - oldGcActive: set with release before Old Phase 1, read with acquire by
//     mutators in HelixBarrier_MarkCardsRange; governs oldDeltaCards marking.
//   - tams (Top-At-Mark-Start): snapshotted per region at Init-Old-Mark STW;
//     Phase 3 RSet build guards region state & tams before HelixCRDT_Load.
//   - cyclePinned: set at Init-Young / Init-Old STW; prevents evacuation of
//     conservatively referenced regions. Pinned Young regions stay in place
//     with populated cards dirtied for parallel workerYoungEvac scanning.
// =============================================================================

static inline void helixCollectorCpuPause(void) {
#if defined(__aarch64__)
    __asm__ volatile("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ volatile("pause" ::: "memory");
#else
    thread_yield();
#endif
}

typedef struct HelixYoungWorkerStats {
    uint64_t copiedBytes;
    uint64_t promotedBytes;
} HelixYoungWorkerStats;

typedef struct YoungSlotCtx {
    bool keepCardDirty;
    bool markSlotCardDirectly;
    size_t lastDirtyCard;
    bool oldMarkingActive;
    HelixLocalStack *youngStack;
    HelixLocalStack *youngWeakStack;
    HelixYoungWorkerStats *stats;
    HelixLocalStack *oldMarkStack;
    HelixLocalStack *oldWeakStack;
    HelixLocalSpanQueue *oldSpanQueue;
    HelixAllocBuffer *youngPlab;
    HelixAllocBuffer *oldPlab;
} YoungSlotCtx;

// O(1) Double Card Table swap strictly inside STW (inspired by JEP 522):
// exchanges the active mutator `cardTable` with the idle, zero-invariant
// `cardSnapshot` and refreshes the shared barrier state cache line in O(1)
// instead of performing an O(committedCards) copy+zero inside STW.
static inline void helixSwapCardTablesSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    heap->cardTable = heap->cardSnapshot;
    heap->cardSnapshot = prevActive;
    scalanative_GC_helix_card_table = heap->cardTable;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
}

// O(1) swap of the active mutator `cardTable` with the zero-invariant
// `oldGroupDrainCards` buffer strictly inside STW so Phase 4.3->4.4 concurrent
// pre-drain workers can scan and merge mutator-dirtied cards outside STW.
static inline void helixSwapCardTableWithDrainSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    heap->cardTable = heap->oldGroupDrainCards;
    heap->oldGroupDrainCards = prevActive;
    scalanative_GC_helix_card_table = heap->cardTable;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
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

// =============================================================================
// Precise Field Iteration Helpers (for whole object or 512B card slice)
// =============================================================================
typedef void (*HelixSlotVisitor)(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                 Object *owner, void *ctx);

typedef enum HelixSlotVisitMode {
    HELIX_VISIT_STRONG = 0,
    HELIX_VISIT_YOUNG_CARD = 1,
    HELIX_VISIT_ALL_REFS_FOR_UPDATE = 2
} HelixSlotVisitMode;

static INLINE void
visitObjectPreciseSlotsRange(HelixHeap *heap, Object *obj, uintptr_t rangeStart,
                             uintptr_t rangeEnd, bool includeSoftReferent,
                             HelixSlotVisitMode mode, HelixSlotVisitor visitor,
                             void *ctx) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    Rtti *rtti = HelixObject_RttiFromHeader(h);

    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            uintptr_t elemsStart = (uintptr_t)(ah + 1);
            uintptr_t elemsEnd =
                elemsStart + (size_t)ah->length * sizeof(uintptr_t);
            uintptr_t lo = elemsStart > rangeStart ? elemsStart : rangeStart;
            uintptr_t hi = elemsEnd < rangeEnd ? elemsEnd : rangeEnd;
            if (lo < hi) {
                size_t firstIdx = (lo - elemsStart) / sizeof(uintptr_t);
                size_t lastIdx = (hi - elemsStart + sizeof(uintptr_t) - 1) /
                                 sizeof(uintptr_t);
                if (lastIdx > (size_t)ah->length)
                    lastIdx = (size_t)ah->length;
                _Atomic(uintptr_t) *elems = (_Atomic(uintptr_t) *)elemsStart;
                for (size_t i = firstIdx; i < lastIdx; i++) {
                    visitor(heap, &elems[i], obj, ctx);
                }
            }
        }
        return;
    }

    int32_t *offsets = rtti->refFieldOffsets;
    for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
        uintptr_t slotAddr = (uintptr_t)obj + (size_t)offsets[i];
        if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
            visitor(heap, (_Atomic(uintptr_t) *)slotAddr, obj, ctx);
        }
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    if (refKind != 0) {
        uintptr_t slotAddr = (uintptr_t)HelixObject_ReferentSlot(obj);
        if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
            if (mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE ||
                (refKind == RTTI_REFERENCE_KIND_SOFT && includeSoftReferent)) {
                visitor(heap, (_Atomic(uintptr_t) *)slotAddr, obj, ctx);
            } else if (mode == HELIX_VISIT_YOUNG_CARD) {
                // Old/pinned Reference pointing into Young CSet must be
                // updated (if referent survives) or cleared (if dead) at STW.
                uintptr_t val = atomic_load_explicit(
                    (_Atomic(uintptr_t) *)slotAddr, memory_order_acquire);
                if (val != 0 && HelixHeap_ContainsAddr(heap, val)) {
                    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
                    if (atomic_load_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[targetR],
                            memory_order_acquire) == HELIX_CSET_YOUNG) {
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
                        // cycle-pinned Young/Survivor), keep the card dirty so
                        // a later Young GC still discovers this cross-gen
                        // Reference once the target is unpinned.
                        HelixRegionState targetSt =
                            (HelixRegionState)atomic_load_explicit(
                                &heap->regions[targetR].state,
                                memory_order_acquire);
                        if (targetSt == HELIX_REGION_YOUNG ||
                            targetSt == HELIX_REGION_YOUNG_SURVIVOR) {
                            YoungSlotCtx *yctx = (YoungSlotCtx *)ctx;
                            if (yctx != NULL) {
                                if (yctx->markSlotCardDirectly) {
                                    size_t slotCard =
                                        HelixHeap_CardIndex(heap, slotAddr);
                                    atomic_store_explicit(
                                        (_Atomic(uint8_t) *)&heap
                                            ->cardTable[slotCard],
                                        1, memory_order_release);
                                    if (atomic_load_explicit(
                                            &heap->oldGcActive,
                                            memory_order_relaxed)) {
                                        atomic_store_explicit(
                                            (_Atomic(uint8_t) *)&heap
                                                ->oldDeltaCards[slotCard],
                                            1, memory_order_release);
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

static INLINE void visitObjectPreciseSlots(HelixHeap *heap, Object *obj,
                                           bool includeSoftReferent,
                                           HelixSlotVisitor visitor,
                                           void *ctx) {
    visitObjectPreciseSlotsRange(heap, obj, 0, UINTPTR_MAX, includeSoftReferent,
                                 HELIX_VISIT_STRONG, visitor, ctx);
}

// Linear O(N) scan of Young TLAB-slice objects overlapping [rangeStart,
// rangeEnd) inside a HELIX_REGION_YOUNG region (whose allocBitmap stores
// 512B-aligned TLAB-slice anchor bits rather than per-object bits).
static void scanYoungRangePreciseSlots(HelixHeap *heap, uint32_t rIdx,
                                       uintptr_t rangeStart, uintptr_t rangeEnd,
                                       uintptr_t scanLimit,
                                       bool includeSoftReferent,
                                       HelixSlotVisitMode mode,
                                       HelixSlotVisitor visitor, void *ctx) {
    HelixRegion *r = &heap->regions[rIdx];
    uintptr_t regionBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t regionTop =
        scanLimit != 0 ? scanLimit
                       : atomic_load_explicit(&r->top, memory_order_acquire);
    if (rangeStart >= regionTop)
        return;
    if (rangeEnd > regionTop)
        rangeEnd = regionTop;

    size_t minGranule = HelixHeap_GranuleIndex(heap, regionBase);
    size_t curGranule = HelixHeap_GranuleIndex(heap, rangeStart);
    size_t endGranule = HelixHeap_GranuleIndex(heap, rangeEnd);

    // Find the 512B-aligned slice anchor at or before rangeStart.
    size_t anchorGranule = 0;
    bool haveAnchor = HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule,
                                              curGranule, &anchorGranule);
    if (!haveAnchor) {
        haveAnchor = HelixBitmap_FindNextSet(&heap->allocBitmap, curGranule,
                                             endGranule, &anchorGranule);
    }

    while (haveAnchor) {
        uintptr_t p = HelixHeap_AddrForGranule(heap, anchorGranule);
        while (p < rangeEnd) {
            Object *obj = (Object *)p;
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (h == 0) {
                break;
            }
            size_t sz;
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd = HelixObject_ForwardedAddr(h);
                uintptr_t fh = HelixObject_LoadHeaderAcquire(fwd);
                sz = HelixObject_SizeFromHeader(fwd, fh);
            } else {
                sz = HelixObject_SizeFromHeader(obj, h);
            }
            if (sz < sizeof(ObjectHeader))
                break;
            size_t alignedSz = Helix_AlignUp(sz, HELIX_ALLOC_ALIGNMENT);
            if (p + alignedSz > rangeStart) {
                visitObjectPreciseSlotsRange(heap, obj, rangeStart, rangeEnd,
                                             includeSoftReferent, mode, visitor,
                                             ctx);
            }
            p += alignedSz;
        }
        if (p >= rangeEnd)
            break;
        uintptr_t nextBoundary =
            Helix_AlignUp(p + HELIX_ALLOC_ALIGNMENT, HELIX_CARD_SIZE);
        if (nextBoundary >= rangeEnd)
            break;
        size_t nextG = HelixHeap_GranuleIndex(heap, nextBoundary);
        haveAnchor = HelixBitmap_FindNextSet(&heap->allocBitmap, nextG,
                                             endGranule, &anchorGranule);
    }
}

// Iterate every valid published object overlapping 512B card `cardIdx`,
// invoking `visitor` on all precise reference slots falling inside that card.
// When `scanLimit != 0`, stop scanning at `scanLimit` (e.g. snapshotted `tams`
// for concurrent Phase 3/4b scanning so active mutator TLABs are never read).
static INLINE void scanCardPreciseSlots(HelixHeap *heap, size_t cardIdx,
                                        uintptr_t scanLimit,
                                        bool includeSoftReferent,
                                        HelixSlotVisitMode mode,
                                        HelixSlotVisitor visitor, void *ctx) {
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
        scanYoungRangePreciseSlots(heap, rIdx, cardStart, cardEnd, scanLimit,
                                   includeSoftReferent, mode, visitor, ctx);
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

    bool filterLiveOld =
        (mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE && st == HELIX_REGION_OLD);
    uintptr_t oldTams =
        filterLiveOld ? atomic_load_explicit(&r->tams, memory_order_acquire)
                      : 0;

    // 1. Check if an object starting before cardStart spans into this card.
    size_t minGranule = HelixHeap_GranuleIndex(heap, regionBase);
    size_t cardStartGranule = HelixHeap_GranuleIndex(heap, cardStart);
    if (cardStartGranule > minGranule) {
        size_t prevGranule = 0;
        if (HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule,
                                    cardStartGranule - 1, &prevGranule)) {
            Object *prevObj =
                (Object *)HelixHeap_AddrForGranule(heap, prevGranule);
            if (!filterLiveOld || (uintptr_t)prevObj >= oldTams ||
                HelixBitmap_Test(&heap->liveBitmap, prevGranule)) {
                uintptr_t h = HelixObject_LoadHeaderAcquire(prevObj);
                if (LIKELY(h != 0) && !HelixObject_IsForwardedWord(h)) {
                    size_t sz = HelixObject_SizeFromHeader(prevObj, h);
                    if ((uintptr_t)prevObj + sz > cardStart) {
                        visitObjectPreciseSlotsRange(
                            heap, prevObj, cardStart, cardEnd,
                            includeSoftReferent, mode, visitor, ctx);
                    }
                }
            }
        }
    }

    // 2. Visit all objects starting inside [cardStart, cardEnd).
    // During Old Phase 3/4, skip dead pre-TAMS Old objects directly via
    // liveBitmap so dead Old slots never scan or resurrect dead Group-g graphs.
    size_t curGranule = cardStartGranule;
    size_t endGranule = HelixHeap_GranuleIndex(heap, cardEnd);
    size_t found = 0;
    if (filterLiveOld && cardStart < oldTams) {
        uintptr_t splitAddr = cardEnd < oldTams ? cardEnd : oldTams;
        size_t splitGranule = HelixHeap_GranuleIndex(heap, splitAddr);
        while (HelixBitmap_FindNextSet(&heap->liveBitmap, curGranule,
                                       splitGranule, &found)) {
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
            visitObjectPreciseSlotsRange(heap, obj, cardStart, cardEnd,
                                         includeSoftReferent, mode, visitor,
                                         ctx);
            curGranule = found + 1;
        }
        curGranule = splitGranule;
    }
    while (HelixBitmap_FindNextSet(&heap->allocBitmap, curGranule, endGranule,
                                   &found)) {
        Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
        visitObjectPreciseSlotsRange(heap, obj, cardStart, cardEnd,
                                     includeSoftReferent, mode, visitor, ctx);
        curGranule = found + 1;
    }
}

// =============================================================================
// Special Objects (BlobArrays & ObjectTracer owners) Conservative Scanning
// =============================================================================
typedef struct SpecialScanCtx {
    HelixHeap *heap;
    bool pinRegions;
    bool skipAboveTams;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onObj;
    void *userCtx;
} SpecialScanCtx;

static inline bool helixRootFilterSkipRegion(HelixRegion *r,
                                             HelixRootFilter filter,
                                             int32_t filterGroupId,
                                             bool pinRegions, bool hasOnObj) {
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        return (st != HELIX_REGION_YOUNG &&
                st != HELIX_REGION_YOUNG_SURVIVOR) ||
               HelixRegion_IsPinned(r);
    }
    if (filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        return st != HELIX_REGION_OLD ||
               atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                   filterGroupId ||
               HelixRegion_IsPinned(r);
    }
    return pinRegions && !hasOnObj && HelixRegion_IsPinned(r);
}

static INLINE bool isYoungRegionState(HelixRegionState st) {
    return st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR;
}

typedef enum HelixMutatorGcOp {
    HELIX_GC_OP_YOUNG = 0,
    HELIX_GC_OP_OLD = 1,
    HELIX_GC_OP_FULL = 2,
    HELIX_GC_OP_FULL_OOM = 3
} HelixMutatorGcOp;

// Shared per-worker PLAB helpers (TLS owned by HelixCollector.c).
HelixAllocBuffer *helixWorkerYoungPlab(void);
HelixAllocBuffer *helixWorkerOldPlab(void);
void resetWorkerPlabs(HelixHeap *heap);
bool shouldDeferReferenceKind(HelixHeap *heap, int32_t refKind);

// Shared core evacuation & special-object helpers (HelixCollector.c).
Object *evacuateObjectImpl(HelixHeap *heap, Object *obj,
                           HelixAllocBuffer *youngPlab,
                           HelixAllocBuffer *oldPlab, YoungSlotCtx *youngCtx,
                           bool inOldPhase4EvacWorker, bool *outWonCopy);
void acquireGcCycleLock(HelixHeap *heap, bool callerIsMutator);
void waitYoungGcIdle(HelixHeap *heap, bool callerIsMutator);
void scanAllSpecialObjects(HelixHeap *heap, bool pinRegions,
                           HelixRootFilter filter, int32_t filterGroupId,
                           HelixRootObjectCallback onObj, void *userCtx);
void updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                     bool pruneDeadOld);
void recomputeRegionPermanentPinsSTW(HelixHeap *heap, HelixRegion *r);
void rescuePinnedCSetRegionsSTW(HelixHeap *heap, uint8_t csetTag,
                                const uint32_t *regionIds,
                                uint32_t regionCount);
void scrubForwardedShellsInPinnedRegionSTW(HelixHeap *heap, uint32_t rIdx);
void scanSpecialConservativeRange(void *rawCtx, void *low, void *high);
void scanObjectConservativeFields(HelixHeap *heap, Object *obj, bool pinRegions,
                                  bool allowObjectTracer, bool skipAboveTams,
                                  HelixRootFilter filter, int32_t filterGroupId,
                                  HelixRootObjectCallback onObj, void *userCtx);
bool collectFullSTWImpl(HelixHeap *heap, bool callerIsMutator,
                        bool clearSoftRefs);
bool collectFullSTWOnOOMImpl(HelixHeap *heap, uint64_t expectedFullGcCount);

// Young GC domain (HelixYoungGC.c).
void workerYoungWeakProc(HelixHeap *heap);
void processYoungWeakSlotsSTW(HelixHeap *heap);
void workerYoungEvac(HelixHeap *heap);
bool collectYoungImpl(HelixHeap *heap, bool callerIsMutator);
bool shouldTriggerYoungGC(const HelixHeap *heap, uint32_t committed,
                          uint32_t youngR, uint32_t freeR);
void servicePendingYoungDuringOld(HelixHeap *heap, bool callerIsMutator);

// Old Mark & RSet build domain (HelixOldMark.c).
void pauseOldMarkWorkers(HelixHeap *heap);
void resumeOldMarkWorkers(HelixHeap *heap);
void markObjectLive(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                    HelixLocalStack *youngStack, HelixLocalStack *oldWeakStack,
                    HelixLocalSpanQueue *localSpans, bool verifiedObjectStart);
void workerOldResolveYoungRoots(HelixHeap *heap);
typedef struct OldMarkRootCtx {
    HelixLocalStack *stack;
    HelixLocalStack *youngStack;
    HelixLocalSpanQueue *spans;
} OldMarkRootCtx;
void oldMarkRootCallback(HelixHeap *heap, Object *obj, void *ctx);
void workerOldMark(HelixHeap *heap, bool recordCRDT, bool allowObjectTracer,
                   bool pinConservative, bool isConcurrent, bool isParallel);
void traceLiveVirtualThreadStacksSTW(HelixHeap *heap, bool recordCRDT);
void workerOldBuildRSet(HelixHeap *heap);

// Old Group Evac & Ref-Update domain (HelixOldEvac.c).
void updateWeakRefsAfterGroupEvacSTW(HelixHeap *heap);
void workerOldWeakProc(HelixHeap *heap);
void processOldWeakSlotsAndSpecialsSTW(HelixHeap *heap);
void updateOldTriggerAfterMajorGC(HelixHeap *heap);
void workerOldEvacGroup(HelixHeap *heap);
void workerOldUpdateRefs(HelixHeap *heap);
void workerOldDrainLvbCopies(HelixHeap *heap);
void workerOldMergeCards(HelixHeap *heap);
bool collectOldImpl(HelixHeap *heap, bool callerIsMutator);

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
#endif // HELIX_COLLECTOR_INTERNAL_H

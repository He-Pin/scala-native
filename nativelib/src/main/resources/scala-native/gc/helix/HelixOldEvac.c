#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollectorInternal.h"
#include "HelixStackWatermark.h"
#include "HelixAssist.h"
#include "HelixTrace.h"
#include "HelixVerify.h"

void helix_updateWeakRefsAfterGroupEvacSTW(HelixHeap *heap,
                                           uint8_t pinDomainMask) {
    // Update WeakSlots pointing to objects evacuated in the finished Old group,
    // and clear any unforwarded slot whose CSet region is not pinned in
    // `pinDomainMask` (and is therefore about to be freed). 8-wide SIMD
    // (`HelixSimd_InHeapMask8`) skips whole 64B cache lines of NULL / non-heap
    // weak slots in a single vector compare.
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSpan = heap->heapMaxBytes;
    helix_lockWeakSlots(heap);
    for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
        void **slots = heap->weakSlotRegions[r].slots;
        size_t count = heap->weakSlotRegions[r].count;
        size_t i = 0U;
        for (; i + 8U <= count; i += 8U) {
            if (i + 32U < count) {
                HelixSwar_PrefetchReadNT(&slots[i + 32U]);
            }
            uintptr_t vals[8];
            for (unsigned lane = 0U; lane < 8U; lane++) {
                vals[lane] = (uintptr_t)__atomic_load_n(&slots[i + lane],
                                                        __ATOMIC_ACQUIRE);
            }
            uint32_t mask = HelixSimd_InHeapMask8(vals, heapBase, heapSpan);
            while (mask != 0U) {
                unsigned lane = HelixSwar_Ctz32(mask);
                mask = HelixSwar_ClearLowestBit32(mask);
                uintptr_t val = vals[lane];
                uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
                if (atomic_load_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                        memory_order_acquire) != HELIX_CSET_OLD)
                    continue;
                uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                if (HelixObject_IsForwardedWord(h)) {
                    (void)helixWeakSlotCasUpdate(
                        &slots[i + lane], val,
                        (void *)HelixObject_ForwardedAddr(h));
                } else if (!HelixRegion_IsPinnedForDomain(&heap->regions[rIdx],
                                                          pinDomainMask)) {
                    (void)helixWeakSlotCasUpdate(&slots[i + lane], val, NULL);
                }
            }
        }
        for (; i < count; i++) {
            uintptr_t val =
                (uintptr_t)__atomic_load_n(&slots[i], __ATOMIC_ACQUIRE);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire) != HELIX_CSET_OLD)
                continue;
            uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
            if (HelixObject_IsForwardedWord(h)) {
                (void)helixWeakSlotCasUpdate(
                    &slots[i], val, (void *)HelixObject_ForwardedAddr(h));
            } else if (!HelixRegion_IsPinnedForDomain(&heap->regions[rIdx],
                                                      pinDomainMask)) {
                (void)helixWeakSlotCasUpdate(&slots[i], val, NULL);
            }
        }
    }
    helix_unlockWeakSlots(heap);
}

// Recompute a region's permanentPinCount from live objects after full marking:
// pinned objects that died release their pin immediately so long-running online
// services never leak regions due to dead hashCode()/synchronized/Buffer
// objects.

void helix_workerOldWeakProc(HelixHeap *heap) {
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(&heap->oldWeakRefQueue)) != NULL) {
        for (size_t i = 0; i < chunk->count; i++) {
            Object *refObj = (Object *)chunk->items[i];
            if (refObj == NULL || !HelixHeap_ContainsPtr(heap, refObj))
                continue;
            uint32_t committed = HelixHeap_CommittedRegions(heap);
            uint32_t refR = HelixHeap_RegionIndex(heap, (uintptr_t)refObj);
            if (refR >= committed)
                continue;
            if (UNLIKELY(atomic_load_explicit(
                             (_Atomic(uint8_t) *)&heap->csetTable[refR],
                             memory_order_acquire) != HELIX_CSET_NONE)) {
                refObj = HelixObject_ResolveForwarded(refObj);
                if (!HelixHeap_ContainsPtr(heap, refObj))
                    continue;
            }
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, refObj))
                continue;
            void *refSlot = HelixObject_ReferentSlot(refObj);
            uintptr_t val =
                HelixSlot_Load(refSlot, false, memory_order_acquire);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t dstR = HelixHeap_RegionIndex(heap, val);
            Object *target = (Object *)val;
            if (dstR < committed &&
                UNLIKELY(atomic_load_explicit(
                             (_Atomic(uint8_t) *)&heap->csetTable[dstR],
                             memory_order_acquire) != HELIX_CSET_NONE)) {
                target = HelixObject_ResolveForwarded(target);
            }
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                if (HelixSlot_CasStrong(refSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                }
            } else {
                if (target != (Object *)val) {
                    HelixSlot_CasStrong(refSlot, false, val, (uintptr_t)target,
                                        memory_order_release,
                                        memory_order_relaxed);
                }
                // Record cross-region Weak/Soft/Phantom referent in CRDT so
                // Phase 3 Group RSet includes it for Phase 4 reference
                // updating.
                if (HelixHeap_ContainsPtr(heap, (const void *)refSlot) &&
                    HelixHeap_ContainsPtr(heap, target)) {
                    uint32_t srcRegion =
                        HelixHeap_RegionIndex(heap, (uintptr_t)refSlot);
                    uint32_t dstRegion =
                        HelixHeap_RegionIndex(heap, (uintptr_t)target);
                    HelixRegionState srcSt =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[srcRegion].state,
                            memory_order_acquire);
                    if (srcRegion != dstRegion && srcSt != HELIX_REGION_YOUNG &&
                        srcSt != HELIX_REGION_YOUNG_SURVIVOR &&
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[dstRegion].state,
                            memory_order_acquire) == HELIX_REGION_OLD) {
                        if (UNLIKELY(HelixCRDT_Record(
                                &heap->crdt,
                                HelixHeap_CardIndex(heap, (uintptr_t)refSlot),
                                dstRegion))) {
                            atomic_fetch_add_explicit(&heap->crdtOverflowCards,
                                                      1ULL,
                                                      memory_order_relaxed);
                        }
                    }
                }
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->oldWeakRefQueue, chunk);
    }
}

void helix_processOldWeakSlotsAndSpecialsSTW(HelixHeap *heap) {
    // Update or clear unbarriered external WeakSlots strictly inside STW via
    // 8-wide SIMD (`HelixSimd_InHeapMask8`).
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSpan = heap->heapMaxBytes;
    helix_lockWeakSlots(heap);
    for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
        void **slots = heap->weakSlotRegions[r].slots;
        size_t count = heap->weakSlotRegions[r].count;
        size_t i = 0U;
        for (; i + 8U <= count; i += 8U) {
            if (i + 32U < count) {
                HelixSwar_PrefetchReadNT(&slots[i + 32U]);
            }
            uintptr_t vals[8];
            for (unsigned lane = 0U; lane < 8U; lane++) {
                vals[lane] = (uintptr_t)__atomic_load_n(&slots[i + lane],
                                                        __ATOMIC_ACQUIRE);
            }
            uint32_t mask = HelixSimd_InHeapMask8(vals, heapBase, heapSpan);
            while (mask != 0U) {
                unsigned lane = HelixSwar_Ctz32(mask);
                mask = HelixSwar_ClearLowestBit32(mask);
                uintptr_t val = vals[lane];
                Object *target = HelixObject_ResolveForwarded((Object *)val);
                if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                    (void)helixWeakSlotCasUpdate(&slots[i + lane], val, NULL);
                } else if (target != (Object *)val) {
                    (void)helixWeakSlotCasUpdate(&slots[i + lane], val,
                                                 (void *)target);
                }
            }
        }
        for (; i < count; i++) {
            uintptr_t val =
                (uintptr_t)__atomic_load_n(&slots[i], __ATOMIC_ACQUIRE);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            Object *target = HelixObject_ResolveForwarded((Object *)val);
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                (void)helixWeakSlotCasUpdate(&slots[i], val, NULL);
            } else if (target != (Object *)val) {
                (void)helixWeakSlotCasUpdate(&slots[i], val, (void *)target);
            }
        }
    }
    helix_unlockWeakSlots(heap);

    // Prune dead specialObjects (BlobArrays / ObjectTracer owners) and resumed
    // one-shot virtual-thread SuspendedStacks whose `stacks` field is NULL,
    // preserving the non-Young `[0..specialOldPrefix)` partition invariant.
    HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
    helix_mutex_lock(&heap->specialObjectsLock);
    size_t oldCount = heap->specialObjectCount;
    HelixSpecialEntry *snapEntries = heap->specialObjects;
    if (oldCount == 0U || snapEntries == NULL) {
        heap->specialOldPrefix = 0U;
        heap->specialObjectCount = 0U;
        atomic_store_explicit(&heap->specialObjectCountHint, 0U,
                              memory_order_relaxed);
        helix_mutex_unlock(&heap->specialObjectsLock);
        return;
    }
    size_t writeIdx = 0U;
    size_t newOldPrefix = 0U;
    bool mutated = false;
    if (oldCount >= HELIX_STW_PRUNE_SPECIALS_MIN &&
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire) >
            0) {
        HelixStwPruneSpecialsState pst;
        pst.entries = snapEntries;
        pst.endIdx = oldCount;
        atomic_init(&pst.cursor, 0U);
        pst.csetTag = 0U;
        pst.pinDomainMask = 0U;
        pst.pruneUnforwarded = true;
        pst.isOldMarkPrune = true;
        size_t workUnits =
            (oldCount + (HELIX_STW_PRUNE_SPECIALS_BATCH * 4U) - 1U) /
            (HELIX_STW_PRUNE_SPECIALS_BATCH * 4U);
        helix_mutex_unlock(&heap->specialObjectsLock);
        atomic_store_explicit(&heap->stwRootScanState, (void *)&pst,
                              memory_order_release);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_PRUNE_SPECIALS,
                                     workUnits, oldCount >= 2048U);
        atomic_store_explicit(&heap->stwRootScanState, NULL,
                              memory_order_release);
        helix_mutex_lock(&heap->specialObjectsLock);

        for (size_t i = 0; i < oldCount; i++) {
            HelixSpecialEntry entry = snapEntries[i];
            uintptr_t raw = (uintptr_t)entry.obj;
            if (raw == 0U) {
                mutated = true;
                continue;
            }
            bool isNonYoung = (raw & HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG) != 0U;
            entry.obj = (Object *)(raw & ~HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG);
            if (isNonYoung) {
                if (writeIdx > newOldPrefix) {
                    snapEntries[writeIdx] = snapEntries[newOldPrefix];
                    snapEntries[newOldPrefix] = entry;
                    mutated = true;
                } else {
                    if (writeIdx != i) {
                        mutated = true;
                    }
                    snapEntries[writeIdx] = entry;
                }
                newOldPrefix++;
                writeIdx++;
            } else {
                if (writeIdx != i) {
                    mutated = true;
                }
                snapEntries[writeIdx++] = entry;
            }
        }
    } else {
        for (size_t i = 0; i < oldCount; i++) {
            HelixSpecialEntry entry = snapEntries[i];
            Object *obj = entry.obj;
            if (obj != NULL && HelixHeap_ContainsPtr(heap, obj) &&
                HelixCollector_IsObjectLiveAfterOldMark(heap, obj) &&
                !helixIsResumedObjectTracerOwner(obj)) {
                // Scope `oldMarkScannedHandle` strictly to a single Old Mark
                // cycle so no stale handle ever carries into the next Old GC.
                entry.oldMarkScannedHandle = NULL;
                uint32_t dstR = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[dstR].state, memory_order_relaxed);
                bool isNonYoung = !isYoungRegionState(dstSt);
                if (isNonYoung) {
                    if (writeIdx > newOldPrefix) {
                        snapEntries[writeIdx] = snapEntries[newOldPrefix];
                        snapEntries[newOldPrefix] = entry;
                        mutated = true;
                    } else {
                        if (writeIdx != i) {
                            mutated = true;
                        }
                        snapEntries[writeIdx] = entry;
                    }
                    newOldPrefix++;
                    writeIdx++;
                } else {
                    if (writeIdx != i) {
                        mutated = true;
                    }
                    snapEntries[writeIdx++] = entry;
                }
            } else {
                mutated = true;
            }
        }
    }
    heap->specialOldPrefix = newOldPrefix;
    heap->specialObjectCount = writeIdx;
    atomic_store_explicit(&heap->specialObjectCountHint, writeIdx,
                          memory_order_relaxed);
    HelixHeap_ShrinkSpecialObjectsLocked(heap);
    if (mutated) {
        // O(1) inside Final-Mark STW: lazily rebuilt outside STW via
        // `HelixHeap_RebuildSpecialHashIfNeeded` or on next registration.
        heap->specialObjectHashSynced = SIZE_MAX;
        atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, true,
                              memory_order_release);
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
}

// Phase 4a: Cursor-resumable preemptive evacuation of live objects in Group g.
// Splits each group region into 64 KiB chunks claimed via persistent
// `heap->oldPhase4Cursor` so preempting Young GCs observe <50us yield latency
// even on 128 MB regions while balancing uneven live-density regions cleanly.
void helix_workerOldEvacGroup(HelixHeap *heap, int workerId) {
    helix_resetWorkerPlabs(heap);
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx < 0 || (uint32_t)gIdx >= heap->groupPlan.groupCount)
        return;
    HelixGroup *group = &heap->groupPlan.groups[gIdx];
    const uint32_t chunkShift = HelixHeap_OldEvacChunkShift(heap);
    const size_t chunkSize = (size_t)1U << chunkShift;
    const size_t chunksPerRegion = heap->regionSize >> chunkShift;
    const size_t totalChunks = (size_t)group->count * chunksPerRegion;
    uint64_t localChunks = 0ULL;
    uint64_t localBytesCopied = 0ULL;

    for (;;) {
        HelixSynchronizer_YieldIfStopPending();
        if (localChunks > 0ULL &&
            UNLIKELY(atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                                          memory_order_acquire))) {
            atomic_store_explicit(&heap->taskSlicePreempted, true,
                                  memory_order_release);
            break;
        }
        size_t unit = atomic_fetch_add_explicit(&heap->oldPhase4Cursor, 1,
                                                memory_order_relaxed);
        if (unit >= totalChunks)
            break;
        size_t regOrder = unit / chunksPerRegion;
        size_t chunkInReg = unit % chunksPerRegion;
        uint32_t rIdx = group->regionIds[regOrder];
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) != HELIX_CSET_OLD) {
            continue;
        }
        HelixRegion *r = &heap->regions[rIdx];
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
        uintptr_t chunkStart = base + (chunkInReg << chunkShift);
        if (chunkStart >= top)
            continue;
        uintptr_t chunkEnd = chunkStart + chunkSize;
        if (chunkEnd > top)
            chunkEnd = top;
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
        if (tams < base)
            tams = base;
        if (tams > top)
            tams = top;

        // 1. Evacuate marked live objects in [chunkStart, min(chunkEnd, tams))
        // with an 8-slot software prefetch ring to hide DRAM header latency.
        bool chunkHadLive = false;
        HelixAllocBuffer *oldPlab = &(*helixWorkerOldPlab());
        HelixAllocBuffer *oldLeafPlab = &(*helixWorkerOldLeafPlab());
        Object *pfRing[8];
        size_t found = 0;
        if (chunkStart < tams) {
            uintptr_t liveEnd = chunkEnd < tams ? chunkEnd : tams;
            size_t gCur = HelixHeap_GranuleIndex(heap, chunkStart);
            size_t gEnd = HelixHeap_GranuleIndex(heap, liveEnd);
            size_t pfHead = 0U;
            size_t pfCount = 0U;
            while (pfCount < 8U && HelixBitmap_FindNextSet(
                                       &heap->liveBitmap, gCur, gEnd, &found)) {
                Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
                HelixSwar_PrefetchReadL1(obj);
                pfRing[(pfHead + pfCount++) & 7U] = obj;
                gCur = found + 1U;
            }
            while (pfCount > 0U) {
                Object *obj = pfRing[pfHead];
                pfHead = (pfHead + 1U) & 7U;
                pfCount--;
                if (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gEnd,
                                            &found)) {
                    Object *nextObj =
                        (Object *)HelixHeap_AddrForGranule(heap, found);
                    HelixSwar_PrefetchReadL1(nextObj);
                    pfRing[(pfHead + pfCount++) & 7U] = nextObj;
                    gCur = found + 1U;
                }
                chunkHadLive = true;
                bool wonCopy = false;
                Object *copy = helix_evacuateObjectImpl(
                    heap, obj, NULL, oldPlab, oldLeafPlab, NULL, true, true,
                    &wonCopy);
                if (wonCopy && copy != NULL) {
                    uintptr_t ch = HelixObject_LoadHeaderAcquire(copy);
                    if (ch != 0 && !HelixObject_IsForwardedWord(ch)) {
                        localBytesCopied +=
                            (uint64_t)HelixObject_SizeFromHeader(copy, ch);
                    }
                }
            }
        }

        // 2. Evacuate allocate-black objects in [max(chunkStart, tams),
        // chunkEnd) with an 8-slot software prefetch ring.
        if (chunkEnd > tams) {
            uintptr_t blackStart = chunkStart > tams ? chunkStart : tams;
            size_t gCur = HelixHeap_GranuleIndex(heap, blackStart);
            size_t gEnd = HelixHeap_GranuleIndex(heap, chunkEnd);
            size_t pfHead = 0U;
            size_t pfCount = 0U;
            while (pfCount < 8U &&
                   HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                           &found)) {
                Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
                HelixSwar_PrefetchReadL1(obj);
                pfRing[(pfHead + pfCount++) & 7U] = obj;
                gCur = found + 1U;
            }
            while (pfCount > 0U) {
                Object *obj = pfRing[pfHead];
                pfHead = (pfHead + 1U) & 7U;
                pfCount--;
                if (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                            &found)) {
                    Object *nextObj =
                        (Object *)HelixHeap_AddrForGranule(heap, found);
                    HelixSwar_PrefetchReadL1(nextObj);
                    pfRing[(pfHead + pfCount++) & 7U] = nextObj;
                    gCur = found + 1U;
                }
                chunkHadLive = true;
                bool wonCopy = false;
                Object *copy = helix_evacuateObjectImpl(
                    heap, obj, NULL, oldPlab, oldLeafPlab, NULL, true, true,
                    &wonCopy);
                if (wonCopy && copy != NULL) {
                    uintptr_t ch = HelixObject_LoadHeaderAcquire(copy);
                    if (ch != 0 && !HelixObject_IsForwardedWord(ch)) {
                        localBytesCopied +=
                            (uint64_t)HelixObject_SizeFromHeader(copy, ch);
                    }
                }
            }
        }
        if (chunkHadLive) {
            localChunks++;
        }
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localChunks, localBytesCopied,
                                  0ULL);
    helix_resetWorkerPlabs(heap);
}

// Phase 4b / 4.3b / 4.4: Update references pointing into current Old Group `g`
// and demote future-group (`dstG > g`) references from delta/snapshot cards
// into `groupRSets[dstG]` so subsequent groups skip already-demoted cards.
// Any late evacuation of an unforwarded Group-g object marks its To-Space copy
// in `oldGroupCardSnapshot` (NEVER `cardTable` or `oldDeltaCards`) and pushes
// `copy` onto the worker-local `OldGroupLateCopyCtx` stack so outgoing Group-g
// and future-group slots inside `copy` are transitively updated/demoted
// in-place in O(late copies).
typedef struct OldGroupLateCopyCtx {
    Object *inlineBuf[256];
    Object **items;
    size_t count;
    size_t cap;
} OldGroupLateCopyCtx;

typedef struct OldGroupUpdateCtx {
    OldGroupLateCopyCtx *lateCtx;
    int currentGroup;
    bool routeFutureGroups;
    bool sawYoungTarget;
    uint64_t demotedEdges;
} OldGroupUpdateCtx;

static inline void oldGroupLateCtxInit(OldGroupLateCopyCtx *ctx) {
    ctx->items = ctx->inlineBuf;
    ctx->count = 0;
    ctx->cap = 256;
}

static inline void oldGroupLateCtxPush(OldGroupLateCopyCtx *ctx, Object *obj) {
    if (UNLIKELY(ctx->count == ctx->cap)) {
        size_t newCap = ctx->cap * 2U;
        Object **grown = (Object **)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, newCap * sizeof(Object *));
        if (grown == NULL)
            abort();
        memcpy(grown, ctx->items, ctx->count * sizeof(Object *));
        if (ctx->items != ctx->inlineBuf)
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, ctx->items,
                                ctx->cap * sizeof(Object *));
        ctx->items = grown;
        ctx->cap = newCap;
    }
    ctx->items[ctx->count++] = obj;
}

static inline void oldGroupLateCtxDestroy(OldGroupLateCopyCtx *ctx) {
    if (ctx->items != ctx->inlineBuf) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, ctx->items,
                            ctx->cap * sizeof(Object *));
        ctx->items = ctx->inlineBuf;
    }
    ctx->count = 0;
    ctx->cap = 256;
}

static void updateOldGroupSlotVisitor(HelixHeap *heap, void *slot, bool isWide,
                                      Object *owner, void *rawCtx) {
    (void)owner;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    OldGroupUpdateCtx *uctx = (OldGroupUpdateCtx *)rawCtx;
    uint32_t dstRegion = HelixHeap_RegionIndex(heap, val);
    if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[dstRegion],
                             memory_order_acquire) != HELIX_CSET_OLD) {
        HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[dstRegion].state, memory_order_relaxed);
        if (dstSt == HELIX_REGION_YOUNG ||
            dstSt == HELIX_REGION_YOUNG_SURVIVOR) {
            if (uctx != NULL) {
                uctx->sawYoungTarget = true;
            }
            return;
        }
        if (uctx != NULL && uctx->routeFutureGroups) {
            int8_t dstGroup = atomic_load_explicit(
                &heap->regions[dstRegion].groupId, memory_order_acquire);
            if (dstGroup > uctx->currentGroup &&
                (uint32_t)dstGroup < heap->groupPlan.groupCount) {
                HelixBitmap_SetAtomic(
                    &heap->groupRSets[dstGroup],
                    HelixHeap_CardIndex(heap, (uintptr_t)slot));
                uctx->demotedEdges++;
            }
        }
        return;
    }
    // Never evacuate/resurrect dead pre-TAMS Group-g objects reachable only
    // from stale slots of dead Old/Young objects in dirty cards.
    if (!HelixCollector_IsObjectLiveAfterOldMark(heap, (Object *)val)) {
        return;
    }
    bool wonCopy = false;
    Object *resolved = helix_evacuateObjectImpl(
        heap, (Object *)val, NULL, &(*helixWorkerOldPlab()),
        &(*helixWorkerOldLeafPlab()), NULL, true, false, &wonCopy);
    if (wonCopy && uctx != NULL && uctx->lateCtx != NULL) {
        oldGroupLateCtxPush(uctx->lateCtx, resolved);
    }
    if (resolved != (Object *)val) {
        HelixSlot_CasStrong(slot, isWide, val, (uintptr_t)resolved,
                            memory_order_release, memory_order_relaxed);
    }
}

static inline void drainOldGroupLateCopies(HelixHeap *heap,
                                           OldGroupUpdateCtx *drainCtx) {
    OldGroupLateCopyCtx *late = drainCtx->lateCtx;
    while (late->count > 0) {
        Object *copy = late->items[--late->count];
        visitObjectPreciseSlotsRange(heap, copy, 0, UINTPTR_MAX, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     updateOldGroupSlotVisitor, drainCtx);
    }
}

void helix_workerOldUpdateRefs(HelixHeap *heap, int workerId) {
    helix_resetWorkerPlabs(heap);
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx < 0 || (uint32_t)gIdx >= heap->groupPlan.groupCount)
        return;
    const bool hasFutureGroups =
        ((uint32_t)(gIdx + 1) < heap->groupPlan.groupCount);
    OldGroupLateCopyCtx lateCtx;
    oldGroupLateCtxInit(&lateCtx);
    // `deltaCtx` routes future-group (`dstG > gIdx`) edges into
    // `groupRSets[dstG]` while `rsetCtx` skips `groupId` lookups on pure
    // Phase 3 RSet cards & Young regions (surviving Young regions are scanned
    // directly in every group). `lateDrainCtx` ALWAYS routes future groups so
    // late Old To-Space copies discovered from Young regions never drop edges.
    OldGroupUpdateCtx deltaCtx = {&lateCtx, gIdx, hasFutureGroups, false, 0ULL};
    OldGroupUpdateCtx rsetCtx = {&lateCtx, gIdx, false, false, 0ULL};
    OldGroupUpdateCtx lateDrainCtx = {&lateCtx, gIdx, hasFutureGroups, false,
                                      0ULL};
    HelixBitmap *rset = &heap->groupRSets[gIdx];
    const size_t totalCards = heap->taskLimit;
    const uint32_t cardsPerRegionShift = heap->regionShift - HELIX_CARD_SHIFT;
    const size_t cardsPerRegion = (size_t)1U << cardsPerRegionShift;
    const size_t fineBatch = HELIX_CARD_FINE_BATCH;
    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    // Strictly immutable across this resumable slice: preemptive Young GC runs
    // only after all Phase 4.3 workers join.
    const bool snapYoungConsumed = atomic_load_explicit(
        &heap->oldGroupSnapYoungConsumed, memory_order_acquire);
    uint64_t localCardsScanned = 0ULL;
    uint64_t localDeltaCardsScanned = 0ULL;
    uint64_t localPrunedSnapCards = 0ULL;
    uint64_t localCasRetries = 0ULL;

    // Two-Gear CAS cursor on persistent `heap->oldPhase4Cursor`:
    //   - Fast Gear 1: skips contiguous Inactive / CSET_OLD / CSET_YOUNG runs.
    //   - Fast Gear 2: skips unallocated tails above r->top (OLD) or r->tams
    //     (YOUNG/SURVIVOR) in 1 CAS with zero card-table DRAM reads.
    //   - Fine Gear: claims bounded 64-card (32 KiB) slices aligned to 64-bit
    //     `rset->words[]` entries, bounding preemption latency & work skew.
    uint64_t localProgressUnits = 0ULL;
    for (;;) {
        HelixSynchronizer_YieldIfStopPending();
        if (localProgressUnits > 0ULL &&
            UNLIKELY(atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                                          memory_order_acquire))) {
            atomic_store_explicit(&heap->taskSlicePreempted, true,
                                  memory_order_release);
            break;
        }
        size_t cur =
            atomic_load_explicit(&heap->oldPhase4Cursor, memory_order_relaxed);
        if (cur >= totalCards)
            break;
        localProgressUnits++;

        uint32_t rIdx = (uint32_t)(cur >> cardsPerRegionShift);
        size_t regionBaseCard = (size_t)rIdx << cardsPerRegionShift;
        size_t regionEndCard = regionBaseCard + cardsPerRegion;
        if (regionEndCard > totalCards)
            regionEndCard = totalCards;

        if (UNLIKELY(rIdx >= committed)) {
            atomic_compare_exchange_weak_explicit(
                &heap->oldPhase4Cursor, &cur, totalCards, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        HelixRegion *reg = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &reg->state, memory_order_acquire);
        uint8_t rCset = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_relaxed);

        // Fast Gear 1: Contiguous Inactive / OLD_LEAF / active-CSet runs ->
        // 1-cycle `scannableRegionBitmap` ctzll leap + single CAS.
        if (HelixRegion_IsInactiveState(st) ||
            HelixRegion_HasFlag(reg, HELIX_REGION_FLAG_LEAF) ||
            rCset == HELIX_CSET_OLD || rCset == HELIX_CSET_YOUNG) {
            uint32_t nextR = helixFindNextScannableRegion(
                heap, rIdx + 1U, committed, /*excludeYoung=*/false);
            while (nextR < committed) {
                HelixRegion *nr = &heap->regions[nextR];
                HelixRegionState nst = (HelixRegionState)atomic_load_explicit(
                    &nr->state, memory_order_acquire);
                uint8_t ncset = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[nextR],
                    memory_order_relaxed);
                if (!HelixRegion_IsInactiveState(nst) &&
                    !HelixRegion_HasFlag(nr, HELIX_REGION_FLAG_LEAF) &&
                    ncset != HELIX_CSET_OLD && ncset != HELIX_CSET_YOUNG) {
                    break;
                }
                nextR = helixFindNextScannableRegion(heap, nextR + 1U,
                                                     committed, false);
            }
            size_t skipTarget = (size_t)nextR << cardsPerRegionShift;
            if (skipTarget > totalCards)
                skipTarget = totalCards;
            atomic_compare_exchange_weak_explicit(
                &heap->oldPhase4Cursor, &cur, skipTarget, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        bool isYoung =
            (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR);
        uintptr_t rBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t scanLimit = 0;
        size_t activeEnd = regionEndCard;
        if (isYoung) {
            // Init-Group-g STW aligned all mutator TLABs and snapshotted
            // Young/Survivor Phase 4.3 scan limits in `oldPhase4YoungLimitOff`
            // (keeping `r->tams` strictly as the pure Mark-Epoch TAMS). Any
            // fresh Young region allocated after Init-Group-g has offset 0 and
            // obeys the To-Space invariant, so Fast Gear 2 skips it in 1 CAS.
            uint32_t limOff =
                (heap->oldPhase4YoungLimitOff != NULL)
                    ? atomic_load_explicit(&heap->oldPhase4YoungLimitOff[rIdx],
                                           memory_order_acquire)
                    : 0U;
            scanLimit = rBase + (uintptr_t)limOff;
            size_t usedBytes = (size_t)limOff;
            size_t usedCards =
                (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
            size_t tamsCard = regionBaseCard + usedCards;
            if (tamsCard < activeEnd)
                activeEnd = tamsCard;
        } else if (st != HELIX_REGION_HUMONGOUS_START &&
                   st != HELIX_REGION_HUMONGOUS_CONT) {
            uintptr_t rTop =
                atomic_load_explicit(&reg->top, memory_order_acquire);
            size_t usedBytes = (rTop > rBase) ? (size_t)(rTop - rBase) : 0U;
            size_t usedCards =
                (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
            size_t topCard = regionBaseCard + usedCards;
            if (topCard < activeEnd)
                activeEnd = topCard;
        }

        // Fast Gear 2: Unallocated / post-TAMS tail -> single CAS.
        if (cur >= activeEnd) {
            atomic_compare_exchange_weak_explicit(
                &heap->oldPhase4Cursor, &cur, regionEndCard,
                memory_order_relaxed, memory_order_relaxed);
            continue;
        }

        // Fine Gear: Claim bounded 64-card (32 KiB) slice inside [cur,
        // activeEnd).
        size_t sliceEnd = cur + fineBatch;
        if (sliceEnd > activeEnd)
            sliceEnd = activeEnd;
        if (!atomic_compare_exchange_weak_explicit(
                &heap->oldPhase4Cursor, &cur, sliceEnd, memory_order_relaxed,
                memory_order_relaxed)) {
            localCasRetries++;
            Helix_CpuPause();
            continue;
        }
        if (isYoung) {
            localCardsScanned += (uint64_t)(sliceEnd - cur);
            if (atomic_load_explicit(&reg->bitmapState, memory_order_acquire) !=
                HELIX_BM_FULL) {
                uintptr_t startAddr = HelixHeap_AddrForCard(heap, cur);
                uintptr_t endAddr = HelixHeap_AddrForCard(heap, sliceEnd);
                helix_scanYoungRangePreciseSlots(
                    heap, rIdx, startAddr, endAddr, scanLimit, true,
                    HELIX_VISIT_ALL_REFS_FOR_UPDATE, updateOldGroupSlotVisitor,
                    &rsetCtx);
            } else {
                for (size_t c = cur; c < sliceEnd; c++) {
                    scanCardPreciseSlots(heap, c, scanLimit, true,
                                         HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                         updateOldGroupSlotVisitor, &rsetCtx);
                }
            }
        } else {
            size_t c = cur;
            const bool hasDeltaBundleSnap =
                (heap->oldGroupDeltaBundleSnap.words != NULL);
            while (c < sliceEnd) {
                if ((c & 63U) == 0U && c + 64U <= sliceEnd) {
                    size_t bundleIdx = c >> 6;
                    uint64_t rsetWord = atomic_load_explicit(
                        &rset->words[bundleIdx], memory_order_relaxed);
                    bool deltaBundleDirty =
                        !hasDeltaBundleSnap ||
                        HelixBitmap_TestRelaxed(&heap->oldGroupDeltaBundleSnap,
                                                bundleIdx);
                    // Hierarchical 64-card (32 KiB) delta bundle skip:
                    // when `oldGroupDeltaBundleSnap[c >> 6] == 0`, skip reading
                    // `oldGroupDeltaSnap[c..c+63]` from DRAM completely (saving
                    // 392 MiB/group on 196 GiB heaps) and evaluate all 64 cards
                    // (`dirtyMask | rsetWord`) in ascending bit order via
                    // ctz64.
                    uint64_t dirtyMask =
                        deltaBundleDirty ? HelixSimd_DeltaDirtyMask64(
                                               &heap->oldGroupCardSnapshot[c],
                                               &heap->oldGroupDeltaSnap[c])
                                         : HelixSimd_SnapDirtyMask64(
                                               &heap->oldGroupCardSnapshot[c]);
                    uint64_t unionMask = dirtyMask | rsetWord;
                    while (unionMask != 0ULL) {
                        unsigned k = HelixSwar_Ctz64(unionMask);
                        uint64_t bit = 1ULL << k;
                        unionMask &= ~bit;
                        localCardsScanned++;
                        if ((dirtyMask & bit) != 0ULL) {
                            size_t cardIdx = c + (size_t)k;
                            localDeltaCardsScanned++;
                            deltaCtx.sawYoungTarget = false;
                            scanCardPreciseSlots(
                                heap, cardIdx, 0, true,
                                HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                updateOldGroupSlotVisitor, &deltaCtx);
                            if (!deltaCtx.sawYoungTarget &&
                                !snapYoungConsumed &&
                                heap->oldGroupCardSnapshot[cardIdx] !=
                                    HELIX_CARD_CLEAN) {
                                atomic_store_explicit(
                                    (_Atomic(uint8_t) *)&heap
                                        ->oldGroupCardSnapshot[cardIdx],
                                    HELIX_CARD_CLEAN, memory_order_release);
                                localPrunedSnapCards++;
                            }
                        } else {
                            scanCardPreciseSlots(
                                heap, c + (size_t)k, 0, true,
                                HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                updateOldGroupSlotVisitor, &rsetCtx);
                        }
                    }
                    c += 64U;
                    continue;
                }

                uint8_t snapVal = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->oldGroupCardSnapshot[c],
                    memory_order_acquire);
                uint8_t deltaVal = heap->oldGroupDeltaSnap[c];
                bool isDeltaDirty = (snapVal == HELIX_CARD_DIRTY) ||
                                    (deltaVal != HELIX_CARD_CLEAN);
                if (isDeltaDirty) {
                    localCardsScanned++;
                    localDeltaCardsScanned++;
                    deltaCtx.sawYoungTarget = false;
                    scanCardPreciseSlots(heap, c, 0, true,
                                         HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                         updateOldGroupSlotVisitor, &deltaCtx);
                    if (!deltaCtx.sawYoungTarget && !snapYoungConsumed &&
                        snapVal != HELIX_CARD_CLEAN) {
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->oldGroupCardSnapshot[c],
                            HELIX_CARD_CLEAN, memory_order_release);
                        localPrunedSnapCards++;
                    }
                } else if (HelixBitmap_TestRelaxed(rset, c)) {
                    localCardsScanned++;
                    scanCardPreciseSlots(heap, c, 0, true,
                                         HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                         updateOldGroupSlotVisitor, &rsetCtx);
                }
                c++;
            }
        }
        if (UNLIKELY(lateCtx.count > 0)) {
            drainOldGroupLateCopies(heap, &lateDrainCtx);
        }
    }
    drainOldGroupLateCopies(heap, &lateDrainCtx);
    oldGroupLateCtxDestroy(&lateCtx);
    if (localDeltaCardsScanned > 0ULL && gIdx >= 0 && gIdx < HELIX_MAX_GROUPS) {
        atomic_fetch_add_explicit(&heap->lastOldGroupDeltaScans[gIdx],
                                  localDeltaCardsScanned, memory_order_relaxed);
    }
    uint64_t totalDemoted = deltaCtx.demotedEdges + lateDrainCtx.demotedEdges;
    if (totalDemoted > 0ULL) {
        atomic_fetch_add_explicit(&heap->lastOldGroupDemotedEdges, totalDemoted,
                                  memory_order_relaxed);
    }
    if (localPrunedSnapCards > 0ULL) {
        atomic_fetch_add_explicit(&heap->oldGroupSnapPrunedCards,
                                  localPrunedSnapCards, memory_order_relaxed);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localCardsScanned,
                                  localCardsScanned * (uint64_t)HELIX_CARD_SIZE,
                                  localCasRetries);
    helix_resetWorkerPlabs(heap);
}

// Snapshot Young/Survivor Phase 4.3 scan limits (`oldPhase4YoungLimitOff`)
// strictly inside Init-Group-g STW in O(YoungRegions) via `youngRegionBitmap`,
// leaving `r->tams` untouched as the pure Mark-Epoch Top-At-Mark-Start!
// Preserves the unique topmost TLAB slice in each region via card-aligned
// snapshot anchors (zero wasted regions on tight heaps) while retiring any
// lower shared-region TLAB so no thread can ever allocate below the Phase 4.3
// scan limit.
static void snapshotYoungPhase4LimitsAndAlignTlabsSTW(HelixHeap *heap) {
    // Retire all thread-local `rawPtrLab` and `leafTlab` slices BEFORE
    // snapshotting `r->top` into `oldPhase4YoungLimitOff[i]` so unused
    // 512B-aligned tails return to `r->top` and no mutator can allocate below
    // the Phase 4.3 scan limit.
    HelixMutatorThreads_ForEach(rt) {
        HelixMutatorThread_RetireRawPtrLab(rt);
        HelixMutatorThread_RetireLeafTlab(rt);
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t youngWordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < youngWordLimit; w++) {
        uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                             memory_order_relaxed);
        while (bits != 0ULL) {
            uint32_t i = (w << 6) + (uint32_t)HelixSwar_Ctz64(bits);
            bits = HelixSwar_ClearLowestBit64(bits);
            if (i >= committed)
                break;
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) {
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                uint32_t off = (top > base) ? (uint32_t)(top - base) : 0U;
                atomic_store_explicit(&heap->oldPhase4YoungLimitOff[i], off,
                                      memory_order_release);
            }
        }
    }
    HelixMutatorThreads_ForEach(t) {
        t->oldCopyPlab.cursor = 0;
        t->oldCopyPlab.limit = 0;
        t->oldCopyPlab.spanStart = 0;
        t->oldCopyPlab.regionId = UINT32_MAX;
        t->oldCopyPlab.nextPlabSize = 0;
        t->oldLeafCopyPlab.cursor = 0;
        t->oldLeafCopyPlab.limit = 0;
        t->oldLeafCopyPlab.spanStart = 0;
        t->oldLeafCopyPlab.regionId = UINT32_MAX;
        t->oldLeafCopyPlab.nextPlabSize = 0;
        if (t->tlab.regionId != UINT32_MAX && t->tlab.regionId < committed) {
            HelixRegion *r = &heap->regions[t->tlab.regionId];
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (t->tlab.limit == rTop) {
                uintptr_t aligned =
                    HelixMutatorThread_AlignTlabForSnapshot(t, HELIX_CARD_SIZE);
                if (aligned != 0) {
                    uintptr_t base = HelixRegion_Base(
                        heap->heapBase, heap->regionShift, t->tlab.regionId);
                    uint32_t off =
                        (aligned > base) ? (uint32_t)(aligned - base) : 0U;
                    atomic_store_explicit(
                        &heap->oldPhase4YoungLimitOff[t->tlab.regionId], off,
                        memory_order_release);
                }
            } else {
                // Another mutator claimed a higher slice in the same Young
                // region: retire this lower TLAB so no thread can allocate
                // below `oldPhase4YoungLimitOff`.
                HelixMutatorThread_RetireBuffers(t);
            }
        }
    }
}

// Phase 4.3b / 4.4: Update outgoing Group-g slots inside To-Space copies
// created by mutator LVB during Phase 4.2/4.3. Because Init-Group-g pinned all
// stack/register/TLS/global Group-g roots and armed evac_active == 1, every
// mutator store during Phase 4 obeys the To-Space invariant; only LVB copies
// (which raw-memcpy'd Group-g fields) can still hold un-updated Group-g
// references. Runs in O(LVB copies) instead of O(heap dirty cards), keeping
// Finish-Group-g STW strictly sub-millisecond on 4-12 GB heaps.
void helix_workerOldDrainLvbCopies(HelixHeap *heap, int workerId,
                                   bool isConcurrent) {
    helix_resetWorkerPlabs(heap);
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx < 0 || (uint32_t)gIdx >= heap->groupPlan.groupCount)
        return;

    const bool hasFutureGroups =
        ((uint32_t)(gIdx + 1) < heap->groupPlan.groupCount);
    OldGroupLateCopyCtx lateCtx;
    oldGroupLateCtxInit(&lateCtx);
    OldGroupUpdateCtx lvbCtx = {&lateCtx, gIdx, hasFutureGroups, false, 0ULL};
    uint64_t localDrainedItems = 0ULL;
    if (!isConcurrent && heap->stwOldLvbSingleChunk != NULL) {
        HelixWorkChunk *single = heap->stwOldLvbSingleChunk;
        const size_t count = single->count;
        for (;;) {
            size_t start = atomic_fetch_add_explicit(&heap->stwOldLvbCursor,
                                                     16U, memory_order_relaxed);
            if (start >= count) {
                break;
            }
            size_t end = start + 16U;
            if (end > count) {
                end = count;
            }
            for (size_t i = start; i < end; i++) {
                localDrainedItems++;
                Object *copy = (Object *)single->items[i];
                if (copy == NULL || !HelixHeap_ContainsPtr(heap, copy))
                    continue;
                uintptr_t h = HelixObject_LoadHeaderAcquire(copy);
                if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
                    continue;
                visitObjectPreciseSlotsRangeWithHeader(
                    heap, copy, h, 0, UINTPTR_MAX, true,
                    HELIX_VISIT_ALL_REFS_FOR_UPDATE, updateOldGroupSlotVisitor,
                    &lvbCtx);
                if (UNLIKELY(lateCtx.count > 0)) {
                    drainOldGroupLateCopies(heap, &lvbCtx);
                }
            }
        }
    }
    HelixWorkChunk *chunk;
    uint64_t localDrainedChunks = 0ULL;
    for (;;) {
        if (isConcurrent) {
            HelixSynchronizer_YieldIfStopPending();
        }
        if (isConcurrent && localDrainedChunks > 0ULL &&
            UNLIKELY(atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                                          memory_order_acquire))) {
            atomic_store_explicit(&heap->taskSlicePreempted, true,
                                  memory_order_release);
            break;
        }
        chunk = HelixWorkQueue_PopChunk(&heap->oldLvbCopyQueue);
        if (chunk == NULL)
            break;
        localDrainedChunks++;
        for (size_t i = 0; i < chunk->count; i++) {
            localDrainedItems++;
            Object *copy = (Object *)chunk->items[i];
            if (copy == NULL || !HelixHeap_ContainsPtr(heap, copy))
                continue;
            uintptr_t h = HelixObject_LoadHeaderAcquire(copy);
            if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
                continue;
            // Every LVB copy already marked active `cardTable` &
            // `oldDeltaCards` via `HelixBarrier_MarkCardsRange` upon creation
            // (HelixCollector.c), so do NOT re-dirty `oldGroupCardSnapshot`
            // here (which would re-snowball pure-Old LVB copies into
            // `YOUNG_ONLY` during `workerOldMergeCards`).
            visitObjectPreciseSlotsRangeWithHeader(
                heap, copy, h, 0, UINTPTR_MAX, true,
                HELIX_VISIT_ALL_REFS_FOR_UPDATE, updateOldGroupSlotVisitor,
                &lvbCtx);
            if (UNLIKELY(lateCtx.count > 0)) {
                drainOldGroupLateCopies(heap, &lvbCtx);
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->oldLvbCopyQueue, chunk);
    }
    drainOldGroupLateCopies(heap, &lvbCtx);
    oldGroupLateCtxDestroy(&lateCtx);
    if (lvbCtx.demotedEdges > 0ULL) {
        atomic_fetch_add_explicit(&heap->lastOldGroupDemotedEdges,
                                  lvbCtx.demotedEdges, memory_order_relaxed);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localDrainedItems, 0ULL,
                                  0ULL);
    helix_resetWorkerPlabs(heap);
}

// Post-STW parallel card-table union after Finish-Group-g STW swaps the active
// mutator cardTable onto the all-zero `oldGroupDrainCards` buffer. Merges
// `oldGroupDrainCards` (Phase 4.2/4.3 mutator `DIRTY` writes -> `oldDeltaCards`
// + `YOUNG_ONLY` into `cardTable`) and `oldGroupCardSnapshot` (carried-over
// Old-to-Young cards -> `YOUNG_ONLY` into `cardTable` via `CAS(0 -> 2)`), and
// zeroes `oldGroupDeltaSnap` in a single 3-table SIMD pass outside STW while
// `youngGcBlocked` holds Young GC until the merge finishes.
enum {
    HELIX_OLD_MERGE_QUANTUM_SHIFT = 7U,
    HELIX_OLD_MERGE_QUANTUM_CARDS = (1U << HELIX_OLD_MERGE_QUANTUM_SHIFT)
};

static inline void
processOldMergeCardSlice(HelixHeap *heap, size_t cStart, size_t cEnd,
                         bool hasDeltaInBundle, bool snapYoungConsumed,
                         uint8_t *drainCards, uint8_t *snapCards,
                         uint8_t *deltaSnapCards, uint8_t *activeCards) {
    if (LIKELY((cStart & 63U) == 0U && (cEnd - cStart) == 64U)) {
        if (snapYoungConsumed) {
            // Pure 3-state 1C+ anti-snowball: a preemptive Young GC already
            // scanned `oldGroupCardSnapshot` and re-dirtied surviving
            // Old->Young cards into active `cardTable` (now `drainCards`), and
            // post-YGC Phase 4.2/4.3 copies also marked `cardTable`. Zero
            // `snapCards` read-before-write first so
            // `HelixSimd_MergeCardLine64` sees an all-zero L1 `snapCards` line
            // and computes `preserveYoungMask` strictly from `drainCards` with
            // zero edits to `HelixSimd.h`.
            (void)HelixSimd_ClearIfDirty64B(&snapCards[cStart]);
        }
        uint64_t drainDirtyMask = 0ULL;
        uint64_t preserveYoungMask = 0ULL;
        if (!HelixSimd_MergeCardLine64(
                &drainCards[cStart], &snapCards[cStart],
                hasDeltaInBundle ? &deltaSnapCards[cStart] : NULL,
                &drainDirtyMask, &preserveYoungMask)) {
            return;
        }
        if (drainDirtyMask != 0ULL) {
            HelixHeap_MarkOldDeltaCardMask64(heap, cStart, drainDirtyMask);
        }
        uint64_t ym = preserveYoungMask;
        while (ym != 0ULL) {
            unsigned lane = HelixSwar_Ctz64(ym);
            ym = HelixSwar_ClearLowestBit64(ym);
            HelixBarrier_MarkCardYoungOnly(activeCards, cStart + (size_t)lane);
        }
        return;
    }
    size_t c = cStart;
    while (c < cEnd) {
        c = hasDeltaInBundle
                ? HelixSimd_FindNextDirtyCardTriple(drainCards, snapCards,
                                                    deltaSnapCards, c, cEnd)
                : HelixSimd_FindNextDirtyCardPair(drainCards, snapCards, c,
                                                  cEnd);
        if (c >= cEnd) {
            break;
        }
        if (hasDeltaInBundle && deltaSnapCards[c] != HELIX_CARD_CLEAN) {
            deltaSnapCards[c] = HELIX_CARD_CLEAN;
        }
        bool preserveYoung = false;
        uint8_t dv = drainCards[c];
        if (dv != HELIX_CARD_CLEAN) {
            drainCards[c] = HELIX_CARD_CLEAN;
            if (dv == HELIX_CARD_DIRTY) {
                HelixHeap_MarkOldDeltaCard(heap, c);
            }
            preserveYoung = true;
        }
        if (snapCards[c] != HELIX_CARD_CLEAN) {
            snapCards[c] = HELIX_CARD_CLEAN;
            if (!snapYoungConsumed) {
                preserveYoung = true;
            }
        }
        if (preserveYoung) {
            HelixBarrier_MarkCardYoungOnly(activeCards, c);
        }
        c++;
    }
}

static NOINLINE void processOldMergeCardRange(
    HelixHeap *heap, size_t cStart, size_t cEnd, bool snapYoungConsumed,
    uint8_t *drainCards, uint8_t *snapCards, uint8_t *deltaSnapCards,
    uint8_t *deltaCards, uint8_t *activeCards, uint64_t *outCardsScanned) {
    (void)deltaCards;
    if (cStart >= cEnd) {
        return;
    }
    *outCardsScanned += (uint64_t)(cEnd - cStart);
    const bool hasBundle = (heap->oldGroupDeltaBundleSnap.words != NULL);
    size_t cur = cStart;
    while (cur < cEnd) {
        size_t nextBoundary = (cur & ~(size_t)63U) + 64U;
        size_t subEnd = (nextBoundary < cEnd) ? nextBoundary : cEnd;
        bool bundleDirty =
            !hasBundle ||
            HelixBitmap_TestRelaxed(&heap->oldGroupDeltaBundleSnap, cur >> 6);
        processOldMergeCardSlice(heap, cur, subEnd, bundleDirty,
                                 snapYoungConsumed, drainCards, snapCards,
                                 deltaSnapCards, activeCards);
        cur = subEnd;
    }
}

static inline void processOldMergeCardsQuantum(
    HelixHeap *heap, uint32_t q, uint32_t cardsPerRegionShift,
    size_t totalCards, uint32_t committed, bool snapYoungConsumed,
    uint8_t *drainCards, uint8_t *snapCards, uint8_t *deltaSnapCards,
    uint8_t *deltaCards, uint8_t *activeCards, uint64_t *outCardsScanned) {
    _Static_assert(
        HELIX_OLD_MERGE_QUANTUM_CARDS == 128U &&
            (HELIX_OLD_MERGE_QUANTUM_CARDS % 128U) == 0U,
        "ForkJoin OldMergeCards quanta must align to 128B Apple Silicon card "
        "coherence granules");
    _Static_assert(((size_t)1U << HELIX_MICRO_REGION_SHIFT) >=
                       ((size_t)32U << HELIX_CARD_SHIFT),
                   "Every micro-region must span at least 32 cards (16 KiB)");
    size_t cStart = ((size_t)q) << HELIX_OLD_MERGE_QUANTUM_SHIFT;
    if (cStart >= totalCards) {
        return;
    }
    uint32_t rIdx = (uint32_t)(cStart >> cardsPerRegionShift);
    if (UNLIKELY(rIdx >= committed)) {
        return;
    }
    HelixRegion *rr = &heap->regions[rIdx];
    HelixRegionState rst = (HelixRegionState)atomic_load_explicit(
        &rr->state, memory_order_acquire);
    if (HelixRegion_IsInactiveState(rst) || rst == HELIX_REGION_RESERVED ||
        HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_LEAF)) {
        return;
    }
    size_t regionEndCard = ((size_t)rIdx + 1U) << cardsPerRegionShift;
    if (regionEndCard > totalCards) {
        regionEndCard = totalCards;
    }
    size_t cEnd = cStart + HELIX_OLD_MERGE_QUANTUM_CARDS;
    if (cEnd > regionEndCard) {
        cEnd = regionEndCard;
    }
    processOldMergeCardRange(heap, cStart, cEnd, snapYoungConsumed, drainCards,
                             snapCards, deltaSnapCards, deltaCards, activeCards,
                             outCardsScanned);
}

uint32_t HelixCollector_ComputeFinishGroupEarlyReclaim(
    uint32_t deferredCount, uint32_t freeNow, uint32_t reserve,
    uint32_t emergNeed, uint64_t stalledMutators, size_t regionSize) {
    if (deferredCount == 0U) {
        return 0U;
    }
    if (stalledMutators == 0ULL && freeNow > reserve) {
        return 0U;
    }
    uint64_t emerg = (emergNeed != 0U) ? 1ULL : 0ULL;
    uint64_t targetFloor = (uint64_t)reserve + emerg;
    if ((uint64_t)freeNow + (uint64_t)deferredCount <= targetFloor) {
        return 0U;
    }
    uint64_t deficit = ((uint64_t)freeNow < targetFloor)
                           ? (targetFloor - (uint64_t)freeNow)
                           : 0ULL;
    // Small burst above the reserve floor (4 regions for <=2 MiB, 2 for >=4 MiB
    // to cap pre-merge metadata-clear work, scaled by stalled mutators up to 8)
    // so woken mutators resume immediately while keeping pre-merge clear short.
    uint64_t burst = (regionSize >= ((size_t)4U << 20)) ? 2ULL : 4ULL;
    if (stalledMutators > burst) {
        burst = (stalledMutators <= 8ULL) ? stalledMutators : 8ULL;
    }
    uint64_t want = deficit + burst;
    return (want >= (uint64_t)deferredCount) ? deferredCount : (uint32_t)want;
}

void helix_workerOldMergeCards(HelixHeap *heap, int workerId) {
    const size_t totalCards = heap->taskLimit;
    const uint32_t cardsPerRegionShift = heap->regionShift - HELIX_CARD_SHIFT;
    const size_t cardsPerRegion = (size_t)1U << cardsPerRegionShift;
    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    const bool useForkJoin =
        (HelixFj_SlotIndex(workerId) >= 0 &&
         cardsPerRegion >= HELIX_OLD_MERGE_QUANTUM_CARDS &&
         atomic_load_explicit(&heap->taskHasHelpers, memory_order_acquire));
    const uint8_t fjDomain =
        useForkJoin ? HelixFj_RegisterWorkerDomain(&heap->fjPool, workerId)
                    : 0U;
    uint8_t *drainCards = heap->oldGroupDrainCards;
    uint8_t *snapCards = heap->oldGroupCardSnapshot;
    uint8_t *deltaSnapCards = heap->oldGroupDeltaSnap;
    uint8_t *deltaCards = heap->oldDeltaCards;
    uint8_t *activeCards = heap->cardTable;
    const bool snapYoungConsumed = atomic_load_explicit(
        &heap->oldGroupSnapYoungConsumed, memory_order_acquire);
    uint64_t localCardsScanned = 0ULL;
    uint64_t localCasRetries = 0ULL;

    // Two-Gear + Dynamic ForkJoin card cursor: Fast Gear skips Inactive & Chez
    // `OLD_LEAF` runs in 1 cycle via `scannableRegionBitmap` (zero DRAM card
    // reads), while Adaptive ForkJoin claims up to 1,024 cards (published as
    // L1-private 128-card / 128B-granule quanta stealable via
    // `HelixFj_TryStealHalfNuma`), cutting shared-cursor CAS contention 8x
    // and eliminating single-P-core cache-line monopolization.
    for (;;) {
        HelixSynchronizer_YieldIfStopPending();
        uint32_t qUnit = 0U;
        if (useForkJoin && HelixFj_ClaimOwn(&heap->fjPool, workerId, &qUnit)) {
            processOldMergeCardsQuantum(
                heap, qUnit, cardsPerRegionShift, totalCards, committed,
                snapYoungConsumed, drainCards, snapCards, deltaSnapCards,
                deltaCards, activeCards, &localCardsScanned);
            continue;
        }

        size_t cur =
            atomic_load_explicit(&heap->taskCursor, memory_order_relaxed);
        if (cur >= totalCards) {
            if (useForkJoin &&
                HelixFj_TryStealHalfNuma(&heap->fjPool, workerId, fjDomain)) {
                continue;
            }
            break;
        }
        uint32_t rIdx = (uint32_t)(cur >> cardsPerRegionShift);
        size_t regionBaseCard = (size_t)rIdx << cardsPerRegionShift;
        size_t regionEndCard = regionBaseCard + cardsPerRegion;
        if (regionEndCard > totalCards) {
            regionEndCard = totalCards;
        }
        if (UNLIKELY(rIdx >= committed)) {
            atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, totalCards, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        // Skip inactive (FREE/RECLAIMING/RESERVED) and Chez `OLD_LEAF`
        // regions without reading card DRAM (zero outgoing pointers).
        // Sound because `drainCards`/`snapCards`/`deltaSnapCards` are frozen
        // Finish-Group-g STW snapshots and `youngGcBlocked == true`.
        HelixRegion *rr = &heap->regions[rIdx];
        HelixRegionState rst = (HelixRegionState)atomic_load_explicit(
            &rr->state, memory_order_acquire);
        if (HelixRegion_IsInactiveState(rst) || rst == HELIX_REGION_RESERVED ||
            HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_LEAF)) {
            uint32_t nextR = helixFindNextScannableRegion(
                heap, rIdx + 1U, committed, /*excludeYoung=*/false);
            size_t skipTarget = (size_t)nextR << cardsPerRegionShift;
            if (skipTarget > totalCards) {
                skipTarget = totalCards;
            }
            atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, skipTarget, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        size_t maxClaim = (size_t)256U;
        if (useForkJoin) {
            if (heap->regionSize >= ((size_t)1U << 20)) {
                maxClaim = (size_t)1024U;
            } else if (heap->regionSize >= ((size_t)512U << 10)) {
                maxClaim = (size_t)512U;
            }
            if (cardsPerRegion >= 4U * HELIX_OLD_MERGE_QUANTUM_CARDS &&
                maxClaim > (cardsPerRegion >> 2)) {
                maxClaim = (cardsPerRegion >> 2) &
                           ~((size_t)HELIX_OLD_MERGE_QUANTUM_CARDS - 1U);
            } else if (cardsPerRegion < 4U * HELIX_OLD_MERGE_QUANTUM_CARDS) {
                maxClaim = HELIX_OLD_MERGE_QUANTUM_CARDS;
            }
            if (maxClaim < HELIX_OLD_MERGE_QUANTUM_CARDS) {
                maxClaim = HELIX_OLD_MERGE_QUANTUM_CARDS;
            }
        } else {
            maxClaim = HELIX_OLD_MERGE_QUANTUM_CARDS;
        }
        size_t claimEnd = cur + maxClaim;
        if (claimEnd > regionEndCard) {
            claimEnd = regionEndCard;
        }
        if (!atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, claimEnd, memory_order_relaxed,
                memory_order_relaxed)) {
            localCasRetries++;
            continue;
        }

        if (UNLIKELY(cardsPerRegion < HELIX_OLD_MERGE_QUANTUM_CARDS)) {
            // `claimEnd` was clamped to `regionEndCard` above after filtering
            // inactive/reserved/LEAF `rIdx`, so `[cur, claimEnd)` never crosses
            // a region boundary even on 16–32 KiB micro-regions.
            assert(cur < claimEnd && claimEnd <= regionEndCard &&
                   (((claimEnd - 1U) >> cardsPerRegionShift) == rIdx));
            processOldMergeCardRange(
                heap, cur, claimEnd, snapYoungConsumed, drainCards, snapCards,
                deltaSnapCards, deltaCards, activeCards, &localCardsScanned);
            continue;
        }

        assert((cur & (HELIX_OLD_MERGE_QUANTUM_CARDS - 1U)) == 0U);
        uint32_t qStart = (uint32_t)(cur >> HELIX_OLD_MERGE_QUANTUM_SHIFT);
        uint32_t qEnd =
            (uint32_t)((claimEnd + HELIX_OLD_MERGE_QUANTUM_CARDS - 1U) >>
                       HELIX_OLD_MERGE_QUANTUM_SHIFT);
        if (useForkJoin && qEnd > qStart + 1U) {
            HelixFj_Publish(&heap->fjPool, workerId, qStart + 1U, qEnd);
            processOldMergeCardsQuantum(
                heap, qStart, cardsPerRegionShift, totalCards, committed,
                snapYoungConsumed, drainCards, snapCards, deltaSnapCards,
                deltaCards, activeCards, &localCardsScanned);
        } else {
            for (uint32_t q = qStart; q < qEnd; q++) {
                processOldMergeCardsQuantum(
                    heap, q, cardsPerRegionShift, totalCards, committed,
                    snapYoungConsumed, drainCards, snapCards, deltaSnapCards,
                    deltaCards, activeCards, &localCardsScanned);
            }
        }
    }
    if (useForkJoin) {
        HelixFj_Clear(&heap->fjPool, workerId);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localCardsScanned,
                                  localCardsScanned * (uint64_t)HELIX_CARD_SIZE,
                                  localCasRetries);
}

uint32_t HelixCollector_ComputeBaseOldTriggerRegions(const HelixHeap *heap,
                                                     uint32_t committed) {
    uint64_t completedOld =
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
    return HelixAssist_ComputeOldTriggerRegions(heap, committed, completedOld);
}

void helix_updateOldTriggerAfterMajorGC(HelixHeap *heap,
                                        bool forOldGcCompletion) {
    uint32_t postCommitted = HelixHeap_CommittedRegions(heap);
    uint32_t survivingOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    if (postCommitted < heap->maxRegions &&
        (double)survivingOldR >=
            (double)postCommitted * (heap->oldTriggerRatio * 0.75)) {
        uint32_t desiredCommitted =
            HelixMemoryControl_ComputeOldHeadroomTargetRegions(
                survivingOldR, heap->regionSize, heap->oldTriggerRatio,
                HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl),
                heap->maxRegions);
        if (desiredCommitted > postCommitted) {
            HelixHeap_TryGrow(heap, desiredCommitted - postCommitted);
            postCommitted = HelixHeap_CommittedRegions(heap);
        }
    }
    uint64_t effectiveOldCount =
        atomic_load_explicit(&heap->oldGcCount, memory_order_relaxed) +
        (forOldGcCompletion ? 1ULL : 0ULL);
    uint32_t baseDyn = HelixAssist_ComputeOldTriggerRegions(heap, postCommitted,
                                                            effectiveOldCount);
    uint32_t hysteresisFloor = HelixPolicy_ComputeOldHysteresisFloor(
        postCommitted, heap->maxRegions, survivingOldR, baseDyn);
    atomic_store_explicit(&heap->oldTriggerMinRegions, hysteresisFloor,
                          memory_order_release);

    // Update post-Old-GC soft-max overshoot retry watermark so an explicit
    // softMaxCeiling < postCommitted with retained non-reclaimable Old regions
    // (including 0 < survivingOldR < baseDyn where hysteresisFloor == 0) never
    // spins back-to-back zero-reclaim Old GCs.
    uint32_t softCeiling = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl);
    if (HelixMemoryControl_IsSoftMaxExplicit(&heap->memCtrl) &&
        postCommitted > softCeiling) {
        uint32_t headroom = postCommitted > survivingOldR
                                ? (postCommitted - survivingOldR)
                                : 0U;
        uint32_t add = headroom >> 2;
        if (add < 2U) {
            add = 2U;
        }
        uint64_t retry64 = (uint64_t)survivingOldR + (uint64_t)add;
        uint32_t retryMin = retry64 > (uint64_t)postCommitted
                                ? postCommitted
                                : (uint32_t)retry64;
        atomic_store_explicit(&heap->memCtrl.softMaxOldRetryMinRegions,
                              retryMin, memory_order_release);
    } else {
        atomic_store_explicit(&heap->memCtrl.softMaxOldRetryMinRegions, 0U,
                              memory_order_release);
    }
}

// Hand the full GC worker pool to a preemptive Young GC while Old Phase 4
// workers are quiesced at a clean chunk boundary (zero active Phase 4 workers,
// empty local lateCtx, retired PLABs, taskDispatchLock unlocked). Always
// re-closes `youngGcBlocked = true` and waits for Young GC completion before
// returning (OldReclosePreemptGate — deadlock-free even if csetCount == 0).
static void helix_servicePreemptedYoungInOldPhase4(HelixHeap *heap,
                                                   bool callerIsMutator) {
    // Always clear both preemption request flags BEFORE evaluating the
    // anti-storm throttle and BEFORE touching `youngGcBlocked`, so suppressed
    // 1..3-region requests can never re-trigger `bgThread` or loop without
    // forward progress.
    atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                          memory_order_release);
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_release);

    uint32_t yNow =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_acquire);
    uint32_t yNonEvac = HelixHeap_LastNonEvacuableYoungRegions(heap);
    uint32_t evacY = yNow > yNonEvac ? (yNow - yNonEvac) : 0U;
    uint32_t freeNow =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t oldGroupRes = atomic_load_explicit(
        &heap->activeOldGroupToSpaceReserve, memory_order_acquire);
    uint32_t availFreeNow =
        freeNow > oldGroupRes ? (freeNow - oldGroupRes) : 0U;
    uint32_t commNow = HelixHeap_CommittedRegions(heap);
    uint32_t effMaxR = HelixHeap_EffectiveMaxRegions(heap);
    uint32_t growableNow = effMaxR > commNow ? (effMaxR - commNow) : 0U;
    if (availFreeNow == 0U && growableNow == 0U) {
        // Zero unreserved free or growable regions remain outside Group g's
        // protected To-Space reserve: preempting Old Phase 4 here would take a
        // guaranteed `csetCount == 0` STW instead of finishing Group g.
        return;
    }
    if (HelixCollector_IsSparseSurvivorPingPong(
            heap, commNow,
            atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed),
            freeNow)) {
        return;
    }
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t skipsNow = atomic_load_explicit(&heap->consecutiveYoungSkips,
                                             memory_order_acquire);
    uint32_t oldNowP4 =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    bool mutatorStalledAtFloor =
        (atomic_load_explicit(&heap->stalledMutators, memory_order_relaxed) >
             0 &&
         freeNow <= reserveR);
    HelixOldPhase4YoungInput p4In = {
        .committed = commNow,
        .oldR = oldNowP4,
        .evacY = evacY,
        .freeNow = freeNow,
        .availFreeNow = availFreeNow,
        .growableNow = growableNow,
        .reserveR = reserveR,
        .skipsNow = skipsNow,
        .mutatorStalledAtFloor = mutatorStalledAtFloor ? 1U : 0U,
        .pad = {0U, 0U, 0U},
    };
    if (!HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(&p4In)) {
        return;
    }

    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_seq_cst);
    HelixHeap_NotifyGcProgress(heap);
    HelixCollector_CollectYoung(heap, callerIsMutator);
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerIsMutator);
}

// Run a cursor-resumable Old Phase 4 task (Phase 4.2 or Phase 4.3) to
// completion, yielding the full worker pool for preemptive Young GCs whenever
// `oldPhase4PreemptRequested` or `bgRequestYoung` fires.
static void helix_runPreemptibleOldPhase4Task(HelixHeap *heap,
                                              HelixWorkerTask task,
                                              size_t totalUnits,
                                              bool callerIsMutator) {
    atomic_store_explicit(&heap->oldPhase4Cursor, 0, memory_order_release);
    for (;;) {
        size_t cur =
            atomic_load_explicit(&heap->oldPhase4Cursor, memory_order_acquire);
        if (cur >= totalUnits)
            break;
        size_t remaining = totalUnits - cur;
        if (callerIsMutator) {
            HelixMutatorThread_PreFlushBeforeUnmanaged(currentMutatorThread);
            HelixMutatorThread_SwitchState(currentMutatorThread,
                                           GC_MutatorThreadState_Unmanaged);
        }
        if (task == HELIX_TASK_OLD_EVAC_GROUP) {
            HelixAssist_OpenOldEvac(heap);
        }
        HelixHeap_RunParallelTaskResumable(heap, task, totalUnits, remaining,
                                           false);
        if (task == HELIX_TASK_OLD_EVAC_GROUP) {
            HelixAssist_CloseOldEvac(heap);
        }
        if (callerIsMutator) {
            HelixMutatorThread_Admit(currentMutatorThread);
        }

        cur =
            atomic_load_explicit(&heap->oldPhase4Cursor, memory_order_acquire);
        bool preempted =
            atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                                 memory_order_acquire) ||
            atomic_load_explicit(&heap->bgRequestYoung, memory_order_acquire);
        if (cur < totalUnits || preempted) {
            helix_servicePreemptedYoungInOldPhase4(heap, callerIsMutator);
        }
    }
}

static void helix_clearOldMetadataRegionRange(HelixHeap *heap,
                                              uint32_t startRegion,
                                              uint32_t endRegion) {
    if (startRegion >= endRegion) {
        return;
    }
    for (uint32_t i = startRegion; i < endRegion; i++) {
        HelixRegion *r = &heap->regions[i];
        if (atomic_load_explicit(&r->state, memory_order_acquire) ==
                HELIX_REGION_OLD &&
            atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                HELIX_BM_FULL) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, i);
        }
    }
    uint32_t gShift = heap->regionShift - HELIX_BITMAP_GRANULARITY_SHIFT;
    uint32_t cShift = heap->regionShift - HELIX_CARD_SHIFT;
    uint32_t sShift = heap->regionShift - HELIX_SPAN_SHIFT;
    size_t startG = ((size_t)startRegion) << gShift;
    size_t endG = ((size_t)endRegion) << gShift;
    size_t startC = ((size_t)startRegion) << cShift;
    size_t endC = ((size_t)endRegion) << cShift;
    size_t cards = endC - startC;
    size_t startS = ((size_t)startRegion) << sShift;
    size_t spans = (((size_t)endRegion) << sShift) - startS;

    HelixBitmap_ClearAlignedRange(&heap->liveBitmap, startG, endG);
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, startG, endG);
#if defined(HELIX_SIMD_TSAN)
    for (size_t s = startS; s < startS + spans; s++) {
        if (atomic_load_explicit(&heap->spanQueueState[s],
                                 memory_order_relaxed) != 0U) {
            atomic_store_explicit(&heap->spanQueueState[s], 0U,
                                  memory_order_relaxed);
        }
    }
#else
    HelixSimd_ClearIfDirtyRange((void *)(heap->spanQueueState + startS),
                                spans * sizeof(*heap->spanQueueState));
#endif
    HelixCRDT_ClearCardRange(&heap->crdt, startC, endC);
    HelixSimd_ClearIfDirtyRange(heap->oldGroupDeltaSnap + startC, cards);
    if (heap->oldDeltaBundle.words != NULL && endC > startC) {
        // Clear 64-card (32 KiB) bundle bits whose entire 64-card span lies
        // inside [startC, endC). Exact 1:1 for all regionSize >= 32 KiB; on
        // 16 KiB micro-regions (32 cards), keeps a shared 2-region bundle bit
        // conservatively set so an active sibling micro-region never races.
        size_t alignedStartB = (startC + 63U) >> 6;
        size_t alignedEndB = endC >> 6;
        if (alignedStartB < alignedEndB) {
            if ((alignedStartB & 63U) == 0U && (alignedEndB & 63U) == 0U) {
                HelixBitmap_ClearAlignedRange(&heap->oldDeltaBundle,
                                              alignedStartB, alignedEndB);
                HelixBitmap_ClearAlignedRange(&heap->oldGroupDeltaBundleSnap,
                                              alignedStartB, alignedEndB);
            } else {
                for (size_t b = alignedStartB; b < alignedEndB; b++) {
                    HelixBitmap_ClearBitAtomic(&heap->oldDeltaBundle, b);
                    HelixBitmap_ClearBitAtomic(&heap->oldGroupDeltaBundleSnap,
                                               b);
                }
            }
        }
    }
    HelixSimd_ClearIfDirtyRange(heap->oldGroupDrainCards + startC, cards);
    HelixSimd_ClearIfDirtyRange(heap->oldGroupCardSnapshot + startC, cards);
#if defined(HELIX_SIMD_TSAN)
    // Under TSan, zero `oldDeltaCards` via relaxed atomic byte stores so any
    // theoretical late mutator write that observed `oldGcActive == true` from
    // the previous Old GC remains strictly atomic-vs-atomic race-free.
    for (size_t c = startC; c < endC; c++) {
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                 memory_order_relaxed) != 0U) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                  0, memory_order_relaxed);
        }
    }
#else
    HelixSimd_ClearIfDirtyRange(heap->oldDeltaCards + startC, cards);
#endif
}

HELIX_INTERNAL void helix_workerOldPreclearMetadata(HelixHeap *heap,
                                                    int workerId) {
    uint32_t limit =
        atomic_load_explicit(&heap->oldPreclearLimit, memory_order_acquire);
    if (limit == 0U) {
        HelixHeap_RecordWorkerMetrics(heap, workerId, 0ULL, 0ULL, 0ULL);
        return;
    }
    // Fine byte-balanced region claim stride (~4 MiB heap = ~193 KiB Old
    // metadata per CAS claim, clamped to [1..16] regions) so 64-128 GiB
    // pre-clear balances smoothly across up to 16 DRAM-BW workers and yields
    // within < 20 us when preempted by a co-running Young GC.
    size_t batch = ((size_t)4U << 20) >> heap->regionShift;
    if (batch < 1U) {
        batch = 1U;
    }
    if (batch > 16U) {
        batch = 16U;
    }
    uint64_t localRegions = 0ULL;
    for (;;) {
        HelixSynchronizer_YieldIfStopPending();
        if (UNLIKELY(atomic_load_explicit(&heap->oldMarkPreemptRequested,
                                          memory_order_acquire))) {
            atomic_store_explicit(&heap->taskSlicePreempted, true,
                                  memory_order_release);
            break;
        }
        size_t start = atomic_fetch_add_explicit(&heap->oldPreclearCursor,
                                                 batch, memory_order_relaxed);
        if (start >= (size_t)limit) {
            break;
        }
        size_t end = start + batch;
        if (end > (size_t)limit) {
            end = (size_t)limit;
        }
        helix_clearOldMetadataRegionRange(heap, (uint32_t)start, (uint32_t)end);
        localRegions += (uint64_t)(end - start);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions,
                                  localRegions * (uint64_t)heap->regionSize,
                                  0ULL);
}

static bool helix_oldMarkQueuesNonEmpty(HelixHeap *heap) {
    return !HelixWorkQueue_IsEmpty(&heap->satbQueue) ||
           !HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) ||
           !HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) ||
           !HelixSpanRingPool_IsEmpty(heap->oldSpanRing) ||
           !HelixArraySliceQueue_IsEmpty(&heap->oldMarkArraySliceQueue);
}

#define HELIX_SATB_RAGGED_WAIT_BUDGET_NS 250000ULL
#define HELIX_SATB_RAGGED_WAIT_BUDGET_LOW_CORE_NS 40000ULL
#define HELIX_SATB_RAGGED_POLL_TIME_MASK 3U

// Wave K3: FUGC-inspired best-effort ragged-safepoint SATB soft handshake.
// Eliminates the legacy 1-2 global pre-drain STWs (`mprotect` TLB shootdown +
// trap signals + TTSP waits) in the steady state by bumping read-mostly
// `satbHandshakeEpoch` so active mutators self-flush `satb` on slow paths
// (SATB write, TLAB refill, `@blocking` Unmanaged entry, non-trap yield) while
// GC workers drain incoming closure concurrently. Final-Mark STW immediately
// afterward unconditionally calls `HelixBarrier_FlushAllMutatorSatb` and drains
// any residual closure to fixpoint, preserving 100% Yuasa SATB soundness.
static bool helix_runRaggedSatbPreDrain(HelixHeap *heap, bool callerIsMutator) {
    MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
    if (self != NULL && self->satb.count > 0U) {
        HelixBarrier_FlushMutatorSatb(heap, self);
    }
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
    // Single-threaded build: no peer mutators exist, so drain our own flushed
    // SATB items once without pointless epoch RMWs.
    if (helix_oldMarkQueuesNonEmpty(heap)) {
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
    }
    atomic_fetch_add_explicit(&heap->satbRaggedHandshakes, 1ULL,
                              memory_order_relaxed);
    if (!helix_oldMarkQueuesNonEmpty(heap)) {
        atomic_fetch_add_explicit(&heap->satbRaggedPreDrainsSaved, 1ULL,
                                  memory_order_relaxed);
        return true;
    }
    atomic_fetch_add_explicit(&heap->satbRaggedFallbacks, 1ULL,
                              memory_order_relaxed);
    HelixSynchronizer_RecordSatbFallback(Time_current_nanos(), 0ULL, 0ULL,
                                         0ULL);
    return false;
#else
    bool sw = helix_enterUnmanagedForGcWork(callerIsMutator);
    bool fullyDrained = false;
    // Law 1 (Busy-Spin Elimination Without Parallel Partner):
    // Scale the ragged SATB soft-wait budget continuously by effective CPU
    // capacity: strictly 0 ns on <= 1.0 vCPU (one zero-spin probe succeeds if
    // already clean, else immediately falls back to Final-Mark STW without
    // burning CFS quota in micro-yield loops), 40 us at 2.0 vCPU, 250 us at 4+.
    uint32_t effCpuMilli = HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
    uint64_t waitBudgetNs = HelixPolicy_ComputeSpinBudgetNs(
        effCpuMilli, HELIX_SATB_RAGGED_WAIT_BUDGET_LOW_CORE_NS,
        HELIX_SATB_RAGGED_WAIT_BUDGET_NS);
    uint64_t diagThreshSatb = HelixSynchronizer_DiagSlowStwNs();
    uint64_t diagStartNs = Time_current_nanos();
    uint32_t lastUnacked = 0U;
    uint32_t unmanagedPending = 0U;
    int passesRun = 0;
    HelixSynchronizer_SetActionBit(HELIX_SP_ACTION_SATB);

    for (int pass = 0; pass < 2; pass++) {
        passesRun = pass + 1;
        uint64_t satbPublishedBefore =
            HelixWorkQueue_PublishedBatches(&heap->satbQueue);
        uint32_t targetEpoch =
            atomic_fetch_add_explicit(&heap->satbHandshakeEpoch, 1U,
                                      memory_order_seq_cst) +
            1U;
        if (self != NULL) {
            atomic_store_explicit(&self->satbAckEpoch, targetEpoch,
                                  memory_order_release);
        }
        atomic_fetch_add_explicit(&heap->satbRaggedHandshakes, 1ULL,
                                  memory_order_relaxed);

        bool didDrain = false;
        uint32_t unackedPending = 0U;
        uint32_t rebufferedPending = 0U;
        uint64_t waitStartNs = Time_current_nanos();
        for (uint32_t poll = 0U;; poll++) {
            unackedPending = 0U;
            rebufferedPending = 0U;
            unmanagedPending = 0U;
            HelixMutatorThreads_LockRead();
            HelixMutatorThreads_ForEach(t) {
                if (t == self) {
                    continue;
                }
                uint8_t hasPending = atomic_load_explicit(&t->satbHasPending,
                                                          memory_order_seq_cst);
                if (hasPending == 0U) {
                    continue;
                }
                uint32_t ack = atomic_load_explicit(&t->satbAckEpoch,
                                                    memory_order_acquire);
                if (!HelixBarrier_EpochReached(ack, targetEpoch)) {
                    if (HelixMutatorThread_IsAtSafepoint(t)) {
                        // Re-check `satbHasPending` and `satbAckEpoch` after
                        // observing `IsAtSafepoint(t)` so a mutator that just
                        // pre-flushed in `EnterUnmanaged` before publishing
                        // `Unmanaged` never triggers a false fallback STW.
                        uint8_t stillPending = atomic_load_explicit(
                            &t->satbHasPending, memory_order_seq_cst);
                        uint32_t ackNow = atomic_load_explicit(
                            &t->satbAckEpoch, memory_order_acquire);
                        if (stillPending == 0U) {
                            continue;
                        }
                        if (HelixBarrier_EpochReached(ackNow, targetEpoch)) {
                            rebufferedPending++;
                            continue;
                        }
                        // Already-Unmanaged parked/blocking mutator holds
                        // buffered SATB entries and cannot self-flush without
                        // STW (nor may we touch `t->satb` while `stopThreads ==
                        // false`): bail out immediately in 0 us instead of
                        // burning CPU in a futile 250 us `sched_yield()` spin.
                        unackedPending++;
                        unmanagedPending++;
                    } else {
                        unackedPending++;
                    }
                } else {
                    rebufferedPending++;
                }
            }
            HelixMutatorThreads_UnlockRead();

            if (unackedPending == 0U || unmanagedPending > 0U ||
                waitBudgetNs == 0ULL) {
                break;
            }
            bool budgetExpired =
                ((didDrain || (poll & HELIX_SATB_RAGGED_POLL_TIME_MASK) ==
                                  HELIX_SATB_RAGGED_POLL_TIME_MASK) &&
                 (Time_current_nanos() - waitStartNs) >= waitBudgetNs);
            if (budgetExpired) {
                break;
            }
            if (helix_oldMarkQueuesNonEmpty(heap)) {
                didDrain = true;
                HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
            }
            Helix_MicroYield();
        }
        uint64_t satbPublishedAfter =
            HelixWorkQueue_PublishedBatches(&heap->satbQueue);
        bool noNewSatbPublished = (satbPublishedAfter == satbPublishedBefore);
        if (helix_oldMarkQueuesNonEmpty(heap)) {
            didDrain = true;
            HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
            noNewSatbPublished = (HelixWorkQueue_PublishedBatches(
                                      &heap->satbQueue) == satbPublishedBefore);
        }
        lastUnacked = unackedPending;
        if (unackedPending > 0U) {
            // At least one mutator is parked Unmanaged with pending SATB or
            // stayed in a tight compute loop past this pass's soft-wait budget:
            // bail out immediately to the single fallback pre-drain STW.
            break;
        }
        if (noNewSatbPublished && !didDrain && rebufferedPending == 0U &&
            !helix_oldMarkQueuesNonEmpty(heap)) {
            atomic_fetch_add_explicit(&heap->satbRaggedMonotonicConverged, 1ULL,
                                      memory_order_relaxed);
            fullyDrained = true;
            break;
        }
        if (!helix_oldMarkQueuesNonEmpty(heap) && pass == 1) {
            fullyDrained = true;
            break;
        }
    }

    HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_SATB);
    if (fullyDrained) {
        atomic_fetch_add_explicit(&heap->satbRaggedPreDrainsSaved, 1ULL,
                                  memory_order_relaxed);
    } else {
        uint64_t diagEndNs = Time_current_nanos();
        uint64_t raggedWaitNs =
            diagEndNs >= diagStartNs ? (diagEndNs - diagStartNs) : 0ULL;
        atomic_fetch_add_explicit(&heap->satbRaggedFallbacks, 1ULL,
                                  memory_order_relaxed);
        HelixSynchronizer_RecordSatbFallback(diagStartNs, (uint64_t)lastUnacked,
                                             (uint64_t)unmanagedPending,
                                             raggedWaitNs);
        if (UNLIKELY(diagThreshSatb > 0ULL)) {
            fprintf(stderr,
                    "[HELIX_DIAG_SATB] fallback=1 wait=%.3fms unacked=%u "
                    "unmgdPending=%u passes=%d\n",
                    (double)raggedWaitNs / 1e6, lastUnacked, unmanagedPending,
                    passesRun);
        }
    }
    helix_leaveUnmanagedForGcWork(sw);
    return fullyDrained;
#endif
}

static inline uint32_t
helix_recomputeAndCountPermanentPinSTW(HelixHeap *heap, HelixRegion *r,
                                       uint32_t *outUncheckedPostTams) {
    bool hasPostTamsPin = helix_recomputeRegionPermanentPinsSTWEx(heap, r);
    if (hasPostTamsPin && outUncheckedPostTams != NULL) {
        (*outUncheckedPostTams)++;
    }
    return atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
                   0U
               ? 1U
               : 0U;
}

void helix_workerStwFinalMarkRegions(HelixHeap *heap, int workerId) {
    HelixStwFinalMarkRegionsState *stState =
        (HelixStwFinalMarkRegionsState *)atomic_load_explicit(
            &heap->stwRescueState, memory_order_acquire);
    if (stState == NULL) {
        return;
    }
    const uint32_t committed = stState->committed;
    uint32_t localEmptyReclaimed = 0U;
    uint32_t localLeafHitRegions = 0U;
    uint32_t localPinnedRegions = 0U;
    uint32_t localUncheckedPermPinOld = 0U;
    uint64_t localRegions = 0ULL;

    for (;;) {
        size_t start = atomic_fetch_add_explicit(
            &stState->cursor, HELIX_STW_FINAL_MARK_REGIONS_BATCH,
            memory_order_relaxed);
        if (start >= (size_t)committed) {
            break;
        }
        size_t end = start + HELIX_STW_FINAL_MARK_REGIONS_BATCH;
        if (end > (size_t)committed) {
            end = (size_t)committed;
        }
        localRegions += (uint64_t)(end - start);
        for (uint32_t i = (uint32_t)start; i < (uint32_t)end; i++) {
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (HelixRegion_IsInactiveState(st) ||
                st == HELIX_REGION_HUMONGOUS_CONT) {
                continue;
            }
            if (st == HELIX_REGION_HUMONGOUS_START) {
                localPinnedRegions +=
                    helix_recomputeAndCountPermanentPinSTW(heap, r, NULL);
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                // Skip freshly allocated Humongous spans still undergoing
                // chunked zeroing (`top == base`).
                if (atomic_load_explicit(&r->top, memory_order_acquire) <=
                    base) {
                    continue;
                }
                if (!HelixRegion_HasTransientPin(r) &&
                    !HelixCollector_IsObjectLiveAfterOldMark(heap,
                                                             (Object *)base)) {
                    uint32_t span = r->humongousSpan ? r->humongousSpan : 1U;
                    uint32_t pos = atomic_fetch_add_explicit(
                        &stState->reclaimCount, span, memory_order_relaxed);
                    for (uint32_t k = 0U; k < span; k++) {
                        heap->oldReclaimIds[pos + k] = i + k;
                    }
                    localEmptyReclaimed++;
                }
            } else if (st == HELIX_REGION_OLD) {
                bool hasLeafHit =
                    HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF_HIT);
                if (hasLeafHit) {
                    localLeafHitRegions++;
                }
                if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT)) {
                    // Constituent pins & emptiness are owned exclusively by
                    // the span's `SUPER_HEAD` to stay race-free across chunks.
                    continue;
                }
                if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
                    uint32_t span = r->humongousSpan;
                    if (span < 2U || span > HELIX_MEDIUM_SUPER_SPAN ||
                        i + span > committed) {
                        localPinnedRegions +=
                            helix_recomputeAndCountPermanentPinSTW(
                                heap, r, &localUncheckedPermPinOld);
                        continue;
                    }
                    for (uint32_t k = 0U; k < span; k++) {
                        localPinnedRegions +=
                            helix_recomputeAndCountPermanentPinSTW(
                                heap, &heap->regions[i + k],
                                &localUncheckedPermPinOld);
                    }
                    bool allEmpty = true;
                    for (uint32_t k = 0U; k < span; k++) {
                        HelixRegion *rk = &heap->regions[i + k];
                        if (atomic_load_explicit(&rk->state,
                                                 memory_order_relaxed) !=
                                HELIX_REGION_OLD ||
                            (k > 0U && !HelixRegion_HasFlag(
                                           rk, HELIX_REGION_FLAG_SUPER_CONT)) ||
                            HelixRegion_IsPinned(rk) ||
                            HelixRegion_HasFlag(rk,
                                                HELIX_REGION_FLAG_LEAF_HIT)) {
                            allEmpty = false;
                            break;
                        }
                        uintptr_t kTams = atomic_load_explicit(
                            &rk->tams, memory_order_relaxed);
                        uintptr_t kTop = atomic_load_explicit(
                            &rk->top, memory_order_relaxed);
                        size_t kLive = atomic_load_explicit(
                            &rk->liveBytes, memory_order_relaxed);
                        if (kLive != 0U || kTop != kTams) {
                            allEmpty = false;
                            break;
                        }
                    }
                    if (allEmpty) {
                        uint32_t pos = atomic_fetch_add_explicit(
                            &stState->reclaimCount, span, memory_order_relaxed);
                        for (uint32_t k = 0U; k < span; k++) {
                            heap->oldReclaimIds[pos + k] = i + k;
                        }
                        localEmptyReclaimed += span;
                    }
                } else {
                    localPinnedRegions +=
                        helix_recomputeAndCountPermanentPinSTW(
                            heap, r, &localUncheckedPermPinOld);
                    if (!hasLeafHit && !HelixRegion_IsPinned(r)) {
                        uintptr_t tams = atomic_load_explicit(
                            &r->tams, memory_order_relaxed);
                        uintptr_t top =
                            atomic_load_explicit(&r->top, memory_order_relaxed);
                        size_t live = atomic_load_explicit(
                            &r->liveBytes, memory_order_relaxed);
                        if (live == 0U && top == tams) {
                            uint32_t pos = atomic_fetch_add_explicit(
                                &stState->reclaimCount, 1U,
                                memory_order_relaxed);
                            heap->oldReclaimIds[pos] = i;
                            localEmptyReclaimed++;
                        }
                    }
                }
            } else {
                localPinnedRegions +=
                    helix_recomputeAndCountPermanentPinSTW(heap, r, NULL);
            }
        }
    }

    if (localEmptyReclaimed > 0U) {
        atomic_fetch_add_explicit(&stState->emptyReclaimed, localEmptyReclaimed,
                                  memory_order_relaxed);
    }
    if (localLeafHitRegions > 0U) {
        atomic_fetch_add_explicit(&stState->leafHitRegions, localLeafHitRegions,
                                  memory_order_relaxed);
    }
    if (localPinnedRegions > 0U) {
        atomic_fetch_add_explicit(&stState->pinnedRegions, localPinnedRegions,
                                  memory_order_relaxed);
    }
    if (localUncheckedPermPinOld > 0U) {
        atomic_fetch_add_explicit(&stState->uncheckedPermPinRegions,
                                  localUncheckedPermPinOld,
                                  memory_order_relaxed);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions,
                                  localRegions * (uint64_t)sizeof(HelixRegion),
                                  0ULL);
}

bool helix_collectOldImpl(HelixHeap *heap, bool callerIsMutator,
                          uint64_t expectedFullGcCount, bool deduplicateStall) {
    uint64_t entryOldGcCount =
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
    if (!callerIsMutator) {
        if (!mutex_tryLock(&heap->gcCycleLock)) {
            return false;
        }
    } else {
        helix_acquireGcCycleLock(heap, true);
    }

    // Deduplicate mutator stall convoys: if an in-flight Old GC already
    // finished while this mutator waited on `gcCycleLock` and restored free
    // headroom above reserve, skip running redundant back-to-back Old GCs.
    if (deduplicateStall && callerIsMutator &&
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire) !=
            entryOldGcCount &&
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire) >
            HelixHeap_EffectiveMutatorMinFree(heap)) {
        mutex_unlock(&heap->gcCycleLock);
        return false;
    }

    // Abort stale or proactive-background Old GC if usable pin-swept recycled
    // gaps are available (closing both Full-STW-epoch races and concurrent
    // gap-hit `recycledGapMisses` 4 -> 0 flips).
    if (UNLIKELY(
            (!callerIsMutator ||
             atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
                 expectedFullGcCount) &&
            HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        mutex_unlock(&heap->gcCycleLock);
        return false;
    }

    // Ensure cardSnapshot, liveBitmap, oldDeltaCards, oldGroupCardSnapshot,
    // CRDT, and normal helper workers are ready BEFORE entering STW.
    HelixHeap_EnsureYoungMetadata(heap);
    HelixHeap_EnsureOldMetadata(heap);
    bool needVtStwBurst = atomic_load_explicit(&heap->specialObjectCountHint,
                                               memory_order_relaxed) >= 1024U;
    HelixHeap_EnsureWorkersForTask(heap, needVtStwBurst);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixRoots_PrepareStackMap(callerIsMutator);
#endif

    uint64_t cycleStartNs = Time_current_nanos();

    // Parallel Old metadata pre-clear BEFORE raising `youngGcBlocked = true`:
    // 1. Invalidate `oldLiveBitmapValid` (`seq_cst`) and drain ONLY an
    //    already-in-flight Young GC (if `oldLiveBitmapValid` was previously
    //    true) without blocking newly triggered Young GCs. Any Young GC
    //    starting after this point observes `oldLiveBitmapValid == false` and
    //    `oldGcActive == false`, so it never reads `liveBitmap` or clears the
    //    8 Old-only tables in `HelixHeap_ClearRegionMetadata`.
    // 2. Zero all 8 Old metadata tables and materialize Old region bitmaps in
    //    parallel (`HELIX_TASK_OLD_PRECLEAR_METADATA`, capped at 16 DRAM-BW
    //    threads) with preemptible resumable cursor handoff so Young GCs keep
    //    running full-core parallel even on 64-128 GiB heaps (3-6 GiB tables).
    bool wasOldLiveValid = atomic_exchange_explicit(
        &heap->oldLiveBitmapValid, false, memory_order_seq_cst);
    if (wasOldLiveValid &&
        atomic_load_explicit(&heap->youngGcActive, memory_order_seq_cst)) {
        helix_waitYoungGcIdle(heap, callerIsMutator);
    }

    for (uint32_t g = 0; g < HELIX_MAX_GROUPS; g++) {
        atomic_store_explicit(&heap->lastOldGroupDeltaScans[g], 0ULL,
                              memory_order_relaxed);
    }
    atomic_store_explicit(&heap->lastOldGroupDemotedEdges, 0ULL,
                          memory_order_relaxed);
    HelixWorkQueue_Clear(&heap->oldMarkQueue);
    HelixWorkQueue_Clear(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Clear(&heap->oldMarkRawYoungRoots);
    HelixArraySliceQueue_Clear(&heap->oldMarkArraySliceQueue);
    HelixSpanRingPool_Clear(heap->oldSpanRing);
    HelixWorkQueue_Clear(&heap->satbQueue);
    HelixWorkQueue_Clear(&heap->oldWeakRefQueue);
    HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);

    uint32_t preCommitted = HelixHeap_CommittedRegions(heap);
    uint64_t preYoungCount =
        atomic_load_explicit(&heap->youngGcCount, memory_order_acquire);
    atomic_store_explicit(&heap->oldPreclearCursor, 0U, memory_order_release);
    atomic_store_explicit(&heap->oldPreclearLimit, preCommitted,
                          memory_order_release);
    uint32_t preclearYields = 0U;
    while (atomic_load_explicit(&heap->oldPreclearCursor,
                                memory_order_acquire) < (size_t)preCommitted) {
        atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                              memory_order_release);
        atomic_store_explicit(&heap->oldMarkPreemptible, true,
                              memory_order_seq_cst);
        if (atomic_load_explicit(&heap->youngGcActive, memory_order_seq_cst) ||
            atomic_load_explicit(&heap->bgRequestYoung, memory_order_seq_cst)) {
            atomic_store_explicit(&heap->oldMarkPreemptible, false,
                                  memory_order_seq_cst);
            atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                                  memory_order_release);
            if (atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire)) {
                helix_waitYoungGcIdle(heap, callerIsMutator);
            } else if (atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                                memory_order_acq_rel) &&
                       !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                uint32_t pComm = HelixHeap_CommittedRegions(heap);
                uint32_t pYoung = atomic_load_explicit(&heap->youngRegionCount,
                                                       memory_order_acquire);
                uint32_t pFree = atomic_load_explicit(&heap->freeRegionCount,
                                                      memory_order_acquire);
                if (!HelixCollector_IsSparseSurvivorPingPong(heap, pComm,
                                                             pYoung, pFree) &&
                    !HelixCollector_ShouldSuppressProactiveTinyYoung(
                        heap, pComm, pYoung, pFree)) {
                    HelixCollector_CollectYoung(heap, callerIsMutator);
                }
            }
            if (++preclearYields >= 4U) {
                break;
            }
            continue;
        }
        size_t cur = atomic_load_explicit(&heap->oldPreclearCursor,
                                          memory_order_acquire);
        size_t rem =
            cur < (size_t)preCommitted ? ((size_t)preCommitted - cur) : 0U;
        if (rem > 0U) {
            bool swPre = helix_enterUnmanagedForGcWork(callerIsMutator);
            HelixHeap_RunParallelTaskResumable(heap,
                                               HELIX_TASK_OLD_PRECLEAR_METADATA,
                                               preCommitted, rem, false);
            helix_leaveUnmanagedForGcWork(swPre);
        }
        atomic_store_explicit(&heap->oldMarkPreemptible, false,
                              memory_order_seq_cst);
        bool preempted =
            atomic_exchange_explicit(&heap->oldMarkPreemptRequested, false,
                                     memory_order_acq_rel) ||
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
            atomic_load_explicit(&heap->bgRequestYoung, memory_order_acquire);
        if (preempted &&
            atomic_load_explicit(&heap->oldPreclearCursor,
                                 memory_order_acquire) < (size_t)preCommitted) {
            if (atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire)) {
                helix_waitYoungGcIdle(heap, callerIsMutator);
            } else if (atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                                memory_order_acq_rel) &&
                       !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                uint32_t pComm = HelixHeap_CommittedRegions(heap);
                uint32_t pYoung = atomic_load_explicit(&heap->youngRegionCount,
                                                       memory_order_acquire);
                uint32_t pFree = atomic_load_explicit(&heap->freeRegionCount,
                                                      memory_order_acquire);
                if (!HelixCollector_IsSparseSurvivorPingPong(heap, pComm,
                                                             pYoung, pFree) &&
                    !HelixCollector_ShouldSuppressProactiveTinyYoung(
                        heap, pComm, pYoung, pFree)) {
                    HelixCollector_CollectYoung(heap, callerIsMutator);
                }
            }
            if (++preclearYields >= 4U) {
                break;
            }
        }
    }
    atomic_store_explicit(&heap->oldMarkPreemptible, false,
                          memory_order_seq_cst);
    atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                          memory_order_release);

    const bool switchedDeferred =
        helix_enterUnmanagedForGcWork(callerIsMutator);
    HelixDeferredRoots_Prepare(heap);
    helix_leaveUnmanagedForGcWork(switchedDeferred);

    // Block new Young GCs and wait for any active Young GC to finish so no
    // Young worker holds a pre-TAMS PLAB before snapshotting TAMS.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerIsMutator);

    // Outside STW (with Young GCs now blocked), finish any bounded-yield
    // pre-clear tail in parallel, clear any heap-growth delta beyond
    // `preCommitted`, and materialize any Young region tenured in-place during
    // a co-running Young GC while Pre-Clear ran.
    bool switchedPostPre = helix_enterUnmanagedForGcWork(callerIsMutator);
    size_t preclearDone =
        atomic_load_explicit(&heap->oldPreclearCursor, memory_order_acquire);
    if (UNLIKELY(preclearDone < (size_t)preCommitted)) {
        HelixHeap_RunParallelTaskResumable(
            heap, HELIX_TASK_OLD_PRECLEAR_METADATA, preCommitted,
            (size_t)preCommitted - preclearDone, false);
    }
    atomic_store_explicit(&heap->oldPreclearLimit, 0U, memory_order_release);
    uint32_t postPreCommitted = HelixHeap_CommittedRegions(heap);
    if (UNLIKELY(postPreCommitted > preCommitted)) {
        helix_clearOldMetadataRegionRange(heap, preCommitted, postPreCommitted);
        preCommitted = postPreCommitted;
    } else if (UNLIKELY(postPreCommitted < preCommitted)) {
        preCommitted = postPreCommitted;
    }
    if (UNLIKELY(atomic_load_explicit(&heap->youngGcCount,
                                      memory_order_acquire) != preYoungCount)) {
        for (uint32_t i = 0U; i < preCommitted; i++) {
            HelixRegion *r = &heap->regions[i];
            if (atomic_load_explicit(&r->state, memory_order_acquire) ==
                    HELIX_REGION_OLD &&
                atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                    HELIX_BM_FULL) {
                HelixHeap_EnsureRegionBitmapMaterialized(heap, i);
            }
        }
    }
    size_t preGranules =
        ((size_t)preCommitted)
        << (heap->regionShift - HELIX_BITMAP_GRANULARITY_SHIFT);
    size_t preCards = ((size_t)preCommitted)
                      << (heap->regionShift - HELIX_CARD_SHIFT);
    size_t preSpans = ((size_t)preCommitted)
                      << (heap->regionShift - HELIX_SPAN_SHIFT);
    helix_leaveUnmanagedForGcWork(switchedPostPre);

    // =========================================================================
    // Phase 1: Concurrent SATB Marking + CRDT Piggyback
    // =========================================================================
    uint64_t diagThreshOld = HelixSynchronizer_DiagSlowStwNs();
    bool dbgOld =
        (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG) || (diagThreshOld > 0ULL);
    helix_stopToScanStacks(heap, callerIsMutator);
    // Atomic STW recheck with all mutators paused: closes any TOCTOU window
    // where a mutator gap hit flipped `recycledGapMisses` 4 -> 0 before STW.
    if (UNLIKELY(
            (!callerIsMutator ||
             atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
                 expectedFullGcCount) &&
            HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        HelixSynchronizer_Release(callerIsMutator);
        HelixDeferredRoots_Release(heap);
        atomic_store_explicit(&heap->youngGcBlocked, false,
                              memory_order_release);
        mutex_unlock(&heap->gcCycleLock);
        HelixHeap_NotifyGcProgress(heap);
        return false;
    }
    uint64_t imT0 = dbgOld ? Time_current_nanos() : 0ULL;
    MemoryPools_beforeCollection();
    uint64_t preMarkExtBytes =
        atomic_load_explicit(&heap->externalMemoryBytes, memory_order_acquire);
    uint64_t preMarkRelEpoch = atomic_load_explicit(
        &heap->externalMemoryReleaseEpoch, memory_order_acquire);

    // Retire mutator TLABs before snapshotting TAMS so every post-Init-Mark
    // allocation lands at addr >= TAMS (allocate-black invariant), and clear
    // shared Old To-Space so post-TAMS promotions do not dirty pre-TAMS sparse
    // Old candidates.
    HelixMutatorThreads_ForEach(t) {
        HelixMutatorThread_RetireBuffersEx(t, false);
    }
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);
    HelixActivePool_ResetSlots(&heap->activeRawPtrPool);
    HelixActivePool_ResetSlots(&heap->activeOldCopyPool);
    HelixActivePool_ResetSlots(&heap->activeOldLeafCopyPool);
    HelixMediumPool_Reset(&heap->activeMediumPool);
    HelixMediumPool_Reset(&heap->activeMediumLeafPool);
    HelixHeap_TenureAllYoungEagerLeafSTW(heap);
    HelixHeap_ClearRecycledGaps(heap);
    // Keep activePinnedPool slots intact across Old Mark if they still hold
    // permanent pins so subsequent BlobArray allocations continue packing into
    // the same pinned regions instead of pinning new regions every Old GC.
    HelixActivePool_PruneUnpinnedSlotsSTW(&heap->activePinnedPool, heap,
                                          HelixHeap_CommittedRegions(heap));
    uint64_t imT1 = dbgOld ? Time_current_nanos() : 0ULL;

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    size_t committedCards = HelixHeap_CommittedCards(heap);
    size_t committedGranules = HelixHeap_CommittedGranules(heap);
    size_t committedSpans = HelixHeap_CommittedSpans(heap);

    // Clear only any newly grown delta if the heap expanded before STW.
    if (UNLIKELY(committedGranules > preGranules)) {
        HelixBitmap_ClearAlignedRange(&heap->liveBitmap, preGranules,
                                      committedGranules);
        HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, preGranules,
                                      committedGranules);
    }
    if (UNLIKELY(committedSpans > preSpans)) {
#if defined(HELIX_SIMD_TSAN)
        for (size_t s = preSpans; s < committedSpans; s++) {
            if (atomic_load_explicit(&heap->spanQueueState[s],
                                     memory_order_relaxed) != 0U) {
                atomic_store_explicit(&heap->spanQueueState[s], 0U,
                                      memory_order_relaxed);
            }
        }
#else
        HelixSimd_ClearIfDirtyRange((void *)(heap->spanQueueState + preSpans),
                                    (committedSpans - preSpans) *
                                        sizeof(*heap->spanQueueState));
#endif
    }
    if (UNLIKELY(committedCards > preCards)) {
        size_t deltaCardsLen = committedCards - preCards;
        HelixCRDT_ClearCardRange(&heap->crdt, preCards, committedCards);
#if defined(HELIX_SIMD_TSAN)
        for (size_t c = preCards; c < committedCards; c++) {
            if (atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                    memory_order_relaxed) != 0U) {
                atomic_store_explicit(
                    (_Atomic(uint8_t) *)&heap->oldDeltaCards[c], 0,
                    memory_order_relaxed);
            }
        }
#else
        HelixSimd_ClearIfDirtyRange(heap->oldDeltaCards + preCards,
                                    deltaCardsLen);
#endif
        HelixSimd_ClearIfDirtyRange(heap->oldGroupDeltaSnap + preCards,
                                    deltaCardsLen);
        if (heap->oldDeltaBundle.words != NULL) {
            size_t preB = (preCards + 63U) >> 6;
            size_t commB = (committedCards + 63U) >> 6;
            for (size_t b = preB; b < commB; b++) {
                HelixBitmap_ClearBitAtomic(&heap->oldDeltaBundle, b);
                HelixBitmap_ClearBitAtomic(&heap->oldGroupDeltaBundleSnap, b);
            }
        }
        HelixSimd_ClearIfDirtyRange(heap->oldGroupDrainCards + preCards,
                                    deltaCardsLen);
        HelixSimd_ClearIfDirtyRange(heap->oldGroupCardSnapshot + preCards,
                                    deltaCardsLen);
    }

    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        if (UNLIKELY(
                i >= preCommitted &&
                atomic_load_explicit(&r->state, memory_order_relaxed) ==
                    HELIX_REGION_OLD &&
                atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                    HELIX_BM_FULL)) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, i);
        }
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        atomic_store_explicit(&r->tams, top, memory_order_release);
        atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_LEAF_HIT);
    }
    uint64_t imT2 = dbgOld ? Time_current_nanos() : 0ULL;

    // Capture specialObjects (including suspended virtual-thread
    // SuspendedStacks & BlobArrays) in the t=0 Yuasa SATB snapshot so a
    // dormant virtual thread unparked during Old Phase 1 Mark cannot hide
    // pre-TAMS Old references when `delimcc_oneshot` clears `fields[0] = NULL`
    // without a SATB barrier. Unchanged dormant VT stacks are then O(1)
    // zero-byte stamped in Final-Mark STW.
    HelixVerify_CheckmarkRecordInitRootsSTW(heap);
    HelixRoots_ScanOldMarkRootsSTW(
        heap, /*pinRegions=*/false,
        /*scanSpecials=*/true, HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG, false);
    HelixStableRef_MarkRootsSTW(heap);
    HelixVerify_CheckmarkFilterPostInitRootsSTW(heap);
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_StartHealingSTW(HELIX_WM_MARK_OLD);
#endif

    atomic_store_explicit(&heap->crdtOverflowCards, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->oldGcActive, true, memory_order_release);
    atomic_store_explicit(&heap->oldMarkingActive, true, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
        memory_order_release);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_OLD_MARK,
                          memory_order_release);
    uint64_t imT3 = dbgOld ? Time_current_nanos() : 0ULL;
    HelixSynchronizer_Release(callerIsMutator);
    if (UNLIKELY(dbgOld &&
                 (imT3 - imT0) >=
                     (diagThreshOld > 0ULL ? diagThreshOld : 500000ULL))) {
        if (diagThreshOld > 0ULL) {
            fprintf(stderr,
                    "[HELIX_DIAG_IM] total=%.3fms retire=%.3fms regions=%.3fms "
                    "roots=%.3fms committed=%u\n",
                    (double)(imT3 - imT0) / 1e6, (double)(imT1 - imT0) / 1e6,
                    (double)(imT2 - imT1) / 1e6, (double)(imT3 - imT2) / 1e6,
                    committed);
        } else {
            GC_LOG_DEBUG("Helix Init-Old-Mark STW slow (%.3fms): retire=%.3fms "
                         "regions=%.3fms roots=%.3fms committed=%u",
                         (double)(imT3 - imT0) / 1e6,
                         (double)(imT1 - imT0) / 1e6,
                         (double)(imT2 - imT1) / 1e6,
                         (double)(imT3 - imT2) / 1e6, committed);
        }
    }

    uint64_t markTraceSid =
        UNLIKELY(HelixTrace_IsRecording()) ? HelixTrace_NextId() : 0ULL;
    if (UNLIKELY(markTraceSid != 0ULL)) {
        HelixTrace_ConcBegin(HELIX_TRACE_CONC_OLD_MARK, markTraceSid);
    }

#if defined(HELIX_WM_SUPPORTED)
    HelixWm_FinishPending(heap);
#endif
    // Resolve deferred unmaterialized Young root words in parallel outside STW
    // while `youngGcBlocked == true` keeps pre-TAMS Young regions fixed.
    if (!HelixWorkQueue_IsEmpty(&heap->oldMarkRawYoungRoots)) {
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS, 1,
                                  false);
    }

    // Concurrent multi-threaded marking with CRDT piggyback. Allow Young GC to
    // co-run throughout Phase 1 AND yield the worker pool cleanly on Young GC
    // requests (`oldMarkPreemptible`) so co-running Young GCs run full-core
    // parallel instead of falling back single-threaded while OldMark holds
    // `taskDispatchLock`.
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);

    uint64_t phase1MarkActiveNs = 0ULL;
    for (;;) {
        // Dekker handshake: clear any stale request, publish preemptibility
        // (`seq_cst`), then check `youngGcActive` / `bgRequestYoung`
        // (`seq_cst`) BEFORE dispatching `OLD_MARK`. Pairs with Young GC
        // setting `youngGcActive = true (seq_cst)` (or `RequestAsyncGC` setting
        // `bgRequestYoung = true (seq_cst)`) before checking
        // `oldMarkPreemptible (seq_cst)`.
        atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                              memory_order_release);
        atomic_store_explicit(&heap->oldMarkPreemptible, true,
                              memory_order_seq_cst);
        if (atomic_load_explicit(&heap->youngGcActive, memory_order_seq_cst) ||
            atomic_load_explicit(&heap->bgRequestYoung, memory_order_seq_cst)) {
            atomic_store_explicit(&heap->oldMarkPreemptible, false,
                                  memory_order_seq_cst);
            atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                                  memory_order_release);
            if (atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire)) {
                helix_waitYoungGcIdle(heap, callerIsMutator);
            } else if (atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                                memory_order_acq_rel) &&
                       !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                uint32_t mComm = HelixHeap_CommittedRegions(heap);
                uint32_t mYoung = atomic_load_explicit(&heap->youngRegionCount,
                                                       memory_order_acquire);
                uint32_t mFree = atomic_load_explicit(&heap->freeRegionCount,
                                                      memory_order_acquire);
                if (!HelixCollector_IsSparseSurvivorPingPong(heap, mComm,
                                                             mYoung, mFree) &&
                    !HelixCollector_ShouldSuppressProactiveTinyYoung(
                        heap, mComm, mYoung, mFree)) {
                    HelixCollector_CollectYoung(heap, callerIsMutator);
                }
            }
            continue;
        }

        if (callerIsMutator) {
            HelixMutatorThread_PreFlushBeforeUnmanaged(currentMutatorThread);
            HelixMutatorThread_SwitchState(currentMutatorThread,
                                           GC_MutatorThreadState_Unmanaged);
        }
        HelixAssist_OpenOldMark(heap);
        uint64_t markSliceT0 = Time_current_nanos();
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
        uint64_t markSliceT1 = Time_current_nanos();
        if (markSliceT1 > markSliceT0) {
            phase1MarkActiveNs += (markSliceT1 - markSliceT0);
        }
        HelixAssist_CloseOldMark(heap);
        if (callerIsMutator) {
            HelixMutatorThread_Admit(currentMutatorThread);
        }

        // Disarm preemptibility immediately after the slice returns so neither
        // `CollectYoung` nor `tryLockDispatchForYoung` can arm a stale request
        // across the wait/collection boundary.
        atomic_store_explicit(&heap->oldMarkPreemptible, false,
                              memory_order_seq_cst);
        bool preempted =
            atomic_exchange_explicit(&heap->oldMarkPreemptRequested, false,
                                     memory_order_acq_rel) ||
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
            atomic_load_explicit(&heap->bgRequestYoung, memory_order_acquire);
        if (preempted) {
            if (atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire)) {
                helix_waitYoungGcIdle(heap, callerIsMutator);
            } else if (atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                                memory_order_acq_rel) &&
                       !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                uint32_t mComm = HelixHeap_CommittedRegions(heap);
                uint32_t mYoung = atomic_load_explicit(&heap->youngRegionCount,
                                                       memory_order_acquire);
                uint32_t mFree = atomic_load_explicit(&heap->freeRegionCount,
                                                      memory_order_acquire);
                if (!HelixCollector_IsSparseSurvivorPingPong(heap, mComm,
                                                             mYoung, mFree) &&
                    !HelixCollector_ShouldSuppressProactiveTinyYoung(
                        heap, mComm, mYoung, mFree)) {
                    HelixCollector_CollectYoung(heap, callerIsMutator);
                }
            }
            continue;
        }
        if (HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) &&
            HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) &&
            HelixSpanRingPool_IsEmpty(heap->oldSpanRing) &&
            HelixArraySliceQueue_IsEmpty(&heap->oldMarkArraySliceQueue) &&
            HelixWorkQueue_IsEmpty(&heap->satbQueue)) {
            break;
        }
    }
    atomic_store_explicit(&heap->oldMarkPreemptible, false,
                          memory_order_seq_cst);
    atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                          memory_order_release);
    atomic_store_explicit(&heap->oldPreclearLimit, 0U, memory_order_release);

    // Block new Young GCs and wait for any co-running Young GC to finish
    // before Final-Mark STW; drain any promoted / Young->Old references
    // discovered during the co-running Young GC concurrently before STW.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerIsMutator);
    if (!HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) ||
        !HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) ||
        !HelixSpanRingPool_IsEmpty(heap->oldSpanRing) ||
        !HelixArraySliceQueue_IsEmpty(&heap->oldMarkArraySliceQueue) ||
        !HelixWorkQueue_IsEmpty(&heap->satbQueue)) {
        bool swDrain = helix_enterUnmanagedForGcWork(callerIsMutator);
        uint64_t markDrainT0 = Time_current_nanos();
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
        uint64_t markDrainT1 = Time_current_nanos();
        if (markDrainT1 > markDrainT0) {
            phase1MarkActiveNs += (markDrainT1 - markDrainT0);
        }
        helix_leaveUnmanagedForGcWork(swDrain);
    }

    // Short STW Final-Mark preceded by Wave K3 ragged-safepoint SATB soft
    // handshake: flushes mutator-local SATB buffers without global STW /
    // mprotect TLB shootdowns in the steady state. Only if a compute-bound
    // mutator retains unflushed SATB entries beyond the bounded soft-wait
    // budget do we fall back to at most 1 pre-drain STW before Final-Mark STW.
    uint64_t fmT0 = 0ULL;
    if (!helix_runRaggedSatbPreDrain(heap, callerIsMutator)) {
        if (UNLIKELY(markTraceSid != 0ULL)) {
            HelixTrace_ConcEnd(HELIX_TRACE_CONC_OLD_MARK, markTraceSid);
            markTraceSid = 0ULL;
        }
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        fmT0 = dbgOld ? Time_current_nanos() : 0ULL;
        HelixBarrier_FlushAllMutatorSatb(heap);
        if (!helix_oldMarkQueuesNonEmpty(heap)) {
            goto final_mark_in_stw;
        }
        HelixSynchronizer_Release(callerIsMutator);
        bool swFallback = helix_enterUnmanagedForGcWork(callerIsMutator);
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
        helix_leaveUnmanagedForGcWork(swFallback);
    }
    if (UNLIKELY(markTraceSid != 0ULL)) {
        HelixTrace_ConcEnd(HELIX_TRACE_CONC_OLD_MARK, markTraceSid);
    }
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    fmT0 = dbgOld ? Time_current_nanos() : 0ULL;
    HelixBarrier_FlushAllMutatorSatb(heap);
final_mark_in_stw:;
    size_t diagFinalMarkUnits = 0U;
    uint32_t diagFinalMarkWorkers = 0U;
    {
        size_t qOld = HelixWorkQueue_ChunkCount(&heap->oldMarkQueue);
        size_t qYoung = HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue);
        size_t qSatb = HelixWorkQueue_ChunkCount(&heap->satbQueue);
        size_t fmQueueChunks = qOld + qYoung + qSatb;
        size_t fmSpans = HelixSpanRingPool_EstimateWorkUnits(heap->oldSpanRing);
        size_t fmSlices =
            HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue);
        bool fmHas32 =
            (fmQueueChunks >= 2U) ||
            (qOld == 1U &&
             HelixWorkQueue_CountAtLeast(&heap->oldMarkQueue, 32U)) ||
            (qYoung == 1U &&
             HelixWorkQueue_CountAtLeast(&heap->oldMarkYoungQueue, 32U)) ||
            (qSatb == 1U && HelixWorkQueue_CountAtLeast(&heap->satbQueue, 32U));
        size_t finalMarkUnits = HelixPolicy_ComputeStwMarkWorkUnits(
            fmQueueChunks, fmHas32, fmSpans, fmSlices);
        diagFinalMarkUnits = finalMarkUnits;
        if (finalMarkUnits > 1U &&
            atomic_load_explicit(&heap->totalWorkerCount,
                                 memory_order_acquire) > 0) {
            heap->stwFinalMarkAllowTracer = false;
            heap->stwFinalMarkRecordCrdt = true;
            atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                                  memory_order_release);
            HelixChunkDequePool_ResetMetadata(heap->oldMarkDeque);
            HelixSpanRingPool_ResetDomains(heap->oldSpanRing);
            HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_FINAL_MARK,
                                         finalMarkUnits, finalMarkUnits >= 4U);
            diagFinalMarkWorkers = (uint32_t)atomic_load_explicit(
                &heap->lastStwRootWorkers, memory_order_acquire);
        } else if (finalMarkUnits > 0U) {
            helix_workerOldMark(heap, HELIX_WORKER_ID_FALLBACK, true,
                                /*allowObjectTracer=*/false,
                                /*pinConservative=*/false,
                                /*isConcurrent=*/false,
                                /*isParallel=*/false);
            diagFinalMarkWorkers = 1U;
        }
    }
    uint64_t fmT1 = dbgOld ? Time_current_nanos() : 0ULL;

    GCHooks_markStarted();
    heap->stwFinalMarkAllowTracer = true;
    helix_traceLiveVirtualThreadStacksSTW(heap, true);
    heap->stwFinalMarkAllowTracer = false;
    HelixVerify_CheckmarkFinalMarkSTW(heap);
    HelixDeferredRoots_DisarmSTW(heap);
    GCHooks_markCompleted();
    uint64_t fmT2 = dbgOld ? Time_current_nanos() : 0ULL;

    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_release);
    atomic_store_explicit(&heap->oldMarkingActive, false, memory_order_release);
    // Flip `oldReclaimedEver` unconditionally alongside `oldLiveBitmapValid`:
    // once `filterLiveOld` can skip dead pre-TAMS Old objects during Young GC,
    // their stale Young slots may later point into recycled Young regions if
    // `oldLiveBitmapValid` is subsequently cleared at the next Old GC.
    atomic_store_explicit(&heap->oldReclaimedEver, true, memory_order_release);
    atomic_store_explicit(&heap->oldLiveBitmapValid, true,
                          memory_order_release);
    HelixVerify_PrintRttiHistogramSTW(heap, "Final-Mark");

    helix_processOldWeakSlotsAndSpecialsSTW(heap);

    uint64_t fmT3 = 0ULL;
    bool concurrentOldWeak =
        HelixWorkQueue_CountAtLeast(&heap->oldWeakRefQueue, 64U);
    if (!concurrentOldWeak) {
        // Fast path (< 64 WeakRefs total across all worker chunks): drain
        // inline in Final-Mark STW with zero extra safepoint overhead.
        helix_workerOldWeakProc(heap);
        fmT3 = dbgOld ? Time_current_nanos() : 0ULL;
    } else {
        // Concurrent Old WeakReference processing: arm
        // HELIX_WEAK_PROC_OLD BEFORE releasing Final-Mark STW and hold
        // youngGcBlocked=true + defer empty region reclamation so no region
        // holding dying referents is recycled before parallel weak-proc ends.
        atomic_fetch_or_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            HELIX_WEAK_PROC_OLD, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        fmT3 = dbgOld ? Time_current_nanos() : 0ULL;
        HelixSynchronizer_Release(callerIsMutator);
        if (UNLIKELY(dbgOld &&
                     (fmT3 - fmT0) >=
                         (diagThreshOld > 0ULL ? diagThreshOld : 500000ULL))) {
            if (diagThreshOld > 0ULL) {
                fprintf(
                    stderr,
                    "[HELIX_DIAG_FM] total=%.3fms satb=%.3fms vt=%.3fms "
                    "weak=%.3fms regions=0.000ms defer=0.000ms "
                    "fmUnits=%zu fmW=%u defCount=0 empty=0 committed=%u\n",
                    (double)(fmT3 - fmT0) / 1e6, (double)(fmT1 - fmT0) / 1e6,
                    (double)(fmT2 - fmT1) / 1e6, (double)(fmT3 - fmT2) / 1e6,
                    diagFinalMarkUnits, diagFinalMarkWorkers, committed);
            }
        }

        uint64_t weakTraceSid =
            UNLIKELY(HelixTrace_IsRecording()) ? HelixTrace_NextId() : 0ULL;
        if (UNLIKELY(weakTraceSid != 0ULL)) {
            HelixTrace_ConcBegin(HELIX_TRACE_CONC_WEAK_REF, weakTraceSid);
        }
        bool swOldWeak = helix_enterUnmanagedForGcWork(callerIsMutator);
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_WEAK_PROC, 1, false);
        helix_leaveUnmanagedForGcWork(swOldWeak);
        if (UNLIKELY(weakTraceSid != 0ULL)) {
            HelixTrace_ConcEnd(HELIX_TRACE_CONC_WEAK_REF, weakTraceSid);
        }

        // Tiny Post-Old-Weak STW: disarm HELIX_WEAK_PROC_OLD before reclaiming
        // dead Humongous and empty Old regions.
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        fmT0 = dbgOld ? Time_current_nanos() : 0ULL;
        fmT1 = fmT0;
        fmT2 = fmT0;
        fmT3 = fmT0;
        diagFinalMarkUnits = 0U;
        diagFinalMarkWorkers = 0U;
        atomic_fetch_and_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            (uint8_t)~HELIX_WEAK_PROC_OLD, memory_order_release);
    }

    // Fused Final-Mark STW region pass: recomputes permanent pins and
    // classifies dead Humongous, empty Old, and empty 4x Medium Super-Regions
    // using Roofline-calibrated worker sizing (`ComputeFinalMarkRegionUnits`),
    // then defers the entire empty batch under a single `regionLock`
    // acquisition via `HelixHeap_DeferFreeOldBatchSTW`.
    _Static_assert(
        ((1U << (HELIX_MIN_REGION_SHIFT - HELIX_BITMAP_GRANULARITY_SHIFT)) %
         64U) == 0U,
        "Disjoint regions must occupy disjoint 64-bit pinBitmap/liveBitmap "
        "words for lock-free parallel Final-Mark pin recomputation");
    committed = HelixHeap_CommittedRegions(heap);
    uint32_t pinnedHint = atomic_load_explicit(
        &heap->lastFinalMarkPinnedRegions, memory_order_acquire);
    if (pinnedHint == 0U) {
        for (uint32_t s = 0U; s < HELIX_ACTIVE_REGION_STRIPES; s++) {
            if (atomic_load_explicit(&heap->activePinnedPool.slots[s],
                                     memory_order_acquire) != UINT32_MAX) {
                pinnedHint++;
            }
        }
    }
    uint32_t fmRegionUnits =
        HelixPolicy_ComputeFinalMarkRegionUnits(committed, pinnedHint);
    HelixStwFinalMarkRegionsState fmState;
    fmState.committed = committed;
    atomic_init(&fmState.cursor, 0U);
    atomic_init(&fmState.reclaimCount, 0U);
    atomic_init(&fmState.emptyReclaimed, 0U);
    atomic_init(&fmState.leafHitRegions, 0U);
    atomic_init(&fmState.pinnedRegions, 0U);
    atomic_init(&fmState.uncheckedPermPinRegions, 0U);
    atomic_store_explicit(&heap->stwRescueState, (void *)&fmState,
                          memory_order_release);
    if (fmRegionUnits > 1U && atomic_load_explicit(&heap->totalWorkerCount,
                                                   memory_order_acquire) > 0) {
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_FINAL_MARK_REGIONS,
                                     (size_t)fmRegionUnits, true);
    } else {
        helix_workerStwFinalMarkRegions(heap, HELIX_WORKER_ID_FALLBACK);
    }
    atomic_store_explicit(&heap->stwRescueState, NULL, memory_order_release);
    atomic_store_explicit(&heap->lastFinalMarkPinnedRegions,
                          (uint32_t)atomic_load_explicit(&fmState.pinnedRegions,
                                                         memory_order_acquire),
                          memory_order_release);
    // Preserve exact count of OLD regions holding unchecked post-TAMS
    // allocate-black permanent pins so concurrent pin churn during Old Mark is
    // not silently dropped before the next Old Mark can recompute them.
    atomic_store_explicit(
        &heap->permPinOldNewSinceMajorGc,
        (uint32_t)atomic_load_explicit(&fmState.uncheckedPermPinRegions,
                                       memory_order_acquire),
        memory_order_release);
    uint64_t fmT4 = dbgOld ? Time_current_nanos() : 0ULL;
    uint32_t deferredFinalReclaim =
        atomic_load_explicit(&fmState.reclaimCount, memory_order_acquire);
    uint32_t emptyReclaimed =
        atomic_load_explicit(&fmState.emptyReclaimed, memory_order_acquire);
    if (deferredFinalReclaim > 0U) {
        HelixHeap_DeferFreeOldBatchSTW(heap, heap->oldReclaimIds,
                                       deferredFinalReclaim);
    }
    // Reset activePinnedPool slots strictly inside Final-Mark STW if they no
    // longer hold permanent pins (preserving any pinned regions excluded from
    // Phase 2 grouping, and preventing concurrent mutator CAS clobbering after
    // STW).
    HelixActivePool_PruneUnpinnedSlotsSTW(&heap->activePinnedPool, heap,
                                          committed);
    HelixVerify_MaybeExplainConfiguredRegionSTW(heap, "Old-FinalMark");
    uint64_t fmT5 = dbgOld ? Time_current_nanos() : 0ULL;
    HelixSynchronizer_Release(callerIsMutator);
    if (UNLIKELY(dbgOld &&
                 (fmT5 - fmT0) >=
                     (diagThreshOld > 0ULL ? diagThreshOld : 500000ULL))) {
        if (diagThreshOld > 0ULL) {
            fprintf(stderr,
                    "[HELIX_DIAG_FM] total=%.3fms satb=%.3fms vt=%.3fms "
                    "weak=%.3fms regions=%.3fms defer=%.3fms fmUnits=%zu "
                    "fmW=%u defCount=%u empty=%u committed=%u\n",
                    (double)(fmT5 - fmT0) / 1e6, (double)(fmT1 - fmT0) / 1e6,
                    (double)(fmT2 - fmT1) / 1e6, (double)(fmT3 - fmT2) / 1e6,
                    (double)(fmT4 - fmT3) / 1e6, (double)(fmT5 - fmT4) / 1e6,
                    diagFinalMarkUnits, diagFinalMarkWorkers,
                    deferredFinalReclaim, emptyReclaimed, committed);
        } else {
            GC_LOG_DEBUG(
                "Helix Final-Mark STW slow (%.3fms): satb=%.3fms vt=%.3fms "
                "weak=%.3fms regions=%.3fms defer=%.3fms fmUnits=%zu "
                "defCount=%u empty=%u committed=%u",
                (double)(fmT5 - fmT0) / 1e6, (double)(fmT1 - fmT0) / 1e6,
                (double)(fmT2 - fmT1) / 1e6, (double)(fmT3 - fmT2) / 1e6,
                (double)(fmT4 - fmT3) / 1e6, (double)(fmT5 - fmT4) / 1e6,
                diagFinalMarkUnits, deferredFinalReclaim, emptyReclaimed,
                committed);
        }
    }
    bool swPostMark = helix_enterUnmanagedForGcWork(callerIsMutator);
    HelixHeap_RebuildSpecialHashIfNeeded(heap);
    if (deferredFinalReclaim > 0U) {
        HelixHeap_FinishDeferredReclaim(heap, heap->oldReclaimIds,
                                        deferredFinalReclaim, true);
        HelixHeap_RefillEmergencyReserve(heap);
    }
    // Prune dead pre-TAMS `allocBitmap` bits across `HELIX_BM_FULL` and
    // surviving pre-TAMS Young/Survivor regions (before unblocking Young GCs)
    // and populate exact `r->liveBytes` for zero-deref marked `OLD_LEAF`
    // regions concurrently outside STW right before Phase 2 Grouping.
    if (committed > 0U) {
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES,
                                  committed, false);
    }
    helix_leaveUnmanagedForGcWork(swPostMark);
    // Allow Young GC to co-run during Phase 2, Phase 3, and between Phase 4
    // Group evacuations.
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);
    if (emptyReclaimed > 0) {
        HelixHeap_NotifyGcProgress(heap);
    }
    const bool switchedRelease = helix_enterUnmanagedForGcWork(callerIsMutator);
    HelixDeferredRoots_Release(heap);
    helix_leaveUnmanagedForGcWork(switchedRelease);
    helix_servicePendingYoungDuringOld(heap, callerIsMutator);

    // =========================================================================
    // Phase 2: Simulation-based Hand-over-Hand Grouping
    // =========================================================================
    // Preserve actively-filling post-TAMS Old / Old-Leaf copy regions
    // (allocated after Init-Mark with 0% pre-TAMS garbage) across Phase 2 so
    // promotions and Phase 4 copies pack densely instead of abandoning
    // 15%-full Old regions; defensively clear any slot selected into a group.
    enum {
        HELIX_ACTIVE_COPY_IDS_CAP =
            HELIX_ACTIVE_REGION_STRIPES * 3U + HELIX_MEDIUM_POOL_SLOTS * 2U,
        HELIX_EXTRA_COPY_IDS_CAP =
            HELIX_ACTIVE_REGION_STRIPES + HELIX_MEDIUM_POOL_SLOTS * 2U
    };
    _Static_assert(
        HELIX_ACTIVE_COPY_IDS_CAP >=
            HELIX_ACTIVE_REGION_STRIPES * 2U + HELIX_EXTRA_COPY_IDS_CAP,
        "activeCopyIds must hold all copy, pinned, and medium heads");
    uint32_t activeCopyIds[HELIX_ACTIVE_COPY_IDS_CAP];
    uint32_t activeCopyCount = 0U;
    for (uint32_t s = 0U; s < HELIX_ACTIVE_REGION_STRIPES; s++) {
        uint32_t rid = atomic_load_explicit(&heap->activeOldCopyPool.slots[s],
                                            memory_order_acquire);
        if (rid != UINT32_MAX && activeCopyCount < HELIX_ACTIVE_COPY_IDS_CAP) {
            activeCopyIds[activeCopyCount++] = rid;
        }
        uint32_t leafRid = atomic_load_explicit(
            &heap->activeOldLeafCopyPool.slots[s], memory_order_acquire);
        if (leafRid != UINT32_MAX &&
            activeCopyCount < HELIX_ACTIVE_COPY_IDS_CAP) {
            activeCopyIds[activeCopyCount++] = leafRid;
        }
    }
    {
        uint32_t extraIds[HELIX_EXTRA_COPY_IDS_CAP];
        uint32_t extraCount = 0U;
        for (uint32_t s = 0U; s < HELIX_ACTIVE_REGION_STRIPES; s++) {
            uint32_t pinId = atomic_load_explicit(
                &heap->activePinnedPool.slots[s], memory_order_acquire);
            if (pinId != UINT32_MAX && extraCount < HELIX_EXTRA_COPY_IDS_CAP) {
                extraIds[extraCount++] = pinId;
            }
        }
        extraCount += HelixMediumPool_CollectActiveHeads(
            &heap->activeMediumPool, extraIds + extraCount,
            HELIX_MEDIUM_POOL_SLOTS);
        extraCount += HelixMediumPool_CollectActiveHeads(
            &heap->activeMediumLeafPool, extraIds + extraCount,
            HELIX_MEDIUM_POOL_SLOTS);
        for (uint32_t m = 0U; m < extraCount; m++) {
            uint32_t cid = extraIds[m];
            bool dup = false;
            for (uint32_t ac = 0U; ac < activeCopyCount; ac++) {
                if (activeCopyIds[ac] == cid) {
                    dup = true;
                    break;
                }
            }
            if (!dup && activeCopyCount < HELIX_ACTIVE_COPY_IDS_CAP) {
                activeCopyIds[activeCopyCount++] = cid;
            }
        }
    }
    committed = HelixHeap_CommittedRegions(heap);
    // Sample dirty cards across committed non-leaf Old regions into
    // `oldCardHotSketch` (single-threaded Phase 2 under `gcCycleLock`, TSan
    // race-free via `HelixSimd_SampleDirtyCardsCapped`) so chronically
    // hot-mutating Old regions carry a bounded tie-break penalty in grouping.
    // Pointer-free `OLD_LEAF` regions never contain reference fields so write
    // barriers never dirty their cards; leap directly across FREE/YOUNG/LEAF
    // spans via Fast-Gear `scannableRegionBitmap & ~youngRegionBitmap`. Bound
    // serial DRAM traffic on large (16-128 GiB) heaps by clamping to active
    // `r->top` and capping per-region scans to <= 8 x 64B (512) strided card
    // probes (`<= 256 KiB` regions scan 100% of active cards).
    uint8_t *sampleCardTable = atomic_load_explicit(
        (_Atomic(uint8_t *) *)&heap->cardTable, memory_order_acquire);
    uint8_t *sampleDeltaCards = atomic_load_explicit(
        (_Atomic(uint8_t *) *)&heap->oldDeltaCards, memory_order_acquire);
    if (sampleCardTable != NULL || sampleDeltaCards != NULL) {
        uint32_t cardsPerRegShift = heap->regionShift - HELIX_CARD_SHIFT;
        size_t cardsPerReg = (size_t)1U << cardsPerRegShift;
        size_t committedCards = (size_t)committed << cardsPerRegShift;
        uint32_t sampledVisited = 0U;
        for (uint32_t i =
                 helixFindNextScannableRegion(heap, 0U, committed, true);
             i < committed;
             i = helixFindNextScannableRegion(heap, i + 1U, committed, true)) {
            if ((sampledVisited++ & 31U) == 0U) {
                HelixSynchronizer_YieldIfStopPending();
            }
            HelixRegion *r = &heap->regions[i];
            if (atomic_load_explicit(&r->state, memory_order_acquire) !=
                    HELIX_REGION_OLD ||
                HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
                continue;
            }
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_acquire);
            if (rTop <= rBase) {
                continue;
            }
            size_t rStartCard = (size_t)i << cardsPerRegShift;
            size_t rEndCard = rStartCard + cardsPerReg;
            if (rEndCard > committedCards) {
                rEndCard = committedCards;
            }
            size_t activeCards =
                ((size_t)(rTop - rBase) + HELIX_CARD_SIZE - 1U) >>
                HELIX_CARD_SHIFT;
            if (rStartCard + activeCards < rEndCard) {
                rEndCard = rStartCard + activeCards;
            }
            if (rStartCard >= rEndCard) {
                continue;
            }
            uint32_t hits = 0U;
            size_t spanCards = rEndCard - rStartCard;
            sampleCardTable = atomic_load_explicit(
                (_Atomic(uint8_t *) *)&heap->cardTable, memory_order_acquire);
            sampleDeltaCards =
                atomic_load_explicit((_Atomic(uint8_t *) *)&heap->oldDeltaCards,
                                     memory_order_acquire);
            if (spanCards <= 512U) {
                if (sampleCardTable != NULL) {
                    hits = HelixSimd_SampleDirtyCardsCapped(
                        sampleCardTable, rStartCard, rEndCard, 4U);
                }
                if (hits < 4U && sampleDeltaCards != NULL) {
                    hits += HelixSimd_SampleDirtyCardsCapped(
                        sampleDeltaCards, rStartCard, rEndCard, 4U - hits);
                }
            } else {
                const size_t kProbes = 8U;
                size_t stride = (spanCards - 64U) / (kProbes - 1U);
                for (size_t p = 0U; p < kProbes && hits < 4U; p++) {
                    size_t wStart = rStartCard + p * stride;
                    size_t wEnd = wStart + 64U;
                    if (wEnd > rEndCard) {
                        wEnd = rEndCard;
                    }
                    if (sampleCardTable != NULL) {
                        hits += HelixSimd_SampleDirtyCardsCapped(
                            sampleCardTable, wStart, wEnd, 4U - hits);
                    }
                    if (hits < 4U && sampleDeltaCards != NULL) {
                        hits += HelixSimd_SampleDirtyCardsCapped(
                            sampleDeltaCards, wStart, wEnd, 4U - hits);
                    }
                }
            }
            if (hits > 0U) {
                HelixFreqSketch_Increment(&heap->oldCardHotSketch, i);
                if (hits >= 4U) {
                    HelixFreqSketch_Increment(&heap->oldCardHotSketch, i);
                }
            }
        }
    }
    double curPromoBps = (double)atomic_load_explicit(&heap->promotionRateBps,
                                                      memory_order_relaxed);
    double curEstSec = (double)atomic_load_explicit(&heap->estimatedOldGcNs,
                                                    memory_order_relaxed) /
                       1e9;
    uint32_t freeAtP2 =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t oldRegionsAtP2 =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_acquire);
    uint32_t reserveAtP2 = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t growAtP2 =
        (heap->maxRegions > committed) ? (heap->maxRegions - committed) : 0U;
    uint32_t lowGainStreak = atomic_load_explicit(
        &heap->consecutiveLowGainOldGcs, memory_order_acquire);
    bool isAggressiveStress =
        (atomic_load_explicit(&heap->stressMode, memory_order_relaxed) ==
         (uint8_t)HELIX_STRESS_AGGRESSIVE);
    uint32_t baseLivePm =
        (heap->liveThreshold > 0.0 && heap->liveThreshold < 1.0)
            ? (uint32_t)(heap->liveThreshold * 1000.0 + 0.5)
            : 850U;
    double effLiveThreshold = heap->liveThreshold;
    if (UNLIKELY(isAggressiveStress)) {
        // Aggressive chaos mode: evacuate even 100%-live unpinned Old regions
        // to maximize barrier/relocation coverage.
        effLiveThreshold = 1.01;
    } else {
        // PITFALL: Do NOT defer tight-heap escalation solely to Pass-2
        // (`planDeadBytes < 2 * regionSize`). On tight fixed-cap heaps (e.g.
        // 16M/64M under sustained multi-thread floods), once `lowGainStreak`
        // reaches >= 1, a baseline 85% Pass-1 plan can barely exceed
        // `2 * regionSize` dead bytes while freeing only ~2 regions—far slower
        // than mutator demand—starving free space into Full STW fallback.
        // Escalating Pass-1 immediately on `lowGainStreak >= 1` keeps
        // concurrent hand-over-hand evacuation ahead of allocation (`F=0`).
        uint32_t initPm = HelixPolicy_ComputeEffectiveOldLivePermille(
            baseLivePm, freeAtP2, reserveAtP2, growAtP2, lowGainStreak, false);
        double initThresh = (double)initPm / 1000.0;
        if (initThresh > effLiveThreshold) {
            effLiveThreshold = initThresh;
        }
    }
    HelixGroupingInput gInput = {.regions = heap->regions,
                                 .regionCount = committed,
                                 .regionSize = heap->regionSize,
                                 .freeRegionCount = freeAtP2,
                                 .promotionRateBytesPerSec = curPromoBps,
                                 .estimatedGcTimeSec = curEstSec,
                                 .liveThreshold = effLiveThreshold,
                                 .youngRatio = heap->youngRatio,
                                 .maxGroups = heap->maxGroups,
                                 .activeCopyRegionIds = activeCopyIds,
                                 .activeCopyRegionCount = activeCopyCount,
                                 .hotMutationSketch = &heap->oldCardHotSketch};
    HelixGrouping_ConstructGroups(&gInput, &heap->groupPlan);
    if (!isAggressiveStress && growAtP2 == 0U &&
        (uint64_t)freeAtP2 <= (uint64_t)reserveAtP2 * 2ULL) {
        uint64_t planLiveBytes = 0ULL;
        for (uint32_t g = 0U; g < heap->groupPlan.groupCount; g++) {
            planLiveBytes += (uint64_t)heap->groupPlan.groups[g].totalLiveBytes;
        }
        uint64_t planCapBytes = (uint64_t)heap->groupPlan.totalSelectedRegions *
                                (uint64_t)heap->regionSize;
        uint64_t planDeadBytes = (planCapBytes > planLiveBytes)
                                     ? (planCapBytes - planLiveBytes)
                                     : 0ULL;
        bool baseYieldLow =
            (planDeadBytes < ((uint64_t)heap->regionSize * 2ULL));
        uint32_t escPm = HelixPolicy_ComputeEffectiveOldLivePermille(
            baseLivePm, freeAtP2, reserveAtP2, growAtP2, lowGainStreak,
            baseYieldLow);
        double escThresh = (double)escPm / 1000.0;
        if (baseYieldLow && escThresh > gInput.liveThreshold + 1e-6) {
            // PITFALL 1: Always clear Pass-1 `groupId` assignments before
            // rebuilding the escalated plan; otherwise regions dropped by
            // Pass-2 retain stale `groupId >= 0`.
            for (uint32_t g = 0U; g < heap->groupPlan.groupCount; g++) {
                const HelixGroup *grp = &heap->groupPlan.groups[g];
                for (uint32_t i = 0U; i < grp->count; i++) {
                    atomic_store_explicit(
                        &heap->regions[grp->regionIds[i]].groupId, -1,
                        memory_order_relaxed);
                }
            }
            // PITFALL 2: Never artificially cap `gInput.maxGroups` (e.g. <= 4)
            // on escalated 94-96%-live plans. When `freeAtP2` is tiny (2..6
            // regions), each early group packs only 1..2 regions and relies on
            // hand-over-hand snowballing across `heap->maxGroups` to accumulate
            // >= 1 region of dead bytes; capping `maxGroups` collapses
            // `planDeadBytes < regionSize`, causing `ShouldSkipZeroGainOldPlan`
            // to discard the entire plan and forcing Full STW fallbacks.
            gInput.liveThreshold = escThresh;
            HelixGrouping_ConstructGroups(&gInput, &heap->groupPlan);
            planLiveBytes = 0ULL;
            for (uint32_t g = 0U; g < heap->groupPlan.groupCount; g++) {
                planLiveBytes +=
                    (uint64_t)heap->groupPlan.groups[g].totalLiveBytes;
            }
            planCapBytes = (uint64_t)heap->groupPlan.totalSelectedRegions *
                           (uint64_t)heap->regionSize;
            planDeadBytes = (planCapBytes > planLiveBytes)
                                ? (planCapBytes - planLiveBytes)
                                : 0ULL;
        }
        if (emptyReclaimed == 0U && heap->groupPlan.groupCount > 0U &&
            HelixPolicy_ShouldSkipZeroGainOldPlan(
                freeAtP2, reserveAtP2, growAtP2, lowGainStreak, planDeadBytes,
                heap->regionSize)) {
            for (uint32_t g = 0U; g < heap->groupPlan.groupCount; g++) {
                const HelixGroup *grp = &heap->groupPlan.groups[g];
                for (uint32_t i = 0U; i < grp->count; i++) {
                    atomic_store_explicit(
                        &heap->regions[grp->regionIds[i]].groupId, -1,
                        memory_order_relaxed);
                }
            }
            HelixGroupPlan_Reset(&heap->groupPlan);
        }
    }
    for (uint32_t g = 0U; g < heap->groupPlan.groupCount; g++) {
        const HelixGroup *grp = &heap->groupPlan.groups[g];
        for (uint32_t i = 0U; i < grp->count; i++) {
            HelixActivePool_ClearRegion(&heap->activeOldCopyPool,
                                        grp->regionIds[i]);
            HelixActivePool_ClearRegion(&heap->activeOldLeafCopyPool,
                                        grp->regionIds[i]);
            HelixActivePool_ClearRegion(&heap->activePinnedPool,
                                        grp->regionIds[i]);
            HelixMediumPool_ClearRegion(&heap->activeMediumPool,
                                        grp->regionIds[i]);
            HelixMediumPool_ClearRegion(&heap->activeMediumLeafPool,
                                        grp->regionIds[i]);
        }
    }

    // =========================================================================
    // Phase 3: Group-wise Remembered Sets Build (using CRDT)
    // =========================================================================
    uint32_t groupReclaimedTotal = 0;
    if (heap->groupPlan.groupCount > 0) {
        atomic_store_explicit(&heap->phase, HELIX_PHASE_OLD_BUILD_RSET,
                              memory_order_release);
        uint64_t crdtStartNs = Time_current_nanos();
        size_t rsetCards = HelixHeap_CommittedCards(heap);
        bool swRSet = helix_enterUnmanagedForGcWork(callerIsMutator);
        for (uint32_t g = 0; g < heap->groupPlan.groupCount; g++) {
            if (!HelixHeap_EnsureGroupRSet(heap, g)) {
                size_t alignedRsetCards = (rsetCards + 63U) & ~(size_t)63U;
                HelixBitmap_ClearAlignedRange(&heap->groupRSets[g], 0,
                                              alignedRsetCards);
            }
        }
        atomic_store_explicit(&heap->lastOldCrdtActiveCards, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->lastOldCrdt12Cards, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->lastOldCrdtOverflowCards, 0ULL,
                              memory_order_relaxed);
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_BUILD_RSET, rsetCards,
                                  false);
        uint64_t crdtEndNs = Time_current_nanos();
        uint64_t crdtDurNs =
            crdtEndNs >= crdtStartNs ? (crdtEndNs - crdtStartNs) : 0ULL;
        HelixSynchronizer_RecordConcurrentPhase("old_crdt", crdtStartNs,
                                                crdtDurNs, crdtDurNs);
        uint64_t crdtActive = atomic_load_explicit(
            &heap->lastOldCrdtActiveCards, memory_order_relaxed);
        uint64_t crdt12 = atomic_load_explicit(&heap->lastOldCrdt12Cards,
                                               memory_order_relaxed);
        uint64_t crdtOvf = atomic_load_explicit(&heap->lastOldCrdtOverflowCards,
                                                memory_order_relaxed);
        HelixSynchronizer_RecordCrdtStats(crdtStartNs, crdtActive, crdt12,
                                          crdtOvf);
        if (UNLIKELY(heap->diagYcAll ||
                     (diagThreshOld > 0ULL && crdtDurNs >= diagThreshOld))) {
            uint64_t crdtZero = (crdtActive >= crdt12 + crdtOvf)
                                    ? (crdtActive - crdt12 - crdtOvf)
                                    : 0ULL;
            uint64_t crdtDirty = crdt12 + crdtOvf;
            double ovfPct = crdtDirty > 0ULL
                                ? (100.0 * (double)crdtOvf / (double)crdtDirty)
                                : 0.0;
            double le2Pct = crdtDirty > 0ULL
                                ? (100.0 * (double)crdt12 / (double)crdtDirty)
                                : 100.0;
            fprintf(stderr,
                    "[HELIX_DIAG_CRDT] cards=%llu zero=%llu c1_2=%llu "
                    "ovf=%llu ovf_rate=%.2f%% le2=%.2f%% build_rset_ms=%.3f\n",
                    (unsigned long long)crdtActive,
                    (unsigned long long)crdtZero, (unsigned long long)crdt12,
                    (unsigned long long)crdtOvf, ovfPct, le2Pct,
                    (double)crdtDurNs / 1e6);
        }
        helix_leaveUnmanagedForGcWork(swRSet);
        helix_servicePendingYoungDuringOld(heap, callerIsMutator);

        // =====================================================================
        // Phase 4: Multi-Round Per-Group Concurrent Evacuation & Reclamation
        // =====================================================================
        atomic_store_explicit(&heap->phase, HELIX_PHASE_OLD_EVAC_GROUP,
                              memory_order_release);

        uint32_t consecutiveToSpaceEmptyGroups = 0U;
        for (uint32_t g = 0; g < heap->groupPlan.groupCount; g++) {
            HelixGroup *group = &heap->groupPlan.groups[g];
            if (group->count == 0)
                continue;

            // Pre-Group Young GC headroom guard: reclaim accumulated Young
            // regions BEFORE `Init-Group-g` arms Group g so high-throughput
            // mutators on 8-12 GB heaps start each group with healthy free
            // headroom.
            uint32_t preYoungR = atomic_load_explicit(&heap->youngRegionCount,
                                                      memory_order_relaxed);
            uint32_t preNonEvacY = HelixHeap_LastNonEvacuableYoungRegions(heap);
            uint32_t preEvacYoungR =
                preYoungR > preNonEvacY ? (preYoungR - preNonEvacY) : 0U;
            uint32_t preFreeR = atomic_load_explicit(&heap->freeRegionCount,
                                                     memory_order_relaxed);
            if (preEvacYoungR >= 8U && preEvacYoungR * 2U >= preFreeR &&
                !HelixCollector_IsSparseSurvivorPingPong(
                    heap, HelixHeap_CommittedRegions(heap), preYoungR,
                    preFreeR)) {
                HelixCollector_CollectYoung(heap, callerIsMutator);
            }

            // Avoid entering Init-Group-g STW when fixed-cap To-Space has
            // strictly < 2 free regions (no 1x or 4x region can be armed).
            uint32_t preCheckFree = atomic_load_explicit(&heap->freeRegionCount,
                                                         memory_order_relaxed);
            uint32_t preCheckComm = HelixHeap_CommittedRegions(heap);
            uint32_t preCheckGrow = heap->maxRegions > preCheckComm
                                        ? (heap->maxRegions - preCheckComm)
                                        : 0U;
            if (preCheckFree + preCheckGrow < 2U) {
                break;
            }

            // Pause new Young GCs and wait for any co-running Young GC to
            // finish before arming Old CSet for Group g.
            atomic_store_explicit(&heap->youngGcBlocked, true,
                                  memory_order_seq_cst);
            helix_waitYoungGcIdle(heap, callerIsMutator);
            HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);

            // 4.1 Short STW Init-Group-g
            helix_stopToScanStacks(heap, callerIsMutator);
            uint64_t diagIgThresh = HelixSynchronizer_DiagSlowStwNs();
            bool dbgIg = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG) ||
                         (diagIgThresh > 0ULL);
            uint64_t igT0 = dbgIg ? Time_current_nanos() : 0ULL;
            snapshotYoungPhase4LimitsAndAlignTlabsSTW(heap);
            for (uint32_t i = 0; i < group->count; i++) {
                HelixRegion_ClearCyclePinMask(
                    &heap->regions[group->regionIds[i]],
                    HELIX_CYCLE_PIN_OLD_GROUP);
            }
            uint64_t igT1 = dbgIg ? Time_current_nanos() : 0ULL;

            // Fused parallel conservative roots & special objects scan: pin hit
            // regions out of Group g (using HELIX_CYCLE_PIN_OLD_GROUP bit
            // only). Propagate pins atomically across 4x Medium Super-Regions.
#if defined(SCALANATIVE_HELIX_STATEPOINT)
            HelixPreciseRootList preciseOldRoots;
            HelixPreciseRootList_Init(&preciseOldRoots);
            HelixRoots_ScanAllAndSpecialsSTWCollectPrecise(
                heap, /*pinRegions=*/true, HELIX_ROOT_FILTER_OLD_GROUP,
                (int32_t)g, 0U, &preciseOldRoots);
#else
            HelixRoots_ScanAllAndSpecialsSTW(heap, /*pinRegions=*/true,
                                             HELIX_ROOT_FILTER_OLD_GROUP,
                                             (int32_t)g);
#endif
            uint64_t igT2 = dbgIg ? Time_current_nanos() : 0ULL;
            uint32_t committedGrp = HelixHeap_CommittedRegions(heap);
            for (uint32_t i = 0U; i < group->count; i++) {
                uint32_t rIdx = group->regionIds[i];
                HelixRegion *r = &heap->regions[rIdx];
                if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
                    uint32_t span = r->humongousSpan;
                    if (span >= 2U && span <= HELIX_MEDIUM_SUPER_SPAN &&
                        rIdx + span <= committedGrp) {
                        bool anyPin = false;
                        for (uint32_t k = 0U; k < span; k++) {
                            if (HelixRegion_IsPinned(
                                    &heap->regions[rIdx + k])) {
                                anyPin = true;
                                break;
                            }
                        }
                        if (anyPin) {
                            for (uint32_t k = 0U; k < span; k++) {
                                HelixRegion_SetCyclePinMask(
                                    &heap->regions[rIdx + k],
                                    HELIX_CYCLE_PIN_OLD_GROUP);
                            }
                        }
                    }
                }
            }

            uint32_t freeGrp = atomic_load_explicit(&heap->freeRegionCount,
                                                    memory_order_relaxed);
            uint32_t growableGrp = heap->maxRegions > committedGrp
                                       ? (heap->maxRegions - committedGrp)
                                       : 0U;
            uint32_t totalFreeGrp = freeGrp + growableGrp;
            // Guard Old-Group arming against tight free headroom so Group g
            // never arms more live bytes than available To-Space minus active
            // copy-stripe tail slack (`activeOldCopyPool` +
            // `activeOldLeafCopyPool` shared by all Old workers via 4 KiB PLAB
            // slices), while leaving
            // >= 25% of free regions for concurrent mutators whenever headroom
            // exceeds `oldPlabSlack + 4`.
            uint32_t oldCopyStripes =
                atomic_load_explicit(&heap->activeOldCopyPool.stripeCount,
                                     memory_order_relaxed) +
                atomic_load_explicit(&heap->activeOldLeafCopyPool.stripeCount,
                                     memory_order_relaxed);
            uint32_t oldPlabSlack = oldCopyStripes + 1U;
            if (oldPlabSlack < 2U) {
                oldPlabSlack = 2U;
            }
            uint32_t oldToSpaceCap = totalFreeGrp;
            if (growableGrp == 0U && totalFreeGrp >= oldPlabSlack + 4U) {
                uint32_t mutatorKeep = totalFreeGrp >> 2;
                if (mutatorKeep < 2U) {
                    mutatorKeep = 2U;
                }
                oldToSpaceCap = totalFreeGrp - mutatorKeep;
            }
            size_t maxArmLiveBytes =
                oldToSpaceCap > oldPlabSlack
                    ? (size_t)(oldToSpaceCap - oldPlabSlack) * heap->regionSize
                    : 0U;
            size_t armedLiveBytes = 0U;
            size_t armedNonSuperLive = 0U;
            size_t armedSuperLeafLive = 0U;
            size_t armedSuperNonLeafLive = 0U;
            uint32_t armedInGroup = 0;
            uint32_t armedSuperRunsNeeded = 0U;
            bool checkedSuperCapacity = false;
            bool sawUnpinnedSingleBudgetFail = false;
            uint32_t availSuperRuns = 0U;
            size_t availLeafMedRem = 0U;
            size_t availNonLeafMedRem = 0U;
            for (uint32_t i = 0; i < group->count; i++) {
                uint32_t rIdx = group->regionIds[i];
                HelixRegion *r = &heap->regions[rIdx];
                if (atomic_load_explicit(&r->state, memory_order_relaxed) !=
                        HELIX_REGION_OLD ||
                    HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT) ||
                    HelixRegion_IsPinned(r)) {
                    continue;
                }
                uint32_t span = 1U;
                if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
                    uint32_t rawSpan = r->humongousSpan;
                    if (rawSpan < 2U || rawSpan > HELIX_MEDIUM_SUPER_SPAN ||
                        rIdx + rawSpan > committedGrp) {
                        continue;
                    }
                    span = rawSpan;
                }
                bool unitOk = true;
                size_t rLive = 0U;
                for (uint32_t k = 0U; k < span; k++) {
                    HelixRegion *rk = &heap->regions[rIdx + k];
                    if (atomic_load_explicit(&rk->state,
                                             memory_order_relaxed) !=
                            HELIX_REGION_OLD ||
                        (k > 0U && !HelixRegion_HasFlag(
                                       rk, HELIX_REGION_FLAG_SUPER_CONT)) ||
                        HelixRegion_IsPinned(rk)) {
                        unitOk = false;
                        break;
                    }
                    rLive += atomic_load_explicit(&rk->liveBytes,
                                                  memory_order_relaxed);
                    uintptr_t kTams =
                        atomic_load_explicit(&rk->tams, memory_order_relaxed);
                    uintptr_t kTop =
                        atomic_load_explicit(&rk->top, memory_order_relaxed);
                    if (kTop > kTams) {
                        rLive += (size_t)(kTop - kTams);
                    }
                }
                if (!unitOk) {
                    continue;
                }
                uint32_t minFreeForUnit = span > 1U ? span : 2U;
                if (totalFreeGrp < minFreeForUnit) {
                    if (span == 1U) {
                        sawUnpinnedSingleBudgetFail = true;
                    }
                    continue;
                }
                bool isLeafUnit =
                    HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
                uint32_t nextSuperRuns = armedSuperRunsNeeded;
                if (span > 1U) {
                    if (!checkedSuperCapacity) {
                        availSuperRuns = HelixHeap_CountDisjointFreeRunsEx(
                            heap, HELIX_MEDIUM_SUPER_SPAN, true);
                        availLeafMedRem = HelixMediumPool_MaxSlotRemainingBytes(
                            &heap->activeMediumLeafPool);
                        availNonLeafMedRem =
                            HelixMediumPool_MaxSlotRemainingBytes(
                                &heap->activeMediumPool);
                        checkedSuperCapacity = true;
                    }
                    // Every medium object <= 2*regionSize, so every newly
                    // opened 4-region Super-Region holds > 2*regionSize before
                    // needing another run. Verify total disjoint 4-region free
                    // runs cover cumulative Leaf + NonLeaf Super-Region demand
                    // BEFORE arming so Phase 4.2 never triggers evacAbort.
                    size_t nextLeafLive =
                        armedSuperLeafLive + (isLeafUnit ? rLive : 0U);
                    size_t nextNonLeafLive =
                        armedSuperNonLeafLive + (isLeafUnit ? 0U : rLive);
                    size_t minPackBytes = heap->regionSize * 2U;
                    uint32_t leafRuns =
                        nextLeafLive <= availLeafMedRem
                            ? 0U
                            : (uint32_t)(((nextLeafLive - availLeafMedRem) +
                                          minPackBytes - 1U) /
                                         minPackBytes);
                    uint32_t nonLeafRuns =
                        nextNonLeafLive <= availNonLeafMedRem
                            ? 0U
                            : (uint32_t)(((nextNonLeafLive -
                                           availNonLeafMedRem) +
                                          minPackBytes - 1U) /
                                         minPackBytes);
                    nextSuperRuns = leafRuns + nonLeafRuns;
                    if (nextSuperRuns > availSuperRuns) {
                        continue;
                    }
                }
                size_t nextTotalDemand =
                    (span > 1U)
                        ? (armedNonSuperLive + (size_t)nextSuperRuns *
                                                   HELIX_MEDIUM_SUPER_SPAN *
                                                   heap->regionSize)
                        : (armedNonSuperLive + rLive +
                           (size_t)nextSuperRuns * HELIX_MEDIUM_SUPER_SPAN *
                               heap->regionSize);
                // Small-object PLAB stripe slack (`oldPlabSlack`) only applies
                // when the group arms non-Super regions that allocate from
                // `activeOldCopyPool` / `activeOldLeafCopyPool`; pure 4x Medium
                // Super-Region groups allocate strictly from medium pools and
                // have already proved `nextSuperRuns <= availSuperRuns`.
                bool hasNonSuper = (armedNonSuperLive > 0U) || (span == 1U);
                size_t effArmBudget =
                    hasNonSuper ? maxArmLiveBytes
                                : ((size_t)oldToSpaceCap * heap->regionSize);
                if (armedInGroup > 0U) {
                    if (nextTotalDemand > effArmBudget ||
                        armedLiveBytes + rLive > effArmBudget) {
                        continue;
                    }
                } else if (span > 1U) {
                    uint32_t singleSuperCap =
                        oldToSpaceCap >= HELIX_MEDIUM_SUPER_SPAN ? oldToSpaceCap
                                                                 : totalFreeGrp;
                    if ((size_t)nextSuperRuns * HELIX_MEDIUM_SUPER_SPAN >
                        singleSuperCap) {
                        continue;
                    }
                } else {
                    uint32_t singleFreeAvail =
                        totalFreeGrp > 1U ? (totalFreeGrp - 1U) : 0U;
                    size_t singleCap =
                        maxArmLiveBytes > 0U
                            ? maxArmLiveBytes
                            : (size_t)singleFreeAvail * heap->regionSize;
                    if (rLive > singleCap) {
                        sawUnpinnedSingleBudgetFail = true;
                        continue;
                    }
                }
                bool hitTransientPin = false;
                for (uint32_t k = 0U; k < span; k++) {
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[rIdx + k],
                        HELIX_CSET_OLD, memory_order_seq_cst);
                }
                for (uint32_t k = 0U; k < span; k++) {
                    if (UNLIKELY(atomic_load_explicit(
                                     &heap->regions[rIdx + k].transientPinCount,
                                     memory_order_seq_cst) > 0U ||
                                 atomic_load_explicit(
                                     &heap->regions[rIdx + k].permanentPinCount,
                                     memory_order_seq_cst) > 0U)) {
                        hitTransientPin = true;
                        break;
                    }
                }
                if (UNLIKELY(hitTransientPin)) {
                    for (uint32_t k = 0U; k < span; k++) {
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[rIdx + k],
                            HELIX_CSET_NONE, memory_order_release);
                    }
                    continue;
                }
                if (span > 1U) {
                    if (isLeafUnit) {
                        armedSuperLeafLive += rLive;
                    } else {
                        armedSuperNonLeafLive += rLive;
                    }
                    armedSuperRunsNeeded = nextSuperRuns;
                } else {
                    armedNonSuperLive += rLive;
                }
                armedLiveBytes += rLive;
                armedInGroup += span;
            }

            uint64_t igT3 = dbgIg ? Time_current_nanos() : 0ULL;
            if (armedInGroup == 0) {
                // No evacuable regions in this group: skip card table swap and
                // release STW directly with zero extra safepoint round-trip.
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                HelixPreciseRootList_Destroy(&preciseOldRoots);
#endif
#if defined(HELIX_WM_SUPPORTED)
                HelixWm_StartHealingSTW(HELIX_WM_NOTHING);
#endif
                atomic_store_explicit(&heap->activeOldGroupToSpaceReserve, 0U,
                                      memory_order_release);
                for (uint32_t i = 0; i < group->count; i++) {
                    HelixRegion_ClearCyclePinMask(
                        &heap->regions[group->regionIds[i]],
                        HELIX_CYCLE_PIN_OLD_GROUP);
                }
                uint64_t igT4 = dbgIg ? Time_current_nanos() : 0ULL;
                HelixSynchronizer_Release(callerIsMutator);
                if (UNLIKELY(dbgIg && (igT4 - igT0) >= (diagIgThresh > 0ULL
                                                            ? diagIgThresh
                                                            : 500000ULL))) {
                    bool swDiagIg =
                        helix_enterUnmanagedForGcWork(callerIsMutator);
                    if (diagIgThresh > 0ULL) {
                        fprintf(stderr,
                                "[HELIX_DIAG_IG] g=%u total=%.3fms snap=%.3fms "
                                "roots=%.3fms arm=%.3fms swap=%.3fms grp=%u "
                                "armed=0\n",
                                g, (double)(igT4 - igT0) / 1e6,
                                (double)(igT1 - igT0) / 1e6,
                                (double)(igT2 - igT1) / 1e6,
                                (double)(igT3 - igT2) / 1e6,
                                (double)(igT4 - igT3) / 1e6, group->count);
                    } else {
                        GC_LOG_DEBUG(
                            "Helix Init-Group-%u STW slow (%.3fms, armed=0): "
                            "snap=%.3fms roots=%.3fms arm=%.3fms swap=%.3fms "
                            "grp=%u",
                            g, (double)(igT4 - igT0) / 1e6,
                            (double)(igT1 - igT0) / 1e6,
                            (double)(igT2 - igT1) / 1e6,
                            (double)(igT3 - igT2) / 1e6,
                            (double)(igT4 - igT3) / 1e6, group->count);
                    }
                    helix_leaveUnmanagedForGcWork(swDiagIg);
                }
                atomic_store_explicit(&heap->youngGcBlocked, false,
                                      memory_order_release);
                HelixHeap_NotifyGcProgress(heap);
                // Groups are ordered by ascending live density; once fixed-cap
                // To-Space cannot fit even one unpinned single region across
                // two consecutive groups (or totalFreeGrp < 2), stop burning
                // empty Init-Group STWs on even denser trailing groups.
                if (totalFreeGrp < 2U) {
                    break;
                }
                if (growableGrp == 0U && sawUnpinnedSingleBudgetFail &&
                    ++consecutiveToSpaceEmptyGroups >= 2U) {
                    break;
                }
                continue;
            }
            consecutiveToSpaceEmptyGroups = 0U;

            // Protect committed Old-Group To-Space on fixed-cap heaps so
            // concurrent mutators and preemptive Young GCs cannot steal free
            // regions mid-group and force an Old-Group evacAbort, bounded by
            // `oldToSpaceCap` so mutators retain concurrent allocation room.
            if (growableGrp == 0U && freeGrp > 0U) {
                uint32_t nonSuperRegions =
                    (uint32_t)((armedNonSuperLive + heap->regionSize - 1U) >>
                               heap->regionShift);
                uint32_t effPlabSlack =
                    (armedNonSuperLive > 0U) ? oldPlabSlack : 0U;
                uint32_t needRegions =
                    nonSuperRegions +
                    armedSuperRunsNeeded * HELIX_MEDIUM_SUPER_SPAN +
                    effPlabSlack;
                if (needRegions > oldToSpaceCap) {
                    needRegions = oldToSpaceCap;
                }
                if (needRegions > freeGrp) {
                    needRegions = freeGrp;
                }
                atomic_store_explicit(&heap->activeOldGroupToSpaceReserve,
                                      needRegions, memory_order_release);
            } else {
                atomic_store_explicit(&heap->activeOldGroupToSpaceReserve, 0U,
                                      memory_order_release);
            }

            // O(1) Double Card Table swaps inside Init-Group-g STW:
            // 1) Swap active `cardTable` <-> `oldGroupCardSnapshot` so
            //    preemptive Young GCs keep owning `cardSnapshot` independently.
            // 2) Swap `oldDeltaCards` <-> zero-invariant `oldGroupDeltaSnap`
            //    so Group g scans & demotes its frozen delta snapshot ONCE
            //    into future `groupRSets[dstG]` while new mutator/Young writes
            //    accumulate cleanly in `oldDeltaCards` for Group g+1.
            helixSwapCardTableWithOldGroupSnapshotSTW(heap);
            helixSwapOldDeltaCardsSTW(heap);

            atomic_store_explicit(&heap->oldGroupSnapYoungConsumed, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->oldGroupPhase43Started, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->oldGroupEvacActive, true,
                                  memory_order_release);
            atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                  HELIX_EVAC_NORMAL, memory_order_release);
            atomic_store_explicit(&heap->currentOldGroup, (int)g,
                                  memory_order_release);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
            HelixRoots_RelocatePreciseRootSlotsSTW(heap, &preciseOldRoots,
                                                   true);
            HelixPreciseRootList_Destroy(&preciseOldRoots);
#endif
#if defined(HELIX_WM_SUPPORTED)
            HelixWm_StartHealingSTW(HELIX_WM_MOVE_OLD);
#endif
            // Movable `StableRef[T]` roots: evacuate any Old Group-g CSet
            // target directly into To-Space (marking `oldGroupCardSnapshot` so
            // Phase 4.3 updates outgoing Group-g slots) with zero region
            // pinning.
            HelixStableRef_EvacuateCSetRootsSTW(heap, HELIX_CSET_OLD);
            atomic_fetch_or_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                HELIX_EVAC_ACTIVE_OLD, memory_order_release);
            atomic_thread_fence(memory_order_seq_cst);
            uint64_t igT4 = dbgIg ? Time_current_nanos() : 0ULL;
            HelixSynchronizer_Release(callerIsMutator);
            if (UNLIKELY(dbgIg &&
                         (igT4 - igT0) >= (diagIgThresh > 0ULL ? diagIgThresh
                                                               : 500000ULL))) {
                bool swDiagIg = helix_enterUnmanagedForGcWork(callerIsMutator);
                if (diagIgThresh > 0ULL) {
                    fprintf(
                        stderr,
                        "[HELIX_DIAG_IG] g=%u total=%.3fms snap=%.3fms "
                        "roots=%.3fms arm=%.3fms swap=%.3fms grp=%u armed=%u\n",
                        g, (double)(igT4 - igT0) / 1e6,
                        (double)(igT1 - igT0) / 1e6,
                        (double)(igT2 - igT1) / 1e6,
                        (double)(igT3 - igT2) / 1e6,
                        (double)(igT4 - igT3) / 1e6, group->count,
                        armedInGroup);
                } else {
                    GC_LOG_DEBUG(
                        "Helix Init-Group-%u STW slow (%.3fms, armed=%u): "
                        "snap=%.3fms roots=%.3fms arm=%.3fms swap=%.3fms "
                        "grp=%u",
                        g, (double)(igT4 - igT0) / 1e6, armedInGroup,
                        (double)(igT1 - igT0) / 1e6,
                        (double)(igT2 - igT1) / 1e6,
                        (double)(igT3 - igT2) / 1e6,
                        (double)(igT4 - igT3) / 1e6, group->count);
                }
                helix_leaveUnmanagedForGcWork(swDiagIg);
            }

#if defined(HELIX_WM_SUPPORTED)
            // A young pause in between must find all stacks healed
            HelixWm_FinishPending(heap);
#endif

            // Enable cursor-resumable Young GC preemption across Phase 4.2,
            // Phase 4.3, and Phase 4.3b.
            uint64_t evacTraceSid =
                UNLIKELY(HelixTrace_IsRecording()) ? HelixTrace_NextId() : 0ULL;
            if (UNLIKELY(evacTraceSid != 0ULL)) {
                HelixTrace_ConcBegin(HELIX_TRACE_CONC_OLD_EVAC, evacTraceSid);
            }
            atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->oldPhase4Preemptible, true,
                                  memory_order_seq_cst);

            // 4.2 Cursor-Resumable Preemptive Evacuation of Group g
            size_t totalEvacChunks =
                (size_t)group->count *
                (heap->regionSize >> HelixHeap_OldEvacChunkShift(heap));
            helix_runPreemptibleOldPhase4Task(heap, HELIX_TASK_OLD_EVAC_GROUP,
                                              totalEvacChunks, callerIsMutator);

            // All Phase 4.2 workers & mutator assists have joined/closed:
            // mark Phase 4.3 started so late copies mark ONLY `cardTable` via
            // `CAS(0 -> 2)`, giving Phase 4.3 single-writer pruning ownership
            // over `oldGroupCardSnapshot`.
            atomic_store_explicit(&heap->oldGroupPhase43Started, true,
                                  memory_order_release);

            // 4.3 Cursor-Resumable Preemptive Reference Updating for Group g
            size_t updateCards = HelixHeap_CommittedCards(heap);
            helix_runPreemptibleOldPhase4Task(heap, HELIX_TASK_OLD_UPDATE_REFS,
                                              updateCards, callerIsMutator);

            // 4.3b Preemptive O(LVB copies) Drain of mutator/Young-evacuated
            // To-Space objects from Group g before Finish-Group-g STW.
            while (!HelixWorkQueue_IsEmpty(&heap->oldLvbCopyQueue)) {
                if (callerIsMutator) {
                    HelixMutatorThread_PreFlushBeforeUnmanaged(
                        currentMutatorThread);
                    HelixMutatorThread_SwitchState(
                        currentMutatorThread, GC_MutatorThreadState_Unmanaged);
                }
                HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_DRAIN_LVB_COPIES,
                                          1, false);
                if (callerIsMutator) {
                    HelixMutatorThread_Admit(currentMutatorThread);
                }
                if (atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                                         memory_order_acquire) ||
                    atomic_load_explicit(&heap->bgRequestYoung,
                                         memory_order_acquire)) {
                    helix_servicePreemptedYoungInOldPhase4(heap,
                                                           callerIsMutator);
                }
            }

            // Close preemption window strictly while youngGcBlocked == true
            // before entering Finish-Group-g STW.
            atomic_store_explicit(&heap->oldPhase4Preemptible, false,
                                  memory_order_seq_cst);
            atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                                  memory_order_release);
            helix_waitYoungGcIdle(heap, callerIsMutator);
            // Re-drain any `oldLvbCopyQueue` copies produced during a trailing
            // preemptive Young GC or `helix_waitYoungGcIdle` wait strictly
            // OUTSIDE Finish-Group-g STW (bounded to 2 passes so continuous
            // concurrent LVB copy bursts can never delay Finish-Group-g STW).
            for (uint32_t lvbPass = 0U;
                 lvbPass < 2U &&
                 !HelixWorkQueue_IsEmpty(&heap->oldLvbCopyQueue);
                 lvbPass++) {
                bool swLvbTail = helix_enterUnmanagedForGcWork(callerIsMutator);
                HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_DRAIN_LVB_COPIES,
                                          1, false);
                helix_leaveUnmanagedForGcWork(swLvbTail);
            }
            if (UNLIKELY(evacTraceSid != 0ULL)) {
                HelixTrace_ConcEnd(HELIX_TRACE_CONC_OLD_EVAC, evacTraceSid);
            }

            // 4.4 Short STW Finish-Group-g & Immediate Per-Group Reclamation
            HelixSynchronizer_AcquireBlocking(callerIsMutator);
            uint64_t diagThresh = HelixSynchronizer_DiagSlowStwNs();
            bool dbgFg = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG) ||
                         (diagThresh > 0ULL);
            uint8_t abortStateFg = atomic_load_explicit(
                &heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                memory_order_relaxed);
            uint64_t fgT0 = dbgFg ? Time_current_nanos() : 0ULL;
            // Flush cold-tail mutator LVB buffers and drain any residual LVB
            // copies created right before STW (typically 0-5 objects ->
            // <0.02ms), then swap active `cardTable` onto the all-zero
            // `oldGroupDrainCards` in O(1) so mutators resume immediately while
            // `helix_workerOldMergeCards` merges cards concurrently outside
            // STW.
            // Quiesce any in-flight Unmanaged/foreign Step-1 Old CSet
            // evacuations before flushing mutator buffers and draining
            // `oldLvbCopyQueue` so no To-Space copy lands after From-Space
            // reclamation.
            HelixHeap_WaitUnmanagedEvacQuiesceSTW(heap);
            HelixBarrier_FlushAllMutatorOldLvb(heap);
            uint32_t diagFgLvbW = 0U;
            size_t diagFgLvbChunks = 0U;
            while (!HelixWorkQueue_IsEmpty(&heap->oldLvbCopyQueue)) {
                size_t lvbChunks =
                    HelixWorkQueue_ChunkCount(&heap->oldLvbCopyQueue);
                bool lvbHas64 =
                    (lvbChunks >= 2U) ||
                    (lvbChunks == 1U &&
                     HelixWorkQueue_CountAtLeast(&heap->oldLvbCopyQueue, 64U));
                size_t lvbUnits =
                    HelixPolicy_ComputeStwOldLvbDrainUnits(lvbChunks, lvbHas64);
                diagFgLvbChunks += lvbChunks;
                if (lvbUnits > 1U &&
                    atomic_load_explicit(&heap->totalWorkerCount,
                                         memory_order_acquire) > 0) {
                    HelixWorkChunk *singleChunk = NULL;
                    if (lvbChunks == 1U) {
                        singleChunk =
                            HelixWorkQueue_PopChunk(&heap->oldLvbCopyQueue);
                        heap->stwOldLvbSingleChunk = singleChunk;
                        atomic_store_explicit(&heap->stwOldLvbCursor, 0U,
                                              memory_order_release);
                    } else {
                        heap->stwOldLvbSingleChunk = NULL;
                    }
                    HelixHeap_RunStwParallelTask(heap,
                                                 HELIX_TASK_STW_OLD_DRAIN_LVB,
                                                 lvbUnits, lvbUnits >= 4U);
                    heap->stwOldLvbSingleChunk = NULL;
                    if (singleChunk != NULL) {
                        HelixWorkQueue_RecycleChunk(&heap->oldLvbCopyQueue,
                                                    singleChunk);
                    }
                    uint32_t w = (uint32_t)atomic_load_explicit(
                        &heap->lastStwRootWorkers, memory_order_acquire);
                    if (w > diagFgLvbW) {
                        diagFgLvbW = w;
                    }
                } else {
                    helix_workerOldDrainLvbCopies(
                        heap, HELIX_WORKER_ID_FALLBACK, false);
                    if (diagFgLvbW < 1U) {
                        diagFgLvbW = 1U;
                    }
                }
            }
            helixSwapCardTableWithDrainSTW(heap);
            size_t mergeCards = HelixHeap_CommittedCards(heap);
            uint64_t fgT1 = dbgFg ? Time_current_nanos() : 0ULL;
            // If any armed region in Group g became emergency-pinned (OOM) or
            // permanently pinned during Phase 4.2/4.3, propagate pins across
            // any 4x Logical Medium Super-Region atomically and run the
            // allocation-free rescue fixpoint until both transitive refs and
            // 4-region Super-Region pin closure converge.
            // Note: `HelixRegion_IsPinnedForDomain(..., OLD_GROUP)` checks both
            // `permanentPinCount > 0` and `HELIX_CYCLE_PIN_OLD_GROUP`
            // (including emergency OOM pins), and
            // `HelixGrouping_ConstructGroups` always places all 4 constituents
            // of a Super-Region into the same group.
            uint32_t commFg = HelixHeap_CommittedRegions(heap);
            for (bool firstPass = true;;) {
                bool newlyPropagated = false;
                for (uint32_t i = 0U; i < group->count; i++) {
                    uint32_t rIdx = group->regionIds[i];
                    HelixRegion *r = &heap->regions[rIdx];
                    if (heap->csetTable[rIdx] == HELIX_CSET_OLD &&
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
                        uint32_t span = r->humongousSpan;
                        if (span >= 2U && span <= HELIX_MEDIUM_SUPER_SPAN &&
                            rIdx + span <= commFg) {
                            bool anyPin = false;
                            for (uint32_t k = 0U; k < span; k++) {
                                if (HelixRegion_IsPinnedForDomain(
                                        &heap->regions[rIdx + k],
                                        HELIX_CYCLE_PIN_OLD_GROUP)) {
                                    anyPin = true;
                                    break;
                                }
                            }
                            if (anyPin) {
                                for (uint32_t k = 0U; k < span; k++) {
                                    if (!HelixRegion_IsPinnedForDomain(
                                            &heap->regions[rIdx + k],
                                            HELIX_CYCLE_PIN_OLD_GROUP)) {
                                        HelixRegion_SetCyclePinMask(
                                            &heap->regions[rIdx + k],
                                            HELIX_CYCLE_PIN_OLD_GROUP);
                                        newlyPropagated = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if (!firstPass && !newlyPropagated) {
                    break;
                }
                firstPass = false;
                helix_rescuePinnedCSetRegionsSTW(
                    heap, HELIX_CSET_OLD, group->regionIds, group->count);
            }
            helix_updateWeakRefsAfterGroupEvacSTW(heap,
                                                  HELIX_CYCLE_PIN_OLD_GROUP);
            helix_updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_OLD, true,
                                                  HELIX_CYCLE_PIN_OLD_GROUP);
            HelixStableRef_UpdateForwardedSTW(heap, HELIX_CSET_OLD,
                                              HELIX_CYCLE_PIN_OLD_GROUP);
            HelixVerify_CheckSTW(heap, HELIX_VERIFY_FINISH_GROUP,
                                 HELIX_CSET_OLD, HELIX_CYCLE_PIN_OLD_GROUP);
            uint64_t fgT2 = dbgFg ? Time_current_nanos() : 0ULL;

            uint32_t deferredGroupReclaim = 0;
            uint32_t pinnedInGroup = 0;
            uint32_t scrubInlineIds[64];
            uint32_t *scrubIds = scrubInlineIds;
            uint32_t scrubCap = 64U;
            uint32_t scrubCount = 0U;
            for (uint32_t i = 0; i < group->count; i++) {
                uint32_t rIdx = group->regionIds[i];
                if (atomic_load_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                        memory_order_relaxed) == HELIX_CSET_OLD) {
                    // An Unmanaged thread pins first and reads the table after
                    // that, so the table has to change before the pins are
                    // read here.
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                        HELIX_CSET_NONE, memory_order_seq_cst);
                    atomic_thread_fence(memory_order_seq_cst);
                    if (!HelixRegion_IsPinnedForDomain(
                            &heap->regions[rIdx], HELIX_CYCLE_PIN_OLD_GROUP)) {
                        heap->oldReclaimIds[deferredGroupReclaim++] = rIdx;
                        groupReclaimedTotal++;
                    } else {
                        pinnedInGroup++;
                        if (scrubCount == scrubCap) {
                            uint32_t newCap = scrubCap * 2U;
                            uint32_t *grown = (uint32_t *)HelixFootprint_Malloc(
                                HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                                (size_t)newCap * sizeof(uint32_t));
                            if (grown != NULL) {
                                memcpy(grown, scrubIds,
                                       scrubCount * sizeof(uint32_t));
                                if (scrubIds != scrubInlineIds) {
                                    HelixFootprint_Free(
                                        HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                                        scrubIds,
                                        (size_t)scrubCap * sizeof(uint32_t));
                                }
                                scrubIds = grown;
                                scrubCap = newCap;
                            }
                        }
                        if (scrubCount < scrubCap) {
                            scrubIds[scrubCount++] = rIdx;
                        } else {
                            helix_scrubForwardedShellsInPinnedRegionSTW(heap,
                                                                        rIdx);
                        }
                        if (g + 1U < heap->groupPlan.groupCount &&
                            !HelixRegion_HasFlag(&heap->regions[rIdx],
                                                 HELIX_REGION_FLAG_LEAF)) {
                            uintptr_t rBase = HelixRegion_Base(
                                heap->heapBase, heap->regionShift, rIdx);
                            size_t usedBytes = HelixRegion_UsedBytes(
                                &heap->regions[rIdx], heap->heapBase,
                                heap->regionShift);
                            size_t usedCards =
                                (usedBytes + HELIX_CARD_SIZE - 1U) >>
                                HELIX_CARD_SHIFT;
                            if (usedCards > 0U) {
                                size_t startCard =
                                    HelixHeap_CardIndex(heap, rBase);
                                HelixHeap_MarkOldDeltaCardRange(heap, startCard,
                                                                usedCards);
                            }
                        }
                    }
                }
                // Strictly O(|G|) cycle-pin clear: Init-Group-g and Phase 4
                // ONLY ever set HELIX_CYCLE_PIN_OLD_GROUP on group->regionIds.
                HelixRegion_ClearCyclePinMask(&heap->regions[rIdx],
                                              HELIX_CYCLE_PIN_OLD_GROUP);
            }
            if (deferredGroupReclaim > 0U) {
                HelixHeap_DeferFreeOldBatchSTW(heap, heap->oldReclaimIds,
                                               deferredGroupReclaim);
            }
            if (scrubCount > 0U) {
                helix_scrubPinnedCSetRegionsSTW(heap, scrubIds, scrubCount);
            }
            if (scrubIds != scrubInlineIds) {
                HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, scrubIds,
                                    (size_t)scrubCap * sizeof(uint32_t));
            }
            atomic_store_explicit(&heap->activeOldGroupToSpaceReserve, 0U,
                                  memory_order_release);
            atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                  HELIX_EVAC_NORMAL, memory_order_release);
            atomic_fetch_and_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                (uint8_t)~HELIX_EVAC_ACTIVE_OLD, memory_order_release);
            atomic_store_explicit(&heap->currentOldGroup, -1,
                                  memory_order_release);
            uint64_t fgT3 = dbgFg ? Time_current_nanos() : 0ULL;
            HelixSynchronizer_Release(callerIsMutator);
            if (UNLIKELY(dbgFg &&
                         (fgT3 - fgT0) >=
                             (diagThresh > 0ULL ? diagThresh : 500000ULL))) {
                fprintf(
                    stderr,
                    "[HELIX_DIAG_FG] g=%u total=%.3fms lvb=%.3fms "
                    "rescue=%.3fms scrub=%.3fms grp=%u pinned=%u "
                    "abort=%u lvbW=%u lvbChunks=%zu\n",
                    g, (double)(fgT3 - fgT0) / 1e6, (double)(fgT1 - fgT0) / 1e6,
                    (double)(fgT2 - fgT1) / 1e6, (double)(fgT3 - fgT2) / 1e6,
                    group->count, pinnedInGroup, (unsigned)abortStateFg,
                    diagFgLvbW, diagFgLvbChunks);
            }
            // Merge Phase 4.2/4.3 dirty cards (`oldGroupDrainCards` ->
            // `oldDeltaCards` & `cardTable`) and pre-Group-g Old-to-Young cards
            // (`oldGroupCardSnapshot` -> `cardTable`) in parallel outside STW
            // while `youngGcBlocked` holds Young GC until the merge finishes.
            // When mutators are stalled or free headroom dropped to or below
            // reserve, reclaim a minimal deficit-compensating prefix before
            // `OLD_MERGE_CARDS` so woken mutators resume immediately instead of
            // waiting out the card-merge pass; `FinishDeferredReclaim` clears
            // all 6 card tables and quiesces any on-demand steals before
            // `OLD_MERGE_CARDS` begins, so recycled regions observe all-zero
            // frozen snapshots and zero card-merge writes.
            bool swPostGroup = helix_enterUnmanagedForGcWork(callerIsMutator);
            HelixHeap_RebuildSpecialHashIfNeeded(heap);
            uint32_t earlyGroupReclaim = 0U;
            if (deferredGroupReclaim > 0U) {
                uint32_t freeNow = atomic_load_explicit(&heap->freeRegionCount,
                                                        memory_order_acquire);
                uint32_t reserve = HelixHeap_EffectiveMutatorMinFree(heap);
                uint64_t stalled = (uint64_t)atomic_load_explicit(
                    &heap->stalledMutators, memory_order_acquire);
                uint32_t emergNeed =
                    (atomic_load_explicit(&heap->emergencyRegionId,
                                          memory_order_acquire) == UINT32_MAX)
                        ? 1U
                        : 0U;
                earlyGroupReclaim =
                    HelixCollector_ComputeFinishGroupEarlyReclaim(
                        deferredGroupReclaim, freeNow, reserve, emergNeed,
                        stalled, heap->regionSize);
                if (earlyGroupReclaim > 0U &&
                    atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                         memory_order_relaxed) > 0ULL) {
                    earlyGroupReclaim = HelixSwar_AlignReclaimPrefixToQuad(
                        heap->oldReclaimIds, deferredGroupReclaim,
                        earlyGroupReclaim);
                }
                if (earlyGroupReclaim > 0U) {
                    HelixHeap_FinishDeferredReclaim(heap, heap->oldReclaimIds,
                                                    earlyGroupReclaim, true);
                    HelixHeap_RefillEmergencyReserve(heap);
                    HelixHeap_NotifyGcProgress(heap);
                }
            }
            HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MERGE_CARDS,
                                      mergeCards, false);
            if (deferredGroupReclaim > earlyGroupReclaim) {
                HelixHeap_FinishDeferredReclaim(
                    heap, heap->oldReclaimIds + earlyGroupReclaim,
                    deferredGroupReclaim - earlyGroupReclaim, true);
            }
            if (heap->oldGroupDeltaBundleSnap.words != NULL) {
                size_t mergedBundleWords =
                    (((mergeCards + 63U) >> 6) + 63U) >> 6;
                if (mergedBundleWords >
                    heap->oldGroupDeltaBundleSnap.wordCount) {
                    mergedBundleWords = heap->oldGroupDeltaBundleSnap.wordCount;
                }
                if (mergedBundleWords > 0U) {
                    memset((void *)heap->oldGroupDeltaBundleSnap.words, 0,
                           mergedBundleWords * sizeof(uint64_t));
                }
            }
            HelixHeap_RefillEmergencyReserve(heap);
            atomic_store_explicit(&heap->oldGroupEvacActive, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->oldGroupSnapYoungConsumed, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->oldGroupPhase43Started, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->youngGcBlocked, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
            helix_leaveUnmanagedForGcWork(swPostGroup);
            helix_servicePendingYoungDuringOld(heap, callerIsMutator);
        }
    }

    uint64_t endNs = Time_current_nanos();
    uint64_t cycleNs = endNs - cycleStartNs;
    double elapsedSec = (double)cycleNs / 1e9;
    uint64_t prevDirectNs = atomic_load_explicit(&heap->lastDirectOldSampleNs,
                                                 memory_order_acquire);
    if (prevDirectNs == 0ULL) {
        atomic_store_explicit(&heap->lastDirectOldSampleNs, endNs,
                              memory_order_release);
    } else if (endNs > prevDirectNs) {
        uint64_t directOldCycleBytes =
            (atomic_load_explicit(&heap->directOldAllocBytes,
                                  memory_order_relaxed) > 0ULL)
                ? atomic_exchange_explicit(&heap->directOldAllocBytes, 0ULL,
                                           memory_order_acq_rel)
                : 0ULL;
        uint64_t directBurstNs =
            (atomic_load_explicit(&heap->directOldBurstStartNs,
                                  memory_order_relaxed) != 0ULL)
                ? atomic_exchange_explicit(&heap->directOldBurstStartNs, 0ULL,
                                           memory_order_acq_rel)
                : 0ULL;
        atomic_store_explicit(&heap->lastDirectOldSampleNs, endNs,
                              memory_order_release);
        if (directOldCycleBytes > 0ULL) {
            uint64_t directActiveNs = HelixPolicy_ActiveBurstElapsedNs(
                endNs, prevDirectNs, directBurstNs,
                HELIX_ELASTIC_MIN_BURST_WINDOW_NS);
            double directElapsedSec = (double)directActiveNs / 1e9;
            if (directElapsedSec > 1e-5) {
                double instDirectBps =
                    (double)directOldCycleBytes / directElapsedSec;
                uint64_t instDirectU64 =
                    instDirectBps > 0.0 ? (uint64_t)instDirectBps : 0ULL;
                uint32_t envFreeHostPm = atomic_load_explicit(
                    &heap->memCtrl.freeHostMemPermille, memory_order_relaxed);
                uint32_t holdFloorPm =
                    HelixMemoryControl_PulseHoldFloorPermille(heap);
                HelixPulseEnvelope promoEnv = {
                    .envRateBps = atomic_load_explicit(
                        &heap->memCtrl.promoEnvRateBps, memory_order_relaxed),
                    .holdTicks = atomic_load_explicit(
                        &heap->memCtrl.promoHoldTicks, memory_order_relaxed),
                    .reserved0 = 0U};
                HelixPolicy_UpdatePulseEnvelope(&promoEnv, instDirectU64,
                                                HELIX_PULSE_DEFAULT_HOLD_TICKS,
                                                envFreeHostPm, holdFloorPm);
                atomic_store_explicit(&heap->memCtrl.promoEnvRateBps,
                                      promoEnv.envRateBps,
                                      memory_order_relaxed);
                atomic_store_explicit(&heap->memCtrl.promoHoldTicks,
                                      promoEnv.holdTicks, memory_order_relaxed);
                uint32_t allocHold = atomic_load_explicit(
                    &heap->memCtrl.allocHoldTicks, memory_order_relaxed);
                uint32_t combinedHold = promoEnv.holdTicks >= allocHold
                                            ? promoEnv.holdTicks
                                            : allocHold;
                atomic_store_explicit(&heap->memCtrl.pulseHoldTicks,
                                      combinedHold, memory_order_relaxed);
                double prevPromo = (double)atomic_load_explicit(
                    &heap->promotionRateBps, memory_order_relaxed);
                double blendedPromo =
                    prevPromo > 0.0 ? (prevPromo * 0.6 + instDirectBps * 0.4)
                                    : instDirectBps;
                uint64_t nextPromoBps =
                    blendedPromo > 0.0 ? (uint64_t)blendedPromo : 0ULL;
                if (promoEnv.envRateBps > nextPromoBps) {
                    nextPromoBps = promoEnv.envRateBps;
                }
                atomic_store_explicit(&heap->promotionRateBps, nextPromoBps,
                                      memory_order_relaxed);
            }
        }
    }
    uint64_t prevEstNs =
        atomic_load_explicit(&heap->estimatedOldGcNs, memory_order_relaxed);
    uint64_t completedBefore =
        atomic_load_explicit(&heap->oldGcCount, memory_order_relaxed);
    uint64_t nextEstNs =
        (completedBefore == 0ULL)
            ? cycleNs
            : (uint64_t)((double)prevEstNs * 0.7 + (double)cycleNs * 0.3);
    if (nextEstNs < 100000ULL)
        nextEstNs = 100000ULL;
    atomic_store_explicit(&heap->estimatedOldGcNs, nextEstNs,
                          memory_order_relaxed);
    double markElapsedSec = (phase1MarkActiveNs >= 100000ULL)
                                ? ((double)phase1MarkActiveNs / 1e9)
                                : elapsedSec;
    if (markElapsedSec > 1e-4) {
        uint64_t liveOldRNow =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
            atomic_load_explicit(&heap->humongousRegionCount,
                                 memory_order_relaxed);
        uint64_t rootBytes = atomic_load_explicit(&heap->lastStwRootScanBytes,
                                                  memory_order_relaxed);
        uint64_t scannedBytes =
            liveOldRNow * (uint64_t)heap->regionSize + rootBytes;
        double instScanBps = (double)scannedBytes / markElapsedSec;
        uint64_t clampedScanBps =
            instScanBps < (double)((uint64_t)16ULL << 20)
                ? ((uint64_t)16ULL << 20)
                : (instScanBps > (double)((uint64_t)64ULL << 30)
                       ? ((uint64_t)64ULL << 30)
                       : (uint64_t)instScanBps);
        uint64_t prevScanBps =
            atomic_load_explicit(&heap->oldScanRateBps, memory_order_relaxed);
        uint64_t nextScanBps =
            completedBefore == 0ULL
                ? clampedScanBps
                : ((prevScanBps * 3ULL + clampedScanBps) >> 2);
        atomic_store_explicit(&heap->oldScanRateBps, nextScanBps,
                              memory_order_relaxed);
        uint64_t curPromoBps =
            atomic_load_explicit(&heap->promotionRateBps, memory_order_relaxed);
        if (curPromoBps > 0ULL) {
            uint64_t consPm64 = (curPromoBps * 1000ULL) /
                                (nextScanBps > 0ULL ? nextScanBps : 1ULL);
            uint32_t consPm = consPm64 > 2000ULL ? 2000U : (uint32_t)consPm64;
            uint32_t rIdx =
                atomic_fetch_add_explicit(&heap->memCtrl.consMarkRingIdx, 1U,
                                          memory_order_relaxed) &
                3U;
            atomic_store_explicit(&heap->memCtrl.consMarkRingPm[rIdx], consPm,
                                  memory_order_relaxed);
        }
    }

    // Hold youngGcBlocked while shrinking free tail regions so no co-running
    // Young GC observes a concurrently shrinking committedRegions limit.
    // Publish `oldTriggerMinRegions` (computed with effective `oldGcCount + 1`
    // and newly measured `estimatedOldGcNs`) BEFORE release-incrementing
    // `oldGcCount`, so concurrent `CheckTriggers` readers never observe
    // `oldGcCount == 1` paired with a stale `oldTriggerMinRegions == 0`.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerIsMutator);
    HelixHeap_TryShrinkTail(heap);
    helix_updateOldTriggerAfterMajorGC(heap, true);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(cycleStartNs, endNs);
    // Serialize escalation-bookkeeping updates under `regionLock` against
    // concurrent `tryGrowLocked` / healthy-Young resets (Young GC is also
    // excluded by `youngGcBlocked == true` + `helix_waitYoungGcIdle`, and
    // `CheckTriggers` escalation is gated on `!oldGcActive (acquire)` below).
    // Publish `consecutiveZeroReclaimOldGcs` (release) BEFORE atomically
    // incrementing `oldGcCount` (`fetch_add(..., release)`) so mutators
    // acquiring `oldGcCount` never observe a stale zero-reclaim count, and
    // record `lastOldGcCountOnYoungSkip = nextOldCount` AFTER the increment so
    // `lastOldGcCountOnYoungSkip <= oldGcCount` stays invariant.
    mutex_lock(&heap->regionLock);
    uint32_t freeAfterOld =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t oldRegionsAfterOld =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed);
    bool netOldProgress = (emptyReclaimed > 0U) || (freeAfterOld > freeAtP2) ||
                          (oldRegionsAfterOld < oldRegionsAtP2);
    if (emptyReclaimed + groupReclaimedTotal > 0U) {
        atomic_store_explicit(&heap->consecutiveYoungSkips, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->lastOldGcCountOnYoungSkip, UINT64_MAX,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->consecutiveZeroReclaimOldGcs, 0U,
                              memory_order_release);
        if (netOldProgress ||
            (uint64_t)freeAfterOld > (uint64_t)reserveAtP2 * 2ULL) {
            atomic_store_explicit(&heap->consecutiveLowGainOldGcs, 0U,
                                  memory_order_release);
        } else {
            uint32_t prevLow = atomic_load_explicit(
                &heap->consecutiveLowGainOldGcs, memory_order_relaxed);
            uint32_t nextLow = (prevLow < 16U) ? (prevLow + 1U) : 16U;
            atomic_store_explicit(&heap->consecutiveLowGainOldGcs, nextLow,
                                  memory_order_release);
        }
        (void)atomic_fetch_add_explicit(&heap->oldGcCount, 1ULL,
                                        memory_order_release);
    } else {
        uint32_t prevZeroOld = atomic_load_explicit(
            &heap->consecutiveZeroReclaimOldGcs, memory_order_relaxed);
        uint32_t nextZeroOld =
            (prevZeroOld < UINT32_MAX) ? (prevZeroOld + 1U) : UINT32_MAX;
        atomic_store_explicit(&heap->consecutiveZeroReclaimOldGcs, nextZeroOld,
                              memory_order_release);
        uint32_t prevLow = atomic_load_explicit(&heap->consecutiveLowGainOldGcs,
                                                memory_order_relaxed);
        uint32_t nextLow = (prevLow < 16U) ? (prevLow + 1U) : 16U;
        atomic_store_explicit(&heap->consecutiveLowGainOldGcs, nextLow,
                              memory_order_release);
        uint64_t nextOldCount =
            atomic_fetch_add_explicit(&heap->oldGcCount, 1ULL,
                                      memory_order_release) +
            1ULL;
        if (atomic_load_explicit(&heap->consecutiveYoungSkips,
                                 memory_order_relaxed) > 0U ||
            atomic_load_explicit(&heap->freeRegionCount,
                                 memory_order_acquire) == 0U) {
            // Old GC reclaimed 0 regions while all Young regions were pinned or
            // free headroom was completely exhausted: suppress immediate repeat
            // zero-progress Old GC spins until free space / Young changes.
            atomic_store_explicit(&heap->lastOldGcCountOnYoungSkip,
                                  nextOldCount, memory_order_relaxed);
        }
    }
    mutex_unlock(&heap->regionLock);

    // Reconcile off-heap external memory baseline & backoff BEFORE releasing
    // `oldGcActive = false` so concurrent `add_memory_pressure` and
    // `CheckTriggers` callers acquiring `oldGcActive == false` observe the
    // updated baseline and backoff state.
    HelixHeap_CompleteExternalMemoryGcCycle(heap, preMarkExtBytes,
                                            preMarkRelEpoch);

    // Tick `YOUNG_EAGER_LEAF` adaptive cooldown once per completed Old GC
    // (or immediately clear cooldown if Old occupancy shrank below 25% or the
    // 10s multi-TB wall-clock ceiling elapsed).
    {
        uint32_t eagerCd = atomic_load_explicit(
            &heap->youngEagerLeafCooldownOldGcs, memory_order_acquire);
        if (eagerCd > 0U) {
            uint32_t commPostOld = HelixHeap_CommittedRegions(heap);
            uint32_t oldPostOld =
                atomic_load_explicit(&heap->oldRegionCount,
                                     memory_order_relaxed) +
                atomic_load_explicit(&heap->humongousRegionCount,
                                     memory_order_relaxed);
            uint64_t armedNs = atomic_load_explicit(
                &heap->youngEagerLeafCooldownArmedNs, memory_order_relaxed);
            bool wallExpired =
                (armedNs > 0ULL && endNs >= armedNs &&
                 (endNs - armedNs) >= HELIX_YOUNG_EAGER_LEAF_COOLDOWN_MAX_NS);
            bool lowOldOcc = (commPostOld > 0U && ((uint64_t)oldPostOld * 4ULL <
                                                   (uint64_t)commPostOld));
            uint32_t nextCd = (lowOldOcc || wallExpired) ? 0U : (eagerCd - 1U);
            atomic_store_explicit(&heap->youngEagerLeafCooldownOldGcs, nextCd,
                                  memory_order_release);
        }
    }

    atomic_store_explicit(&heap->lastAnyGcEndNs, endNs, memory_order_release);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_IDLE, memory_order_release);
    // Clear any stale async Old GC request set during pre-STW startup before
    // `oldGcActive` became true so Old GC never fires back-to-back right after
    // reclaiming Old regions.
    atomic_store_explicit(&heap->bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&heap->oldGcActive, false, memory_order_release);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);

    mutex_unlock(&heap->gcCycleLock);
    HelixWorkQueue_TrimFreeLists(&heap->oldMarkQueue);
    HelixWorkQueue_TrimFreeLists(&heap->oldMarkYoungQueue);
    HelixWorkQueue_TrimFreeLists(&heap->satbQueue);
    HelixWorkQueue_TrimFreeLists(&heap->oldWeakRefQueue);
    HelixWorkQueue_TrimFreeLists(&heap->oldLvbCopyQueue);
    HelixMemoryControl_OnGcCycleEnd(heap, true, cycleStartNs, endNs,
                                    emptyReclaimed + groupReclaimedTotal);
    HelixHeap_DecayAfterOldGC(heap, callerIsMutator, cycleStartNs, endNs);

    if (!callerIsMutator) {
        HelixCollector_InvokePendingWeakRefCallback(heap, false);
    }

    GC_LOG_DEBUG(
        "Helix Old GC #%llu: groups=%u, emptyReclaimed=%u, "
        "groupReclaimed=%u in %.2fms (y=%u o=%u h=%u free=%u comm=%u)",
        (unsigned long long)atomic_load(&heap->oldGcCount),
        heap->groupPlan.groupCount, emptyReclaimed, groupReclaimedTotal,
        elapsedSec * 1000.0,
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed),
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed),
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed),
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed),
        HelixHeap_CommittedRegions(heap));
    return true;
}

#endif // defined(SCALANATIVE_GC_HELIX)

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollectorInternal.h"
#include "HelixAssist.h"
#include "HelixVerify.h"

bool HelixCollector_MarkYoungPinnedObject(HelixHeap *heap, Object *obj,
                                          uint32_t rIdx,
                                          HelixLocalStack *localStack,
                                          bool verifiedSource) {
    if (UNLIKELY(obj == NULL)) {
        return false;
    }
#ifdef GC_ASSERTIONS
    {
        assert(rIdx == HelixHeap_RegionIndex(heap, (uintptr_t)obj));
        HelixRegion *mr = &heap->regions[rIdx];
        uintptr_t mrBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t mrTop = atomic_load_explicit(&mr->top, memory_order_acquire);
        assert((uintptr_t)obj >= mrBase && (uintptr_t)obj < mrTop);
        assert(HelixRegion_HasFlag(mr, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY));
    }
#endif
    size_t g = HelixHeap_GranuleIndex(heap, (uintptr_t)obj);
    if (!HelixBitmap_SetAtomic(&heap->youngPinLiveBitmap, g)) {
        return false;
    }
    if (!HelixRegion_HasFlagRelaxed(&heap->regions[rIdx],
                                    HELIX_REGION_FLAG_LEAF)) {
        uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
        if (LIKELY(h != 0U && !HelixObject_IsForwardedWord(h))) {
            const Rtti *rtti = HelixObject_RttiFromHeader(h);
            if (!HelixObject_IsPointerFree(rtti)) {
                void *item = verifiedSource
                                 ? (void *)((uintptr_t)obj |
                                            HELIX_YOUNG_ITEM_VERIFIED_TAG)
                                 : (void *)obj;
                if (localStack != NULL) {
                    HelixLocalStack_Push(localStack, item);
                } else {
                    HelixWorkQueue_PushItems(&heap->youngWorkQueue, &item, 1U);
                }
            }
        }
    }
    return true;
}

static inline bool helix_isYoungEagerSpanPinned(const HelixHeap *heap,
                                                uint32_t headId, uint32_t span,
                                                memory_order order) {
    return HelixHeap_IsYoungEagerSpanPinned(heap, headId, span, order);
}

static uint64_t helix_tenureYoungEagerSpanSTW(HelixHeap *heap, uint32_t headId,
                                              uint32_t span) {
    uint64_t usedTotal = 0ULL;
    uint32_t decCount = 0U;
    for (uint32_t k = 0U; k < span; k++) {
        uint32_t id = headId + k;
        HelixRegion *rk = &heap->regions[id];
        usedTotal += (uint64_t)HelixRegion_UsedBytes(rk, heap->heapBase,
                                                     heap->regionShift);
        if (HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_YOUNG_EAGER)) {
            decCount++;
        }
        HelixRegion_ClearFlag(rk, HELIX_REGION_FLAG_YOUNG_EAGER |
                                      HELIX_REGION_FLAG_LEAF_HIT);
        HelixRegion_ClearCyclePinMask(rk, HELIX_CYCLE_PIN_YOUNG);
        if (LIKELY(heap->youngEagerLeafBitmap != NULL)) {
            atomic_fetch_and_explicit(&heap->youngEagerLeafBitmap[id >> 6],
                                      ~(1ULL << (id & 63U)),
                                      memory_order_acq_rel);
        }
    }
    if (decCount > 0U) {
        atomic_fetch_sub_explicit(&heap->youngEagerLeafRegionCount, decCount,
                                  memory_order_release);
    }
    return usedTotal;
}

void helix_workerYoungWeakProc(HelixHeap *heap) {
    helix_resetWorkerPlabs(heap);
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(&heap->youngWeakRefQueue)) !=
           NULL) {
        for (size_t i = 0; i < chunk->count; i++) {
            Object *refObj = (Object *)chunk->items[i];
            if (refObj == NULL)
                continue;
            refObj = HelixObject_ResolveForwarded(refObj);
            if (!HelixHeap_ContainsPtr(heap, refObj))
                continue;
            void *refSlot = HelixObject_ReferentSlot(refObj);
            uintptr_t val =
                HelixSlot_Load(refSlot, false, memory_order_acquire);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            uint8_t cset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire);
            if (cset == HELIX_CSET_YOUNG) {
                uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                if (HelixObject_IsForwardedWord(h)) {
                    // Referent survived and moved: CAS-update weak referent
                    // slot so a concurrent mutator clear() is never
                    // overwritten.
                    Object *newRef = HelixObject_ForwardedAddr(h);
                    if (HelixSlot_CasStrong(
                            refSlot, false, val, (uintptr_t)newRef,
                            memory_order_release, memory_order_relaxed)) {
                        HelixBarrier_MarkCardsRange(heap, (uintptr_t)refSlot,
                                                    sizeof(HelixRef_t));
                    }
                } else if (!HelixRegion_IsPinnedForDomain(
                               &heap->regions[rIdx], HELIX_CYCLE_PIN_YOUNG)) {
                    // Referent not reached strongly and not in a rescued
                    // pinned region -> clear weak reference atomically.
                    if (HelixSlot_CasStrong(refSlot, false, val, 0,
                                            memory_order_release,
                                            memory_order_relaxed)) {
                        atomic_store_explicit(&heap->weakRefsCollectedPending,
                                              true, memory_order_release);
                    }
                } else {
                    // Emergency-pinned Young region stays in place; keep card
                    // dirty in case refObj resides in Old.
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)refSlot,
                                                sizeof(HelixRef_t));
                }
            } else if (UNLIKELY(cset == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                uint32_t span = HelixHeap_SpanLength(heap, headId);
                if (HelixHeap_IsYoungEagerSpanAlive(heap, headId, span,
                                                    memory_order_acquire)) {
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)refSlot,
                                                sizeof(HelixRef_t));
                } else {
                    if (HelixSlot_CasStrong(refSlot, false, val, 0,
                                            memory_order_release,
                                            memory_order_relaxed)) {
                        atomic_store_explicit(&heap->weakRefsCollectedPending,
                                              true, memory_order_release);
                    }
                }
            } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(cset))) {
                if (HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) ||
                    HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                     HelixHeap_GranuleIndex(heap, val))) {
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)refSlot,
                                                sizeof(HelixRef_t));
                } else {
                    if (HelixSlot_CasStrong(refSlot, false, val, 0,
                                            memory_order_release,
                                            memory_order_relaxed)) {
                        atomic_store_explicit(&heap->weakRefsCollectedPending,
                                              true, memory_order_release);
                    }
                }
            } else if (UNLIKELY(cset == HELIX_CSET_OLD)) {
                // Preemptive Young GC during active Old Group Phase 4:
                // newly evacuated Young WeakReference (copied into fresh
                // Survivor/Old with addr >= tams) will NOT be rescanned by
                // workerOldUpdateRefs, so resolve/evacuate its live Old CSet
                // referent (or clear if dead after Old Mark) right here.
                if (!HelixCollector_IsObjectLiveAfterOldMark(heap,
                                                             (Object *)val)) {
                    if (HelixSlot_CasStrong(refSlot, false, val, 0,
                                            memory_order_release,
                                            memory_order_relaxed)) {
                        atomic_store_explicit(&heap->weakRefsCollectedPending,
                                              true, memory_order_release);
                    }
                } else {
                    Object *newRef = helix_evacuateObjectImpl(
                        heap, (Object *)val, NULL, &(*helixWorkerOldPlab()),
                        &(*helixWorkerOldLeafPlab()), NULL, false, false, NULL);
                    if (newRef != (Object *)val) {
                        if (HelixSlot_CasStrong(
                                refSlot, false, val, (uintptr_t)newRef,
                                memory_order_release, memory_order_relaxed)) {
                            HelixBarrier_MarkCardsRange(
                                heap, (uintptr_t)refSlot, sizeof(HelixRef_t));
                        }
                    }
                }
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->youngWeakRefQueue, chunk);
    }
    helix_resetWorkerPlabs(heap);
}

void helix_processYoungWeakSlotsSTW(HelixHeap *heap, bool checkPrunedNonLeaf) {
    // Update or clear unbarriered external WeakSlots pointing into Young CSet
    // strictly inside STW via 8-wide SIMD (`HelixSimd_InHeapMask8`) so mutators
    // cannot observe dying WeakSlot entries, and opportunistically heal
    // already-forwarded HELIX_CSET_OLD entries. When `checkPrunedNonLeaf` is
    // true (post-Phase-F2a final pass), also clear slots pointing into dead
    // siblings of exact-pruned `!LEAF` Young regions that Phase F2a already
    // disarmed (`cset == NONE`, `HELIX_BM_FULL`, `allocBitmap == 0`).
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
                uint8_t cset = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                    memory_order_acquire);
                if (cset == HELIX_CSET_YOUNG) {
                    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                    if (HelixObject_IsForwardedWord(h)) {
                        (void)helixWeakSlotCasUpdate(
                            &slots[i + lane], val,
                            (void *)HelixObject_ForwardedAddr(h));
                    } else if (!HelixRegion_IsPinnedForDomain(
                                   &heap->regions[rIdx],
                                   HELIX_CYCLE_PIN_YOUNG)) {
                        (void)helixWeakSlotCasUpdate(&slots[i + lane], val,
                                                     NULL);
                    }
                } else if (UNLIKELY(cset == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                    uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                    uint32_t span = HelixHeap_SpanLength(heap, headId);
                    if (!HelixHeap_IsYoungEagerSpanAlive(
                            heap, headId, span, memory_order_acquire)) {
                        (void)helixWeakSlotCasUpdate(&slots[i + lane], val,
                                                     NULL);
                    }
                } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(cset))) {
                    if (!HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) &&
                        !HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                          HelixHeap_GranuleIndex(heap, val))) {
                        (void)helixWeakSlotCasUpdate(&slots[i + lane], val,
                                                     NULL);
                    }
                } else if (UNLIKELY(cset == HELIX_CSET_OLD)) {
                    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                    if (HelixObject_IsForwardedWord(h)) {
                        (void)helixWeakSlotCasUpdate(
                            &slots[i + lane], val,
                            (void *)HelixObject_ForwardedAddr(h));
                    }
                } else if (UNLIKELY(checkPrunedNonLeaf)) {
                    HelixRegion *wReg = &heap->regions[rIdx];
                    HelixRegionState wSt =
                        (HelixRegionState)atomic_load_explicit(
                            &wReg->state, memory_order_relaxed);
                    if (isYoungRegionState(wSt) &&
                        atomic_load_explicit(&wReg->bitmapState,
                                             memory_order_acquire) ==
                            HELIX_BM_FULL &&
                        !HelixBitmap_Test(&heap->allocBitmap,
                                          HelixHeap_GranuleIndex(heap, val))) {
                        (void)helixWeakSlotCasUpdate(&slots[i + lane], val,
                                                     NULL);
                    }
                }
            }
        }
        for (; i < count; i++) {
            uintptr_t val =
                (uintptr_t)__atomic_load_n(&slots[i], __ATOMIC_ACQUIRE);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            uint8_t cset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire);
            if (cset == HELIX_CSET_YOUNG) {
                uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                if (HelixObject_IsForwardedWord(h)) {
                    (void)helixWeakSlotCasUpdate(
                        &slots[i], val, (void *)HelixObject_ForwardedAddr(h));
                } else if (!HelixRegion_IsPinnedForDomain(
                               &heap->regions[rIdx], HELIX_CYCLE_PIN_YOUNG)) {
                    (void)helixWeakSlotCasUpdate(&slots[i], val, NULL);
                }
            } else if (UNLIKELY(cset == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                uint32_t span = HelixHeap_SpanLength(heap, headId);
                if (!HelixHeap_IsYoungEagerSpanAlive(heap, headId, span,
                                                     memory_order_acquire)) {
                    (void)helixWeakSlotCasUpdate(&slots[i], val, NULL);
                }
            } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(cset))) {
                if (!HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) &&
                    !HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                      HelixHeap_GranuleIndex(heap, val))) {
                    (void)helixWeakSlotCasUpdate(&slots[i], val, NULL);
                }
            } else if (UNLIKELY(cset == HELIX_CSET_OLD)) {
                uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                if (HelixObject_IsForwardedWord(h)) {
                    (void)helixWeakSlotCasUpdate(
                        &slots[i], val, (void *)HelixObject_ForwardedAddr(h));
                }
            } else if (UNLIKELY(checkPrunedNonLeaf)) {
                HelixRegion *wReg = &heap->regions[rIdx];
                HelixRegionState wSt = (HelixRegionState)atomic_load_explicit(
                    &wReg->state, memory_order_relaxed);
                if (isYoungRegionState(wSt) &&
                    atomic_load_explicit(&wReg->bitmapState,
                                         memory_order_acquire) ==
                        HELIX_BM_FULL &&
                    !HelixBitmap_Test(&heap->allocBitmap,
                                      HelixHeap_GranuleIndex(heap, val))) {
                    (void)helixWeakSlotCasUpdate(&slots[i], val, NULL);
                }
            }
        }
    }
    helix_unlockWeakSlots(heap);
}

// =============================================================================
// Phase Implementation: Single-Phase Concurrent Young GC
// =============================================================================
// `slot` now refers to an object that stays in the Young generation.
static inline INLINE void youngKeepSlotCard(HelixHeap *heap, void *slot,
                                            YoungSlotCtx *ctx) {
    if (!ctx->markSlotCardDirectly) {
        ctx->keepCardDirty = true;
        return;
    }
    size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
    if (sc != ctx->lastDirtyCard) {
        if (UNLIKELY(ctx->oldGcActive)) {
            HelixBarrier_MarkCardYoungOnly(heap->cardTable, sc);
        } else {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[sc],
                                  HELIX_CARD_DIRTY, memory_order_release);
        }
        ctx->lastDirtyCard = sc;
    }
}

// `slot`, now referring to `resolved`, may need its card kept. `casWon`: this
// thread has just redirected it to an evacuated copy.
static inline INLINE void youngKeepCardOfTarget(HelixHeap *heap, void *slot,
                                                Object *resolved, bool casWon,
                                                YoungSlotCtx *ctx) {
    // If a Young CSet target was promoted into Old during an active Old GC,
    // record the source slot's card in `oldDeltaCards`: a carried-over
    // `HELIX_CARD_YOUNG_ONLY (2)` snapshot card does not propagate to
    // `oldDeltaCards` on its own, yet Phase 2 Grouping can select the freshly
    // promoted Old region into a collection group whose Phase 4.3 update scan
    // must visit this brand-new Old->Old edge.
    // If the resolved target still resides in Young/Survivor, keep the Old/
    // Pinned-Young card non-zero in the newly active cardTable. When an Old GC
    // is active, use `CAS(CLEAN -> YOUNG_ONLY)` so promoted/LVB objects keep
    // their pre-existing `DIRTY (1)` mark while redirected Phase 4.2 copies &
    // pinned Young regions avoid poisoning `oldDeltaCards` for Group g+1.
    if (HelixHeap_ContainsPtr(heap, resolved)) {
        uint32_t resRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)resolved);
        HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[resRIdx].state, memory_order_relaxed);
        if (UNLIKELY(casWon && ctx->oldGcActive && resSt == HELIX_REGION_OLD)) {
            if (ctx->markSlotCardDirectly) {
                if (HelixHeap_ContainsPtr(heap, (const void *)slot)) {
                    uint32_t slotRIdx =
                        HelixHeap_RegionIndex(heap, (uintptr_t)slot);
                    HelixRegionState slotSt =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[slotRIdx].state,
                            memory_order_relaxed);
                    if (slotSt != HELIX_REGION_YOUNG &&
                        slotSt != HELIX_REGION_YOUNG_SURVIVOR) {
                        size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
                        HelixHeap_MarkOldDeltaCard(heap, sc);
                    }
                }
            } else {
                ctx->keepOldDeltaDirty = true;
            }
        }
        if (resSt == HELIX_REGION_YOUNG ||
            resSt == HELIX_REGION_YOUNG_SURVIVOR ||
            UNLIKELY(HelixRegion_HasFlagRelaxed(
                &heap->regions[resRIdx], HELIX_REGION_FLAG_YOUNG_EAGER))) {
            youngKeepSlotCard(heap, slot, ctx);
        }
    }
}

// `val`, read from `slot`, points into region `targetRegionId`.
static NOINLINE void youngVisitHeapTarget(HelixHeap *heap, void *slot,
                                          bool isWide, uintptr_t val,
                                          uint32_t targetRegionId, uint8_t cset,
                                          YoungSlotCtx *ctx) {
    Object *resolved = (Object *)val;
    bool youngCasWon = false;
    if (cset == HELIX_CSET_YOUNG) {
        resolved = helix_evacuateObjectImpl(
            heap, (Object *)val, ctx->youngPlabs, ctx->oldPlab,
            ctx->oldLeafPlab, ctx, false, ctx->verifiedObjectStart, NULL);
        if (resolved != (Object *)val) {
            youngCasWon =
                HelixSlot_CasStrong(slot, isWide, val, (uintptr_t)resolved,
                                    memory_order_release, memory_order_relaxed);
        } else if (UNLIKELY(ctx->oldMarkingActive && ctx->fromEvacuatedCopy)) {
            // Pre-TAMS Young object evacuated to a post-TAMS To-Space copy
            // (which OldMark skips as allocate-black) hit an unforwarded
            // HELIX_CSET_YOUNG child (evacAbort / permanent pin): mark that
            // child live for OldMark before returning.
            HelixRegion *targetR = &heap->regions[targetRegionId];
            if (val <
                atomic_load_explicit(&targetR->tams, memory_order_acquire)) {
                if (ctx->oldMarkStack != NULL) {
                    helix_markObjectLive(heap, (Object *)val, ctx->oldMarkStack,
                                         ctx->oldMarkYoungStack,
                                         ctx->oldWeakStack, ctx->oldSpanQueue,
                                         ctx->oldLiveCache,
                                         ctx->verifiedObjectStart);
                } else {
                    HelixLocalStack tmpStack;
                    HelixLocalStack tmpYoungStack;
                    HelixLocalStack_Init(&tmpStack, &heap->oldMarkQueue);
                    HelixLocalStack_Init(&tmpYoungStack,
                                         &heap->oldMarkYoungQueue);
                    helix_markObjectLive(heap, (Object *)val, &tmpStack,
                                         &tmpYoungStack, ctx->oldWeakStack,
                                         ctx->oldSpanQueue, ctx->oldLiveCache,
                                         ctx->verifiedObjectStart);
                    HelixLocalStack_Flush(&tmpStack);
                    HelixLocalStack_Flush(&tmpYoungStack);
                }
            }
        }
    } else if (UNLIKELY(cset == HELIX_CSET_YOUNG_EAGER_LEAF)) {
        // Probed Young-Eager-LEAF span (4x Medium LEAF Super-Region or
        // Humongous LEAF): never copy/move. Mark span head live via
        // `HELIX_REGION_FLAG_LEAF_HIT` (relaxed pre-check avoids repeat RMWs).
        uint32_t headId = HelixHeap_SpanHeadId(heap, targetRegionId);
        HelixRegion *head = &heap->regions[headId];
        if (!HelixRegion_HasFlagRelaxed(head, HELIX_REGION_FLAG_LEAF_HIT)) {
            HelixRegion_SetFlag(head, HELIX_REGION_FLAG_LEAF_HIT);
        }
    } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(cset))) {
        // Probed/exact-traced pinned Young region: never copy/move. Mark target
        // granule live in `youngPinLiveBitmap` (and for non-LEAF exact-traced
        // regions, enqueue on first 0 -> 1 discovery onto `youngStack`) so
        // Finish-Young STW preserves live pins, reclaims dead YOUNG_LEAF
        // regions directly in Young, and traces live non-leaf graphs without
        // `YOUNG_FULL_SCAN`.
        Object *targetObj = (Object *)val;
        if (!ctx->verifiedObjectStart && !HelixHeap_IsValidRetiredObjectStart(
                                             heap, targetRegionId, targetObj)) {
            targetObj = HelixHeap_FindObjectContaining(heap, val);
        }
        if (targetObj != NULL) {
            (void)HelixCollector_MarkYoungPinnedObject(
                heap, targetObj, targetRegionId, ctx->youngStack,
                ctx->verifiedObjectStart);
        }
    } else if (UNLIKELY(cset == HELIX_CSET_OLD && ctx->oldGroupEvacActive)) {
        // Preemptive Young GC during active Old Group Phase 4: resolve/evacuate
        // live HELIX_CSET_OLD targets and CAS self-heal so surviving Young
        // copies landing in fresh Survivor/Old regions (addr >= tams) never
        // retain stale Old From-Space pointers.
        if (HelixCollector_IsObjectLiveAfterOldMark(heap, (Object *)val)) {
            resolved = helix_evacuateObjectImpl(heap, (Object *)val, NULL,
                                                ctx->oldPlab, ctx->oldLeafPlab,
                                                ctx, false, false, NULL);
            if (resolved != (Object *)val) {
                HelixSlot_CasStrong(slot, isWide, val, (uintptr_t)resolved,
                                    memory_order_release, memory_order_relaxed);
            }
        }
    } else {
        // Co-running Young + Old GC: if an Old concurrent mark is active
        // and we are scanning a newly evacuated post-TAMS To-Space copy
        // (`ctx->fromEvacuatedCopy == true`, which OldMark skips as
        // allocate-black), mark any non-CSet pre-TAMS target (Old, Humongous,
        // or pinned/overflow Young/Survivor) live so OldMark cannot miss a
        // pre-TAMS object reached exclusively through a moved copy.
        // CRITICAL: Restrict strictly to `ctx->fromEvacuatedCopy`! In Step 1
        // (`fromEvacuatedCopy == false`), `oldLiveBitmapValid == false` causes
        // card sweeps to visit un-swept dead corpses in Old and pinned Young
        // regions; marking their targets would resurrect dead subgraphs into
        // `liveBitmap` (including corpses holding stale recycled addresses),
        // whereas live non-CSet parents are already traced directly by OldMark
        // + Yuasa SATB.
        if (UNLIKELY(ctx->oldMarkingActive && ctx->fromEvacuatedCopy)) {
            HelixRegion *targetR = &heap->regions[targetRegionId];
            HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
                &targetR->state, memory_order_relaxed);
            if ((targetSt == HELIX_REGION_OLD ||
                 targetSt == HELIX_REGION_HUMONGOUS_START ||
                 targetSt == HELIX_REGION_YOUNG ||
                 targetSt == HELIX_REGION_YOUNG_SURVIVOR) &&
                val < atomic_load_explicit(&targetR->tams,
                                           memory_order_acquire)) {
                if (ctx->oldMarkStack != NULL) {
                    helix_markObjectLive(heap, resolved, ctx->oldMarkStack,
                                         ctx->oldMarkYoungStack,
                                         ctx->oldWeakStack, ctx->oldSpanQueue,
                                         ctx->oldLiveCache,
                                         ctx->verifiedObjectStart);
                } else {
                    HelixLocalStack tmpStack;
                    HelixLocalStack tmpYoungStack;
                    HelixLocalStack_Init(&tmpStack, &heap->oldMarkQueue);
                    HelixLocalStack_Init(&tmpYoungStack,
                                         &heap->oldMarkYoungQueue);
                    helix_markObjectLive(heap, resolved, &tmpStack,
                                         &tmpYoungStack, ctx->oldWeakStack,
                                         ctx->oldSpanQueue, ctx->oldLiveCache,
                                         ctx->verifiedObjectStart);
                    HelixLocalStack_Flush(&tmpStack);
                    HelixLocalStack_Flush(&tmpYoungStack);
                }
            }
        }
    }

    youngKeepCardOfTarget(heap, slot, resolved, youngCasWon, ctx);
}

// Atomic, because an active Old GC may still sample the table swapped out last.
static inline INLINE void youngCleanSnapshotCard(HelixHeap *heap, size_t c) {
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardSnapshot[c],
                          HELIX_CARD_CLEAN, memory_order_relaxed);
}

#ifndef USES_SEPARATE_LOCKWORD
// Largest object that youngVisitEasyTarget evacuates.
#define HELIX_YOUNG_SMALL_COPY_BYTES 128U

// Most targets are forwarded already, or are small and stay in the Young
// generation. For one of these, does in one go what youngVisitHeapTarget does
// through helix_evacuateObjectImpl. Returns false for whatever needs more care,
// which youngVisitHeapTarget can then still handle from the start. Needs the
// copier stripe held, so that no abort completes before the object is
// forwarded. That is only so with threads.
static inline bool youngVisitEasyTarget(HelixHeap *heap,
                                        const HelixYoungEdge *e,
                                        YoungSlotCtx *ctx) {
    const uintptr_t val = e->val;
    if (UNLIKELY((val & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U ||
                 ctx->youngPlabs == NULL || ctx->youngStack == NULL ||
                 ctx->stats == NULL)) {
        return false;
    }
    Object *obj = (Object *)val;
    HelixRegion *srcRegion = &heap->regions[HelixHeap_RegionIndex(heap, val)];
    const size_t srcGranule = HelixHeap_GranuleIndex(heap, val);
    if (!e->verifiedObjectStart &&
        (atomic_load_explicit(&srcRegion->bitmapState, memory_order_acquire) !=
             HELIX_BM_FULL ||
         !HelixBitmap_Test(&heap->allocBitmap, srcGranule))) {
        return false;
    }
    uintptr_t header = HelixObject_LoadHeaderAcquire(obj);
    if (HelixObject_IsForwardedWord(header)) {
        // About half of the edges lead to an object that others refer to, too.
        Object *resolved = HelixObject_ForwardedAddr(header);
        const bool casWon =
            HelixSlot_CasStrong(e->slot, e->isWide, val, (uintptr_t)resolved,
                                memory_order_release, memory_order_relaxed);
        youngKeepCardOfTarget(heap, e->slot, resolved, casWon, ctx);
        return true;
    }
    // The thread that announced an abort waits for this one to leave.
    if (UNLIKELY(
            header == 0U ||
            atomic_load_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                                 memory_order_relaxed) != HELIX_EVAC_NORMAL)) {
        return false;
    }
    HelixObject_AssertLockWords(obj, header);
    if (UNLIKELY(
            HelixRegion_HasFlag(srcRegion, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY |
                                               HELIX_REGION_FLAG_RAW_PTR))) {
        return false;
    }

    const Rtti *rtti = HelixObject_RttiFromHeader(header);
    const int32_t flags = rtti->rt.flags;
    bool pointerFree;
    if ((flags & RTTI_FLAG_IS_ARRAY) != 0) {
        const int32_t scan = flags & RTTI_ARRAY_SCAN_MASK;
        if (UNLIKELY(scan == RTTI_ARRAY_SCAN_CONSERVATIVE)) {
            return false;
        }
        pointerFree = scan == RTTI_ARRAY_SCAN_NONE;
    } else {
        if (UNLIKELY((flags &
                      (RTTI_REFERENCE_KIND_MASK | RTTI_FLAG_HAS_OBJECT_TRACER |
                       RTTI_FLAG_HAS_CONSERVATIVE_FIELDS)) != 0)) {
            return false;
        }
        if (LIKELY(HelixRtti_HasInlineRefMap(flags))) {
            pointerFree = HelixRtti_InlineRefSlotMask(flags) == 0U;
        } else {
            // Raw pointer fields that only `refFieldOffsets` tells of matter to
            // a running Old mark.
            if (UNLIKELY(atomic_load_explicit(&heap->oldMarkingActive,
                                              memory_order_acquire))) {
                return false;
            }
            pointerFree = HelixObject_IsPointerFree(rtti);
        }
    }
    const size_t size = HelixObject_SizeFromHeader(obj, header);
    if (UNLIKELY(size > HELIX_YOUNG_SMALL_COPY_BYTES)) {
        return false;
    }

    const uint8_t srcAge =
        atomic_load_explicit(&srcRegion->age, memory_order_relaxed);
    const uint8_t age =
        UNLIKELY(srcAge > 0U &&
                 HelixRegion_HasFlagRelaxed(srcRegion,
                                            HELIX_REGION_FLAG_UNCOMPACTED_SURV))
            ? 1U
            : (uint8_t)(srcAge + 1U);
    if (age >= atomic_load_explicit(&heap->tenuringThreshold,
                                    memory_order_relaxed) ||
        age >= HELIX_MAX_PROMOTION_AGE) {
        return false;
    }
    HelixAllocBuffer *plab = &ctx->youngPlabs->byAge[age];
    if (plab->regionId == UINT32_MAX || plab->cursor + size > plab->limit) {
        return false;
    }
    HelixRegion *dstRegion = &heap->regions[plab->regionId];
    if (UNLIKELY(
            atomic_load_explicit(&dstRegion->state, memory_order_acquire) !=
                (int)HELIX_REGION_YOUNG_SURVIVOR ||
            atomic_load_explicit(&dstRegion->age, memory_order_relaxed) !=
                age ||
            atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[plab->regionId],
                memory_order_relaxed) != HELIX_CSET_NONE)) {
        return false;
    }

    Object *copy = (Object *)plab->cursor;
    plab->cursor += size;
    HelixSwar_PrefetchWriteL1((const uint8_t *)copy +
                              HELIX_COPY_PREFETCH_BYTES);
    HelixObject_StoreHeaderRelaxed(copy, header);
    for (size_t off = sizeof(uintptr_t); off < size; off += sizeof(uintptr_t)) {
        uintptr_t w;
        HELIX_SWAR_MEMCPY(&w, (const uint8_t *)obj + off, sizeof(w));
        HELIX_SWAR_MEMCPY((uint8_t *)copy + off, &w, sizeof(w));
    }
    // Before the object is forwarded, as in evacuateObjectCore.
    HelixRegion_SetFlag(srcRegion, HELIX_REGION_FLAG_HAS_FORWARDED);
    if (UNLIKELY(!HelixObject_TryInstallForwarding(obj, &header, copy))) {
        // Forwarded by another thread, or a new identity hash or lock.
        HelixHeap_UndoCopy(heap, plab, copy, size);
        return false;
    }
    const size_t copyGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)copy);
    HelixBitmap_SetAtomic(&heap->allocBitmap, copyGranule);
    helix_propagateRacingPin(heap, srcRegion, srcGranule, copyGranule);
    ctx->stats->copiedBytes += size;
    if (!pointerFree) {
        HelixLocalStack_Push(
            ctx->youngStack,
            e->verifiedObjectStart
                ? (void *)((uintptr_t)copy | HELIX_YOUNG_ITEM_VERIFIED_TAG)
                : (void *)copy);
    }
    HelixSlot_CasStrong(e->slot, e->isWide, val, (uintptr_t)copy,
                        memory_order_release, memory_order_relaxed);
    youngKeepSlotCard(heap, e->slot, ctx);
    return true;
}
#endif

static NOINLINE void youngEvacuateOldestEdge(HelixHeap *heap,
                                             HelixYoungEdgeQueue *q) {
    const HelixYoungEdge e = q->edges[q->head];
    q->head = (q->head + 1U) & (HELIX_YOUNG_EDGE_CAPACITY - 1U);
    q->count--;
    if (q->heldStripe == NULL) {
        HelixYoungEdgeQueue_EnterStripe(heap, q);
    }
    YoungSlotCtx *ctx = &q->ctx;
    ctx->verifiedObjectStart = e.verifiedObjectStart;
    ctx->fromEvacuatedCopy = e.fromEvacuatedCopy;
    ctx->markSlotCardDirectly = e.markSlotCardDirectly;
#ifndef USES_SEPARATE_LOCKWORD
    const bool done =
        q->heldStripe != NULL && youngVisitEasyTarget(heap, &e, ctx);
#else
    const bool done = false;
#endif
    if (!done) {
        youngVisitHeapTarget(heap, e.slot, e.isWide, e.val,
                             HelixHeap_RegionIndex(heap, e.val),
                             HELIX_CSET_YOUNG, ctx);
    }
    if (q->heldLeft == 0U || --q->heldLeft == 0U) {
        HelixYoungEdgeQueue_LeaveStripe(q);
    }
}

static inline void youngVisitSlotWithVal(HelixHeap *heap, void *slot,
                                         bool isWide, uintptr_t val,
                                         YoungSlotCtx *ctx) {
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;

    uint32_t targetRegionId = HelixHeap_RegionIndex(heap, val);
    // csetTable is immutable outside STW, so relaxed loads avoid ARM64 ldaprb.
    uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[targetRegionId],
        memory_order_relaxed);
    HelixYoungEdgeQueue *q = ctx->edges;
    if (q != NULL && cset == HELIX_CSET_YOUNG) {
        HelixSwar_PrefetchReadL1((const void *)val);
        if (q->count == HELIX_YOUNG_EDGE_CAPACITY) {
            youngEvacuateOldestEdge(heap, q);
        }
        HelixYoungEdge *e = &q->edges[(q->head + q->count++) &
                                      (HELIX_YOUNG_EDGE_CAPACITY - 1U)];
        e->slot = slot;
        e->val = val;
        e->isWide = isWide;
        e->verifiedObjectStart = ctx->verifiedObjectStart;
        e->fromEvacuatedCopy = ctx->fromEvacuatedCopy;
        // The card of a card sweep is the card of the slot.
        e->markSlotCardDirectly =
            ctx->markSlotCardDirectly || !ctx->fromEvacuatedCopy;
        return;
    }
    if (LIKELY(cset == HELIX_CSET_NONE &&
               !(ctx->oldMarkingActive && ctx->fromEvacuatedCopy))) {
        youngKeepCardOfTarget(heap, slot, (Object *)val, false, ctx);
        return;
    }
    youngVisitHeapTarget(heap, slot, isWide, val, targetRegionId, cset, ctx);
}

static inline void youngVisitSlot(HelixHeap *heap, void *slot, bool isWide,
                                  Object *owner, void *rawCtx) {
    (void)owner;
    YoungSlotCtx *ctx = (YoungSlotCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
    youngVisitSlotWithVal(heap, slot, isWide, val, ctx);
}

// 16-slot (64B cache-line) NEON/AVX2 FilterNil -> `ptrBuf[64]` array scanner
// for Young GC Step 2 large/bisected `Object[]` evacuation.
static NOINLINE void youngVisitArrayRange(HelixHeap *heap, ArrayHeader *ah,
                                          size_t startIdx, size_t endIdx,
                                          YoungSlotCtx *sctx,
                                          HelixLocalStack *local,
                                          bool isParallel) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    _Atomic(uint32_t) *elems = (_Atomic(uint32_t) *)(ah + 1);
    const uintptr_t heapDecodeBase = scalanative_GC_helix_heap_decode_base;
    size_t i = startIdx;
#if !defined(HELIX_SIMD_TSAN)
    uintptr_t ptrBuf[64];
    size_t idxBuf[64];
    size_t bufCount = 0U;
    size_t iter16 = 0U;
    for (; i + 16U <= endIdx; i += 16U) {
        uint32_t encs[16];
        for (size_t k = 0U; k < 16U; k++) {
            encs[k] = atomic_load_explicit(&elems[i + k], memory_order_relaxed);
        }
        size_t added = HelixSimd_FilterHeapRefs16Compressed(
            encs, heapDecodeBase, HELIX_COMPRESSED_SHIFT, ptrBuf + bufCount,
            idxBuf + bufCount, i);
        if (added > 0U) {
            atomic_thread_fence(memory_order_acquire);
            bufCount += added;
        }
        if (bufCount >= 48U) {
            for (size_t j = 0U; j < bufCount; j++) {
                if (j + 6U < bufCount) {
                    HelixSwar_PrefetchReadL1((const void *)ptrBuf[j + 6U]);
                }
                youngVisitSlotWithVal(heap, (void *)&elems[idxBuf[j]], false,
                                      ptrBuf[j], sctx);
            }
            bufCount = 0U;
        }
        if (UNLIKELY((++iter16 & 15U) == 0U)) {
            HelixYoungEdgeQueue_LeaveStripe(sctx->edges);
            if (isParallel) {
                HelixLocalStack_ShareHalf(local);
            }
        }
    }
    if (bufCount > 0U) {
        for (size_t j = 0U; j < bufCount; j++) {
            if (j + 6U < bufCount) {
                HelixSwar_PrefetchReadL1((const void *)ptrBuf[j + 6U]);
            }
            youngVisitSlotWithVal(heap, (void *)&elems[idxBuf[j]], false,
                                  ptrBuf[j], sctx);
        }
    }
#else
    (void)heapDecodeBase;
    (void)isParallel;
    (void)local;
#endif
    for (; i < endIdx; i++) {
        uint32_t enc = atomic_load_explicit(&elems[i], memory_order_acquire);
        if (HelixCompressed_IsHeapEnc(enc)) {
            youngVisitSlotWithVal(heap, (void *)&elems[i], false,
                                  HelixCompressed_DecodeHeap(enc), sctx);
        }
    }
#else
    _Atomic(uintptr_t) *elems = (_Atomic(uintptr_t) *)(ah + 1);
    size_t ei = startIdx;
#if !defined(HELIX_SIMD_TSAN)
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSize = heap->heapMaxBytes;
    uintptr_t ptrBuf[64];
    size_t idxBuf[64];
    size_t bufCount = 0U;
    size_t iter8 = 0U;
    // Full 64B cache-line (8-wide) SIMD InHeap filter -> 64-entry edge-FIFO +
    // 6-slot read-intent child-header prefetch for wide `Object[]` evacuation.
    for (; ei + 8U <= endIdx; ei += 8U) {
        uintptr_t vals[8];
        for (size_t k = 0U; k < 8U; k++) {
            vals[k] =
                atomic_load_explicit(&elems[ei + k], memory_order_relaxed);
        }
        size_t added = HelixSimd_FilterHeapRefs8(
            vals, heapBase, heapSize, ptrBuf + bufCount, idxBuf + bufCount, ei);
        if (added > 0U) {
            atomic_thread_fence(memory_order_acquire);
            bufCount += added;
        }
        if (bufCount >= 48U) {
            for (size_t j = 0U; j < bufCount; j++) {
                if (j + 6U < bufCount) {
                    HelixSwar_PrefetchReadL1((const void *)ptrBuf[j + 6U]);
                }
                youngVisitSlotWithVal(heap, (void *)&elems[idxBuf[j]], false,
                                      ptrBuf[j], sctx);
            }
            bufCount = 0U;
        }
        if (UNLIKELY((++iter8 & 31U) == 0U)) {
            HelixYoungEdgeQueue_LeaveStripe(sctx->edges);
            if (isParallel) {
                HelixLocalStack_ShareHalf(local);
            }
        }
    }
    if (bufCount > 0U) {
        for (size_t j = 0U; j < bufCount; j++) {
            if (j + 6U < bufCount) {
                HelixSwar_PrefetchReadL1((const void *)ptrBuf[j + 6U]);
            }
            youngVisitSlotWithVal(heap, (void *)&elems[idxBuf[j]], false,
                                  ptrBuf[j], sctx);
        }
    }
#else
    (void)isParallel;
    (void)local;
#endif
    for (; ei < endIdx; ei++) {
        youngVisitSlot(heap, (void *)&elems[ei], false, (Object *)ah, sctx);
    }
#endif
}

typedef struct HelixDeferredCardRange {
    size_t start;
    size_t end;
    uint32_t regionId;
} HelixDeferredCardRange;

static inline void
helixYoungYieldIfStopPending(HelixHeap *heap, HelixYoungEdgeQueue *edges,
                             HelixSpecialBatchBuf *specialBatch,
                             HelixLiveBytesCache *oldLiveCache) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_relaxed))) {
        while (edges->count > 0U) {
            youngEvacuateOldestEdge(heap, edges);
        }
        HelixYoungEdgeQueue_LeaveStripe(edges);
        edges->ctx.lastDirtyCard = SIZE_MAX;
        HelixSpecialBatch_Flush(heap, specialBatch);
        HelixLiveBytesCache_Flush(heap, oldLiveCache);
        HelixSynchronizer_YieldForPendingStw();
    }
#else
    (void)heap;
    (void)edges;
    (void)specialBatch;
    (void)oldLiveCache;
#endif
}

typedef struct HelixYoungStwBudget {
    size_t maxDirtyCards;
    uint64_t maxCopiedBytes;
    uint32_t maxStep2Objs;
    uint64_t deadlineNs;
    size_t cardsScanned;
    bool exhausted;
} HelixYoungStwBudget;

static void helix_workerYoungEvacImpl(HelixHeap *heap, int workerId,
                                      bool isConcurrent, bool skipCardScan,
                                      HelixYoungStwBudget *stwBudget) {
    helix_resetWorkerPlabs(heap);
    const bool isParallel =
        (workerId != HELIX_WORKER_ID_FALLBACK &&
         atomic_load_explicit(&heap->taskHasHelpers, memory_order_acquire));
    if (isParallel) {
        atomic_fetch_add_explicit(&heap->youngEvacWorkingWorkers, 1,
                                  memory_order_acq_rel);
    }
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    bool oldGroupActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    const bool oldGroupSnapConsumed =
        oldGroupActive && atomic_load_explicit(&heap->oldGroupSnapYoungConsumed,
                                               memory_order_acquire);
    const uint8_t *oldGroupSnap =
        (oldGroupActive && !oldGroupSnapConsumed &&
         HelixHeap_HasOldMetadata(heap))
            ? atomic_load_explicit(
                  (_Atomic(uint8_t *) *)&heap->oldGroupCardSnapshot,
                  memory_order_acquire)
            : NULL;
    bool oldMarking =
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_acquire);
    const bool oldReclaimed =
        atomic_load_explicit(&heap->oldReclaimedEver, memory_order_acquire);
    // Single immutable boolean driving BOTH pre-TAMS dead-corpse filtering
    // (`filterLiveOld`) and `cardVerified` across Step 1 (Dekker-paired with
    // `HelixOldEvac.c` preclear via `Init-Young STW` `youngOldLiveValid`).
    // Never fall back to an unprotected live `oldLiveBitmapValid` load when
    // `youngGcActive == false`: degrade safely to `false`.
    const bool oldLiveValid =
        atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) &&
        atomic_load_explicit(&heap->youngOldLiveValid, memory_order_acquire);
    uint64_t completedYoungGcs =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    // Low-survival workloads (<10% EWMA, or Young GC #1 before history) almost
    // never promote pinned Young regions or hit >=8 evacuations when recycled
    // next cycle, so scanning their dense dirty runs in a single linear
    // zero-atomic-write pass aligned to 64KB TLAB slices avoids materializing
    // tens of thousands of dead objects. High-survival workloads
    // pre-materialize non-blockingly (with local deferral) so Cycle N+1 CSet
    // evacuations get O(1) allocBitmap lookups without contention inside
    // helix_evacuateObjectImpl.
    bool lowSurvival = (completedYoungGcs == 0ULL) ||
                       (atomic_load_explicit(&heap->youngSurvivalPermille,
                                             memory_order_relaxed) < 100ULL);

    HelixLocalStack local;
    HelixLocalStack_Init(&local, &heap->youngWorkQueue);
    if (isParallel && HelixHeap_HasYoungMetadata(heap) &&
        heap->youngWorkDeque != NULL) {
        HelixLocalStack_AttachDeque(&local, heap->youngWorkDeque, workerId);
    }
    HelixLocalStack youngWeakStack;
    HelixLocalStack_Init(&youngWeakStack, &heap->youngWeakRefQueue);
    HelixLocalStack coOldStack;
    HelixLocalStack_Init(&coOldStack, &heap->oldMarkQueue);
    HelixLocalStack coOldYoungStack;
    HelixLocalStack_Init(&coOldYoungStack, &heap->oldMarkYoungQueue);
    HelixLocalStack coOldWeakStack;
    HelixLocalStack_Init(&coOldWeakStack, &heap->oldWeakRefQueue);
    HelixSpanLocal coOldSpans;
    HelixSpanLocal_Init(&coOldSpans,
                        (oldMarking && HelixHeap_HasOldMetadata(heap))
                            ? heap->oldSpanRing
                            : NULL);
    HelixLiveBytesCache coOldLiveCache;
    HelixLiveBytesCache_Init(&coOldLiveCache);
    HelixYoungWorkerStats stats = {0, 0};
    // Worker-local RAW_PTR survivor chunk handle (lock-free MPSC + Caffeine-
    // style 3-state atomic Drain-by-Winner amortizes `specialObjectsLock`
    // 254:1+). Safe because `HelixHeap_AllocCopyEx` /
    // `HelixHeap_AllocMediumCopy` are park-free, every worker yield uses
    // `helixYoungYieldIfStopPending`, and `HelixHeap_RunYoungEvacTask` joins
    // all workers before Finish-Young STW.
    HelixSpecialBatchBuf specialBatch = {0};
    HelixYoungPlabSet *youngPlabs = helixWorkerYoungPlabs();
    HelixAllocBuffer *oldPlab = &(*helixWorkerOldPlab());
    HelixAllocBuffer *oldLeafPlab = &(*helixWorkerOldLeafPlab());
    HelixYoungEdgeQueue edges;
    edges.head = 0U;
    edges.count = 0U;
    edges.heldStripe = NULL;
    edges.heldLeft = 0U;
    edges.ctx = (YoungSlotCtx){
        .lastDirtyCard = SIZE_MAX,
        .oldGcActive = oldActive,
        .oldGroupEvacActive = oldGroupActive,
        .oldMarkingActive = oldMarking,
        .youngStack = &local,
        .youngWeakStack = &youngWeakStack,
        .stats = &stats,
        .oldMarkStack = oldMarking ? &coOldStack : NULL,
        .oldMarkYoungStack = oldMarking ? &coOldYoungStack : NULL,
        .oldWeakStack = oldMarking ? &coOldWeakStack : NULL,
        .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
        .oldLiveCache = oldMarking ? &coOldLiveCache : NULL,
        .youngPlabs = youngPlabs,
        .oldPlab = oldPlab,
        .oldLeafPlab = oldLeafPlab,
        .specialBatch = &specialBatch,
        .edges = &edges,
    };

    // Cap private deferred slices at 4 x 64 cards (<= 1 slice per materializing
    // region) so a worker never hoards an entire 8 MB pinned region into its
    // private stack while another worker materializes `allocBitmap`.
    HelixDeferredCardRange deferred[4];
    size_t deferredCount = 0;

    // Step 1: Two-Gear + Dynamic Busy-Region ForkJoin parallel SIMD card sweep:
    //   Ownership & single-writer invariants (TSan-verified):
    //   - Init-Young STW swapped `cardTable` <-> `cardSnapshot`; mutators write
    //     only to the fresh `cardTable` while Young workers exclusively own
    //     `cardSnapshot`.
    //   - Preemptive Phase 4 Old workers have fully yielded before Young GC
    //     runs, so `oldGroupCardSnapshot` is strictly read-only here.
    //   - `youngCardCursor` + `fjPool` partition `[0, totalCards)` into
    //     disjoint 64-card quanta; `totalCards` is snapshotted at Init-Young
    //     STW (`committed_at_STW << cardsPerRegionShift`) and
    //     `committedRegions` never shrinks during an active Young GC.
    //   - Fast Gear 1: `scannableRegionBitmap` 1-cycle leap past Inactive
    //     (FREE/RECLAIMING) and Chez `OLD_LEAF` regions (0 cardSnapshot reads).
    //   - Fast Gear 2: single monotonic CAS leaps straight past unallocated
    //     region tails [topCard, regionEndCard).
    //   - ForkJoin Fine Gear: each worker claims one 64-card quantum (32 KiB,
    //     64B cache-line aligned) per cursor advance (publishing any
    //     multi-quantum tail into `fjPool.slots[workerId]`) so concentrated
    //     arrays and giant Humongous Object[] spans fan out across sibling
    //     workers immediately.
    const uint32_t cardsPerRegionShift = heap->regionShift - HELIX_CARD_SHIFT;
    const size_t cardsPerRegion = (size_t)1U << cardsPerRegionShift;
    const size_t totalCards = heap->youngCardLimit;
    const size_t fineBatch = HELIX_CARD_FINE_BATCH;
    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    const bool useForkJoin =
        (!skipCardScan && isParallel && HelixFj_SlotIndex(workerId) >= 0 &&
         cardsPerRegion >= fineBatch);
    const uint8_t fjDomain =
        useForkJoin ? HelixFj_RegisterWorkerDomain(&heap->fjPool, workerId)
                    : 0U;
    bool includeSoftCards =
        !atomic_load_explicit(&heap->clearSoftReferences, memory_order_acquire);
    size_t localDirtyCardsScanned = 0U;
    uint64_t localStallSpins = 0ULL;

    // Step 0: Resolve Init-Young STW conservative root words targeting
    // exact-traced non-leaf `HELIX_CSET_YOUNG_PINNED` regions in parallel
    // outside STW (`HelixHeap_FindObjectContaining` -> `youngPinLiveBitmap` ->
    // `youngWorkQueue`), replacing blind `YOUNG_FULL_SCAN` sweeps of dead
    // sibling objects in shared `activeYoungPool` regions.
    if (!skipCardScan && heap->youngPinnedRootWords != NULL &&
        !atomic_load_explicit(&heap->youngPinnedRootOverflow,
                              memory_order_acquire)) {
        uint32_t rootCount = atomic_load_explicit(&heap->youngPinnedRootCount,
                                                  memory_order_acquire);
        if (rootCount > HELIX_YOUNG_PINNED_ROOT_CAP) {
            rootCount = HELIX_YOUNG_PINNED_ROOT_CAP;
        }
        if (rootCount > 0U) {
            enum { HELIX_YOUNG_PINNED_ROOT_BATCH = 8U };
            for (;;) {
                if (UNLIKELY(stwBudget != NULL &&
                             (uint64_t)Time_current_nanos() >=
                                 stwBudget->deadlineNs)) {
                    stwBudget->exhausted = true;
                    break;
                }
                uint32_t start = atomic_fetch_add_explicit(
                    &heap->youngPinnedRootCursor,
                    (uint32_t)HELIX_YOUNG_PINNED_ROOT_BATCH,
                    memory_order_relaxed);
                if (start >= rootCount) {
                    break;
                }
                uint32_t end = start + (uint32_t)HELIX_YOUNG_PINNED_ROOT_BATCH;
                if (end > rootCount) {
                    end = rootCount;
                }
                uintptr_t lastW = 0U;
                for (uint32_t idx = start; idx < end; idx++) {
                    uintptr_t w = heap->youngPinnedRootWords[idx];
                    if (w == 0U || w == lastW ||
                        !HelixHeap_ContainsAddr(heap, w)) {
                        continue;
                    }
                    lastW = w;
                    uint32_t wRIdx = HelixHeap_RegionIndex(heap, w);
                    if (UNLIKELY(wRIdx >= committed)) {
                        continue;
                    }
                    if (!HelixHeap_IsYoungPinnedCSet(atomic_load_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[wRIdx],
                            memory_order_relaxed)) ||
                        HelixRegion_HasFlagRelaxed(&heap->regions[wRIdx],
                                                   HELIX_REGION_FLAG_LEAF)) {
                        continue;
                    }
                    // Fast already-marked short-circuit: `youngPinLiveBitmap`
                    // bits are only ever set at exact object base granules, so
                    // an already-marked aligned root word skips walking the
                    // TLAB slice completely.
                    if ((w & ~HELIX_ALLOC_ALIGNMENT_MASK) == 0U &&
                        HelixBitmap_TestRelaxed(
                            &heap->youngPinLiveBitmap,
                            HelixHeap_GranuleIndex(heap, w))) {
                        continue;
                    }
                    // `HELIX_CSET_YOUNG_PINNED` regions are frozen at
                    // Init-Young STW (no mutator allocates into them;
                    // `!oldActive`), so caching 512B object-start anchors in
                    // `allocBitmap` is monotonic and avoids re-walking TLAB
                    // slices for sibling stack roots.
                    Object *obj = HelixHeap_FindObjectContainingEx(
                        heap, w, /*allowAnchorBackfill=*/true);
                    if (obj != NULL) {
                        uint32_t objRIdx =
                            HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                        if (LIKELY(objRIdx < committed &&
                                   HelixHeap_IsYoungPinnedCSet(
                                       atomic_load_explicit(
                                           (_Atomic(uint8_t) *)&heap
                                               ->csetTable[objRIdx],
                                           memory_order_relaxed)))) {
                            (void)HelixCollector_MarkYoungPinnedObject(
                                heap, obj, objRIdx, &local,
                                !oldReclaimed || oldLiveValid);
                        }
                    }
                }
            }
            if (isParallel) {
                HelixLocalStack_ShareHalf(&local);
            }
        }
    }

    uint32_t step1Iters = 0U;
    size_t prevBudgetDirtyCards = 0U;
    for (; !skipCardScan && (stwBudget == NULL || !stwBudget->exhausted);) {
        // A sweep of clean cards evacuates nothing and would let an aborting
        // thread wait.
        HelixYoungEdgeQueue_LeaveStripe(&edges);
        if (UNLIKELY(stwBudget != NULL)) {
            bool cardsGrew = (localDirtyCardsScanned > prevBudgetDirtyCards);
            prevBudgetDirtyCards = localDirtyCardsScanned;
            if (localDirtyCardsScanned >= stwBudget->maxDirtyCards ||
                stats.copiedBytes >= stwBudget->maxCopiedBytes ||
                (((step1Iters++ & 15U) == 15U || cardsGrew) &&
                 (uint64_t)Time_current_nanos() >= stwBudget->deadlineNs)) {
                stwBudget->exhausted = true;
                break;
            }
        }
        if (isConcurrent && isParallel) {
            helixYoungYieldIfStopPending(heap, &edges, &specialBatch,
                                         &coOldLiveCache);
        }
        size_t cur = 0U;
        size_t scanEnd = 0U;
        uint32_t rIdx = 0U;
        HelixRegion *reg = NULL;
        HelixRegionState st = HELIX_REGION_FREE;
        size_t activeEnd = 0U;

        uint32_t qUnit = 0U;
        if (useForkJoin && HelixFj_ClaimOwn(&heap->fjPool, workerId, &qUnit)) {
            cur = ((size_t)qUnit) << 6;
            scanEnd = cur + fineBatch;
            if (scanEnd > totalCards) {
                scanEnd = totalCards;
            }
            rIdx = (uint32_t)(cur >> cardsPerRegionShift);
            if (UNLIKELY(rIdx >= committed)) {
                continue;
            }
            reg = &heap->regions[rIdx];
            st = (HelixRegionState)atomic_load_explicit(&reg->state,
                                                        memory_order_acquire);
            if (HelixRegion_IsInactiveState(st) ||
                HelixRegion_HasFlag(reg, HELIX_REGION_FLAG_LEAF) ||
                heap->csetTable[rIdx] == HELIX_CSET_YOUNG ||
                HelixHeap_IsYoungPinnedCSet(heap->csetTable[rIdx])) {
                continue;
            }
            size_t regionBaseCard = (size_t)rIdx << cardsPerRegionShift;
            activeEnd = regionBaseCard + cardsPerRegion;
            if (activeEnd > totalCards) {
                activeEnd = totalCards;
            }
            if (st != HELIX_REGION_HUMONGOUS_START &&
                st != HELIX_REGION_HUMONGOUS_CONT) {
                uintptr_t rBase =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
                uintptr_t rTop =
                    atomic_load_explicit(&reg->top, memory_order_acquire);
                size_t usedBytes = (rTop > rBase) ? (size_t)(rTop - rBase) : 0U;
                size_t usedCards =
                    (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
                size_t topCard = regionBaseCard + usedCards;
                if (topCard < activeEnd) {
                    activeEnd = topCard;
                }
            }
            if (scanEnd > activeEnd) {
                scanEnd = activeEnd;
            }
            if (cur >= scanEnd) {
                continue;
            }
            goto scan_active_slice;
        }

        cur =
            atomic_load_explicit(&heap->youngCardCursor, memory_order_relaxed);
        if (cur >= totalCards) {
            if (useForkJoin &&
                HelixFj_TryStealHalfNuma(&heap->fjPool, workerId, fjDomain)) {
                continue;
            }
            break;
        }

        rIdx = (uint32_t)(cur >> cardsPerRegionShift);
        size_t regionBaseCard = (size_t)rIdx << cardsPerRegionShift;
        size_t regionEndCard = regionBaseCard + cardsPerRegion;
        if (regionEndCard > totalCards)
            regionEndCard = totalCards;

        if (UNLIKELY(rIdx >= committed)) {
            // `totalCards == committed_at_InitYoungSTW << cardsPerRegionShift`
            // and `committedRegions` never shrinks during Young GC; advance
            // non-destructively to `totalCards` if ever reached defensively.
            atomic_compare_exchange_weak_explicit(
                &heap->youngCardCursor, &cur, totalCards, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        reg = &heap->regions[rIdx];
        st = (HelixRegionState)atomic_load_explicit(&reg->state,
                                                    memory_order_acquire);

        // Fast Gear 1: Contiguous Inactive (FREE/RECLAIMING) or Chez OLD_LEAF
        // run -> 1-cycle `scannableRegionBitmap` ctzll leap + single CAS.
        if (HelixRegion_IsInactiveState(st) ||
            HelixRegion_HasFlag(reg, HELIX_REGION_FLAG_LEAF)) {
            uint32_t nextR = helixFindNextScannableRegion(
                heap, rIdx + 1U, committed, /*excludeYoung=*/false);
            while (nextR < committed) {
                HelixRegion *nr = &heap->regions[nextR];
                HelixRegionState nst = (HelixRegionState)atomic_load_explicit(
                    &nr->state, memory_order_acquire);
                if (!HelixRegion_IsInactiveState(nst) &&
                    !HelixRegion_HasFlag(nr, HELIX_REGION_FLAG_LEAF)) {
                    break;
                }
                nextR = helixFindNextScannableRegion(heap, nextR + 1U,
                                                     committed, false);
            }
            size_t skipTarget = (size_t)nextR << cardsPerRegionShift;
            if (skipTarget > totalCards)
                skipTarget = totalCards;
            atomic_compare_exchange_weak_explicit(
                &heap->youngCardCursor, &cur, skipTarget, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        // Compute active populated prefix [regionBaseCard, activeEnd).
        activeEnd = regionEndCard;
        if (st != HELIX_REGION_HUMONGOUS_START &&
            st != HELIX_REGION_HUMONGOUS_CONT) {
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            uintptr_t rTop =
                atomic_load_explicit(&reg->top, memory_order_acquire);
            size_t usedBytes = (rTop > rBase) ? (size_t)(rTop - rBase) : 0U;
            size_t usedCards =
                (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
            size_t topCard = regionBaseCard + usedCards;
            if (topCard < activeEnd) {
                activeEnd = topCard;
            }
        }

        // Fast Gear 2: Unallocated tail [activeEnd, regionEndCard) -> single
        // CAS.
        if (cur >= activeEnd) {
            atomic_compare_exchange_weak_explicit(
                &heap->youngCardCursor, &cur, regionEndCard,
                memory_order_relaxed, memory_order_relaxed);
            continue;
        }

        {
            uint8_t rCset = heap->csetTable[rIdx];
            if (rCset == HELIX_CSET_YOUNG ||
                HelixHeap_IsYoungPinnedCSet(rCset)) {
                size_t step =
                    !oldActive ? HELIX_CARD_CSET_CLEAR_BATCH : fineBatch;
                scanEnd = cur + step;
                if (scanEnd > activeEnd)
                    scanEnd = activeEnd;
                size_t nextCsetCursor =
                    (scanEnd >= activeEnd) ? regionEndCard : scanEnd;
                if (!atomic_compare_exchange_weak_explicit(
                        &heap->youngCardCursor, &cur, nextCsetCursor,
                        memory_order_relaxed, memory_order_relaxed)) {
                    localStallSpins++;
                    Helix_CpuPause();
                    continue;
                }
                if (UNLIKELY(oldActive)) {
                    size_t k = cur;
                    size_t alignedStart = (k + 63U) & ~(size_t)63U;
                    size_t prefixEnd =
                        alignedStart < scanEnd ? alignedStart : scanEnd;
                    while (k < prefixEnd) {
                        k = HelixSimd_FindNextDirtyCard(heap->cardSnapshot, k,
                                                        prefixEnd);
                        if (k >= prefixEnd)
                            break;
                        uint8_t sv = heap->cardSnapshot[k];
                        youngCleanSnapshotCard(heap, k);
                        if (sv == HELIX_CARD_DIRTY) {
                            HelixHeap_MarkOldDeltaCard(heap, k);
                        }
                        k++;
                    }
                    for (; k + 64U <= scanEnd; k += 64U) {
                        uint64_t dirtyMask = 0ULL;
                        if (HelixSimd_ClearSnapAndExtractDirty64(
                                &heap->cardSnapshot[k], &dirtyMask) &&
                            dirtyMask != 0ULL) {
                            HelixHeap_MarkOldDeltaCardMask64(heap, k,
                                                             dirtyMask);
                        }
                    }
                    while (k < scanEnd) {
                        k = HelixSimd_FindNextDirtyCard(heap->cardSnapshot, k,
                                                        scanEnd);
                        if (k >= scanEnd)
                            break;
                        uint8_t sv = heap->cardSnapshot[k];
                        youngCleanSnapshotCard(heap, k);
                        if (sv == HELIX_CARD_DIRTY) {
                            HelixHeap_MarkOldDeltaCard(heap, k);
                        }
                        k++;
                    }
                } else {
                    memset(&heap->cardSnapshot[cur], 0, scanEnd - cur);
                }
                continue;
            }
        }

        // Fine Gear claim inside active scannable region `rIdx`:
        // Always claim 64 cards (32 KiB, 64B cache-line aligned) per cursor
        // advance so concentrated 32-bit compressed Object[] arrays (e.g.
        // 16k-entry session tables spanning 64 KiB = 128 cards -> 33+ MiB of
        // Young ByteArray targets) fan out across sibling cores at t = 0
        // instead of landing both halves inside a single 256-card claim.
        // PITFALL: Do NOT subdivide 64-card claims into 16-card ForkJoin
        // sub-quanta via `fjPool`; doing so breaks 64-byte SIMD card-snapshot
        // alignment, quadruples `fjPool` atomic traffic, increases card-scan
        // skew, and cuts 256 MiB ceiling throughput by ~12%.
        _Static_assert(HELIX_CARD_FINE_BATCH == 64U,
                       "ForkJoin Young card quanta assume 64-card Fine Gear");
        _Static_assert(
            (HELIX_CARD_CSET_CLEAR_BATCH & 63U) == 0U,
            "CSet clear batch must preserve 64-card cursor alignment");
        size_t maxClaim = fineBatch;
        size_t claimEnd = cur + maxClaim;
        if (claimEnd > activeEnd)
            claimEnd = activeEnd;
        // Never materialize an unmaterialized region bitmap inside the bounded
        // micro-Young STW fast path (including `YOUNG_FULL_SCAN` regions): bail
        // out cleanly BEFORE advancing `youngCardCursor` so concurrent workers
        // materialize & scan `[cur, ...)` and `deferredCount` stays strictly 0.
        if (UNLIKELY(
                stwBudget != NULL &&
                atomic_load_explicit(&reg->bitmapState, memory_order_acquire) !=
                    HELIX_BM_FULL &&
                (HelixRegion_HasFlag(reg, HELIX_REGION_FLAG_YOUNG_FULL_SCAN) ||
                 HelixSimd_FindNextDirtyCard(heap->cardSnapshot, cur,
                                             claimEnd) < claimEnd))) {
            stwBudget->exhausted = true;
            break;
        }
        size_t nextCursor = (claimEnd >= activeEnd) ? regionEndCard : claimEnd;
        if (!atomic_compare_exchange_weak_explicit(
                &heap->youngCardCursor, &cur, nextCursor, memory_order_relaxed,
                memory_order_relaxed)) {
            localStallSpins++;
            Helix_CpuPause();
            continue;
        }
        if (useForkJoin) {
            assert((cur & 63U) == 0U);
            uint32_t qStart = (uint32_t)(cur >> 6);
            uint32_t qEnd = (uint32_t)((claimEnd + fineBatch - 1U) >> 6);
            if (qEnd > qStart + 1U) {
                HelixFj_Publish(&heap->fjPool, workerId, qStart + 1U, qEnd);
            }
            scanEnd = cur + fineBatch;
            if (scanEnd > claimEnd)
                scanEnd = claimEnd;
        } else {
            scanEnd = claimEnd;
        }

    scan_active_slice:
        // Active OLD / HUMONGOUS / Pinned or Overflow YOUNG slice [c, scanEnd):
        // sweep with 64B cache-line SIMD/SWAR. When
        // `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` is set (pinned or partial-CSet
        // overflow Young region stamped in O(1) inside Init-Young STW), sweep
        // every populated card in `[cur, scanEnd)` without skipping clean
        // `cardSnapshot` bytes while still clearing any non-zero `cardSnapshot`
        // entries and propagating genuine `HELIX_CARD_DIRTY` cards into
        // `oldDeltaCards` when `oldActive`. When preempting active Old Group
        // Phase 4, union-scan `cardSnapshot | oldGroupCardSnapshot` while
        // clearing ONLY `cardSnapshot` (never `oldGroupCardSnapshot`).
        {
            const bool fullYoungScan =
                HelixRegion_HasFlag(reg, HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
            size_t c = cur;
            while (c < scanEnd) {
                if (!fullYoungScan) {
                    c = oldGroupSnap != NULL
                            ? HelixSimd_FindNextDirtyCardPair(
                                  heap->cardSnapshot, oldGroupSnap, c, scanEnd)
                            : HelixSimd_FindNextDirtyCard(heap->cardSnapshot, c,
                                                          scanEnd);
                    if (c >= scanEnd) {
                        break;
                    }
                }

                uintptr_t cardStart = HelixHeap_AddrForCard(heap, c);
                if (UNLIKELY(atomic_load_explicit(&reg->bitmapState,
                                                  memory_order_acquire) !=
                             HELIX_BM_FULL)) {
                    // PITFALL: Newly in-place-tenured OLD regions (promoted
                    // from pinned Young inside Init-Young STW with
                    // `HELIX_REGION_FLAG_YOUNG_FULL_SCAN`) still hold
                    // `HELIX_BM_ANCHORS_ONLY`. Sweeping them linearly avoids
                    // worker materialization spin-waits and 512+ per-card
                    // `scanCardPreciseSlotsEx` calls regardless of
                    // `lowSurvival`. Restrict strictly to `tams <= regionBase`
                    // (zero pre-TAMS dead corpses) and `cset != HELIX_CSET_OLD`
                    // (zero Old From-Space forwarded shells); any later cycle
                    // with sparse dirty cards (`fullYoungScan == false`) lazily
                    // materializes once to `HELIX_BM_FULL`.
                    const bool linearFullScanOld =
                        fullYoungScan && st == HELIX_REGION_OLD &&
                        atomic_load_explicit(&reg->tams,
                                             memory_order_acquire) <=
                            HelixRegion_Base(heap->heapBase, heap->regionShift,
                                             rIdx) &&
                        atomic_load_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                            memory_order_relaxed) != HELIX_CSET_OLD;
                    if (linearFullScanOld ||
                        (lowSurvival && st != HELIX_REGION_OLD)) {
                        size_t runEnd = c;
                        if (fullYoungScan) {
                            runEnd = scanEnd;
                        } else {
                            while (runEnd < scanEnd &&
                                   (heap->cardSnapshot[runEnd] != 0 ||
                                    (oldGroupSnap != NULL &&
                                     oldGroupSnap[runEnd] != 0))) {
                                runEnd++;
                            }
                        }
                        size_t runLen = runEnd - c;
                        if (linearFullScanOld || runLen >= 16U ||
                            (c == cur && runEnd == activeEnd)) {
                            // Clear only non-zero `cardSnapshot` bytes so clean
                            // demand-zero card pages incur 0 write faults, and
                            // preserve genuine `HELIX_CARD_DIRTY` cards into
                            // `oldDeltaCards` when `oldActive`.
                            size_t k = c;
                            if (LIKELY((k & 63U) == 0U && k + 64U <= runEnd)) {
                                for (; k + 64U <= runEnd; k += 64U) {
                                    uint64_t dirtyMask = 0ULL;
                                    if (HelixSimd_ClearSnapAndExtractDirty64(
                                            &heap->cardSnapshot[k],
                                            &dirtyMask) &&
                                        UNLIKELY(oldActive &&
                                                 dirtyMask != 0ULL)) {
                                        HelixHeap_MarkOldDeltaCardMask64(
                                            heap, k, dirtyMask);
                                    }
                                }
                            }
                            for (; k < runEnd;) {
                                k = HelixSimd_FindNextDirtyCard(
                                    heap->cardSnapshot, k, runEnd);
                                if (k >= runEnd) {
                                    break;
                                }
                                uint8_t sv = heap->cardSnapshot[k];
                                youngCleanSnapshotCard(heap, k);
                                if (UNLIKELY(oldActive &&
                                             sv == HELIX_CARD_DIRTY)) {
                                    HelixHeap_MarkOldDeltaCard(heap, k);
                                }
                                k++;
                            }
                            uintptr_t rangeEnd =
                                HelixHeap_AddrForCard(heap, runEnd);
                            YoungSlotCtx sctx = {
                                .keepCardDirty = false,
                                .keepOldDeltaDirty = false,
                                .markSlotCardDirectly = true,
                                .verifiedObjectStart =
                                    !oldReclaimed || oldLiveValid,
                                .lastDirtyCard = SIZE_MAX,
                                .oldGcActive = oldActive,
                                .oldGroupEvacActive = oldGroupActive,
                                .oldMarkingActive = oldMarking,
                                .fromEvacuatedCopy = false,
                                .youngStack = &local,
                                .youngWeakStack = &youngWeakStack,
                                .stats = &stats,
                                .oldMarkStack = oldMarking ? &coOldStack : NULL,
                                .oldMarkYoungStack =
                                    oldMarking ? &coOldYoungStack : NULL,
                                .oldWeakStack =
                                    oldMarking ? &coOldWeakStack : NULL,
                                .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
                                .oldLiveCache =
                                    oldMarking ? &coOldLiveCache : NULL,
                                .youngPlabs = youngPlabs,
                                .oldPlab = oldPlab,
                                .oldLeafPlab = oldLeafPlab,
                                .specialBatch = &specialBatch,
                                .edges = &edges,
                            };
                            helix_scanYoungRangePreciseSlotsEx(
                                heap, rIdx, cardStart, rangeEnd, 0,
                                includeSoftCards, HELIX_VISIT_YOUNG_CARD,
                                oldLiveValid, youngVisitSlot, &sctx);
                            localDirtyCardsScanned += runLen;
                            c = runEnd;
                            continue;
                        }
                    }
                    if (!HelixHeap_TryEnsureRegionBitmapMaterialized(heap,
                                                                     rIdx)) {
                        bool alreadyDeferredRegion = false;
                        for (size_t di = 0U; di < deferredCount; di++) {
                            if (deferred[di].regionId == rIdx) {
                                alreadyDeferredRegion = true;
                                break;
                            }
                        }
                        if (deferredCount >= 4U || alreadyDeferredRegion) {
                            HelixYoungEdgeQueue_LeaveStripe(&edges);
                            HelixHeap_EnsureRegionBitmapMaterialized(heap,
                                                                     rIdx);
                            goto scan_card_now;
                        }
                        deferred[deferredCount].start = c;
                        deferred[deferredCount].end = scanEnd;
                        deferred[deferredCount].regionId = rIdx;
                        deferredCount++;
                        break;
                    }
                }

            scan_card_now:;
                {
                    uint8_t snapVal = heap->cardSnapshot[c];
                    if (snapVal != HELIX_CARD_CLEAN) {
                        youngCleanSnapshotCard(heap, c);
                        if (UNLIKELY(oldActive &&
                                     snapVal == HELIX_CARD_DIRTY)) {
                            HelixHeap_MarkOldDeltaCard(heap, c);
                        }
                    }
                    bool cardVerified = (st == HELIX_REGION_HUMONGOUS_START ||
                                         st == HELIX_REGION_HUMONGOUS_CONT) ||
                                        !oldReclaimed || oldLiveValid;
                    YoungSlotCtx sctx = {
                        .keepCardDirty = false,
                        .keepOldDeltaDirty = false,
                        .markSlotCardDirectly = false,
                        .verifiedObjectStart = cardVerified,
                        .lastDirtyCard = SIZE_MAX,
                        .oldGcActive = oldActive,
                        .oldGroupEvacActive = oldGroupActive,
                        .oldMarkingActive = oldMarking,
                        .fromEvacuatedCopy = false,
                        .youngStack = &local,
                        .youngWeakStack = &youngWeakStack,
                        .stats = &stats,
                        .oldMarkStack = oldMarking ? &coOldStack : NULL,
                        .oldMarkYoungStack =
                            oldMarking ? &coOldYoungStack : NULL,
                        .oldWeakStack = oldMarking ? &coOldWeakStack : NULL,
                        .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
                        .oldLiveCache = oldMarking ? &coOldLiveCache : NULL,
                        .youngPlabs = youngPlabs,
                        .oldPlab = oldPlab,
                        .oldLeafPlab = oldLeafPlab,
                        .specialBatch = &specialBatch,
                        .edges = &edges,
                    };
                    scanCardPreciseSlotsEx(heap, c, 0, includeSoftCards,
                                           HELIX_VISIT_YOUNG_CARD, oldLiveValid,
                                           youngVisitSlot, &sctx);
                    if (UNLIKELY(sctx.keepOldDeltaDirty &&
                                 st != HELIX_REGION_YOUNG &&
                                 st != HELIX_REGION_YOUNG_SURVIVOR)) {
                        HelixHeap_MarkOldDeltaCard(heap, c);
                    }
                    if (sctx.keepCardDirty) {
                        if (UNLIKELY(oldActive)) {
                            HelixBarrier_MarkCardYoungOnly(heap->cardTable, c);
                        } else {
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&heap->cardTable[c],
                                HELIX_CARD_DIRTY, memory_order_release);
                        }
                    }
                    localDirtyCardsScanned++;
                    if (isParallel && ((c & 15U) == 15U)) {
                        HelixLocalStack_ShareHalf(&local);
                    }
                    c++;
                }
            }
        }
        if (isParallel) {
            HelixLocalStack_ShareHalf(&local);
        }
    }
    if (useForkJoin) {
        HelixFj_Clear(&heap->fjPool, workerId);
    }

    // Step 2 + Step 2b + parallel termination rendezvous:
    // Drain thread-local & shared Young evacuation work queues with an 8-slot
    // software prefetch ring (hiding 70-100 ns DRAM pointer-chase latency),
    // card-aligned binary strip-mining for huge To-Space `Object[]` arrays
    // (`youngEvacArraySliceQueue`), O(log P) half-chunk sharing, and active
    // worker termination rendezvous (`youngEvacWorkingWorkers`).
    uint32_t step2Objs = 0U;
    for (; stwBudget == NULL || !stwBudget->exhausted;) {
        if (isConcurrent && isParallel) {
            helixYoungYieldIfStopPending(heap, &edges, &specialBatch,
                                         &coOldLiveCache);
        }
        for (;;) {
            if (UNLIKELY(stwBudget != NULL && (step2Objs & 31U) == 31U)) {
                if (step2Objs >= stwBudget->maxStep2Objs ||
                    stats.copiedBytes >= stwBudget->maxCopiedBytes ||
                    (uint64_t)Time_current_nanos() >= stwBudget->deadlineNs) {
                    stwBudget->exhausted = true;
                    break;
                }
            }
            if (isConcurrent && isParallel &&
                UNLIKELY((step2Objs & 63U) == 63U)) {
                helixYoungYieldIfStopPending(heap, &edges, &specialBatch,
                                             &coOldLiveCache);
            }
            // The targets of the slots of an object, not the object itself,
            // were just prefetched: the copy at the top is still in the cache.
            void *rawEntry = HelixLocalStack_Pop(&local);
            if (rawEntry == NULL) {
                if (edges.count == 0U) {
                    break;
                }
                youngEvacuateOldestEdge(heap, &edges);
                continue;
            }
            step2Objs++;

            uintptr_t rawBits = (uintptr_t)rawEntry;
            bool itemVerified =
                ((rawBits & HELIX_YOUNG_ITEM_VERIFIED_TAG) != 0U) ||
                !oldReclaimed;
            Object *obj = HelixObject_ResolveForwarded(
                (Object *)(rawBits & ~HELIX_YOUNG_ITEM_VERIFIED_TAG));
            if (!HelixHeap_ContainsPtr(heap, obj))
                continue;
            uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            HelixRegionState objSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[objRIdx].state, memory_order_relaxed);
            bool objNeedsCard = (objSt == HELIX_REGION_OLD ||
                                 objSt == HELIX_REGION_HUMONGOUS_START ||
                                 HelixRegion_HasFlagRelaxed(
                                     &heap->regions[objRIdx],
                                     HELIX_REGION_FLAG_YOUNG_PIN_TENURING));
            YoungSlotCtx sctx = {
                .keepCardDirty = false,
                .keepOldDeltaDirty = false,
                .markSlotCardDirectly = objNeedsCard,
                .verifiedObjectStart = itemVerified,
                .lastDirtyCard = SIZE_MAX,
                .oldGcActive = oldActive,
                .oldGroupEvacActive = oldGroupActive,
                .oldMarkingActive = oldMarking,
                .fromEvacuatedCopy = true,
                .youngStack = &local,
                .youngWeakStack = &youngWeakStack,
                .stats = &stats,
                .oldMarkStack = oldMarking ? &coOldStack : NULL,
                .oldMarkYoungStack = oldMarking ? &coOldYoungStack : NULL,
                .oldWeakStack = oldMarking ? &coOldWeakStack : NULL,
                .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
                .oldLiveCache = oldMarking ? &coOldLiveCache : NULL,
                .youngPlabs = youngPlabs,
                .oldPlab = oldPlab,
                .oldLeafPlab = oldLeafPlab,
                .specialBatch = &specialBatch,
                .edges = &edges,
            };
            uintptr_t oh = HelixObject_LoadHeaderAcquire(obj);
            if (UNLIKELY(oh == 0U || HelixObject_IsForwardedWord(oh))) {
                continue;
            }
            Rtti *oRtti = HelixObject_RttiFromHeader(oh);
            if (isParallel &&
                UNLIKELY(Rtti_HasFlag(oRtti, RTTI_FLAG_IS_ARRAY) &&
                         Rtti_ArrayScan(oRtti) == RTTI_ARRAY_SCAN_REFERENCES)) {
                ArrayHeader *ah = (ArrayHeader *)obj;
                size_t len = (size_t)ah->length;
                if (UNLIKELY(len > HELIX_ARRAY_SLICE_THRESHOLD) &&
                    len <= (size_t)UINT32_MAX) {
                    HelixArraySlice rem = {
                        .array = (void *)obj,
                        .startIdx = (uint32_t)HELIX_ARRAY_SLICE_THRESHOLD,
                        .endIdx = (uint32_t)len,
                        .srcRegion = objRIdx,
                        .flags =
                            itemVerified ? HELIX_ARRAY_SLICE_FLAG_VERIFIED : 0U,
                    };
                    HelixArraySliceQueue_Push(&heap->youngEvacArraySliceQueue,
                                              rem);
                    youngVisitArrayRange(heap, ah, 0U,
                                         HELIX_ARRAY_SLICE_THRESHOLD, &sctx,
                                         &local, true);
                    HelixLocalStack_ShareHalf(&local);
                    continue;
                }
            }
            bool includeSoft = !helix_shouldDeferReferenceKind(
                heap, Rtti_ReferenceKind(oRtti));
            visitObjectPreciseSlotsRangeWithHeader(
                heap, obj, oh, 0, UINTPTR_MAX, includeSoft,
                HELIX_VISIT_YOUNG_CARD, youngVisitSlot, &sctx);
            if (isParallel) {
                HelixLocalStack_ShareHalf(&local);
            }
        }

        if (UNLIKELY(stwBudget != NULL && stwBudget->exhausted)) {
            break;
        }

        // Drain huge To-Space Object[] array slices with card-aligned binary
        // halving so all cores share giant arrays immediately.
        HelixArraySlice ySlice;
        if (HelixArraySliceQueue_Pop(&heap->youngEvacArraySliceQueue,
                                     &ySlice)) {
            while (isParallel && (ySlice.endIdx - ySlice.startIdx) >
                                     HELIX_ARRAY_SLICE_THRESHOLD) {
                uint64_t half =
                    (uint64_t)(ySlice.endIdx - ySlice.startIdx) >> 1;
                uint64_t mid64 = ((uint64_t)ySlice.startIdx + half +
                                  (uint64_t)HELIX_CARD_REF_ELEMS - 1ULL) &
                                 ~((uint64_t)HELIX_CARD_REF_ELEMS - 1ULL);
                if (mid64 <= (uint64_t)ySlice.startIdx ||
                    mid64 >= (uint64_t)ySlice.endIdx) {
                    break;
                }
                uint32_t mid = (uint32_t)mid64;
                HelixArraySlice right = ySlice;
                right.startIdx = mid;
                HelixArraySliceQueue_Push(&heap->youngEvacArraySliceQueue,
                                          right);
                ySlice.endIdx = mid;
            }
            Object *arrObj = (Object *)ySlice.array;
            uintptr_t arrHdr = HelixObject_LoadHeaderAcquire(arrObj);
            if (UNLIKELY(arrHdr == 0U || HelixObject_IsForwardedWord(arrHdr))) {
                continue;
            }
            step2Objs++;
            ArrayHeader *ah = (ArrayHeader *)arrObj;
            HelixRegionState objSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[ySlice.srcRegion].state, memory_order_acquire);
            if (UNLIKELY(HelixRegion_IsInactiveState(objSt))) {
                continue;
            }
            bool objNeedsCard = (objSt == HELIX_REGION_OLD ||
                                 objSt == HELIX_REGION_HUMONGOUS_START ||
                                 HelixRegion_HasFlagRelaxed(
                                     &heap->regions[ySlice.srcRegion],
                                     HELIX_REGION_FLAG_YOUNG_PIN_TENURING));
            bool sliceVerified =
                ((ySlice.flags & HELIX_ARRAY_SLICE_FLAG_VERIFIED) != 0U) ||
                !oldReclaimed;
            YoungSlotCtx sctx = {
                .keepCardDirty = false,
                .keepOldDeltaDirty = false,
                .markSlotCardDirectly = objNeedsCard,
                .verifiedObjectStart = sliceVerified,
                .lastDirtyCard = SIZE_MAX,
                .oldGcActive = oldActive,
                .oldGroupEvacActive = oldGroupActive,
                .oldMarkingActive = oldMarking,
                .fromEvacuatedCopy = true,
                .youngStack = &local,
                .youngWeakStack = &youngWeakStack,
                .stats = &stats,
                .oldMarkStack = oldMarking ? &coOldStack : NULL,
                .oldMarkYoungStack = oldMarking ? &coOldYoungStack : NULL,
                .oldWeakStack = oldMarking ? &coOldWeakStack : NULL,
                .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
                .oldLiveCache = oldMarking ? &coOldLiveCache : NULL,
                .youngPlabs = youngPlabs,
                .oldPlab = oldPlab,
                .oldLeafPlab = oldLeafPlab,
                .specialBatch = &specialBatch,
                .edges = &edges,
            };
            youngVisitArrayRange(heap, ah, (size_t)ySlice.startIdx,
                                 (size_t)ySlice.endIdx, &sctx, &local,
                                 isParallel);
            if (isParallel) {
                HelixLocalStack_ShareHalf(&local);
            }
            continue;
        }

        if (UNLIKELY(deferredCount > 0)) {
            for (size_t di = 0; di < deferredCount; di++) {
                size_t dStart = deferred[di].start;
                size_t dEnd = deferred[di].end;
                uint32_t dRegId = deferred[di].regionId;
                assert(dRegId < committed);
                bool fullYoungScan =
                    (dRegId < committed) &&
                    HelixRegion_HasFlag(&heap->regions[dRegId],
                                        HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
                for (size_t c = dStart; c < dEnd; c++) {
                    uint8_t snapVal = heap->cardSnapshot[c];
                    if (!fullYoungScan && snapVal == HELIX_CARD_CLEAN &&
                        (oldGroupSnap == NULL || oldGroupSnap[c] == 0))
                        continue;
                    uintptr_t cardStart = HelixHeap_AddrForCard(heap, c);
                    uint32_t rIdx = HelixHeap_RegionIndex(heap, cardStart);
                    if (rIdx >= committed)
                        continue;
                    HelixRegionState st =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[rIdx].state, memory_order_acquire);
                    if (HelixRegion_IsInactiveState(st) ||
                        HelixRegion_HasFlag(&heap->regions[rIdx],
                                            HELIX_REGION_FLAG_LEAF) ||
                        heap->csetTable[rIdx] == HELIX_CSET_YOUNG ||
                        HelixHeap_IsYoungPinnedCSet(heap->csetTable[rIdx])) {
                        continue;
                    }
                    if (snapVal != HELIX_CARD_CLEAN) {
                        youngCleanSnapshotCard(heap, c);
                        if (UNLIKELY(oldActive &&
                                     snapVal == HELIX_CARD_DIRTY)) {
                            HelixHeap_MarkOldDeltaCard(heap, c);
                        }
                    }
                    if (UNLIKELY(atomic_load_explicit(
                                     &heap->regions[rIdx].bitmapState,
                                     memory_order_acquire) != HELIX_BM_FULL)) {
                        HelixYoungEdgeQueue_LeaveStripe(&edges);
                        HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
                    }
                    bool cardVerified = (st == HELIX_REGION_HUMONGOUS_START ||
                                         st == HELIX_REGION_HUMONGOUS_CONT) ||
                                        !oldReclaimed || oldLiveValid;
                    YoungSlotCtx sctx = {
                        .keepCardDirty = false,
                        .keepOldDeltaDirty = false,
                        .markSlotCardDirectly = false,
                        .verifiedObjectStart = cardVerified,
                        .lastDirtyCard = SIZE_MAX,
                        .oldGcActive = oldActive,
                        .oldGroupEvacActive = oldGroupActive,
                        .oldMarkingActive = oldMarking,
                        .fromEvacuatedCopy = false,
                        .youngStack = &local,
                        .youngWeakStack = &youngWeakStack,
                        .stats = &stats,
                        .oldMarkStack = oldMarking ? &coOldStack : NULL,
                        .oldMarkYoungStack =
                            oldMarking ? &coOldYoungStack : NULL,
                        .oldWeakStack = oldMarking ? &coOldWeakStack : NULL,
                        .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
                        .oldLiveCache = oldMarking ? &coOldLiveCache : NULL,
                        .youngPlabs = youngPlabs,
                        .oldPlab = oldPlab,
                        .oldLeafPlab = oldLeafPlab,
                        .specialBatch = &specialBatch,
                        .edges = &edges,
                    };
                    scanCardPreciseSlotsEx(heap, c, 0, includeSoftCards,
                                           HELIX_VISIT_YOUNG_CARD, oldLiveValid,
                                           youngVisitSlot, &sctx);
                    if (UNLIKELY(sctx.keepOldDeltaDirty &&
                                 st != HELIX_REGION_YOUNG &&
                                 st != HELIX_REGION_YOUNG_SURVIVOR)) {
                        HelixHeap_MarkOldDeltaCard(heap, c);
                    }
                    if (sctx.keepCardDirty) {
                        if (UNLIKELY(oldActive)) {
                            HelixBarrier_MarkCardYoungOnly(heap->cardTable, c);
                        } else {
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&heap->cardTable[c],
                                HELIX_CARD_DIRTY, memory_order_release);
                        }
                    }
                    localDirtyCardsScanned++;
                    if (isParallel && ((c & 15U) == 15U)) {
                        HelixLocalStack_ShareHalf(&local);
                    }
                }
                if (isParallel) {
                    HelixLocalStack_ShareHalf(&local);
                }
            }
            deferredCount = 0;
            continue;
        }

        if (!isParallel) {
            break;
        }
        assert(edges.count == 0U);
        HelixYoungEdgeQueue_LeaveStripe(&edges);
        HelixLocalStack_Flush(&local);
        if (HelixWorkQueue_ChunkCount(&heap->youngWorkQueue) > 0U ||
            HelixChunkDequePool_HasWork(heap->youngWorkDeque) ||
            HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue) > 0U) {
            continue;
        }

        atomic_fetch_sub_explicit(&heap->youngEvacWorkingWorkers, 1,
                                  memory_order_seq_cst);
        bool resumed = false;
        for (;;) {
            if (HelixWorkQueue_ChunkCount(&heap->youngWorkQueue) > 0U ||
                HelixChunkDequePool_HasWork(heap->youngWorkDeque) ||
                HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue) >
                    0U) {
                atomic_fetch_add_explicit(&heap->youngEvacWorkingWorkers, 1,
                                          memory_order_acq_rel);
                resumed = true;
                break;
            }
            if (atomic_load_explicit(&heap->youngEvacWorkingWorkers,
                                     memory_order_seq_cst) == 0 &&
                (!isConcurrent ||
                 atomic_load_explicit(&heap->youngAssistInFlight,
                                      memory_order_seq_cst) == 0)) {
                if (HelixWorkQueue_ChunkCount(&heap->youngWorkQueue) == 0U &&
                    !HelixChunkDequePool_HasWork(heap->youngWorkDeque) &&
                    HelixArraySliceQueue_Count(
                        &heap->youngEvacArraySliceQueue) == 0U) {
                    if (!isConcurrent ||
                        atomic_load_explicit(&heap->youngAssistInFlight,
                                             memory_order_seq_cst) == 0) {
                        break;
                    }
                } else {
                    atomic_fetch_add_explicit(&heap->youngEvacWorkingWorkers, 1,
                                              memory_order_acq_rel);
                    resumed = true;
                    break;
                }
            }
            localStallSpins++;
            if ((localStallSpins & 255U) == 255U) {
                Helix_MicroYield();
            } else {
                Helix_CpuPause();
            }
        }
        if (!resumed) {
            break;
        }
    }

    if (UNLIKELY(stwBudget != NULL && stwBudget->exhausted)) {
        assert(deferredCount == 0U);
        while (edges.count > 0U) {
            youngEvacuateOldestEdge(heap, &edges);
        }
    }
    assert(edges.count == 0U);
    HelixYoungEdgeQueue_LeaveStripe(&edges);
    HelixLocalStack_Flush(&local);
    HelixLocalStack_Flush(&youngWeakStack);
    HelixLocalStack_Flush(&coOldStack);
    HelixLocalStack_Flush(&coOldYoungStack);
    HelixLocalStack_Flush(&coOldWeakStack);
    HelixSpanLocal_Flush(&coOldSpans);
    HelixLiveBytesCache_Flush(heap, &coOldLiveCache);
    HelixSpecialBatch_Flush(heap, &specialBatch);
    if (stats.copiedBytes > 0) {
        atomic_fetch_add_explicit(&heap->youngEvacCopiedBytes,
                                  stats.copiedBytes, memory_order_relaxed);
    }
    if (stats.promotedBytes > 0) {
        atomic_fetch_add_explicit(&heap->youngPromotedBytes,
                                  stats.promotedBytes, memory_order_relaxed);
    }
    if (stwBudget != NULL) {
        stwBudget->cardsScanned = localDirtyCardsScanned;
    }
    if (!skipCardScan) {
        if (workerId >= 0 && workerId <= HELIX_MAX_GC_THREADS) {
            atomic_store_explicit(&heap->youngWorkerCardsScanned[workerId],
                                  localDirtyCardsScanned, memory_order_release);
        } else if (workerId == HELIX_WORKER_ID_FALLBACK &&
                   (stwBudget == NULL || !stwBudget->exhausted)) {
            // Publish current-cycle single-thread fallback scan telemetry
            // without touching `youngWorkerCardsScanned[]`,
            // `lastYoungCardTotalScanned`, or `workerMetrics[]` (preserving
            // parallel-dispatch skew invariants while keeping `[HELIX_DIAG_YC]`
            // current during Old Phase 1/3).
            atomic_store_explicit(&heap->lastYoungCycleCardsScanned,
                                  localDirtyCardsScanned, memory_order_release);
        }
    }
    HelixHeap_RecordWorkerMetrics(
        heap, workerId,
        skipCardScan ? (uint64_t)step2Objs : (uint64_t)localDirtyCardsScanned,
        (uint64_t)stats.copiedBytes, localStallSpins);
    helix_resetWorkerPlabs(heap);
}

void helix_workerYoungEvac(HelixHeap *heap, int workerId) {
    helix_workerYoungEvacImpl(heap, workerId, /*isConcurrent=*/true,
                              /*skipCardScan=*/false, NULL);
}

// Parallel STW Phase F2a dual-bitmap pruning for exact-traced pinned non-leaf
// Young regions (`HELIX_TASK_STW_PRUNE_PINNED_F2A`): splits large multi-MiB
// region bitmaps across the active STW worker pool in 1024-word (8 KiB) slices
// so 32-128 MiB regions never stall Finish-Young STW on a single thread.
enum {
    HELIX_STW_PRUNE_F2A_CHUNK_WORDS = 1024U,
    HELIX_STW_PRUNE_F2A_PARALLEL_MIN_CHUNKS = 8U,
    HELIX_STW_PRUNE_F2A_INLINE_CAP = 64U
};

typedef struct HelixStwPruneF2aItem {
    size_t wStart;
    size_t wEnd;
    size_t chunkStart;
    size_t chunkEnd;
    bool conservativeKeep;
    _Atomic(uint32_t) anyLive;
} HelixStwPruneF2aItem;

typedef struct HelixStwPruneF2aState {
    HelixStwPruneF2aItem *items;
    uint32_t itemCount;
    size_t totalChunks;
    bool hasOldLiveBm;
    _Atomic(size_t) cursor;
} HelixStwPruneF2aState;

static inline bool helixPrunePinnedF2aWordRange(HelixHeap *heap, size_t wStart,
                                                size_t wEnd,
                                                bool conservativeKeep,
                                                bool hasOldLiveBm) {
    bool anyLive = false;
    if (!conservativeKeep) {
        // `atomic_exchange(csetTable[i], NONE, seq_cst)` did not observe
        // `LATCHED`, so Dekker + GenMC Kernel #42 prove zero concurrent writers
        // can touch `youngPinLiveBitmap`, `allocBitmap`, or `liveBitmap` for
        // region `i` during STW. Process 64B (8 x uint64_t = 4 KiB heap) cache
        // lines via `HelixSimd_PrunePinnedBitmap8STW` (NEON / AVX2 / SSE2) so
        // empty pinned-Eden spans skip dirty stores in ~6 instructions/line.
        _Atomic(uint64_t) *pinWords = heap->youngPinLiveBitmap.words;
        _Atomic(uint64_t) *allocWords = heap->allocBitmap.words;
        _Atomic(uint64_t) *liveWords =
            hasOldLiveBm ? heap->liveBitmap.words : NULL;
        size_t pw = wStart;
        while (pw < wEnd && (pw & 7U) != 0U) {
            uint64_t liveW =
                atomic_load_explicit(&pinWords[pw], memory_order_relaxed);
            if (liveW != 0ULL) {
                anyLive = true;
                atomic_store_explicit(&pinWords[pw], 0ULL,
                                      memory_order_relaxed);
            }
            if (atomic_load_explicit(&allocWords[pw], memory_order_relaxed) !=
                liveW) {
                atomic_store_explicit(&allocWords[pw], liveW,
                                      memory_order_relaxed);
            }
            if (liveWords != NULL) {
                uint64_t oldLiveW =
                    atomic_load_explicit(&liveWords[pw], memory_order_relaxed);
                if ((oldLiveW & ~liveW) != 0ULL) {
                    atomic_store_explicit(&liveWords[pw], oldLiveW & liveW,
                                          memory_order_relaxed);
                }
            }
            pw++;
        }
        while (pw + 8U <= wEnd) {
            if (HelixSimd_PrunePinnedBitmap8STW(
                    &pinWords[pw], &allocWords[pw],
                    liveWords != NULL ? &liveWords[pw] : NULL)) {
                anyLive = true;
            }
            pw += 8U;
        }
        while (pw < wEnd) {
            uint64_t liveW =
                atomic_load_explicit(&pinWords[pw], memory_order_relaxed);
            if (liveW != 0ULL) {
                anyLive = true;
                atomic_store_explicit(&pinWords[pw], 0ULL,
                                      memory_order_relaxed);
            }
            if (atomic_load_explicit(&allocWords[pw], memory_order_relaxed) !=
                liveW) {
                atomic_store_explicit(&allocWords[pw], liveW,
                                      memory_order_relaxed);
            }
            if (liveWords != NULL) {
                uint64_t oldLiveW =
                    atomic_load_explicit(&liveWords[pw], memory_order_relaxed);
                if ((oldLiveW & ~liveW) != 0ULL) {
                    atomic_store_explicit(&liveWords[pw], oldLiveW & liveW,
                                          memory_order_relaxed);
                }
            }
            pw++;
        }
    } else {
        for (size_t pw = wStart; pw < wEnd; pw++) {
            uint64_t liveW = atomic_load_explicit(
                &heap->youngPinLiveBitmap.words[pw], memory_order_relaxed);
            if (liveW != 0ULL) {
                atomic_fetch_and_explicit(&heap->youngPinLiveBitmap.words[pw],
                                          ~liveW, memory_order_acq_rel);
            }
        }
    }
    return anyLive;
}

void helix_workerStwPrunePinnedF2a(HelixHeap *heap, int workerId) {
    HelixStwPruneF2aState *st = (HelixStwPruneF2aState *)atomic_load_explicit(
        &heap->stwRescueState, memory_order_acquire);
    if (st == NULL || st->items == NULL || st->totalChunks == 0U) {
        return;
    }
    uint64_t localChunks = 0ULL;
    uint64_t localWords = 0ULL;
    for (;;) {
        size_t chunkIdx =
            atomic_fetch_add_explicit(&st->cursor, 1U, memory_order_relaxed);
        if (chunkIdx >= st->totalChunks) {
            break;
        }
        uint32_t lo = 0U;
        uint32_t hi = st->itemCount;
        while (lo + 1U < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1U);
            if (st->items[mid].chunkStart <= chunkIdx) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        HelixStwPruneF2aItem *item = &st->items[lo];
        assert(chunkIdx >= item->chunkStart && chunkIdx < item->chunkEnd);
        size_t relChunk = chunkIdx - item->chunkStart;
        size_t cwStart =
            item->wStart + relChunk * (size_t)HELIX_STW_PRUNE_F2A_CHUNK_WORDS;
        size_t cwEnd = cwStart + (size_t)HELIX_STW_PRUNE_F2A_CHUNK_WORDS;
        if (cwEnd > item->wEnd) {
            cwEnd = item->wEnd;
        }
        if (cwStart < cwEnd) {
            bool anyLive = helixPrunePinnedF2aWordRange(
                heap, cwStart, cwEnd, item->conservativeKeep, st->hasOldLiveBm);
            if (anyLive && atomic_load_explicit(&item->anyLive,
                                                memory_order_relaxed) == 0U) {
                atomic_store_explicit(&item->anyLive, 1U, memory_order_relaxed);
            }
            localWords += (uint64_t)(cwEnd - cwStart);
        }
        localChunks++;
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localChunks,
                                  localWords * sizeof(uint64_t), 0ULL);
}

void helix_workerStwYoungDrain(HelixHeap *heap, int workerId) {
    helix_workerYoungEvacImpl(heap, workerId, /*isConcurrent=*/false,
                              /*skipCardScan=*/true, NULL);
}

static void drainYoungWindowBInStw(HelixHeap *heap, uint32_t *outWorkers,
                                   size_t *outChunks) {
    uint32_t maxWorkers = 0U;
    size_t totalChunks = 0U;
    for (;;) {
        HelixBarrier_FlushAllMutatorYoungLvb(heap);
        bool hasDeque = (heap->youngWorkDeque != NULL &&
                         HelixChunkDequePool_HasWork(heap->youngWorkDeque));
        if (UNLIKELY(hasDeque)) {
            // Defensively flush any residual Chase-Lev deque chunks into the
            // shared `youngWorkQueue` BEFORE resetting deque metadata or
            // taking the inline fallback path (STW guarantees zero concurrent
            // Young workers).
            for (int s = 0; s < HELIX_FJ_MAX_SLOTS; s++) {
                HelixChunkDeque_FlushOwner(heap->youngWorkDeque, s,
                                           &heap->youngWorkQueue);
            }
        }
        size_t qChunks = HelixWorkQueue_ChunkCount(&heap->youngWorkQueue);
        size_t slices =
            HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue);
        bool has32 = (qChunks >= 2U) ||
                     (qChunks == 1U &&
                      HelixWorkQueue_CountAtLeast(&heap->youngWorkQueue, 32U));
        size_t drainUnits = HelixPolicy_ComputeStwYoungDrainUnits(
            qChunks, has32, slices, hasDeque);
        if (drainUnits == 0U) {
            break;
        }
        totalChunks += qChunks + slices;
        if (drainUnits > 1U && atomic_load_explicit(&heap->totalWorkerCount,
                                                    memory_order_acquire) > 0) {
            atomic_store_explicit(&heap->youngEvacWorkingWorkers, 0,
                                  memory_order_release);
            HelixChunkDequePool_ResetMetadata(heap->youngWorkDeque);
            HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_YOUNG_DRAIN,
                                         drainUnits, drainUnits >= 4U);
            uint32_t w = (uint32_t)atomic_load_explicit(
                &heap->lastStwRootWorkers, memory_order_acquire);
            if (w > maxWorkers) {
                maxWorkers = w;
            }
        } else {
            helix_workerStwYoungDrain(heap, HELIX_WORKER_ID_FALLBACK);
            if (maxWorkers < 1U) {
                maxWorkers = 1U;
            }
        }
    }
    if (outWorkers != NULL) {
        *outWorkers = maxWorkers;
    }
    if (outChunks != NULL) {
        *outChunks = totalChunks;
    }
}

// Cooperative pause/resume handshake for concurrent Old Phase 1 marking
// workers so a co-running Young GC can rewrite/prune oldMarkQueue, satbQueue,
// and oldWeakRefQueue at Finish-Young STW before freeing Young CSet regions.

static void pushToChunkList(HelixWorkQueue *pool, HelixWorkChunk **head,
                            void *item) {
    HelixWorkChunk *c = *head;
    if (c == NULL || c->count == HELIX_WORK_CHUNK_SIZE) {
        c = HelixWorkQueue_AllocChunk(pool);
        c->next = *head;
        *head = c;
    }
    c->items[c->count++] = item;
}

static void spliceChunkList(HelixWorkQueue *dst, HelixWorkChunk *head) {
    while (head != NULL) {
        HelixWorkChunk *next = head->next;
        head->next = NULL;
        HelixWorkQueue_PushChunk(dst, head);
        head = next;
    }
}

// Fast object-start check strictly for retired HELIX_CSET_YOUNG regions (all
// mutator TLABs were retired at Init-Young STW, so slice layouts are frozen).
static inline INLINE bool satbBridgeIsValidObjectStart(HelixHeap *heap,
                                                       uint32_t rIdx,
                                                       const Object *obj) {
    return HelixHeap_IsValidRetiredObjectStart(heap, rIdx, obj);
}

typedef struct SatbDyingCSetBridgeCtx {
    HelixLocalStack *oldStack;
    HelixLocalStack *youngStack;
    HelixLocalStack *remainStack;
    HelixWorkChunk **cleanYoungList;
    HelixLocalStack *weakStack;
    HelixSpanLocal *spans;
    Object *inlineBuf[512];
    Object **bridgeItems;
    size_t bridgeCount;
    size_t bridgeCap;
    uint32_t committed;
    bool isSTW;
    HelixLiveBytesCache liveCache;
} SatbDyingCSetBridgeCtx;

static inline void satbBridgeFlushLiveBytes(HelixHeap *heap,
                                            SatbDyingCSetBridgeCtx *bctx) {
    HelixLiveBytesCache_Flush(heap, &bctx->liveCache);
}

static inline void satbBridgeAddLiveBytes(HelixHeap *heap,
                                          SatbDyingCSetBridgeCtx *bctx,
                                          uint32_t rIdx, size_t sz) {
    HelixLiveBytesCache_Add(heap, &bctx->liveCache, rIdx, sz);
}

static inline void
satbBridgeInit(SatbDyingCSetBridgeCtx *bctx, HelixLocalStack *oldStack,
               HelixLocalStack *youngStack, HelixLocalStack *remainStack,
               HelixWorkChunk **cleanYoungList, HelixLocalStack *weakStack,
               HelixSpanLocal *spans, uint32_t committed, bool isSTW) {
    bctx->oldStack = oldStack;
    bctx->youngStack = youngStack;
    bctx->remainStack = remainStack;
    bctx->cleanYoungList = cleanYoungList;
    bctx->weakStack = weakStack;
    bctx->spans = spans;
    bctx->bridgeItems = bctx->inlineBuf;
    bctx->bridgeCount = 0U;
    bctx->bridgeCap = 512U;
    bctx->committed = committed;
    bctx->isSTW = isSTW;
    HelixLiveBytesCache_Init(&bctx->liveCache);
}

static inline void satbBridgeDestroy(HelixHeap *heap,
                                     SatbDyingCSetBridgeCtx *bctx) {
    satbBridgeFlushLiveBytes(heap, bctx);
    if (bctx->bridgeItems != NULL && bctx->bridgeItems != bctx->inlineBuf) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, bctx->bridgeItems,
                            bctx->bridgeCap * sizeof(Object *));
    }
    bctx->bridgeItems = bctx->inlineBuf;
    bctx->bridgeCount = 0U;
    bctx->bridgeCap = 512U;
}

static inline void satbBridgePush(SatbDyingCSetBridgeCtx *bctx, Object *obj) {
    if (UNLIKELY(bctx->bridgeCount == bctx->bridgeCap)) {
        size_t newCap = bctx->bridgeCap * 2U;
        Object **grown = (Object **)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, newCap * sizeof(Object *));
        if (grown == NULL) {
            abort();
        }
        memcpy(grown, bctx->bridgeItems, bctx->bridgeCount * sizeof(Object *));
        if (bctx->bridgeItems != bctx->inlineBuf) {
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                                bctx->bridgeItems,
                                bctx->bridgeCap * sizeof(Object *));
        }
        bctx->bridgeItems = grown;
        bctx->bridgeCap = newCap;
    }
    bctx->bridgeItems[bctx->bridgeCount++] = obj;
}

static inline void satbBridgeRouteForwarded(HelixHeap *heap,
                                            SatbDyingCSetBridgeCtx *bctx,
                                            uintptr_t forwardedHdr) {
    Object *fwd =
        HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(forwardedHdr));
    if (!HelixHeap_ContainsPtr(heap, fwd))
        return;
    uint32_t fwdR = HelixHeap_RegionIndex(heap, (uintptr_t)fwd);
    if (fwdR >= bctx->committed)
        return;
    HelixRegionState fwdSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[fwdR].state, memory_order_relaxed);
    if (UNLIKELY(HelixRegion_IsInactiveState(fwdSt)))
        return;
    if (isYoungRegionState(fwdSt)) {
        if (bctx->cleanYoungList != NULL) {
            pushToChunkList(&heap->oldMarkYoungQueue, bctx->cleanYoungList,
                            (void *)fwd);
        } else {
            HelixLocalStack_Push(bctx->youngStack, (void *)fwd);
        }
    } else {
        HelixLocalStack_Push(bctx->oldStack, (void *)fwd);
    }
}

static void satbBridgeProcessTarget(HelixHeap *heap, Object *target,
                                    SatbDyingCSetBridgeCtx *bctx,
                                    bool verifiedStart) {
    if (target == NULL || !HelixHeap_ContainsPtr(heap, target))
        return;
    uintptr_t addr = (uintptr_t)target;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U)
        return;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= bctx->committed)
        return;
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st))
        return;
    if (heap->csetTable[rIdx] == HELIX_CSET_YOUNG) {
        if (addr >= atomic_load_explicit(&r->tams, memory_order_acquire)) {
            return;
        }
        if (verifiedStart) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
            if (UNLIKELY(addr < base || addr >= top)) {
                return;
            }
        } else if (!satbBridgeIsValidObjectStart(heap, rIdx, target)) {
            return;
        }
        uintptr_t h = HelixObject_LoadHeaderAcquire(target);
        if (HelixObject_IsForwardedWord(h)) {
            satbBridgeRouteForwarded(heap, bctx, h);
            return;
        }
        if (UNLIKELY(h == 0U)) {
            return;
        }
        if (HelixRegion_IsPinned(r)) {
            helix_markObjectLive(heap, target, bctx->oldStack, bctx->youngStack,
                                 bctx->weakStack, bctx->spans, &bctx->liveCache,
                                 true);
        } else {
            // Another dying pre-TAMS Young CSet object being freed in this
            // cycle: keep walking transitively so any reachable live Old /
            // pinned Young child (copied by a mutator into a post-TAMS
            // container before overwriting the parent) is preserved per SATB.
            // Defer ObjectTracer owners (e.g. SuspendedStacks) to Finish-Young
            // STW when running outside STW so we never trace a stack
            // concurrently with mutators.
            Rtti *rtti = HelixObject_RttiFromHeader(h);
            if (!bctx->isSTW &&
                UNLIKELY(Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
                assert(bctx->remainStack != NULL);
                HelixLocalStack_Push(bctx->remainStack, (void *)target);
                return;
            }
            size_t g = HelixHeap_GranuleIndex(heap, addr);
            if (HelixBitmap_SetAtomic(&heap->liveBitmap, g)) {
                // Accumulate per-region liveBytes and flush via
                // `satbBridgeDestroy` (strictly before Finish-Young /
                // Finish-Old-Mark STW inspect `liveBytes`) so `liveBitmap =>
                // liveBytes` stays exact if `r` is emergency-pinned.
                satbBridgeAddLiveBytes(heap, bctx, rIdx,
                                       HelixObject_SizeFromHeader(target, h));
                if (!HelixObject_IsPointerFree(rtti)) {
                    satbBridgePush(bctx, target);
                }
            }
        }
        return;
    }
    if (addr < atomic_load_explicit(&r->tams, memory_order_acquire)) {
        helix_markObjectLive(heap, target, bctx->oldStack, bctx->youngStack,
                             bctx->weakStack, bctx->spans, &bctx->liveCache,
                             verifiedStart);
    }
}

static void satbBridgeSlotVisitor(HelixHeap *heap, void *slot, bool isWide,
                                  Object *owner, void *rawCtx) {
    (void)owner;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    // Dying pre-TAMS objects in emergency-rescued regions can retain stale
    // precise slots pointing into later-recycled regions whose layout changed
    // (e.g. ByteArray payload bytes). Always validate object-start boundaries
    // before reading target headers or RTTI.
    satbBridgeProcessTarget(heap, (Object *)val,
                            (SatbDyingCSetBridgeCtx *)rawCtx, false);
}

static void satbBridgeRootCb(HelixHeap *heap, Object *obj, void *rawCtx) {
    satbBridgeProcessTarget(heap, obj, (SatbDyingCSetBridgeCtx *)rawCtx, true);
}

static void drainSatbDyingCSetBridge(HelixHeap *heap,
                                     SatbDyingCSetBridgeCtx *bctx) {
    while (bctx->bridgeCount > 0U) {
        Object *obj = bctx->bridgeItems[--bctx->bridgeCount];
        uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
        if (h == 0U)
            continue;
        if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
            // Concurrent mutator LVB forwarded `obj` before we scanned it:
            // route the To-Space copy onto OldMark queues so its precise +
            // conservative fields are never dropped.
            satbBridgeRouteForwarded(heap, bctx, h);
            continue;
        }
        Rtti *rtti = HelixObject_RttiFromHeader(h);
        if (HelixObject_IsPointerFree(rtti))
            continue;
        if (!bctx->isSTW &&
            UNLIKELY(Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
            assert(bctx->remainStack != NULL);
            HelixLocalStack_Push(bctx->remainStack, (void *)obj);
            continue;
        }
        bool deferRef =
            helix_shouldDeferReferenceKind(heap, Rtti_ReferenceKind(rtti));
        if (UNLIKELY(deferRef)) {
            // If this Young CSet region becomes emergency-pinned before
            // Finish-Young STW, retain `obj` on oldWeakRefQueue so Old Mark
            // processes its referent; if freed, STW pruning drops it cleanly.
            HelixLocalStack_Push(bctx->weakStack, (void *)obj);
        }
        bool includeSoft = !deferRef;
        visitObjectPreciseSlotsRangeWithHeader(heap, obj, h, 0, UINTPTR_MAX,
                                               includeSoft, HELIX_VISIT_STRONG,
                                               satbBridgeSlotVisitor, bctx);
        helix_scanObjectConservativeFields(
            heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/bctx->isSTW,
            /*skipAboveTams=*/true, HELIX_ROOT_FILTER_ALL, -1, satbBridgeRootCb,
            bctx);
        if (!bctx->isSTW) {
            // Re-check header after scanning: if a mutator LVB concurrently
            // installed a forwarding word mid-scan (causing
            // visitObjectPreciseSlotsRange / helix_scanObjectConservativeFields
            // to bail out early), enqueue the To-Space copy so no field edge
            // is lost.
            uintptr_t h2 = HelixObject_LoadHeaderAcquire(obj);
            if (UNLIKELY(HelixObject_IsForwardedWord(h2))) {
                satbBridgeRouteForwarded(heap, bctx, h2);
            }
        }
    }
}

static void rewriteOldQueueForYoungCSetSTW(
    HelixHeap *heap, HelixWorkQueue *srcQueue, HelixWorkQueue *forwardedOldDest,
    HelixWorkQueue *forwardedYoungDest, bool promoteNonCSetOld,
    bool drainDyingCSetForSatb, bool srcAlreadyMarked) {
    HelixWorkChunk *pending = NULL;
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(srcQueue)) != NULL) {
        chunk->next = pending;
        pending = chunk;
    }
    if (pending == NULL) {
        return;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    HelixLocalStack keepStack;
    HelixLocalStack_Init(&keepStack, srcQueue);
    HelixLocalStack fwdOldStack;
    bool separateOld = (forwardedOldDest != srcQueue);
    if (separateOld) {
        HelixLocalStack_Init(&fwdOldStack, forwardedOldDest);
    }
    HelixLocalStack fwdYoungStack;
    bool separateYoung = (forwardedYoungDest != srcQueue &&
                          forwardedYoungDest != forwardedOldDest);
    if (separateYoung) {
        HelixLocalStack_Init(&fwdYoungStack, forwardedYoungDest);
    }
    HelixLocalStack bridgeWeakStack;
    HelixSpanLocal bridgeSpans;
    SatbDyingCSetBridgeCtx bctx;
    if (drainDyingCSetForSatb) {
        HelixLocalStack_Init(&bridgeWeakStack, &heap->oldWeakRefQueue);
        HelixSpanLocal_Init(&bridgeSpans, heap->oldSpanRing);
        satbBridgeInit(&bctx, separateOld ? &fwdOldStack : &keepStack,
                       separateYoung ? &fwdYoungStack : &keepStack, NULL, NULL,
                       &bridgeWeakStack, &bridgeSpans, committed, true);
    }

    while (pending != NULL) {
        HelixWorkChunk *cur = pending;
        pending = cur->next;
        cur->next = NULL;
        for (size_t i = 0; i < cur->count; i++) {
            Object *obj = (Object *)cur->items[i];
            if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            if (rIdx >= committed)
                continue;
            if (heap->csetTable[rIdx] == HELIX_CSET_YOUNG) {
                if (!srcAlreadyMarked &&
                    !satbBridgeIsValidObjectStart(heap, rIdx, obj)) {
                    continue;
                }
                uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                if (HelixObject_IsForwardedWord(h)) {
                    Object *fwd = HelixObject_ResolveForwarded(
                        HelixObject_ForwardedAddr(h));
                    if (!HelixHeap_ContainsPtr(heap, fwd))
                        continue;
                    uint32_t fwdRIdx =
                        HelixHeap_RegionIndex(heap, (uintptr_t)fwd);
                    HelixRegionState fwdSt =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[fwdRIdx].state,
                            memory_order_relaxed);
                    if (isYoungRegionState(fwdSt)) {
                        HelixLocalStack *dst =
                            separateYoung
                                ? &fwdYoungStack
                                : (forwardedYoungDest == forwardedOldDest &&
                                           separateOld
                                       ? &fwdOldStack
                                       : &keepStack);
                        HelixLocalStack_Push(dst, (void *)fwd);
                    } else {
                        HelixLocalStack_Push(separateOld ? &fwdOldStack
                                                         : &keepStack,
                                             (void *)fwd);
                    }
                } else if (HelixRegion_IsPinned(&heap->regions[rIdx])) {
                    HelixRegionState curSt =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[rIdx].state, memory_order_relaxed);
                    if (promoteNonCSetOld && !isYoungRegionState(curSt) &&
                        separateOld) {
                        HelixLocalStack_Push(&fwdOldStack, (void *)obj);
                    } else {
                        HelixLocalStack_Push(&keepStack, (void *)obj);
                    }
                } else if (drainDyingCSetForSatb && h != 0U) {
                    // SATB soundness: even though `obj` in this unpinned Young
                    // CSet region is dead NOW (so Young GC did not evacuate
                    // it), it was live at Init-Old-Mark and may hold the ONLY
                    // pre-TAMS bridge to live Old or pinned-Young children that
                    // a mutator copied into a post-TAMS object before
                    // overwriting the parent pointer. Trace its outgoing
                    // references before reclaiming `rIdx`.
                    uintptr_t addr = (uintptr_t)obj;
                    if (addr < atomic_load_explicit(&heap->regions[rIdx].tams,
                                                    memory_order_acquire)) {
                        if (srcAlreadyMarked) {
                            if (!HelixObject_IsPointerFree(
                                    HelixObject_RttiFromHeader(h))) {
                                satbBridgePush(&bctx, obj);
                            }
                        } else {
                            size_t g = HelixHeap_GranuleIndex(heap, addr);
                            if (HelixBitmap_SetAtomic(&heap->liveBitmap, g)) {
                                satbBridgeAddLiveBytes(
                                    heap, &bctx, rIdx,
                                    HelixObject_SizeFromHeader(obj, h));
                                if (!HelixObject_IsPointerFree(
                                        HelixObject_RttiFromHeader(h))) {
                                    satbBridgePush(&bctx, obj);
                                }
                            }
                        }
                    }
                }
            } else {
                HelixRegionState curSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[rIdx].state, memory_order_relaxed);
                if (promoteNonCSetOld && !isYoungRegionState(curSt) &&
                    separateOld) {
                    HelixLocalStack_Push(&fwdOldStack, (void *)obj);
                } else {
                    HelixLocalStack_Push(&keepStack, (void *)obj);
                }
            }
        }
        HelixWorkQueue_RecycleChunk(srcQueue, cur);
    }

    if (drainDyingCSetForSatb) {
        if (bctx.bridgeCount > 0U) {
            drainSatbDyingCSetBridge(heap, &bctx);
        }
        satbBridgeDestroy(heap, &bctx);
        HelixLocalStack_Flush(&bridgeWeakStack);
        HelixSpanLocal_Flush(&bridgeSpans);
    }

    HelixLocalStack_Flush(&keepStack);
    if (separateOld) {
        HelixLocalStack_Flush(&fwdOldStack);
    }
    if (separateYoung) {
        HelixLocalStack_Flush(&fwdYoungStack);
    }
}

// Concurrent pre-pass outside Finish-Young STW (after helix_workerYoungEvac
// finished and helix_workerOldMark threads are paused): partitions
// `oldMarkYoungQueue`, `satbQueue`, and `oldWeakRefQueue` so non-CSet items,
// already-forwarded Young CSet items, AND dying unpinned Young CSet SATB
// bridges are processed OUTSIDE STW, leaving Finish-Young STW only pinned
// CSet entries and last-microsecond mutator SATB residuals (<0.1 ms).
static void preRewriteOldQueueOutsideSTW(
    HelixHeap *heap, HelixWorkQueue *srcQueue, HelixWorkQueue *forwardedOldDest,
    HelixWorkChunk **cleanSrcList, HelixWorkChunk **cleanYoungList,
    bool promoteNonCSetOld, bool drainDyingCSetForSatb, bool srcAlreadyMarked) {
    HelixWorkChunk *pending = NULL;
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(srcQueue)) != NULL) {
        chunk->next = pending;
        pending = chunk;
    }
    if (pending == NULL) {
        return;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    HelixLocalStack remainStack;
    HelixLocalStack_Init(&remainStack, srcQueue);
    HelixLocalStack fwdOldStack;
    bool separateOld = (forwardedOldDest != srcQueue);
    if (separateOld) {
        HelixLocalStack_Init(&fwdOldStack, forwardedOldDest);
    }
    HelixLocalStack bridgeYoungStack;
    HelixLocalStack bridgeWeakStack;
    HelixSpanLocal bridgeSpans;
    SatbDyingCSetBridgeCtx bctx;
    if (drainDyingCSetForSatb) {
        HelixLocalStack_Init(&bridgeYoungStack, &heap->oldMarkYoungQueue);
        HelixLocalStack_Init(&bridgeWeakStack, &heap->oldWeakRefQueue);
        HelixSpanLocal_Init(&bridgeSpans, heap->oldSpanRing);
        satbBridgeInit(&bctx, separateOld ? &fwdOldStack : &remainStack,
                       &bridgeYoungStack, &remainStack, cleanYoungList,
                       &bridgeWeakStack, &bridgeSpans, committed, false);
    }

    while (pending != NULL) {
        HelixWorkChunk *cur = pending;
        pending = cur->next;
        cur->next = NULL;
        for (size_t i = 0; i < cur->count; i++) {
            Object *obj = (Object *)cur->items[i];
            if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            if (rIdx >= committed)
                continue;
            if (heap->csetTable[rIdx] == HELIX_CSET_YOUNG) {
                if (!srcAlreadyMarked &&
                    !satbBridgeIsValidObjectStart(heap, rIdx, obj)) {
                    continue;
                }
                uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                if (HelixObject_IsForwardedWord(h)) {
                    Object *fwd = HelixObject_ResolveForwarded(
                        HelixObject_ForwardedAddr(h));
                    if (!HelixHeap_ContainsPtr(heap, fwd))
                        continue;
                    uint32_t fwdRIdx =
                        HelixHeap_RegionIndex(heap, (uintptr_t)fwd);
                    HelixRegionState fwdSt =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[fwdRIdx].state,
                            memory_order_relaxed);
                    if (isYoungRegionState(fwdSt)) {
                        if (cleanYoungList != NULL) {
                            pushToChunkList(&heap->oldMarkYoungQueue,
                                            cleanYoungList, (void *)fwd);
                        } else {
                            pushToChunkList(srcQueue, cleanSrcList,
                                            (void *)fwd);
                        }
                    } else if (separateOld) {
                        HelixLocalStack_Push(&fwdOldStack, (void *)fwd);
                    } else {
                        pushToChunkList(srcQueue, cleanSrcList, (void *)fwd);
                    }
                } else if (drainDyingCSetForSatb && h != 0U &&
                           !HelixRegion_IsPinned(&heap->regions[rIdx])) {
                    uintptr_t addr = (uintptr_t)obj;
                    if (addr < atomic_load_explicit(&heap->regions[rIdx].tams,
                                                    memory_order_acquire)) {
                        if (srcAlreadyMarked) {
                            Rtti *rtti = HelixObject_RttiFromHeader(h);
                            if (UNLIKELY(Rtti_HasFlag(
                                    rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
                                HelixLocalStack_Push(&remainStack, (void *)obj);
                            } else if (!HelixObject_IsPointerFree(rtti)) {
                                satbBridgePush(&bctx, obj);
                            }
                        } else {
                            Rtti *rtti = HelixObject_RttiFromHeader(h);
                            if (UNLIKELY(Rtti_HasFlag(
                                    rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
                                HelixLocalStack_Push(&remainStack, (void *)obj);
                            } else {
                                size_t g = HelixHeap_GranuleIndex(heap, addr);
                                if (HelixBitmap_SetAtomic(&heap->liveBitmap,
                                                          g)) {
                                    satbBridgeAddLiveBytes(
                                        heap, &bctx, rIdx,
                                        HelixObject_SizeFromHeader(obj, h));
                                    if (!HelixObject_IsPointerFree(rtti)) {
                                        satbBridgePush(&bctx, obj);
                                    }
                                }
                            }
                        }
                    }
                } else {
                    // Pinned CSet item, deferred ObjectTracer owner, or
                    // non-bridge queue (`oldWeakRefQueue`): keep in srcQueue
                    // for Finish-Young STW.
                    HelixLocalStack_Push(&remainStack, (void *)obj);
                }
            } else {
                HelixRegionState curSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[rIdx].state, memory_order_relaxed);
                if (promoteNonCSetOld && !isYoungRegionState(curSt) &&
                    separateOld) {
                    HelixLocalStack_Push(&fwdOldStack, (void *)obj);
                } else {
                    pushToChunkList(srcQueue, cleanSrcList, (void *)obj);
                }
            }
        }
        HelixWorkQueue_RecycleChunk(srcQueue, cur);
    }

    if (drainDyingCSetForSatb) {
        if (bctx.bridgeCount > 0U) {
            drainSatbDyingCSetBridge(heap, &bctx);
        }
        satbBridgeDestroy(heap, &bctx);
        HelixLocalStack_Flush(&bridgeYoungStack);
        HelixLocalStack_Flush(&bridgeWeakStack);
        HelixSpanLocal_Flush(&bridgeSpans);
    }

    HelixLocalStack_Flush(&remainStack);
    if (separateOld) {
        HelixLocalStack_Flush(&fwdOldStack);
    }
}

static void updateAndPruneOldMarkQueuesForYoungCSetSTW(HelixHeap *heap) {
    // Invariant: heap->oldMarkQueue contains ONLY Old/Humongous/promoted
    // objects (never HELIX_CSET_YOUNG), so Finish-Young STW never scans
    // hundreds of thousands of promoted Old objects in STW.
    rewriteOldQueueForYoungCSetSTW(heap, &heap->oldMarkYoungQueue,
                                   &heap->oldMarkQueue,
                                   &heap->oldMarkYoungQueue, true, true, true);
    // Forwarded SATB objects now live in To-Space (>= TAMS), so route them
    // directly into oldMarkQueue (Old) or oldMarkYoungQueue (Survivor), and
    // transitively drain any unforwarded dying CSet SATB bridges before free.
    rewriteOldQueueForYoungCSetSTW(heap, &heap->satbQueue, &heap->oldMarkQueue,
                                   &heap->oldMarkYoungQueue, false, true,
                                   false);
    rewriteOldQueueForYoungCSetSTW(heap, &heap->oldWeakRefQueue,
                                   &heap->oldWeakRefQueue,
                                   &heap->oldWeakRefQueue, false, false, false);
}

// Bounded microsecond proportional Young assist batch invoked from
// `HelixAssist_TryHelpActiveGC` when concurrent mutators are paced by
// `activeYoungToSpaceReserve` while a Young GC is in flight. Drains up to 2
// chunks / 25 us reusing tiny 512B PLABs (retiring ONCE at the end of the
// burst so Survivor/Old copy stripes never accumulate 4-32 KiB PLAB tail
// fragmentation) and yields immediately if an STW pause is requested.
bool helix_assistYoungWorkChunk(HelixHeap *heap) {
    HelixWorkChunk *chunk = HelixWorkQueue_PopChunk(&heap->youngWorkQueue);
    if (chunk == NULL) {
        return false;
    }
    const bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    const bool oldGroupActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    const bool oldMarking =
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_acquire);
    const bool oldReclaimed =
        atomic_load_explicit(&heap->oldReclaimedEver, memory_order_acquire);

    HelixLocalStack local;
    HelixLocalStack_Init(&local, &heap->youngWorkQueue);
    HelixLocalStack youngWeakStack;
    HelixLocalStack_Init(&youngWeakStack, &heap->youngWeakRefQueue);
    HelixLocalStack coOldStack;
    HelixLocalStack_Init(&coOldStack, &heap->oldMarkQueue);
    HelixLocalStack coOldYoungStack;
    HelixLocalStack_Init(&coOldYoungStack, &heap->oldMarkYoungQueue);
    HelixLocalStack coOldWeakStack;
    HelixLocalStack_Init(&coOldWeakStack, &heap->oldWeakRefQueue);
    HelixSpanLocal coOldSpans;
    HelixSpanLocal_Init(&coOldSpans,
                        (oldMarking && HelixHeap_HasOldMetadata(heap))
                            ? heap->oldSpanRing
                            : NULL);
    HelixLiveBytesCache coOldLiveCache;
    HelixLiveBytesCache_Init(&coOldLiveCache);
    HelixYoungWorkerStats stats = {0, 0};
    HelixYoungPlabSet localYoungPlabs;
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        localYoungPlabs.byAge[a].cursor = 0;
        localYoungPlabs.byAge[a].limit = 0;
        localYoungPlabs.byAge[a].spanStart = 0;
        localYoungPlabs.byAge[a].regionId = UINT32_MAX;
        localYoungPlabs.byAge[a].nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES;
    }
    HelixAllocBuffer localOldPlab = {0, 0, 0, UINT32_MAX,
                                     HELIX_ALLOC_BITMAP_WORD_BYTES};
    HelixAllocBuffer localOldLeafPlab = {0, 0, 0, UINT32_MAX,
                                         HELIX_ALLOC_BITMAP_WORD_BYTES};

    uint64_t batchStartNs = Time_current_nanos();
    for (uint32_t batch = 0U; batch < 2U && chunk != NULL; batch++) {
        for (size_t i = 0U; i < chunk->count; i++) {
            if (UNLIKELY((i & 15U) == 15U &&
                         atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_acquire))) {
                // Re-queue remaining unvisited items in this chunk so zero work
                // is dropped when yielding to an incoming STW pause.
                for (size_t rem = i; rem < chunk->count; rem++) {
                    HelixLocalStack_Push(&local, chunk->items[rem]);
                }
                HelixWorkQueue_RecycleChunk(&heap->youngWorkQueue, chunk);
                chunk = NULL;
                goto finish_assist_batch;
            }
            uintptr_t rawBits = (uintptr_t)chunk->items[i];
            bool itemVerified =
                ((rawBits & HELIX_YOUNG_ITEM_VERIFIED_TAG) != 0U) ||
                !oldReclaimed;
            Object *obj = HelixObject_ResolveForwarded(
                (Object *)(rawBits & ~HELIX_YOUNG_ITEM_VERIFIED_TAG));
            if (!HelixHeap_ContainsPtr(heap, obj))
                continue;
            uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            HelixRegionState objSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[objRIdx].state, memory_order_relaxed);
            bool objNeedsCard = (objSt == HELIX_REGION_OLD ||
                                 objSt == HELIX_REGION_HUMONGOUS_START ||
                                 HelixRegion_HasFlagRelaxed(
                                     &heap->regions[objRIdx],
                                     HELIX_REGION_FLAG_YOUNG_PIN_TENURING));
            YoungSlotCtx sctx = {
                .keepCardDirty = false,
                .keepOldDeltaDirty = false,
                .markSlotCardDirectly = objNeedsCard,
                .verifiedObjectStart = itemVerified,
                .lastDirtyCard = SIZE_MAX,
                .oldGcActive = oldActive,
                .oldGroupEvacActive = oldGroupActive,
                .oldMarkingActive = oldMarking,
                .fromEvacuatedCopy = true,
                .youngStack = &local,
                .youngWeakStack = &youngWeakStack,
                .stats = &stats,
                .oldMarkStack = oldMarking ? &coOldStack : NULL,
                .oldMarkYoungStack = oldMarking ? &coOldYoungStack : NULL,
                .oldWeakStack = oldMarking ? &coOldWeakStack : NULL,
                .oldSpanQueue = oldMarking ? &coOldSpans : NULL,
                .oldLiveCache = oldMarking ? &coOldLiveCache : NULL,
                .youngPlabs = &localYoungPlabs,
                .oldPlab = &localOldPlab,
                .oldLeafPlab = &localOldLeafPlab,
                // Leave `specialBatch == NULL`: Young assist runs on a Managed
                // mutator thread, so `evacuateObjectCore` routes surviving
                // RAW_PTR copies straight to lock-free `self->specialBuf`
                // (drained by every STW & thread-exit path, zero extra stack).
                .specialBatch = NULL,
            };
            uintptr_t oh = HelixObject_LoadHeaderAcquire(obj);
            if (UNLIKELY(oh == 0U || HelixObject_IsForwardedWord(oh)))
                continue;
            Rtti *oRtti = HelixObject_RttiFromHeader(oh);
            if (UNLIKELY(Rtti_HasFlag(oRtti, RTTI_FLAG_IS_ARRAY) &&
                         Rtti_ArrayScan(oRtti) == RTTI_ARRAY_SCAN_REFERENCES)) {
                ArrayHeader *ah = (ArrayHeader *)obj;
                size_t len = (size_t)ah->length;
                if (UNLIKELY(len > 1024U) && len <= (size_t)UINT32_MAX) {
                    // Hand off large Object[] arrays to the parallel array
                    // slice queue instead of stalling a Managed mutator across
                    // a multi-hundred-us assist scan.
                    HelixArraySlice rem = {
                        .array = (void *)obj,
                        .startIdx = 0U,
                        .endIdx = (uint32_t)len,
                        .srcRegion = objRIdx,
                        .flags =
                            itemVerified ? HELIX_ARRAY_SLICE_FLAG_VERIFIED : 0U,
                    };
                    HelixArraySliceQueue_Push(&heap->youngEvacArraySliceQueue,
                                              rem);
                    continue;
                }
            }
            bool includeSoft = !helix_shouldDeferReferenceKind(
                heap, Rtti_ReferenceKind(oRtti));
            visitObjectPreciseSlotsRangeWithHeader(
                heap, obj, oh, 0, UINTPTR_MAX, includeSoft,
                HELIX_VISIT_YOUNG_CARD, youngVisitSlot, &sctx);
        }
        HelixWorkQueue_RecycleChunk(&heap->youngWorkQueue, chunk);
        chunk = NULL;
        if (batch + 1U >= 2U ||
            !atomic_load_explicit(&heap->youngAssistOpen,
                                  memory_order_acquire) ||
            atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_acquire) ||
            (Time_current_nanos() - batchStartNs) >= 25000ULL) {
            break;
        }
        chunk = HelixWorkQueue_PopChunk(&heap->youngWorkQueue);
    }

finish_assist_batch:
    HelixLocalStack_Flush(&local);
    HelixLocalStack_Flush(&youngWeakStack);
    HelixLocalStack_Flush(&coOldStack);
    HelixLocalStack_Flush(&coOldYoungStack);
    HelixLocalStack_Flush(&coOldWeakStack);
    HelixSpanLocal_Flush(&coOldSpans);
    HelixLiveBytesCache_Flush(heap, &coOldLiveCache);
    if (stats.copiedBytes > 0ULL) {
        atomic_fetch_add_explicit(&heap->youngEvacCopiedBytes,
                                  stats.copiedBytes, memory_order_relaxed);
    }
    if (stats.promotedBytes > 0ULL) {
        atomic_fetch_add_explicit(&heap->youngPromotedBytes,
                                  stats.promotedBytes, memory_order_relaxed);
    }
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        HelixHeap_RetirePlab(heap, &localYoungPlabs.byAge[a]);
    }
    HelixHeap_RetirePlab(heap, &localOldPlab);
    HelixHeap_RetirePlab(heap, &localOldLeafPlab);
    return true;
}

static inline void
helix_tenurePinnedYoungRegionInPlaceSTW(HelixHeap *heap, uint32_t regionId,
                                        HelixRegion *r, HelixRegionState st) {
    // In-place Young->OLD tenuring is strictly forbidden while an Old GC cycle
    // is active (`HelixOldMark.c` skips CRDT writes for Young source regions
    // relying on this invariant so surviving Young regions remain scanned in
    // Phase 4.3 rather than turning into un-CRDT'd Old regions).
    assert(!atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));
    // Clear Young cycle pin immediately before tenuring to OLD (which clears
    // this region from youngRegionBitmap).
    // CRITICAL: Preserve any existing `r->tams > base` from a prior Full-STW or
    // Old Mark! (`r->tams` is strictly pure Mark-Epoch TAMS, decoupled from
    // Phase 4's `oldPhase4YoungLimitOff`.) Overwriting `r->tams = base` while
    // `oldLiveBitmapValid == true` would reclassify dead pre-TAMS corpses
    // (`liveBitmap == 0`) as post-TAMS allocate-black, allowing subsequent
    // Young card scans to chase stale pointers into freed or reused regions.
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    HelixRegion_ClearCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_UNCOMPACTED_SURV);
    uintptr_t curTams = atomic_load_explicit(&r->tams, memory_order_acquire);
    if (curTams < base) {
        atomic_store_explicit(&r->tams, base, memory_order_release);
    }
    // Publish summary bitmaps (`oldRegionBitmap` set, `youngRegionBitmap`
    // cleared) strictly BEFORE `r->state = HELIX_REGION_OLD` so concurrent Old
    // Mark fast-path readers always observe `oldRegionBitmap` as a superset of
    // `r->state == HELIX_REGION_OLD`.
    helixUpdateRegionBitmaps(
        heap, regionId, HELIX_REGION_OLD,
        atomic_load_explicit(&r->regionFlags, memory_order_acquire));
    atomic_store_explicit(&r->state, HELIX_REGION_OLD, memory_order_release);
    HelixHeap_AccountRegionStateChange(heap, st, HELIX_REGION_OLD);
    // PITFALL: Every in-place pinned tenuring transfers an entire region to OLD
    // with `promotedBytes == 0` (whether held by `permanentPinCount > 0` or by
    // conservative stack/scoped pins across `effPromoAge` cycles), so
    // `promotionRateBps` cannot predict the resulting OLD region surge. Account
    // it here so `CheckTriggers` schedules an early concurrent Old Mark to
    // reclaim dead tenured regions before free regions drop to reserve and
    // trigger heap expansion.
    atomic_fetch_add_explicit(&heap->permPinOldNewSinceMajorGc, 1U,
                              memory_order_release);
}

bool helix_collectYoungImpl(HelixHeap *heap, bool callerIsMutator,
                            uint64_t expectedFullGcCount,
                            bool deduplicateStall) {
    // Only one Young GC runs at a time; can co-run with Old GC Phase 1
    // (Concurrent Mark), Phase 2 (Grouping), Phase 3 (RSet build), between
    // Phase 4 Groups, and preemptively inside Phase 4.2/4.3/4.3b once Old
    // Phase 4 yields its worker pool and opens `youngGcBlocked`.
    const uint64_t runningYoung =
        atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ? 1ULL
                                                                         : 0ULL;
    uint64_t entryYoungGcCount =
        atomic_load_explicit(&heap->youngGcCount, memory_order_acquire);
    uint64_t minFreshYoungGcCount = entryYoungGcCount + runningYoung;
    for (;;) {
        uint64_t curYoungGcCount =
            atomic_load_explicit(&heap->youngGcCount, memory_order_acquire);
        if (deduplicateStall && callerIsMutator &&
            curYoungGcCount != entryYoungGcCount) {
            // A sibling mutator or background coordinator completed a Young GC
            // while we waited: skip redundant back-to-back 1-region convoy YGCs
            // immediately when free headroom is restored, or when a Young cycle
            // that began after our call found all remaining Young regions
            // pinned during an active Old GC.
            if (atomic_load_explicit(&heap->freeRegionCount,
                                     memory_order_acquire) >
                HelixHeap_EffectiveMutatorMinFree(heap)) {
                return false;
            }
            if (curYoungGcCount > minFreshYoungGcCount &&
                atomic_load_explicit(&heap->oldGcActive,
                                     memory_order_acquire)) {
                uint32_t yNow = atomic_load_explicit(&heap->youngRegionCount,
                                                     memory_order_acquire);
                uint32_t yNonEvac =
                    HelixHeap_LastNonEvacuableYoungRegions(heap);
                if (yNow <= yNonEvac) {
                    return false;
                }
            }
        }
        if (atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
            if (!HelixHeap_HasUnreservedYoungRoom(heap) &&
                atomic_load_explicit(&heap->oldGcActive,
                                     memory_order_acquire)) {
                return false;
            }
            if (atomic_load_explicit(&heap->oldPhase4Preemptible,
                                     memory_order_acquire)) {
                atomic_store_explicit(&heap->oldPhase4PreemptRequested, true,
                                      memory_order_release);
            }
            if (!callerIsMutator) {
                return false;
            }
            if (deduplicateStall && heap->bgThreadStarted &&
                (atomic_load_explicit(&heap->oldGcActive,
                                      memory_order_acquire) ||
                 atomic_load_explicit(&heap->bgOldRunning,
                                      memory_order_acquire))) {
                HelixHeap_RequestAsyncGC(heap, true, false);
                return false;
            }
            HelixMutator_SafeYieldBackoff(true);
            continue;
        }
        bool expected = false;
        if (atomic_compare_exchange_strong_explicit(
                &heap->youngGcActive, &expected, true, memory_order_seq_cst,
                memory_order_acquire)) {
            if (atomic_load_explicit(&heap->youngGcBlocked,
                                     memory_order_seq_cst)) {
                atomic_store_explicit(&heap->youngGcActive, false,
                                      memory_order_release);
                if (!HelixHeap_HasUnreservedYoungRoom(heap) &&
                    atomic_load_explicit(&heap->oldGcActive,
                                         memory_order_acquire)) {
                    HelixHeap_NotifyGcProgress(heap);
                    return false;
                }
                if (atomic_load_explicit(&heap->oldPhase4Preemptible,
                                         memory_order_acquire)) {
                    atomic_store_explicit(&heap->oldPhase4PreemptRequested,
                                          true, memory_order_release);
                }
                if (!callerIsMutator) {
                    return false;
                }
                if (deduplicateStall && heap->bgThreadStarted &&
                    (atomic_load_explicit(&heap->oldGcActive,
                                          memory_order_acquire) ||
                     atomic_load_explicit(&heap->bgOldRunning,
                                          memory_order_acquire))) {
                    HelixHeap_RequestAsyncGC(heap, true, false);
                    return false;
                }
                HelixMutator_SafeYieldBackoff(true);
                continue;
            }
            break;
        }
        if (!callerIsMutator) {
            return false;
        }
        // Safepoint-friendly wait so an in-flight Young GC finishes without
        // burning CPU cores on a mutator convoy spin.
        if (deduplicateStall) {
            helix_waitBgProgressSlice(heap, 1000000ULL);
        }
        HelixMutator_SafeYieldBackoff(true);
    }

    // Abort stale or proactive-background Young GC if usable pin-swept recycled
    // gaps are available: background coordinators (`!callerIsMutator`) must
    // always defer to usable recycled gaps (even if a concurrent gap hit reset
    // `recycledGapMisses` from 4 -> 0 without changing `fullGcCount`), while
    // mutator callers abort when a Full STW completed since
    // `expectedFullGcCount`.
    if (UNLIKELY(
            (!callerIsMutator ||
             atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
                 expectedFullGcCount) &&
            HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        atomic_store_explicit(&heap->youngGcActive, false,
                              memory_order_release);
        HelixHeap_NotifyGcProgress(heap);
        return false;
    }

    // Clear any stale Phase 4 preemption request now that Young GC has entered,
    // and request preemptible Phase 1 OldMark to yield the worker pool early
    // so Init-Young STW & YoungEvac avoid CPU oversubscription and 1-thread
    // fallback.
    atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                          memory_order_release);
    if (atomic_load_explicit(&heap->oldMarkPreemptible, memory_order_seq_cst)) {
        atomic_store_explicit(&heap->oldMarkPreemptRequested, true,
                              memory_order_release);
    }

    // Invariant: oldMarkingActive and oldGroupEvacActive only transition inside
    // Old STW boundaries while youngGcBlocked==true && youngGcActive==false,
    // so both flags stay constant throughout this entire Young GC cycle.
    if (atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        uint32_t preComm = HelixHeap_CommittedRegions(heap);
        uint32_t preFree =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
        uint32_t preOldRes = atomic_load_explicit(
            &heap->activeOldGroupToSpaceReserve, memory_order_acquire);
        if (preComm >= heap->maxRegions && preFree <= preOldRes) {
            // Active Old GC protects all remaining free regions on a fixed-cap
            // heap (0 evacuable Young budget and 0 in-place tenuring allowed;
            // `activeYoungToSpaceReserve` is still 0 prior to Init-Young STW):
            // bail out before entering STW so mutator TLABs are not shattered.
            atomic_fetch_add_explicit(&heap->consecutiveYoungSkips, 1U,
                                      memory_order_relaxed);
            atomic_store_explicit(&heap->youngGcActive, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
            return false;
        }
    }
    const bool coRunningOldMark =
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_acquire);
    const bool coRunningOldGroup =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);

    uint64_t cycleStartNs = Time_current_nanos();
    atomic_store_explicit(&heap->youngPromotedBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->youngEvacCopiedBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->youngFallbackPromoted, false,
                          memory_order_relaxed);

    // Ensure cardSnapshot is mapped and helper workers are spawned BEFORE
    // entering STW (bursting to chasing threads when >= 1024 parked VTs exist
    // so parallel Init-Young / Final-Mark STW root scanning stays < 1 ms).
    HelixHeap_EnsureYoungMetadata(heap);
    if (UNLIKELY((atomic_load_explicit(&heap->youngPermPinSeen,
                                       memory_order_acquire) ||
                  atomic_load_explicit(&heap->youngPinnedNonLeafSeen,
                                       memory_order_acquire)) &&
                 !HelixHeap_HasYoungPinProbeBitmap(heap))) {
        HelixHeap_EnsureYoungPinProbeBitmap(heap);
    }
    // Pre-drain any pending MPSC `specialObjects` chunks concurrently OUTSIDE
    // STW so `Init-Young` STW only flushes small per-mutator tails and reads an
    // up-to-date `specialObjectCountHint` before sizing chasing STW workers.
    if (UNLIKELY(atomic_load_explicit(&heap->specialPendingHead,
                                      memory_order_acquire) != NULL)) {
        bool swSpecPre = helix_enterUnmanagedForGcWork(callerIsMutator);
        HelixHeap_DrainPendingSpecialChunks(heap);
        helix_leaveUnmanagedForGcWork(swSpecPre);
    }
    bool needVtStwBurst = atomic_load_explicit(&heap->specialObjectCountHint,
                                               memory_order_relaxed) >= 1024U;
    HelixHeap_EnsureWorkersForTask(heap, needVtStwBurst);

    // If preemptible Phase 1 OldMark or OldPreclear currently holds
    // `taskDispatchLock`, wait briefly OUTSIDE STW (typically < 30 us, capped
    // at 2 ms) for it to exit its slice and release the worker pool so
    // `Init-Young` STW runs full-core parallel root & special-object scanning
    // instead of falling back to `stwW = 1` on `mutex_tryLock`.
    if (UNLIKELY(atomic_load_explicit(&heap->oldMarkPreemptible,
                                      memory_order_acquire) &&
                 !atomic_load_explicit(&heap->oldMarkPauseRequested,
                                       memory_order_acquire))) {
        atomic_store_explicit(&heap->oldMarkPreemptRequested, true,
                              memory_order_release);
        uint64_t waitDeadlineNs = Time_current_nanos() + 2000000ULL;
        for (uint32_t spin = 0U;; spin++) {
            if (!atomic_load_explicit(&heap->oldMarkPreemptible,
                                      memory_order_acquire) ||
                atomic_load_explicit(&heap->oldMarkPauseRequested,
                                     memory_order_acquire)) {
                break;
            }
            if ((spin & 31U) == 31U) {
                if ((uint64_t)Time_current_nanos() >= waitDeadlineNs) {
                    break;
                }
                HelixMutator_SafeYieldBackoff(callerIsMutator);
            } else {
                Helix_CpuPause();
            }
        }
    }

    // -------------------------------------------------------------------------
    // Short STW Init-Young
    // -------------------------------------------------------------------------
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    // Atomic STW recheck with all mutators paused: closes any TOCTOU window
    // where a mutator gap hit flipped `recycledGapMisses` 4 -> 0 (or a Full
    // STW completed) before STW acquisition.
    if (UNLIKELY(
            (!callerIsMutator ||
             atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
                 expectedFullGcCount) &&
            HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        HelixSynchronizer_Release(callerIsMutator);
        atomic_store_explicit(&heap->youngGcActive, false,
                              memory_order_release);
        HelixHeap_NotifyGcProgress(heap);
        return false;
    }
    if (UNLIKELY(
            atomic_load_explicit(&heap->oldGcActive, memory_order_acquire))) {
        uint32_t stwCommCheck = HelixHeap_CommittedRegions(heap);
        uint32_t stwFreeCheck =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
        uint32_t stwOldResCheck = atomic_load_explicit(
            &heap->activeOldGroupToSpaceReserve, memory_order_acquire);
        if (stwCommCheck >= heap->maxRegions &&
            stwFreeCheck <= stwOldResCheck) {
            atomic_fetch_add_explicit(&heap->consecutiveYoungSkips, 1U,
                                      memory_order_relaxed);
            atomic_store_explicit(&heap->activeYoungToSpaceReserve, 0U,
                                  memory_order_release);
            HelixSynchronizer_Release(callerIsMutator);
            atomic_store_explicit(&heap->youngGcActive, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
            return false;
        }
    }
    uint64_t diagThreshY = HelixSynchronizer_DiagSlowStwNs();
    bool dbgTiming =
        (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG) || (diagThreshY > 0ULL);
    uint64_t iyT0 = dbgTiming ? Time_current_nanos() : 0ULL;
    MemoryPools_beforeCollection();

    // Retire mutator TLABs so new allocations go to fresh non-CSet Young
    // regions, and clear stale shared Survivor To-Space region before CSet
    // selection.
    HelixMutatorThreads_ForEach(t) {
        HelixMutatorThread_RetireBuffersEx(t, false);
    }
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);
    HelixActivePool_ResetSlots(&heap->activeRawPtrPool);
    HelixActivePool_ResetSlots(&heap->activeSurvivorCopyPool);
    HelixHeap_ResetSurvivorAgeSlots(heap);
    HelixHeap_ClearRecycledGaps(heap);

    // Clear Young-domain cycle pins strictly on Young/Survivor regions via
    // `youngRegionBitmap` (O(YoungRegions), skipping 64 Old/Free regions per
    // cycle instead of scanning 16k+ committed descriptors inside STW).
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t youngWordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < youngWordLimit; w++) {
        uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                             memory_order_relaxed);
        while (bits != 0ULL) {
            uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            bits &= bits - 1ULL;
            if (i >= committed)
                break;
            HelixRegion_ClearCyclePinMask(&heap->regions[i],
                                          HELIX_CYCLE_PIN_YOUNG);
            HelixRegion_ClearFlag(&heap->regions[i],
                                  HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN |
                                      HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
        }
    }
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    uint32_t activeMediumLeafHeads[HELIX_MEDIUM_POOL_SLOTS];
    uint32_t activeMediumLeafHeadCount = 0U;
    bool canYoungEagerLeaf =
        (!oldActive && heap->youngEagerLeafBitmap != NULL &&
         HelixHeap_YoungEagerLeafRegions(heap) > 0U);
    if (canYoungEagerLeaf) {
        // Retire idle, tight-heap, or explicit-GC `activeMediumLeafPool`
        // `YOUNG_EAGER` slots so dead trailing 4x super-regions reclaim in
        // this Young GC, while keeping actively filling slots open when free
        // headroom is healthy so bimodal medium allocations preserve ~92-96%
        // packing density.
        uint32_t freePreRetire =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        uint32_t resPreRetire = HelixHeap_MinFreeReserveRegions(heap);
        bool forceRetireActiveMed =
            callerIsMutator || (freePreRetire <= resPreRetire + 8U);
        if (atomic_load_explicit(&heap->activeMediumLeafPool.activeMask,
                                 memory_order_acquire) != 0U) {
            mutex_lock(&heap->activeMediumLeafPool.lock);
            uint32_t nextMask = 0U;
            for (uint32_t s = 0U; s < HELIX_MEDIUM_POOL_SLOTS; s++) {
                HelixMediumSuperSlot *slot =
                    &heap->activeMediumLeafPool.slots[s];
                uint32_t hId =
                    atomic_load_explicit(&slot->headId, memory_order_relaxed);
                if (hId == UINT32_MAX || hId >= committed) {
                    heap->activeMediumLeafLastCursor[s] = 0U;
                    continue;
                }
                if (HelixRegion_HasFlag(&heap->regions[hId],
                                        HELIX_REGION_FLAG_YOUNG_EAGER)) {
                    if (forceRetireActiveMed ||
                        slot->cursor == heap->activeMediumLeafLastCursor[s]) {
                        atomic_store_explicit(&slot->headId, UINT32_MAX,
                                              memory_order_release);
                        slot->fill = HELIX_MEDIUM_FILL_COPY;
                        slot->cursor = 0U;
                        slot->limit = 0U;
                        heap->activeMediumLeafLastCursor[s] = 0U;
                    } else {
                        heap->activeMediumLeafLastCursor[s] = slot->cursor;
                        activeMediumLeafHeads[activeMediumLeafHeadCount++] =
                            hId;
                        nextMask |= (1U << s);
                    }
                } else {
                    nextMask |= (1U << s);
                }
            }
            atomic_store_explicit(&heap->activeMediumLeafPool.activeMask,
                                  nextMask, memory_order_release);
            mutex_unlock(&heap->activeMediumLeafPool.lock);
        }
        for (uint32_t w = 0U; w < youngWordLimit; w++) {
            uint64_t ebits = atomic_load_explicit(
                &heap->youngEagerLeafBitmap[w], memory_order_relaxed);
            while (ebits != 0ULL) {
                uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(ebits);
                ebits &= ebits - 1ULL;
                if (i >= committed)
                    break;
                HelixRegion *er = &heap->regions[i];
                HelixRegion_ClearCyclePinMask(er, HELIX_CYCLE_PIN_YOUNG);
                HelixRegion_ClearFlag(er, HELIX_REGION_FLAG_LEAF_HIT);
            }
        }
    }
    uint64_t iyT1 = dbgTiming ? Time_current_nanos() : 0ULL;

    uint8_t curTenuring =
        atomic_load_explicit(&heap->tenuringThreshold, memory_order_relaxed);
    uint8_t eagerCurTenuring = HelixPolicy_EffectiveYoungEagerLeafTenuring(
        curTenuring, &heap->tenuringAgeGuard);
    uint8_t vtPinnedPromoAge = HelixPolicy_ComputePinnedYoungPromoAge(
        curTenuring, heap->maxPromotionAge, true);
    uint8_t normalPinnedPromoAge = HelixPolicy_ComputePinnedYoungPromoAge(
        curTenuring, heap->maxPromotionAge, false);

    // Fused parallel STW root + specialObjects scan: steals mutator thread
    // stacks, custom roots, and specialObjects (BlobArrays & SuspendedStacks
    // with O(1) youngCleanHandle skipping) across already-spawned GC workers
    // using 8-wide 64B SIMD in-heap filtering + O(1) word < r->top pinning.
    // Pass `vtPinnedPromoAge` when `!oldActive` so regions pinned by dormant
    // VT stacks (`HELIX_REGION_FLAG_YOUNG_VT_PIN`) and guaranteed to tenure
    // in-place to OLD before this STW releases cache `youngCleanHandle` on the
    // exact same cycle (zero extra rescan cycle).
    atomic_store_explicit(&heap->youngPinnedRootCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngPinnedRootCursor, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngPinnedRootOverflow, false,
                          memory_order_relaxed);
    heap->youngPinnedRootCaptureActive =
        (!oldActive && HelixHeap_HasYoungPinProbeBitmap(heap) &&
         heap->youngPinLiveBitmap.words != NULL &&
         heap->youngPinnedRootWords != NULL);
    HelixRoots_ScanAllAndSpecialsSTWEx(heap, /*pinRegions=*/true,
                                       HELIX_ROOT_FILTER_YOUNG_ONLY, -1,
                                       oldActive ? 0U : vtPinnedPromoAge);
    heap->youngPinnedRootCaptureActive = false;
    uint64_t iyT2 = dbgTiming ? Time_current_nanos() : 0ULL;
    uint64_t iyT3 = iyT2;

    // Populate Young CSet (all non-empty, unpinned Young/Survivor regions) via
    // phase-transition-safe sizing (`HelixAssist_ComputeYoungCSetBudget`) and
    // O(YoungRegions) `youngRegionBitmap` traversal.
    uint32_t freeNow =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t oldGroupRes = atomic_load_explicit(
        &heap->activeOldGroupToSpaceReserve, memory_order_acquire);
    uint32_t availFreeNow =
        freeNow > oldGroupRes ? (freeNow - oldGroupRes) : 0U;
    uint32_t maxYoungCSet = UINT32_MAX;
    uint32_t effMaxR = HelixHeap_EffectiveMaxRegions(heap);
    uint32_t growableR = effMaxR > committed ? (effMaxR - committed) : 0U;
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    double estSurvForReserve = 0.0;
    uint32_t toSpaceBudgetCap = 0U;
    HelixYoungWeightedBudget weightedBudget = {0};
    HelixAssist_ComputeYoungWeightedBudget(
        heap, committed, availFreeNow, growableR, reserveR, &maxYoungCSet,
        &estSurvForReserve, &toSpaceBudgetCap, &weightedBudget);
    if (committed >= 16U &&
        HelixPolicy_ClassifyPressureZone(availFreeNow, reserveR, reserveR,
                                         growableR) == HELIX_PRESSURE_REDLINE) {
        uint64_t yCnt =
            atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
        uint64_t peakSurvPm = atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed);
        uint64_t ewmaSurvPm = atomic_load_explicit(&heap->youngSurvivalPermille,
                                                   memory_order_relaxed);
        // Zero-lag Deep-Redline & High-Survival 1000-permille micro-CSet:
        // engage unconditionally whenever free headroom has eroded past half
        // the evacuation reserve (`availFreeNow <= max(2, reserveR / 2)`,
        // zero prior-cycle lag against abrupt 5% -> 100% survival shocks), on
        // cold start (`yCnt < 2`), or on empirically high-survival /
        // recently-aborted waves (`peakSurvPm >= 500 || ewmaSurvPm >= 350`).
        // PITFALL: Do NOT override `ComputeYoungWeightedBudget` above
        // `reserveR / 2` on low-survival waves (`availFreeNow` in
        // `(reserveR / 2, 2 * reserveR]`). On fixed heaps, routine proactive
        // Young GC triggers at <=12% free headroom and mutator race during
        // Init-Young commonly lands `availFreeNow` near `reserveR` (6.25%);
        // forcing 500..1000 permille there shrinks CSet 2.5x..8x, adds
        // +28%..54% Young GCs, and cuts 64 MiB fixed-heap throughput by
        // 15%..36%.
        uint32_t deepFreeThresh = (reserveR >> 1) >= 2U ? (reserveR >> 1) : 2U;
        if (availFreeNow <= deepFreeThresh || yCnt < 2ULL ||
            peakSurvPm >= 500ULL || ewmaSurvPm >= 350ULL) {
            uint32_t redCap = HelixPolicy_ComputeElasticYoungCSetCap(
                HELIX_PRESSURE_REDLINE, availFreeNow, reserveR, 1000U);
            if (redCap >= 1U && maxYoungCSet > redCap) {
                maxYoungCSet = redCap;
            }
            estSurvForReserve = 1.0;
            if (weightedBudget.applyWeightedCap) {
                weightedBudget.edenWeightPm = 1000U;
                weightedBudget.survivorAge1WeightPm = 1000U;
                weightedBudget.survivorAgedWeightPm = 1000U;
                weightedBudget.resEdenWeightPm = 1000U;
                weightedBudget.resSurvAge1WeightPm = 1000U;
                weightedBudget.resSurvAgedWeightPm = 1000U;
            }
        }
    }

    bool needPartialWeighted = false;
    uint64_t edenBudgetMilliR = 0ULL;
    uint64_t survBudgetMilliR = 0ULL;
    if (weightedBudget.applyWeightedCap && maxYoungCSet > 0U) {
        uint64_t totalEdenDemandMilliR = 0ULL;
        uint64_t totalSurvDemandMilliR = 0ULL;
        for (uint32_t w = 0U; w < youngWordLimit; w++) {
            uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                 memory_order_relaxed);
            while (bits != 0ULL) {
                uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(bits);
                bits &= bits - 1ULL;
                if (i >= committed)
                    break;
                HelixRegion *r = &heap->regions[i];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if (st != HELIX_REGION_YOUNG &&
                    st != HELIX_REGION_YOUNG_SURVIVOR)
                    continue;
                size_t usedBytes =
                    HelixRegion_UsedBytes(r, heap->heapBase, heap->regionShift);
                if (usedBytes == 0U || HelixRegion_IsPinned(r))
                    continue;
                if (st == HELIX_REGION_YOUNG) {
                    totalEdenDemandMilliR +=
                        (uint64_t)HelixPolicy_RegionWeightedMilliR(
                            usedBytes, heap->regionSize,
                            weightedBudget.edenWeightPm);
                } else {
                    uint8_t rAge =
                        atomic_load_explicit(&r->age, memory_order_relaxed);
                    uint32_t survWPm =
                        HelixPolicy_IsAgedOrPromotingSurvivor(
                            rAge, curTenuring, weightedBudget.edenWeightPm)
                            ? weightedBudget.survivorAgedWeightPm
                            : weightedBudget.survivorAge1WeightPm;
                    totalSurvDemandMilliR +=
                        (uint64_t)HelixPolicy_RegionWeightedMilliR(
                            usedBytes, heap->regionSize, survWPm);
                }
            }
        }
        bool fitsWeighted =
            (totalEdenDemandMilliR <= weightedBudget.usableToSpaceMilliR) &&
            (totalSurvDemandMilliR <=
             weightedBudget.usableToSpaceMilliR - totalEdenDemandMilliR);
        if (!fitsWeighted) {
            needPartialWeighted = true;
            HelixPolicy_SplitYoungWeightedBudget(
                weightedBudget.usableToSpaceMilliR, totalEdenDemandMilliR,
                totalSurvDemandMilliR, &edenBudgetMilliR, &survBudgetMilliR);
        }
    }

    const bool canYoungPinProbe = !oldActive &&
                                  HelixHeap_HasYoungPinProbeBitmap(heap) &&
                                  heap->youngPinLiveBitmap.words != NULL;
    uint32_t csetCount = 0;
    uint32_t youngPinnedProbeCount = 0;
    uint32_t youngPinnedTraceCount = 0;
    uint32_t youngPinnedProbeReclaimed = 0;
    uint32_t youngPinnedProbeUnpinned = 0;
    uint32_t youngPinnedProbeKept = 0;
    uint32_t pinTenureLeafAge = 0;
    uint32_t pinTenureLeafTrans = 0;
    uint32_t pinTenureLeafCyc = 0;
    uint32_t pinTenureNonLeaf = 0;
    uint32_t pinTenureZeroPerm = 0;
    uint32_t youngEagerLeafProbeCount = 0;
    uint32_t pinnedYoungCount = 0;
    uint32_t remainingPinnedYoung = 0;
    uint32_t emptyYoungCount = 0;
    uint32_t youngFullScanCount = 0;
    bool partialYoungCSet = false;
    size_t csetSurvInputBytes = 0U;
    size_t csetSurvInputAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    memset(csetSurvInputAgeBytes, 0, sizeof(csetSurvInputAgeBytes));
    uint64_t skippedUnpinnedSurvAge2PlusBytes = 0ULL;
    uint64_t edenAdmittedMilliR = 0ULL;
    uint64_t survAdmittedMilliR = 0ULL;
    uint64_t csetResWeightedMilliR = 0ULL;
    for (uint32_t w = 0U; w < youngWordLimit; w++) {
        uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                             memory_order_relaxed);
        while (bits != 0ULL) {
            uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            bits &= bits - 1ULL;
            if (i >= committed)
                break;
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR)
                continue;
            size_t usedBytes =
                HelixRegion_UsedBytes(r, heap->heapBase, heap->regionShift);
            if (usedBytes == 0) {
                emptyYoungCount++;
                continue;
            }
            bool isPinned = HelixRegion_IsPinned(r);
            uint8_t rAge =
                (st == HELIX_REGION_YOUNG_SURVIVOR)
                    ? atomic_load_explicit(&r->age, memory_order_relaxed)
                    : 0U;
            uint32_t costMilliR = 0U;
            bool overWeightedBudget = false;
            if (!isPinned) {
                uint32_t wPm =
                    (st == HELIX_REGION_YOUNG)
                        ? weightedBudget.edenWeightPm
                        : (HelixPolicy_IsAgedOrPromotingSurvivor(
                               rAge, curTenuring, weightedBudget.edenWeightPm)
                               ? weightedBudget.survivorAgedWeightPm
                               : weightedBudget.survivorAge1WeightPm);
                costMilliR = HelixPolicy_RegionWeightedMilliR(
                    usedBytes, heap->regionSize, wPm);
                if (needPartialWeighted) {
                    if (st == HELIX_REGION_YOUNG) {
                        overWeightedBudget =
                            (edenAdmittedMilliR + (uint64_t)costMilliR >
                             edenBudgetMilliR);
                    } else {
                        overWeightedBudget =
                            (survAdmittedMilliR + (uint64_t)costMilliR >
                             survBudgetMilliR);
                    }
                    if (overWeightedBudget && csetCount == 0U &&
                        (weightedBudget.usableToSpaceMilliR < 1000ULL ||
                         (uint64_t)costMilliR <=
                             weightedBudget.usableToSpaceMilliR)) {
                        overWeightedBudget = false;
                    }
                }
            }
            bool hitLegacyCap =
                (!weightedBudget.applyWeightedCap && csetCount >= maxYoungCSet);
            if (isPinned || hitLegacyCap || overWeightedBudget) {
                if (!isPinned) {
                    partialYoungCSet = true;
                    if (st == HELIX_REGION_YOUNG_SURVIVOR && rAge >= 2U) {
                        skippedUnpinnedSurvAge2PlusBytes += (uint64_t)usedBytes;
                    }
                    // Stamp O(1) `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` and record
                    // `i` in the idle `youngReclaimIds` scratch buffer instead
                    // of `memset`ing `regionSize / 512` card bytes inside STW
                    // (skip pure-LEAF regions which carry zero reference
                    // slots).
                    if (!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
                        HelixRegion_SetFlag(r,
                                            HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
                        assert(youngFullScanCount < heap->maxRegions);
                        heap->youngReclaimIds[youngFullScanCount++] = i;
                    }
                } else {
                    pinnedYoungCount++;
                    uint8_t curAge =
                        atomic_load_explicit(&r->age, memory_order_relaxed);
                    uint8_t nextAge =
                        curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
                    uint32_t permPins = atomic_load_explicit(
                        &r->permanentPinCount, memory_order_relaxed);
                    bool vtPinned =
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_VT_PIN);
                    if (vtPinned) {
                        HelixRegion_ClearFlag(r,
                                              HELIX_REGION_FLAG_YOUNG_VT_PIN);
                    }
                    bool cachedVtPin = HelixRegion_HasFlag(
                        r, HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN);
                    if (cachedVtPin) {
                        HelixRegion_ClearFlag(
                            r, HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN);
                    }
                    bool isLeafReg =
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
                    bool isRawPtrReg =
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR);
                    bool isYoungLeafProbeable =
                        canYoungPinProbe && isLeafReg && !isRawPtrReg;
                    uint8_t effPromoAge =
                        vtPinned ? vtPinnedPromoAge : normalPinnedPromoAge;
                    // Non-VT `YOUNG_LEAF` regions carry zero reference slots
                    // (0 card scans in `YOUNG_SURVIVOR`) and zero copying under
                    // `HELIX_CSET_YOUNG_PINNED`. Extending their tenuring
                    // horizon to `HELIX_MAX_PROMOTION_AGE` keeps short-to-mid
                    // lived pooled/per-request FFI buffers in Young until
                    // reclaimed in-place instead of prematurely tenuring into
                    // `OLD_LEAF` after 2 fast Young GCs. Keep `vtPinned` at
                    // `vtPinnedPromoAge` so `HelixStwRoots.c` cached VT pin
                    // replay stays exact.
                    if (isYoungLeafProbeable && !vtPinned &&
                        effPromoAge < (uint8_t)HELIX_MAX_PROMOTION_AGE) {
                        effPromoAge = (uint8_t)HELIX_MAX_PROMOTION_AGE;
                    }

                    // Young-generation Pin-Probe (`HELIX_CSET_YOUNG_PINNED`):
                    // 1) For `YOUNG_LEAF` with `permPins > 0`, `transPins ==
                    // 0`,
                    //    `!hasCycPin`, `!oldActive`: probe liveness in-place
                    //    and reclaim dead `YOUNG_LEAF` regions directly in
                    //    Young (including at `curAge >= effPromoAge`).
                    // 2) For non-`LEAF`, non-`RAW_PTR`, non-cached-VT regions
                    //    held purely by conservative stack/global cycle pins
                    //    (`permPins == 0`, `transPins == 0`, `hasCycPin`,
                    //    `!youngPinnedRootOverflow`, `!oldActive`): arm
                    //    `HELIX_CSET_YOUNG_PINNED` with exact root-word tracing
                    //    (skipping `YOUNG_FULL_SCAN` of dead sibling objects
                    //    and, on in-place tenuring, dirtying Old cards strictly
                    //    for live objects via
                    //    `HELIX_REGION_FLAG_YOUNG_PIN_TENURING`).
                    uint32_t transPins = atomic_load_explicit(
                        &r->transientPinCount, memory_order_relaxed);
                    bool hasCycPin =
                        (atomic_load_explicit(&r->cyclePinned,
                                              memory_order_relaxed) &
                         HELIX_CYCLE_PIN_YOUNG) != 0U;
                    bool dekkerBackoff = false;
                    bool canProbeThis = isYoungLeafProbeable && permPins > 0U &&
                                        transPins == 0U && !hasCycPin;
                    if (canProbeThis) {
                        uintptr_t pBase = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, i);
                        size_t gStart = HelixHeap_GranuleIndex(heap, pBase);
                        size_t gCount =
                            heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
                        if (UNLIKELY(HelixRegion_HasFlag(
                                r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY))) {
                            HelixBitmap_ClearAlignedRange(
                                &heap->youngPinLiveBitmap, gStart,
                                gStart + gCount);
                        }
#ifdef GC_ASSERTIONS
                        else {
                            size_t aw0 = gStart >> 6;
                            size_t aw1 = (gStart + gCount) >> 6;
                            for (size_t aw = aw0; aw < aw1; aw++) {
                                assert(atomic_load_explicit(
                                           &heap->youngPinLiveBitmap.words[aw],
                                           memory_order_relaxed) == 0ULL);
                            }
                        }
#endif
                        HelixRegion_SetFlag(
                            r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i],
                            HELIX_CSET_YOUNG_PINNED, memory_order_seq_cst);
                        if (LIKELY(atomic_load_explicit(&r->transientPinCount,
                                                        memory_order_seq_cst) ==
                                   0U)) {
                            youngPinnedProbeCount++;
                            continue;
                        }
                        // Racing Unmanaged/FFI `pinScoped` / `pin_raw_ptr`
                        // grabbed `transientPinCount`: back off cleanly to
                        // normal pinned Young handling via `seq_cst` exchange
                        // so any concurrent `CAS(3 -> 5)` is totally ordered.
                        // Intentionally keep `YOUNG_PIN_BM_DIRTY` set in case
                        // the racing FFI thread observed `YOUNG_PINNED` before
                        // exchange and writes a bit after waking up.
                        dekkerBackoff = true;
                        (void)atomic_exchange_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i],
                            HELIX_CSET_NONE, memory_order_seq_cst);
                    }

                    bool rootOverflow = atomic_load_explicit(
                        &heap->youngPinnedRootOverflow, memory_order_relaxed);
                    bool canExactTraceNonLeaf =
                        canYoungPinProbe &&
                        (availFreeNow > 0U || growableR > 0U) &&
                        heap->youngPinnedRootWords != NULL && !rootOverflow &&
                        !isLeafReg && !isRawPtrReg && !cachedVtPin &&
                        permPins == 0U && transPins == 0U && hasCycPin;
                    if (canExactTraceNonLeaf) {
                        uintptr_t pBase = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, i);
                        size_t gStart = HelixHeap_GranuleIndex(heap, pBase);
                        size_t gCount =
                            heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
                        if (UNLIKELY(HelixRegion_HasFlag(
                                r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY))) {
                            HelixBitmap_ClearAlignedRange(
                                &heap->youngPinLiveBitmap, gStart,
                                gStart + gCount);
                        }
#ifdef GC_ASSERTIONS
                        else {
                            size_t aw0 = gStart >> 6;
                            size_t aw1 = (gStart + gCount) >> 6;
                            for (size_t aw = aw0; aw < aw1; aw++) {
                                assert(atomic_load_explicit(
                                           &heap->youngPinLiveBitmap.words[aw],
                                           memory_order_relaxed) == 0ULL);
                            }
                        }
#endif
                        HelixRegion_SetFlag(
                            r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
                        HelixRegion_ClearCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i],
                            HELIX_CSET_YOUNG_PINNED, memory_order_seq_cst);
                        if (LIKELY(atomic_load_explicit(&r->transientPinCount,
                                                        memory_order_seq_cst) ==
                                       0U &&
                                   atomic_load_explicit(&r->permanentPinCount,
                                                        memory_order_seq_cst) ==
                                       0U)) {
                            // Non-VT exact-traced `!LEAF` regions have zero
                            // permanent/transient pins and zero
                            // `YOUNG_FULL_SCAN` overhead (Phase F2a prunes dead
                            // objects & cards). When free headroom is healthy,
                            // grant a bounded 4-cycle horizon so transient
                            // 2-cycle stack pins unpin and evacuate cleanly in
                            // Young instead of tenuring sparse regions into Old
                            // (`pinTenureZeroPerm`).
                            uint8_t exactNonLeafPromoAge = effPromoAge;
                            uint8_t nonLeafHorizon =
                                (heap->maxPromotionAge < 4U)
                                    ? heap->maxPromotionAge
                                    : 4U;
                            if (!vtPinned && availFreeNow > reserveR + 4U &&
                                exactNonLeafPromoAge < nonLeafHorizon) {
                                exactNonLeafPromoAge = nonLeafHorizon;
                            }
                            if (HelixPolicy_WillPinnedRegionTenureThisStw(
                                    oldActive, curAge, exactNonLeafPromoAge, 0U,
                                    false)) {
                                HelixRegion_SetFlag(
                                    r, HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
                            }
                            youngPinnedTraceCount++;
                            continue;
                        }
                        // Racing Unmanaged/FFI thread acquired an explicit pin:
                        // restore cycle pin and fall back cleanly to
                        // `YOUNG_FULL_SCAN` via `seq_cst` exchange so any
                        // concurrent `CAS(3 -> 5)` is totally ordered. Keep
                        // `YOUNG_PIN_BM_DIRTY` set for any racing FFI write.
                        dekkerBackoff = true;
                        (void)atomic_exchange_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i],
                            HELIX_CSET_NONE, memory_order_seq_cst);
                        HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                    }

                    if (!isLeafReg) {
                        HelixRegion_SetFlag(r,
                                            HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
                        assert(youngFullScanCount < heap->maxRegions);
                        heap->youngReclaimIds[youngFullScanCount++] = i;
                        if (!isRawPtrReg &&
                            !atomic_load_explicit(&heap->youngPinnedNonLeafSeen,
                                                  memory_order_relaxed)) {
                            atomic_store_explicit(&heap->youngPinnedNonLeafSeen,
                                                  true, memory_order_release);
                        }
                    }

                    atomic_store_explicit(&r->age, nextAge,
                                          memory_order_relaxed);
                    // Probeable non-VT `YOUNG_LEAF` regions carry zero
                    // reference slots (0 card scans in `YOUNG_SURVIVOR`). When
                    // a stray stack/register/scoped pin temporarily blocks
                    // probing right at `effPromoAge - 1`, grant strictly 1
                    // bounded grace cycle (`effPromoAge + 1`) so the next
                    // unblocked cycle runs a final probe before tenuring.
                    uint8_t blockedTenureAge =
                        (isYoungLeafProbeable && !vtPinned && permPins > 0U &&
                         effPromoAge < 255U)
                            ? (uint8_t)(effPromoAge + 1U)
                            : effPromoAge;
                    if (HelixPolicy_WillPinnedRegionTenureThisStw(
                            oldActive, curAge, blockedTenureAge,
                            isYoungLeafProbeable ? 0U : permPins, false)) {
                        helix_tenurePinnedYoungRegionInPlaceSTW(heap, i, r, st);
                        if (permPins == 0U) {
                            pinTenureZeroPerm++;
                        } else if (!isYoungLeafProbeable) {
                            pinTenureNonLeaf++;
                        } else if (transPins > 0U || dekkerBackoff) {
                            pinTenureLeafTrans++;
                        } else if (hasCycPin) {
                            pinTenureLeafCyc++;
                        } else {
                            pinTenureLeafAge++;
                        }
                    } else {
                        if (st == HELIX_REGION_YOUNG) {
                            HelixRegion_SetFlag(
                                r, HELIX_REGION_FLAG_UNCOMPACTED_SURV);
                            atomic_store_explicit(&r->state,
                                                  HELIX_REGION_YOUNG_SURVIVOR,
                                                  memory_order_release);
                        }
                        HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                        remainingPinnedYoung++;
                    }
                }
                continue;
            }
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                  HELIX_CSET_YOUNG, memory_order_seq_cst);
            if (UNLIKELY(atomic_load_explicit(&r->transientPinCount,
                                              memory_order_seq_cst) > 0U ||
                         atomic_load_explicit(&r->permanentPinCount,
                                              memory_order_seq_cst) > 0U)) {
                atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                      HELIX_CSET_NONE, memory_order_release);
                if (!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
                    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
                    assert(youngFullScanCount < heap->maxRegions);
                    heap->youngReclaimIds[youngFullScanCount++] = i;
                }
                pinnedYoungCount++;
                if (st == HELIX_REGION_YOUNG) {
                    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_UNCOMPACTED_SURV);
                    atomic_store_explicit(&r->state,
                                          HELIX_REGION_YOUNG_SURVIVOR,
                                          memory_order_release);
                }
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                remainingPinnedYoung++;
                continue;
            }
            if (st == HELIX_REGION_YOUNG) {
                edenAdmittedMilliR += (uint64_t)costMilliR;
                csetResWeightedMilliR +=
                    (uint64_t)HelixPolicy_RegionWeightedMilliR(
                        usedBytes, heap->regionSize,
                        weightedBudget.resEdenWeightPm);
            } else {
                survAdmittedMilliR += (uint64_t)costMilliR;
                uint32_t resSurvWPm =
                    HelixPolicy_IsAgedOrPromotingSurvivor(
                        rAge, curTenuring, weightedBudget.edenWeightPm)
                        ? weightedBudget.resSurvAgedWeightPm
                        : weightedBudget.resSurvAge1WeightPm;
                csetResWeightedMilliR +=
                    (uint64_t)HelixPolicy_RegionWeightedMilliR(
                        usedBytes, heap->regionSize, resSurvWPm);
                if (rAge >= 1U && !HelixRegion_HasFlagRelaxed(
                                      r, HELIX_REGION_FLAG_UNCOMPACTED_SURV)) {
                    csetSurvInputBytes += usedBytes;
                    uint8_t inBucket =
                        (rAge <= (uint8_t)HELIX_MAX_PROMOTION_AGE)
                            ? rAge
                            : (uint8_t)HELIX_MAX_PROMOTION_AGE;
                    csetSurvInputAgeBytes[inBucket] += usedBytes;
                }
            }
            csetCount++;
        }
    }
    atomic_store_explicit(&heap->lastYoungPinnedRegions, remainingPinnedYoung,
                          memory_order_release);
    atomic_store_explicit(
        &heap->lastYoungEmptyRegions,
        (csetCount == 0U && !partialYoungCSet) ? emptyYoungCount : 0U,
        memory_order_release);

    // Arm closed, unpinned `YOUNG_EAGER` pointer-free large spans (4x Medium
    // LEAF Super-Regions and Humongous LEAF spans) in `csetTable` with
    // `HELIX_CSET_YOUNG_EAGER_LEAF` using the exact `seq_cst` Store-Buffer
    // Dekker handshake against concurrent Unmanaged/FFI pins across every
    // constituent region `h .. h + span - 1`.
    if (canYoungEagerLeaf) {
        for (uint32_t w = 0U; w < youngWordLimit; w++) {
            uint64_t ebits = atomic_load_explicit(
                &heap->youngEagerLeafBitmap[w], memory_order_relaxed);
            while (ebits != 0ULL) {
                uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(ebits);
                ebits &= ebits - 1ULL;
                if (i >= committed) {
                    break;
                }
                HelixRegion *head = &heap->regions[i];
                if (!HelixRegion_HasFlag(head, HELIX_REGION_FLAG_YOUNG_EAGER)) {
                    continue;
                }
                if (HelixHeap_SpanHeadId(heap, i) != i) {
                    continue;
                }
                uint32_t span = HelixHeap_SpanLength(heap, i);
                if (span == 0U || i + span > committed) {
                    continue;
                }
                // Skip super-regions intentionally kept open in
                // `activeMediumLeafPool` so mutators can continue packing them
                // safely during concurrent Young GC.
                bool isActiveOpen = false;
                for (uint32_t s = 0U; s < activeMediumLeafHeadCount; s++) {
                    if (activeMediumLeafHeads[s] == i) {
                        isActiveOpen = true;
                        break;
                    }
                }
                if (isActiveOpen) {
                    continue;
                }
                // Skip initializing Humongous spans (`top == base` while
                // zeroing in Unmanaged state).
                if (HelixRegion_UsedBytes(head, heap->heapBase,
                                          heap->regionShift) == 0U) {
                    continue;
                }
                bool spanPinned = helix_isYoungEagerSpanPinned(
                    heap, i, span, memory_order_relaxed);
                if (!spanPinned) {
                    for (uint32_t k = 0U; k < span; k++) {
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i + k],
                            HELIX_CSET_YOUNG_EAGER_LEAF, memory_order_seq_cst);
                    }
                    bool racedPin = false;
                    for (uint32_t k = 0U; k < span; k++) {
                        HelixRegion *rk = &heap->regions[i + k];
                        if (UNLIKELY(atomic_load_explicit(
                                         &rk->transientPinCount,
                                         memory_order_seq_cst) > 0U ||
                                     atomic_load_explicit(
                                         &rk->permanentPinCount,
                                         memory_order_seq_cst) > 0U)) {
                            racedPin = true;
                            break;
                        }
                    }
                    if (LIKELY(!racedPin)) {
                        youngEagerLeafProbeCount += span;
                        continue;
                    }
                    for (uint32_t k = 0U; k < span; k++) {
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i + k],
                            HELIX_CSET_NONE, memory_order_release);
                    }
                }
                // Pinned `YOUNG_EAGER` span: age and tenure promptly once it
                // reaches `HelixPolicy_ComputeYoungEagerLeafTenureAge`.
                uint8_t curAge =
                    atomic_load_explicit(&head->age, memory_order_relaxed);
                uint8_t nextAge = curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
                atomic_store_explicit(&head->age, nextAge,
                                      memory_order_relaxed);
                uint32_t initEagerSurvPm = atomic_load_explicit(
                    &heap->youngEagerLeafSurvPermille, memory_order_relaxed);
                if (HelixPolicy_ShouldTenureYoungEagerLeaf(
                        nextAge, eagerCurTenuring, initEagerSurvPm,
                        HelixPolicy_CompactScaleRegions(committed,
                                                        heap->regionSize))) {
                    uint64_t tenuredBytes =
                        helix_tenureYoungEagerSpanSTW(heap, i, span);
                    if (tenuredBytes > 0ULL) {
                        atomic_fetch_add_explicit(&heap->directOldAllocBytes,
                                                  tenuredBytes,
                                                  memory_order_relaxed);
                    }
                }
            }
        }
    }

    if (csetCount == 0U && youngPinnedProbeCount == 0U &&
        youngPinnedTraceCount == 0U && youngEagerLeafProbeCount == 0U) {
        // Nothing eligible to evacuate in Young: clear every O(1) full-scan
        // flag recorded above before releasing STW. If a pinned non-leaf Young
        // region was already tenured in-place to `HELIX_REGION_OLD` above, it
        // has left `youngRegionBitmap` and no card scan will run in this cycle,
        // so conservatively dirty its populated cards now to preserve future
        // `OLD -> Young` cross-gen edge discovery.
        for (uint32_t k = 0U; k < youngFullScanCount; k++) {
            uint32_t rid = heap->youngReclaimIds[k];
            HelixRegion *fr = &heap->regions[rid];
            assert(!HelixRegion_HasFlag(fr, HELIX_REGION_FLAG_LEAF));
            HelixRegion_ClearFlag(fr, HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
            if (atomic_load_explicit(&fr->state, memory_order_relaxed) ==
                HELIX_REGION_OLD) {
                // In-place Young -> OLD tenuring above only runs when
                // `!oldActive`, so `HELIX_CARD_DIRTY` is always exact here.
                assert(!oldActive);
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rid);
                size_t usedBytes = HelixRegion_UsedBytes(fr, heap->heapBase,
                                                         heap->regionShift);
                size_t startCard = HelixHeap_CardIndex(heap, base);
                size_t usedCards =
                    (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
                if (usedCards > 0U) {
                    memset(&heap->cardTable[startCard], HELIX_CARD_DIRTY,
                           usedCards);
                }
            }
        }
        // Nothing eligible to evacuate or exact-trace in Young.
        assert(youngPinnedTraceCount == 0U);
        atomic_fetch_add_explicit(&heap->consecutiveYoungSkips, 1U,
                                  memory_order_relaxed);
        atomic_store_explicit(&heap->activeYoungToSpaceReserve, 0U,
                              memory_order_release);
        for (uint32_t w = 0U; w < youngWordLimit; w++) {
            uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                 memory_order_relaxed);
            while (bits != 0ULL) {
                uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(bits);
                bits &= bits - 1ULL;
                if (i >= committed)
                    break;
                HelixRegion_ClearCyclePinMask(&heap->regions[i],
                                              HELIX_CYCLE_PIN_YOUNG);
            }
        }
        // Clear work queues STRICTLY AFTER disarming `csetTable` (`seq_cst`) so
        // no racing thread can observe `HELIX_CSET_YOUNG_PINNED` after clear.
        HelixWorkQueue_Clear(&heap->youngWorkQueue);
        HelixArraySliceQueue_Clear(&heap->youngEvacArraySliceQueue);
        HelixWorkQueue_Clear(&heap->youngWeakRefQueue);
        atomic_store_explicit(&heap->lastYoungPinnedRegions,
                              remainingPinnedYoung, memory_order_release);
        if (canYoungEagerLeaf) {
            for (uint32_t w = 0U; w < youngWordLimit; w++) {
                uint64_t ebits = atomic_load_explicit(
                    &heap->youngEagerLeafBitmap[w], memory_order_relaxed);
                while (ebits != 0ULL) {
                    uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(ebits);
                    ebits &= ebits - 1ULL;
                    if (i >= committed)
                        break;
                    HelixRegion_ClearCyclePinMask(&heap->regions[i],
                                                  HELIX_CYCLE_PIN_YOUNG);
                    HelixRegion_ClearFlag(&heap->regions[i],
                                          HELIX_REGION_FLAG_LEAF_HIT);
                }
            }
        }
        HelixSynchronizer_Release(callerIsMutator);
        atomic_store_explicit(&heap->youngGcActive, false,
                              memory_order_release);
        HelixHeap_NotifyGcProgress(heap);
        if (UNLIKELY(GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG)) {
            MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
            bool wasManaged =
                (self != NULL && currentThreadInfo.isInitialized &&
                 atomic_load_explicit(&self->state, memory_order_relaxed) ==
                     GC_MutatorThreadState_Managed);
            if (wasManaged) {
                HelixMutatorThread_PreFlushBeforeUnmanaged(self);
                HelixMutatorThread_SwitchState(self,
                                               GC_MutatorThreadState_Unmanaged);
            }
            GC_LOG_DEBUG(
                "Helix Young GC skipped: csetCount=0 (youngRegions=%u)",
                atomic_load_explicit(&heap->youngRegionCount,
                                     memory_order_relaxed));
            if (wasManaged) {
                HelixMutatorThread_Admit(self);
            }
        }
        return false;
    }

    atomic_store_explicit(&heap->consecutiveYoungSkips, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_relaxed);

    uint32_t youngReserve = HelixAssist_ComputeYoungToSpaceReserveWeighted(
        heap, committed, availFreeNow, growableR, reserveR, csetCount,
        estSurvForReserve, toSpaceBudgetCap, csetResWeightedMilliR);
    atomic_store_explicit(&heap->activeYoungToSpaceReserve, youngReserve,
                          memory_order_release);

    if (coRunningOldMark) {
        atomic_fetch_add_explicit(&heap->coRunYoungDuringOldMarkCount, 1,
                                  memory_order_relaxed);
    }
    if (coRunningOldGroup) {
        atomic_fetch_add_explicit(&heap->preemptYoungDuringOldPhase4Count, 1,
                                  memory_order_relaxed);
        if (atomic_load_explicit(&heap->oldGroupSnapYoungConsumed,
                                 memory_order_acquire)) {
            atomic_fetch_add_explicit(&heap->oldGroupSnapYoungSkips, 1ULL,
                                      memory_order_relaxed);
        }
    }

    // O(1) Double Card Table swap inside Init-Young STW: mutators resume onto
    // the clean zeroed card table while parallel workers scan, merge into
    // oldDeltaCards (when co-running with Old GC), and re-zero `cardSnapshot`
    // concurrently outside STW.
    size_t snapshotCards = HelixHeap_CommittedCards(heap);
    helixSwapCardTablesSTW(heap);

    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    // Snapshot `oldLiveBitmapValid` once inside Init-Young STW (in the same
    // `helix_collectYoungImpl` thread as `CAS(youngGcActive, false->true,
    // seq_cst)` above, so program order gives `CAS <_po load` in the `seq_cst`
    // total order against `HelixOldEvac.c`'s `exchange(oldLiveBitmapValid,
    // false, seq_cst)` + `load(youngGcActive, seq_cst)` +
    // `helix_waitYoungGcIdle` drain) and release-publish `youngOldLiveValid`
    // before parallel worker dispatch. `helix_workerYoungEvac` drives BOTH
    // pre-TAMS dead-corpse filtering (`filterLiveOld`) and `cardVerified` from
    // this single immutable boolean with zero TOCTOU race and zero per-card
    // `oldLiveBitmapValid` loads.
    assert(
        !atomic_load_explicit(&heap->youngOldLiveValid, memory_order_relaxed));
    bool snapOldLiveValid =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_seq_cst) &&
        HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL;
    atomic_store_explicit(&heap->youngOldLiveValid, snapOldLiveValid,
                          memory_order_release);
    HelixWorkQueue_Clear(&heap->youngWorkQueue);
    HelixArraySliceQueue_Clear(&heap->youngEvacArraySliceQueue);
    // Movable `StableRef[T]` roots: evacuate any Young CSet target directly to
    // To-Space and seed `youngWorkQueue` with zero region pinning.
    HelixStableRef_EvacuateCSetRootsSTW(heap, HELIX_CSET_YOUNG);

    bool pausedOldMark = false;
    HelixWorkChunk *cleanOldYoungHead = NULL;
    HelixWorkChunk *cleanSatbHead = NULL;
    HelixWorkChunk *cleanOldWeakHead = NULL;
    bool completedInSingleStw = false;
    bool stwPreEvacRan = false;
    size_t stwPreScannedCards = 0U;

    // Work-bounded single-STW micro-Young fast path:
    // When no Old GC phase co-runs, free headroom is healthy, and recent
    // empirical survival & dirty-card work are tiny, attempt bounded
    // synchronous evacuation inside Init-Young STW (hard-capped at <=768 dirty
    // cards, <=192 KiB copied, <=8192 traced objects, and <=350 us wall-clock).
    // If all work completes within budget, we skip arming `evacActive` (0%
    // load-barrier slow-path duty cycle) and merge Init-Young + Finish-Young
    // into one sub-ms STW pause; if the budget is exceeded, we arm
    // `evacActive`, release STW, and seamlessly resume concurrent evacuation
    // from the exact `youngPinnedRootCursor` / `youngCardCursor` / work queues.
    {
        uint32_t microCooldown = atomic_load_explicit(
            &heap->youngMicroStwCooldown, memory_order_relaxed);
        if (microCooldown > 0U) {
            atomic_store_explicit(&heap->youngMicroStwCooldown,
                                  microCooldown - 1U, memory_order_relaxed);
        } else {
            uint64_t yCntMicro =
                atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
            uint64_t ewmaSurvMicro = atomic_load_explicit(
                &heap->youngSurvivalPermille, memory_order_relaxed);
            uint64_t peakSurvMicro = atomic_load_explicit(
                &heap->youngSurvivalPeakPermille, memory_order_relaxed);
            size_t lastCardsMicro = atomic_load_explicit(
                &heap->lastYoungCycleCardsScanned, memory_order_relaxed);
            uint64_t lastCopiedMicro = atomic_load_explicit(
                &heap->lastYoungCopiedBytes, memory_order_relaxed);
            uint32_t pinRootCntMicro = atomic_load_explicit(
                &heap->youngPinnedRootCount, memory_order_relaxed);
            bool pinRootOvMicro = atomic_load_explicit(
                &heap->youngPinnedRootOverflow, memory_order_relaxed);
            bool tryMicroStw =
                !callerIsMutator && !coRunningOldMark && !coRunningOldGroup &&
                !partialYoungCSet && youngFullScanCount <= 2U &&
                availFreeNow > reserveR + 2U &&
                !atomic_load_explicit(&heap->stressEvacEnabled,
                                      memory_order_relaxed) &&
                !atomic_load_explicit(&heap->raceJitterEnabled,
                                      memory_order_relaxed) &&
                yCntMicro >= 4ULL && ewmaSurvMicro < 25ULL &&
                peakSurvMicro < 50ULL && lastCardsMicro <= 768U &&
                lastCopiedMicro <= ((uint64_t)192U << 10) && !pinRootOvMicro &&
                pinRootCntMicro <= 256U &&
                snapshotCards <= ((size_t)1024U << 10);
            if (tryMicroStw) {
                heap->youngCardLimit = snapshotCards;
                heap->youngEvacWorkUnits =
                    csetCount + pinnedYoungCount + youngEagerLeafProbeCount;
                atomic_store_explicit(&heap->youngPinnedRootCursor, 0U,
                                      memory_order_release);
                atomic_store_explicit(&heap->youngCardCursor, 0,
                                      memory_order_release);
                HelixYoungStwBudget microBudget = {
                    .maxDirtyCards = 768U,
                    .maxCopiedBytes = (uint64_t)192U << 10,
                    .maxStep2Objs = 8192U,
                    .deadlineNs = Time_current_nanos() + 350000ULL,
                    .cardsScanned = 0U,
                    .exhausted = false,
                };
                helix_workerYoungEvacImpl(heap, HELIX_WORKER_ID_FALLBACK,
                                          /*isConcurrent=*/false,
                                          /*skipCardScan=*/false, &microBudget);
                stwPreEvacRan = true;
                stwPreScannedCards = microBudget.cardsScanned;
                if (!microBudget.exhausted &&
                    !HelixWorkQueue_CountAtLeast(&heap->youngWeakRefQueue,
                                                 64U)) {
                    completedInSingleStw = true;
                    atomic_store_explicit(&heap->youngMicroStwBailStreak, 0U,
                                          memory_order_relaxed);
                    atomic_fetch_add_explicit(
                        &heap->youngMicroStwCompletedCount, 1ULL,
                        memory_order_relaxed);
                    // Clear `YOUNG_FULL_SCAN` BEFORE Finish-Young reuses
                    // `heap->youngReclaimIds` (matching the concurrent post-
                    // scan cleanup below).
                    for (uint32_t k = 0U; k < youngFullScanCount; k++) {
                        HelixRegion_ClearFlag(
                            &heap->regions[heap->youngReclaimIds[k]],
                            HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
                    }
                } else {
                    atomic_fetch_add_explicit(&heap->youngMicroStwBailoutCount,
                                              1ULL, memory_order_relaxed);
                    uint32_t prevStreak = atomic_load_explicit(
                        &heap->youngMicroStwBailStreak, memory_order_relaxed);
                    uint32_t nextStreak =
                        prevStreak < 3U ? (prevStreak + 1U) : 3U;
                    atomic_store_explicit(&heap->youngMicroStwBailStreak,
                                          nextStreak, memory_order_relaxed);
                    uint32_t nextCooldown =
                        (nextStreak == 1U) ? 2U
                                           : ((nextStreak == 2U) ? 4U : 8U);
                    atomic_store_explicit(&heap->youngMicroStwCooldown,
                                          nextCooldown, memory_order_relaxed);
                }
            }
        }
    }

    uint64_t fyT0 = 0ULL;
    uint32_t diagFyEvacW = 0U;
    size_t diagFyEvacChunks = 0U;
    if (!completedInSingleStw) {
        atomic_fetch_or_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        uint64_t iyT4 = dbgTiming ? Time_current_nanos() : 0ULL;
        HelixSynchronizer_Release(callerIsMutator);

        // ---------------------------------------------------------------------
        // Concurrent Single-Phase Mark-and-Copy & Reference Updating
        // ---------------------------------------------------------------------
        bool switchedYoung = helix_enterUnmanagedForGcWork(callerIsMutator);
        if (UNLIKELY(dbgTiming &&
                     (iyT4 - iyT0) >=
                         (diagThreshY > 0ULL ? diagThreshY : 500000ULL))) {
            if (diagThreshY > 0ULL) {
                fprintf(
                    stderr,
                    "[HELIX_DIAG_IY] total=%.3fms prep=%.3fms roots=%.3fms "
                    "cset=%.3fms csetCount=%u free=%u maxCSet=%u spec=%zu "
                    "skip=%llu res=%zu stkKB=%llu custKB=%llu specKB=%llu "
                    "dynKB=%llu dyn=%.3fms partial=%d fullScan=%u edenW=%u "
                    "weighted=%u mut=%zu stwW=%u\n",
                    (double)(iyT4 - iyT0) / 1e6, (double)(iyT1 - iyT0) / 1e6,
                    (double)(iyT2 - iyT1) / 1e6, (double)(iyT4 - iyT3) / 1e6,
                    csetCount, freeNow, maxYoungCSet, heap->specialObjectCount,
                    (unsigned long long)atomic_load_explicit(
                        &heap->lastStwSpecialYoungSkipped,
                        memory_order_relaxed),
                    atomic_load_explicit(&heap->stwResumedSpecials,
                                         memory_order_relaxed),
                    (unsigned long long)(atomic_load_explicit(
                                             &heap->lastStwDiagStackBytes,
                                             memory_order_relaxed) >>
                                         10),
                    (unsigned long long)(atomic_load_explicit(
                                             &heap->lastStwDiagCustomBytes,
                                             memory_order_relaxed) >>
                                         10),
                    (unsigned long long)(atomic_load_explicit(
                                             &heap->lastStwDiagSpecialBytes,
                                             memory_order_relaxed) >>
                                         10),
                    (unsigned long long)(atomic_load_explicit(
                                             &heap->lastStwDiagDynBytes,
                                             memory_order_relaxed) >>
                                         10),
                    (double)atomic_load_explicit(&heap->lastStwDiagDynNs,
                                                 memory_order_relaxed) /
                        1e6,
                    (int)partialYoungCSet, youngFullScanCount,
                    weightedBudget.edenWeightPm,
                    (unsigned)weightedBudget.applyWeightedCap,
                    atomic_load_explicit(&heap->lastStwMutatorCount,
                                         memory_order_relaxed),
                    (unsigned)atomic_load_explicit(&heap->lastStwRootWorkers,
                                                   memory_order_relaxed));
            } else {
                GC_LOG_DEBUG(
                    "Helix Init-Young STW slow (%.3fms): prep=%.3fms "
                    "roots=%.3fms spec=%.3fms cset=%.3fms csetCount=%u "
                    "free=%u maxCSet=%u specCount=%zu",
                    (double)(iyT4 - iyT0) / 1e6, (double)(iyT1 - iyT0) / 1e6,
                    (double)(iyT2 - iyT1) / 1e6, (double)(iyT3 - iyT2) / 1e6,
                    (double)(iyT4 - iyT3) / 1e6, csetCount, freeNow,
                    maxYoungCSet, heap->specialObjectCount);
            }
        }
        HelixAssist_OpenYoung(heap);
        HelixHeap_RunYoungEvacTaskEx(heap, snapshotCards, csetCount,
                                     pinnedYoungCount +
                                         youngEagerLeafProbeCount,
                                     stwPreEvacRan, stwPreScannedCards);
        HelixAssist_CloseYoung(heap);
        // Drain any residual chunks re-queued by concurrent mutator assist /
        // LVB array handoffs OUTSIDE STW after `youngAssistOpen` closes so
        // Finish-Young STW only sees sub-50us Window-B stragglers.
        for (uint32_t prePass = 0U;
             prePass < 2U &&
             (!HelixWorkQueue_IsEmpty(&heap->youngWorkQueue) ||
              HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue) > 0U);
             prePass++) {
            helix_workerYoungEvacImpl(heap, HELIX_WORKER_ID_FALLBACK,
                                      /*isConcurrent=*/true,
                                      /*skipCardScan=*/true, NULL);
        }
        // All parallel Young card-scan workers AND residual drain passes have
        // finished (`youngCardCursor >= totalCards`, `youngAssistOpen ==
        // false`): clear `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` outside STW across
        // every recorded non-CSet region (covering both regions remaining in
        // `youngRegionBitmap` and pinned regions tenured in-place to OLD)
        // BEFORE Finish-Young STW reuses `heap->youngReclaimIds`.
        for (uint32_t k = 0U; k < youngFullScanCount; k++) {
            HelixRegion_ClearFlag(&heap->regions[heap->youngReclaimIds[k]],
                                  HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
        }

        // If co-running with Old Phase 1 Concurrent Mark, pause
        // helix_workerOldMark threads OUTSIDE STW before Finish-Young and
        // pre-rewrite non-CSet / already-forwarded entries out of
        // oldMarkYoungQueue, satbQueue, and oldWeakRefQueue so Finish-Young STW
        // stays strictly <1ms even on 12 GB heaps under heavy SATB traffic.
        if (coRunningOldMark) {
            helix_pauseOldMarkWorkers(heap);
            pausedOldMark = true;
            preRewriteOldQueueOutsideSTW(
                heap, &heap->oldMarkYoungQueue, &heap->oldMarkQueue,
                &cleanOldYoungHead, &cleanOldYoungHead, true, true, true);
            preRewriteOldQueueOutsideSTW(
                heap, &heap->satbQueue, &heap->oldMarkQueue, &cleanSatbHead,
                &cleanOldYoungHead, false, true, false);
            preRewriteOldQueueOutsideSTW(
                heap, &heap->oldWeakRefQueue, &heap->oldWeakRefQueue,
                &cleanOldWeakHead, NULL, false, false, false);
        }
        helix_leaveUnmanagedForGcWork(switchedYoung);

        // ---------------------------------------------------------------------
        // Short STW Finish-Young
        // ---------------------------------------------------------------------
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        fyT0 = dbgTiming ? Time_current_nanos() : 0ULL;
    } else {
        fyT0 = dbgTiming ? iyT0 : 0ULL;
    }

    // Drain any final objects (including late Window-B mutator LVB Old copies)
    // to a strict fixpoint while all mutators are paused at safepoints.
    // Substantial Window-B backlogs fan out across all idle hardware cores via
    // `HELIX_TASK_STW_YOUNG_DRAIN` (`HelixHeap_RunStwParallelTask` uses
    // non-blocking `trylock` on `taskDispatchLock` and safely falls back to
    // `HELIX_WORKER_ID_FALLBACK` if Old Phase 3 holds the pool).
    // Quiesce any in-flight Unmanaged/foreign Step-1 CSet evacuations (paired
    // via `seq_cst` Dekker with `HelixSynchronizer_stopThreads = true`) before
    // draining final Window-B items so no To-Space copy can land after queues
    // are drained and From-Space is reclaimed.
    HelixHeap_WaitUnmanagedEvacQuiesceSTW(heap);
    drainYoungWindowBInStw(heap, &diagFyEvacW, &diagFyEvacChunks);
    // Update movable `StableRef[T]` slots BEFORE rescue and weak/special
    // processing so any newly-discovered non-leaf `HELIX_CSET_YOUNG_PINNED`
    // referent enqueued into `youngWorkQueue` is drained to fixpoint and any
    // un-forwarded emergency CSet target is rescued cleanly.
    HelixStableRef_UpdateForwardedSTW(heap, HELIX_CSET_YOUNG,
                                      HELIX_CYCLE_PIN_YOUNG);
    if (UNLIKELY(!HelixWorkQueue_IsEmpty(&heap->youngWorkQueue) ||
                 HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue) >
                     0U)) {
        drainYoungWindowBInStw(heap, NULL, NULL);
    }
    uint64_t fyT1 = dbgTiming ? Time_current_nanos() : 0ULL;

    // If any armed Young CSet region became emergency-pinned (OOM) or
    // permanently pinned during concurrent evacuation, run the allocation-free
    // fixpoint to update forwarded peer refs / pin un-forwarded peers before
    // freeing the remaining CSet regions.
    // First, if Young evacuation aborted OR an Unmanaged/FFI thread acquired an
    // explicit pin on an exact-traced non-leaf `HELIX_CSET_YOUNG_PINNED` region
    // mid-cycle, stamp `HELIX_CYCLE_PIN_YOUNG` on it BEFORE rescue so the
    // fixpoint also repairs every un-traced object slot and dirties cross-gen
    // cards before weak processing and reclamation.
    uint32_t committedEnd = HelixHeap_CommittedRegions(heap);
    bool youngEvacAborted =
        (atomic_load_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                              memory_order_acquire) != HELIX_EVAC_NORMAL);
    if (UNLIKELY(youngPinnedTraceCount > 0U)) {
        uint32_t tWordLim = (committedEnd + 63U) >> 6;
        for (uint32_t pw = 0U; pw < tWordLim; pw++) {
            uint64_t pbits = atomic_load_explicit(&heap->youngRegionBitmap[pw],
                                                  memory_order_relaxed);
            while (pbits != 0ULL) {
                uint32_t pi = (pw << 6) + (uint32_t)__builtin_ctzll(pbits);
                pbits &= pbits - 1ULL;
                if (pi >= committedEnd)
                    break;
                uint8_t pCSet = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[pi],
                    memory_order_acquire);
                if (HelixHeap_IsYoungPinnedCSet(pCSet)) {
                    HelixRegion *pr = &heap->regions[pi];
                    if (!HelixRegion_HasFlagRelaxed(pr,
                                                    HELIX_REGION_FLAG_LEAF) &&
                        (youngEvacAborted ||
                         pCSet == HELIX_CSET_YOUNG_PINNED_LATCHED ||
                         atomic_load_explicit(&pr->transientPinCount,
                                              memory_order_acquire) > 0U ||
                         atomic_load_explicit(&pr->permanentPinCount,
                                              memory_order_acquire) > 0U)) {
                        HelixRegion_SetCyclePinMask(pr, HELIX_CYCLE_PIN_YOUNG);
                    }
                }
            }
        }
    }
    helix_rescuePinnedCSetRegionsSTW(heap, HELIX_CSET_YOUNG, NULL,
                                     committedEnd);
    if (UNLIKELY(
            (youngPinnedProbeCount > 0U || youngEagerLeafProbeCount > 0U) &&
            youngEvacAborted)) {
        // Young evacuation aborted: traced liveness into probed regions may be
        // incomplete, so mark every `HELIX_CSET_YOUNG_PINNED` and
        // `HELIX_CSET_YOUNG_EAGER_LEAF` region conservatively live before weak
        // processing & reclamation.
        uint32_t pWordLim = (committedEnd + 63U) >> 6;
        if (youngPinnedProbeCount > 0U) {
            for (uint32_t pw = 0U; pw < pWordLim; pw++) {
                uint64_t pbits = atomic_load_explicit(
                    &heap->youngRegionBitmap[pw], memory_order_relaxed);
                while (pbits != 0ULL) {
                    uint32_t pi = (pw << 6) + (uint32_t)__builtin_ctzll(pbits);
                    pbits &= pbits - 1ULL;
                    if (pi >= committedEnd)
                        break;
                    if (HelixHeap_IsYoungPinnedCSet(heap->csetTable[pi])) {
                        HelixRegion_SetCyclePinMask(&heap->regions[pi],
                                                    HELIX_CYCLE_PIN_YOUNG);
                    }
                }
            }
        }
        if (youngEagerLeafProbeCount > 0U &&
            heap->youngEagerLeafBitmap != NULL) {
            for (uint32_t pw = 0U; pw < pWordLim; pw++) {
                uint64_t ebits = atomic_load_explicit(
                    &heap->youngEagerLeafBitmap[pw], memory_order_relaxed);
                while (ebits != 0ULL) {
                    uint32_t pi = (pw << 6) + (uint32_t)__builtin_ctzll(ebits);
                    ebits &= ebits - 1ULL;
                    if (pi >= committedEnd)
                        break;
                    if (heap->csetTable[pi] == HELIX_CSET_YOUNG_EAGER_LEAF) {
                        uint32_t headId = HelixHeap_SpanHeadId(heap, pi);
                        HelixRegion_SetCyclePinMask(&heap->regions[headId],
                                                    HELIX_CYCLE_PIN_YOUNG);
                    }
                }
            }
        }
    }
    uint64_t fyT2 = dbgTiming ? Time_current_nanos() : 0ULL;

    if (coRunningOldMark) {
        // Flush mutator SATB buffers and rewrite/prune Young-only Old Mark
        // queues while both mutators and helix_workerOldMark threads are paused
        // so zero freed Young CSet pointers remain in any queue.
        HelixBarrier_FlushAllMutatorSatb(heap);
        updateAndPruneOldMarkQueuesForYoungCSetSTW(heap);
    }
    uint64_t fyT4 = dbgTiming ? Time_current_nanos() : 0ULL;

    uint64_t ryT0 = 0ULL;
    bool concurrentYoungWeak =
        !completedInSingleStw &&
        HelixWorkQueue_CountAtLeast(&heap->youngWeakRefQueue, 64U);
    if (!concurrentYoungWeak) {
        // Fast path (< 64 WeakRefs total across all worker chunks): drain
        // inline in Finish-Young STW with zero extra safepoint overhead.
        // External `weakSlotRegions` are processed once strictly AFTER Phase
        // F2a late rescue & dual-bitmap pruning below.
        helix_workerYoungWeakProc(heap);
    } else {
        // Concurrent WeakReference processing:
        // 1) Pre-clear/update unbarriered external `weakSlotRegions` BEFORE
        //    releasing Finish-Young STW so mutators running during Window-B
        //    cannot read a pre-existing dying WeakSlot onto their stack (which
        //    Reclaim-Young STW does not re-scan) or resurrect dying targets.
        //    A second pass runs inside Reclaim-Young STW strictly AFTER
        //    Window-B rescue and Phase F2a pruning to handle any WeakSlots
        //    registered or written during Window-B as well as exact-pruned
        //    `!LEAF` regions.
        // 2) Arm `HELIX_WEAK_PROC_YOUNG` before resuming mutators so
        //    `weak_ref_get`/`refers_to` cannot resurrect dying referents while
        //    parallel workers drain `youngWeakRefQueue` outside STW.
        uint64_t fyPreWeakT0 = dbgTiming ? Time_current_nanos() : 0ULL;
        helix_processYoungWeakSlotsSTW(heap, false);
        uint64_t fyPreWeakT1 = dbgTiming ? Time_current_nanos() : 0ULL;
        atomic_fetch_or_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            HELIX_WEAK_PROC_YOUNG, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        HelixSynchronizer_Release(callerIsMutator);

        bool switchedWeak = helix_enterUnmanagedForGcWork(callerIsMutator);
        if (UNLIKELY(dbgTiming &&
                     (fyPreWeakT1 - fyT0) >=
                         (diagThreshY > 0ULL ? diagThreshY : 500000ULL))) {
            uint64_t preWeakNs = (fyPreWeakT1 >= fyPreWeakT0)
                                     ? (fyPreWeakT1 - fyPreWeakT0)
                                     : 0ULL;
            if (diagThreshY > 0ULL) {
                fprintf(stderr,
                        "[HELIX_DIAG_FY] total=%.3fms evac=%.3fms "
                        "rescue=%.3fms weak=%.3fms coOld=%.3fms "
                        "reclaim=0.000ms coRun=%d concWeak=1 evacW=%u "
                        "evacChunks=%zu\n",
                        (double)(fyPreWeakT1 - fyT0) / 1e6,
                        (double)(fyT1 - fyT0) / 1e6,
                        (double)(fyT2 - fyT1) / 1e6, (double)preWeakNs / 1e6,
                        (double)(fyT4 - fyT2) / 1e6, (int)coRunningOldMark,
                        diagFyEvacW, diagFyEvacChunks);
            } else {
                GC_LOG_DEBUG(
                    "Helix Finish-Young STW slow (%.3fms, concWeak=1): "
                    "evac=%.3fms rescue=%.3fms weak=%.3fms coOld=%.3fms "
                    "coRun=%d",
                    (double)(fyPreWeakT1 - fyT0) / 1e6,
                    (double)(fyT1 - fyT0) / 1e6, (double)(fyT2 - fyT1) / 1e6,
                    (double)preWeakNs / 1e6, (double)(fyT4 - fyT2) / 1e6,
                    (int)coRunningOldMark);
            }
        }
        HelixHeap_RunYoungWeakProcTask(heap);
        helix_leaveUnmanagedForGcWork(switchedWeak);

        // Tiny Reclaim-Young STW: disarm HELIX_WEAK_PROC_YOUNG, drain any
        // residual Window-B Young work items produced during concurrent weak
        // processing, and free unpinned Young CSet regions.
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        ryT0 = dbgTiming ? Time_current_nanos() : 0ULL;
        atomic_fetch_and_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            (uint8_t)~HELIX_WEAK_PROC_YOUNG, memory_order_release);
        HelixHeap_WaitUnmanagedEvacQuiesceSTW(heap);
        drainYoungWindowBInStw(heap, NULL, NULL);
        if (UNLIKELY(youngPinnedTraceCount > 0U)) {
            uint32_t tWordLim = (committedEnd + 63U) >> 6;
            bool needWeakWindowRescue = false;
            for (uint32_t pw = 0U; pw < tWordLim; pw++) {
                uint64_t pbits = atomic_load_explicit(
                    &heap->youngRegionBitmap[pw], memory_order_relaxed);
                while (pbits != 0ULL) {
                    uint32_t pi = (pw << 6) + (uint32_t)__builtin_ctzll(pbits);
                    pbits &= pbits - 1ULL;
                    if (pi >= committedEnd)
                        break;
                    uint8_t pCSet = atomic_load_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[pi],
                        memory_order_acquire);
                    if (HelixHeap_IsYoungPinnedCSet(pCSet)) {
                        HelixRegion *pr = &heap->regions[pi];
                        if (!HelixRegion_HasFlagRelaxed(
                                pr, HELIX_REGION_FLAG_LEAF) &&
                            (pCSet == HELIX_CSET_YOUNG_PINNED_LATCHED ||
                             atomic_load_explicit(&pr->transientPinCount,
                                                  memory_order_acquire) > 0U ||
                             atomic_load_explicit(&pr->permanentPinCount,
                                                  memory_order_acquire) > 0U ||
                             (atomic_load_explicit(&pr->cyclePinned,
                                                   memory_order_acquire) &
                              HELIX_CYCLE_PIN_YOUNG) != 0U)) {
                            HelixRegion_SetCyclePinMask(pr,
                                                        HELIX_CYCLE_PIN_YOUNG);
                            needWeakWindowRescue = true;
                        }
                    }
                }
            }
            if (needWeakWindowRescue) {
                helix_rescuePinnedCSetRegionsSTW(heap, HELIX_CSET_YOUNG, NULL,
                                                 committedEnd);
            }
        }
        // A mutator that evacuates a reference object of an Old group may copy
        // it before a weak worker updates the referent, and queue the copy
        // after the workers have left. Its referent still points into a region
        // that is freed below.
        if (UNLIKELY(!HelixWorkQueue_IsEmpty(&heap->youngWeakRefQueue))) {
            helix_workerYoungWeakProc(heap);
        }
        if (coRunningOldMark) {
            HelixBarrier_FlushAllMutatorSatb(heap);
            updateAndPruneOldMarkQueuesForYoungCSetSTW(heap);
        }
    }

    // Phase F2a (strictly BEFORE `helix_updateAndPruneSpecialObjectsSTW`,
    // `HelixVerify_CheckSTW`, and reclaiming ANY `HELIX_CSET_YOUNG` region):
    // Atomically disarm every exact-traced `!LEAF` `HELIX_CSET_YOUNG_PINNED`
    // region (`prevCSet = atomic_exchange(NONE, seq_cst)` -> check
    // `prevCSet == LATCHED`, `transientPinCount`, `permanentPinCount`, and
    // `HELIX_CYCLE_PIN_YOUNG`). Reuses idle `heap->youngReclaimIds`
    // (`[0..maxRegions)`, zero malloc/OOM inside STW) with bit 31 =
    // `latePinned` (`conservativeKeep`) and bit 30 = `anyLive`.
    // When `hasLateRescue` is true, conservatively rescue ALL `nlEntries` so
    // transitive references `R_A -> R_B` across multiple disarmed `!LEAF`
    // regions close to fixpoint; otherwise prune dead siblings from BOTH
    // `allocBitmap` and `liveBitmap` (`HELIX_BM_FULL`) so `specialObjects`
    // pruning and `HelixVerify_CheckSTW` both see the finalized exact graph.
    committedEnd = HelixHeap_CommittedRegions(heap);
    uint32_t endWordLimit = (committedEnd + 63U) >> 6;
    uint32_t *nlEntries = heap->youngReclaimIds;
    uint32_t nlCount = 0U;
    bool hasPrunedNonLeaf = false;
    if (UNLIKELY(youngPinnedTraceCount > 0U)) {
        bool hasLateRescue = false;
        for (uint32_t w = 0U; w < endWordLimit; w++) {
            uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                 memory_order_relaxed);
            while (bits != 0ULL) {
                uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(bits);
                bits &= bits - 1ULL;
                if (i >= committedEnd)
                    break;
                uint8_t curCSet = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[i],
                    memory_order_relaxed);
                if (!HelixHeap_IsYoungPinnedCSet(curCSet)) {
                    continue;
                }
                HelixRegion *pr = &heap->regions[i];
                if (HelixRegion_HasFlagRelaxed(pr, HELIX_REGION_FLAG_LEAF)) {
                    continue;
                }
                uint8_t prevCSet = atomic_exchange_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[i], HELIX_CSET_NONE,
                    memory_order_seq_cst);
                bool latePinned =
                    (prevCSet == HELIX_CSET_YOUNG_PINNED_LATCHED) ||
                    (atomic_load_explicit(&pr->transientPinCount,
                                          memory_order_seq_cst) > 0U) ||
                    (atomic_load_explicit(&pr->permanentPinCount,
                                          memory_order_seq_cst) > 0U) ||
                    ((atomic_load_explicit(&pr->cyclePinned,
                                           memory_order_acquire) &
                      HELIX_CYCLE_PIN_YOUNG) != 0U);
                assert(nlCount < heap->maxRegions);
                assert((i & 0xC0000000U) == 0U);
                nlEntries[nlCount++] = i | (latePinned ? 0x80000000U : 0U);
                if (latePinned) {
                    hasLateRescue = true;
                }
            }
        }
        if (UNLIKELY(hasLateRescue)) {
            for (uint32_t k = 0U; k < nlCount; k++) {
                nlEntries[k] |= 0x80000000U;
            }
            helix_rescueExplicitYoungRegionsAndFixpointSTW(
                heap, nlEntries, nlCount, committedEnd);
            if (UNLIKELY(!HelixWorkQueue_IsEmpty(&heap->youngWeakRefQueue))) {
                helix_workerYoungWeakProc(heap);
            }
        }
        const bool hasOldLiveBm =
            HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL;
        HelixStwPruneF2aItem inlineItems[HELIX_STW_PRUNE_F2A_INLINE_CAP];
        HelixStwPruneF2aItem *f2aItems = inlineItems;
        size_t f2aTotalChunks = 0U;
        bool useParallelF2a =
            (nlCount > 0U && atomic_load_explicit(&heap->totalWorkerCount,
                                                  memory_order_acquire) > 0);
        if (useParallelF2a && nlCount > HELIX_STW_PRUNE_F2A_INLINE_CAP) {
            f2aItems = (HelixStwPruneF2aItem *)HelixFootprint_Malloc(
                HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                (size_t)nlCount * sizeof(HelixStwPruneF2aItem));
            if (f2aItems == NULL) {
                f2aItems = inlineItems;
                useParallelF2a = false;
            }
        }
        if (useParallelF2a) {
            for (uint32_t k = 0U; k < nlCount; k++) {
                uint32_t entry = nlEntries[k];
                uint32_t i = entry & 0x3FFFFFFFU;
                bool conservativeKeep = (entry & 0x80000000U) != 0U;
                HelixRegion *pr = &heap->regions[i];
                uintptr_t pBase =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                uintptr_t pTop =
                    atomic_load_explicit(&pr->top, memory_order_relaxed);
                size_t gStart = HelixHeap_GranuleIndex(heap, pBase);
                size_t gTop = (pTop > pBase)
                                  ? HelixHeap_GranuleIndex(heap, pTop)
                                  : gStart;
                size_t wStart = gStart >> 6;
                size_t wEnd = (gTop + 63U) >> 6;
                size_t words = (wEnd > wStart) ? (wEnd - wStart) : 0U;
                size_t chunks = (words + HELIX_STW_PRUNE_F2A_CHUNK_WORDS - 1U) /
                                HELIX_STW_PRUNE_F2A_CHUNK_WORDS;
                f2aItems[k].wStart = wStart;
                f2aItems[k].wEnd = wEnd;
                f2aItems[k].chunkStart = f2aTotalChunks;
                f2aItems[k].chunkEnd = f2aTotalChunks + chunks;
                f2aItems[k].conservativeKeep = conservativeKeep;
                atomic_init(&f2aItems[k].anyLive, 0U);
                f2aTotalChunks += chunks;
            }
            if (f2aTotalChunks < HELIX_STW_PRUNE_F2A_PARALLEL_MIN_CHUNKS) {
                useParallelF2a = false;
            }
        }
        if (useParallelF2a) {
            HelixStwPruneF2aState pst;
            pst.items = f2aItems;
            pst.itemCount = nlCount;
            pst.totalChunks = f2aTotalChunks;
            pst.hasOldLiveBm = hasOldLiveBm;
            atomic_init(&pst.cursor, 0U);
            size_t workUnits = (f2aTotalChunks + 1U) >> 1U;
            atomic_store_explicit(&heap->stwRescueState, (void *)&pst,
                                  memory_order_release);
            HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_PRUNE_PINNED_F2A,
                                         workUnits, workUnits >= 4U);
            atomic_store_explicit(&heap->stwRescueState, NULL,
                                  memory_order_release);
            for (uint32_t k = 0U; k < nlCount; k++) {
                if (!f2aItems[k].conservativeKeep) {
                    uint32_t i = nlEntries[k] & 0x3FFFFFFFU;
                    HelixRegion *pr = &heap->regions[i];
                    // Uncontended Phase F2a (`!conservativeKeep`): zero FFI
                    // threads won `CAS(3 -> 5)` before `exchange(NONE)` and
                    // `helixPrunePinnedF2aWordRange` cleared every bit in
                    // `[wStart, wEnd)`, so `youngPinLiveBitmap[i]` is clean.
                    HelixRegion_ClearFlag(pr,
                                          HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
                    atomic_store_explicit(&pr->bitmapState, HELIX_BM_FULL,
                                          memory_order_release);
                    if (atomic_load_explicit(&f2aItems[k].anyLive,
                                             memory_order_relaxed) != 0U) {
                        nlEntries[k] |= 0x40000000U;
                    }
                    hasPrunedNonLeaf = true;
                }
            }
        } else {
            for (uint32_t k = 0U; k < nlCount; k++) {
                uint32_t entry = nlEntries[k];
                uint32_t i = entry & 0x3FFFFFFFU;
                bool conservativeKeep = (entry & 0x80000000U) != 0U;
                HelixRegion *pr = &heap->regions[i];
                uintptr_t pBase =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                uintptr_t pTop =
                    atomic_load_explicit(&pr->top, memory_order_relaxed);
                size_t gStart = HelixHeap_GranuleIndex(heap, pBase);
                size_t gTop = (pTop > pBase)
                                  ? HelixHeap_GranuleIndex(heap, pTop)
                                  : gStart;
                size_t wStart = gStart >> 6;
                size_t wEnd = (gTop + 63U) >> 6;
                bool anyLive = helixPrunePinnedF2aWordRange(
                    heap, wStart, wEnd, conservativeKeep, hasOldLiveBm);
                if (!conservativeKeep) {
                    HelixRegion_ClearFlag(pr,
                                          HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
                    atomic_store_explicit(&pr->bitmapState, HELIX_BM_FULL,
                                          memory_order_release);
                    if (anyLive) {
                        nlEntries[k] |= 0x40000000U;
                    }
                    hasPrunedNonLeaf = true;
                }
            }
        }
        if (f2aItems != inlineItems) {
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, f2aItems,
                                (size_t)nlCount * sizeof(HelixStwPruneF2aItem));
        }
    }

    // Finalize external `weakSlotRegions` strictly AFTER Window-B (when
    // `concurrentYoungWeak` ran) and Phase F2a late rescue / dual-bitmap
    // pruning so:
    //  1) any WeakSlot registered or mutated during Window-B targeting Young
    //     CSet / `YOUNG_EAGER_LEAF` / `YOUNG_PINNED` is updated or cleared,
    //  2) late-rescued `!LEAF` regions keep valid WeakSlots intact, and
    //  3) exact-pruned dead siblings (`cset == NONE`, `HELIX_BM_FULL`,
    //     `allocBitmap == 0`) are cleared before `HelixVerify_CheckSTW` and
    //     region reclamation.
    uint64_t fyWeakT0 = dbgTiming ? Time_current_nanos() : 0ULL;
    helix_processYoungWeakSlotsSTW(heap, hasPrunedNonLeaf);
    uint64_t fyWeakT1 = dbgTiming ? Time_current_nanos() : 0ULL;

    // Prune dead `specialObjects` strictly AFTER Phase F2a late rescue &
    // dual-bitmap pruning so late-rescued `!LEAF` regions never lose live
    // special entries while exact-pruned dead siblings are removed cleanly
    // before `HelixVerify_CheckSTW`.
    uint64_t fySpecT0 = dbgTiming ? Time_current_nanos() : 0ULL;
    helix_updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_YOUNG, true,
                                          HELIX_CYCLE_PIN_YOUNG);
    uint64_t fySpecT1 = dbgTiming ? Time_current_nanos() : 0ULL;

    // Pure 3-state 1C+ anti-snowball: this Young GC (`csetCount > 0`) has
    // completed scanning `oldGroupCardSnapshot` and re-dirtying every
    // surviving Old->Young card into active `cardTable`. Mark
    // `oldGroupSnapYoungConsumed = true` strictly inside Finish-Young STW
    // BEFORE `HelixVerify_CheckSTW` so:
    //  1) `GC_HELIX_VERIFY=1` immediately checks that zero surviving
    //     Old->Young cards rely on `oldGroupCardSnapshot`,
    //  2) subsequent preemptive Young GCs #2..K during this Group `g` skip
    //     `oldGroupCardSnapshot` completely, and
    //  3) `workerOldMergeCards` clears `oldGroupCardSnapshot` without merging
    //     dead cards into `cardTable`.
    if (atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire)) {
        atomic_store_explicit(&heap->oldGroupSnapYoungConsumed, true,
                              memory_order_release);
    }

    assert(HelixWorkQueue_IsEmpty(&heap->youngWeakRefQueue));
    HelixVerify_CheckSTW(heap, HELIX_VERIFY_FINISH_YOUNG, HELIX_CSET_YOUNG,
                         HELIX_CYCLE_PIN_YOUNG);

    // Reclaim every Young CSet region that was not pinned in place.
    // Defer bitmap/card/CRDT metadata zeroing outside STW (in parallel across
    // GC workers) across ALL phases so Finish-Young STW stays strictly <1 ms
    // even on 4-12 GB heaps when overlapping with Old Phase 2/3
    // (`workerOldBuildRSet` skips `YOUNG`/`YOUNG_SURVIVOR`/`RECLAIMING` regions
    // before touching CRDT or bitmaps, and `HelixGrouping` inspects `OLD`
    // regions only). Keep only a tiny region-size-scaled inline seed when free
    // headroom is tight.
    bool oldActiveNow =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    const bool canDeferReclaim = true;
    uint32_t reserveREnd = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t freeBeforeReclaim =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t inlineTarget = 0U;
    if (freeBeforeReclaim <= reserveREnd + 8U) {
        if (heap->regionSize <= ((size_t)2U << 20)) {
            inlineTarget = 2U;
        } else {
            inlineTarget = 1U;
        }
    }
    atomic_store_explicit(&heap->activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    uint32_t reclaimed = 0;
    uint32_t deferredYoungReclaim = 0;
    uint32_t emergencyPinnedYoung = 0;
    uint64_t emergencyPinnedUsedBytes = 0ULL;
    size_t survAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    size_t unpinnedSurvAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    uint32_t survAgeRegions[HELIX_MAX_PROMOTION_AGE + 1];
    memset(survAgeBytes, 0, sizeof(survAgeBytes));
    memset(unpinnedSurvAgeBytes, 0, sizeof(unpinnedSurvAgeBytes));
    memset(survAgeRegions, 0, sizeof(survAgeRegions));

    // Phase F2b (post-verify finalization of `nlEntries[0..nlCount-1]` before
    // the main reclaim loop begins appending deferred IDs to
    // `heap->youngReclaimIds`): reclaim 0-live exact-traced `!LEAF` regions
    // inline, increment age, tenure `YOUNG_PIN_TENURING` regions in-place to
    // `OLD`, or transition to `YOUNG_SURVIVOR` with temporary
    // `HELIX_CYCLE_PIN_YOUNG` for main-loop survivor accounting.
    for (uint32_t k = 0U; k < nlCount; k++) {
        uint32_t entry = nlEntries[k];
        uint32_t i = entry & 0x3FFFFFFFU;
        bool conservativeKeep = (entry & 0x80000000U) != 0U;
        bool anyLive = (entry & 0x40000000U) != 0U;
        HelixRegion *pr = &heap->regions[i];
        bool willTenureNonLeaf =
            HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
        if (willTenureNonLeaf) {
            HelixRegion_ClearFlag(pr, HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
        }
        HelixRegion_ClearCyclePinMask(pr, HELIX_CYCLE_PIN_YOUNG);

        if (!conservativeKeep && !anyLive &&
            atomic_load_explicit(&pr->permanentPinCount,
                                 memory_order_seq_cst) == 0U &&
            atomic_load_explicit(&pr->transientPinCount,
                                 memory_order_seq_cst) == 0U) {
            // 0-live exact-traced non-leaf region (e.g., stale gap
            // conservative root word): defer bitmap/card zeroing outside STW
            // via safe in-place compaction (`deferredYoungReclaim <= k`) so
            // multi-MiB regions never stall Finish-Young STW. Reset state/age
            // so the main `youngRegionBitmap` loop skips survivor accounting
            // while `DeferFreeYoungBatchSTW` accounts `youngDec` identically.
            if (!canDeferReclaim || reclaimed < inlineTarget) {
                HelixHeap_FreeRegion(heap, i);
            } else {
                HelixRegion_ClearFlag(pr, HELIX_REGION_FLAG_UNCOMPACTED_SURV);
                atomic_store_explicit(&pr->age, 0U, memory_order_relaxed);
                atomic_store_explicit(&pr->state, HELIX_REGION_YOUNG,
                                      memory_order_relaxed);
                assert(deferredYoungReclaim <= k);
                heap->youngReclaimIds[deferredYoungReclaim++] = i;
            }
            reclaimed++;
            continue;
        }
        uint8_t curAge = atomic_load_explicit(&pr->age, memory_order_relaxed);
        uint8_t nextAge = curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
        atomic_store_explicit(&pr->age, nextAge, memory_order_relaxed);
        HelixRegionState pst = (HelixRegionState)atomic_load_explicit(
            &pr->state, memory_order_relaxed);
        if (willTenureNonLeaf && !oldActiveNow) {
            helix_tenurePinnedYoungRegionInPlaceSTW(heap, i, pr, pst);
            pinTenureZeroPerm++;
            continue;
        }
        if (pst == HELIX_REGION_YOUNG) {
            HelixRegion_SetFlag(pr, HELIX_REGION_FLAG_UNCOMPACTED_SURV);
            atomic_store_explicit(&pr->state, HELIX_REGION_YOUNG_SURVIVOR,
                                  memory_order_release);
        }
        remainingPinnedYoung++;
        // Mark as pinned survivor for the main loop's `else` branch below
        // (which records `survAgeBytes`/`survAgeRegions` once and clears
        // `HELIX_CYCLE_PIN_YOUNG` before STW release).
        HelixRegion_SetCyclePinMask(pr, HELIX_CYCLE_PIN_YOUNG);
    }

    uint32_t scrubInlineIds[64];
    uint32_t *scrubIds = scrubInlineIds;
    uint32_t scrubCap = 64U;
    uint32_t scrubCount = 0U;
    for (uint32_t w = 0U; w < endWordLimit; w++) {
        uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                             memory_order_relaxed);
        while (bits != 0ULL) {
            uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            bits &= bits - 1ULL;
            if (i >= committedEnd)
                break;
            uint8_t regionCSet = atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[i], memory_order_relaxed);
            if (regionCSet == HELIX_CSET_YOUNG) {
                atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                      HELIX_CSET_NONE, memory_order_release);
                if (!HelixRegion_IsPinnedForDomain(&heap->regions[i],
                                                   HELIX_CYCLE_PIN_YOUNG)) {
                    if (!canDeferReclaim || reclaimed < inlineTarget) {
                        HelixHeap_FreeRegion(heap, i);
                    } else {
                        heap->youngReclaimIds[deferredYoungReclaim++] = i;
                    }
                    reclaimed++;
                } else {
                    emergencyPinnedYoung++;
                    emergencyPinnedUsedBytes += (uint64_t)HelixRegion_UsedBytes(
                        &heap->regions[i], heap->heapBase, heap->regionShift);
                    atomic_store_explicit(&heap->oldReclaimedEver, true,
                                          memory_order_release);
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
                                    HELIX_FOOTPRINT_RUNTIME_BUFFERS, scrubIds,
                                    (size_t)scrubCap * sizeof(uint32_t));
                            }
                            scrubIds = grown;
                            scrubCap = newCap;
                        }
                    }
                    if (scrubCount < scrubCap) {
                        scrubIds[scrubCount++] = i;
                    } else {
                        helix_scrubForwardedShellsInPinnedRegionSTW(heap, i);
                    }
                    HelixRegion_ClearCyclePinMask(&heap->regions[i],
                                                  HELIX_CYCLE_PIN_YOUNG);
                }
            } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(regionCSet))) {
                HelixRegion *pr = &heap->regions[i];
                assert(HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_LEAF));
                // Atomically disarm `csetTable[i]` (`exchange(NONE, seq_cst)`)
                // BEFORE reading `transientPinCount` (`seq_cst`), capturing any
                // `HELIX_CSET_YOUNG_PINNED_LATCHED` transition from WeakRef /
                // WeakSlot preservation and forming a symmetric Dekker pair
                // with concurrent Unmanaged/FFI threads calling `pin_raw_ptr` /
                // `pin_scoped` (`AddTransientPin(seq_cst)` ->
                // `load(csetTable[i], seq_cst)`).
                uint8_t prevCSet = atomic_exchange_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[i], HELIX_CSET_NONE,
                    memory_order_seq_cst);
                bool conservativeKeep =
                    (prevCSet == HELIX_CSET_YOUNG_PINNED_LATCHED) ||
                    (atomic_load_explicit(&pr->transientPinCount,
                                          memory_order_seq_cst) > 0U) ||
                    ((atomic_load_explicit(&pr->cyclePinned,
                                           memory_order_acquire) &
                      HELIX_CYCLE_PIN_YOUNG) != 0U);
                HelixRegion_ClearCyclePinMask(pr, HELIX_CYCLE_PIN_YOUNG);

                uintptr_t pBase =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                uintptr_t pTop =
                    atomic_load_explicit(&pr->top, memory_order_relaxed);
                size_t gStart = HelixHeap_GranuleIndex(heap, pBase);
                size_t gTop = (pTop > pBase)
                                  ? HelixHeap_GranuleIndex(heap, pTop)
                                  : gStart;
                size_t wStart = gStart >> 6;
                size_t wEnd = (gTop + 63U) >> 6;

                if (!conservativeKeep) {
                    bool anyLive = false;
                    for (size_t pw = wStart; pw < wEnd; pw++) {
                        uint64_t liveW = atomic_load_explicit(
                            &heap->youngPinLiveBitmap.words[pw],
                            memory_order_acquire);
                        if (liveW != 0ULL) {
                            anyLive = true;
                            atomic_fetch_and_explicit(
                                &heap->youngPinLiveBitmap.words[pw], ~liveW,
                                memory_order_acq_rel);
                        }
                        uint64_t pins = atomic_load_explicit(
                            &heap->pinBitmap.words[pw], memory_order_acquire);
                        uint64_t deadPins = pins & ~liveW;
                        if (deadPins != 0ULL) {
                            // Never blind-store `pinBitmap` or
                            // `permanentPinCount`: an Unmanaged FFI thread may
                            // concurrently observe `csetTable[i] == NONE` and
                            // pin a live object in the same word (`liveW` has
                            // that bit set, so `deadPins` excludes it).
                            uint64_t prev = atomic_fetch_and_explicit(
                                &heap->pinBitmap.words[pw], ~deadPins,
                                memory_order_acq_rel);
                            uint32_t removed =
                                (uint32_t)__builtin_popcountll(prev & deadPins);
                            if (removed > 0U) {
                                atomic_fetch_sub_explicit(
                                    &pr->permanentPinCount, removed,
                                    memory_order_acq_rel);
                            }
                        }
                    }
                    // Uncontended LEAF sweep (`!conservativeKeep`): Dekker
                    // `seq_cst` guarantees zero racing Unmanaged/FFI threads
                    // can write `youngPinLiveBitmap` after `exchange(NONE)`,
                    // and every written word in `[wStart, wEnd)` is now zero.
                    HelixRegion_ClearFlag(pr,
                                          HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
                    uint32_t livePinCount = atomic_load_explicit(
                        &pr->permanentPinCount, memory_order_seq_cst);
                    uint32_t liveTransPins = atomic_load_explicit(
                        &pr->transientPinCount, memory_order_seq_cst);
                    if (!anyLive && livePinCount == 0U && liveTransPins == 0U &&
                        HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_LEAF)) {
                        // Zero-live probed `YOUNG_LEAF` region: reclaim
                        // directly back to FREE in Young GC with zero Old
                        // tenuring and zero Old Mark pressure.
                        if (!canDeferReclaim || reclaimed < inlineTarget) {
                            HelixHeap_FreeRegion(heap, i);
                        } else {
                            heap->youngReclaimIds[deferredYoungReclaim++] = i;
                        }
                        reclaimed++;
                        youngPinnedProbeReclaimed++;
                        continue;
                    }
                    uint8_t curAge =
                        atomic_load_explicit(&pr->age, memory_order_relaxed);
                    uint8_t nextAge =
                        curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
                    atomic_store_explicit(&pr->age, nextAge,
                                          memory_order_relaxed);
                    HelixRegionState pst =
                        (HelixRegionState)atomic_load_explicit(
                            &pr->state, memory_order_relaxed);
                    uint8_t leafPromoAge =
                        (normalPinnedPromoAge <
                         (uint8_t)HELIX_MAX_PROMOTION_AGE)
                            ? (uint8_t)HELIX_MAX_PROMOTION_AGE
                            : normalPinnedPromoAge;
                    if (HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
                            oldActiveNow, curAge, leafPromoAge, livePinCount,
                            false)) {
                        helix_tenurePinnedYoungRegionInPlaceSTW(heap, i, pr,
                                                                pst);
                        pinTenureLeafAge++;
                        continue;
                    }
                    if (pst == HELIX_REGION_YOUNG) {
                        HelixRegion_SetFlag(pr,
                                            HELIX_REGION_FLAG_UNCOMPACTED_SURV);
                        atomic_store_explicit(&pr->state,
                                              HELIX_REGION_YOUNG_SURVIVOR,
                                              memory_order_release);
                    }
                    if (livePinCount > 0U) {
                        remainingPinnedYoung++;
                        youngPinnedProbeKept++;
                    } else {
                        youngPinnedProbeUnpinned++;
                    }
                    uint8_t bucket = (nextAge <= HELIX_MAX_PROMOTION_AGE)
                                         ? nextAge
                                         : (uint8_t)HELIX_MAX_PROMOTION_AGE;
                    size_t used = HelixRegion_UsedBytes(pr, heap->heapBase,
                                                        heap->regionShift);
                    survAgeBytes[bucket] += used;
                    survAgeRegions[bucket]++;
                    if (livePinCount == 0U &&
                        !HelixRegion_HasFlagRelaxed(
                            pr, HELIX_REGION_FLAG_UNCOMPACTED_SURV)) {
                        unpinnedSurvAgeBytes[bucket] += used;
                    }
                } else {
                    for (size_t pw = wStart; pw < wEnd; pw++) {
                        uint64_t liveW = atomic_load_explicit(
                            &heap->youngPinLiveBitmap.words[pw],
                            memory_order_relaxed);
                        if (liveW != 0ULL) {
                            atomic_fetch_and_explicit(
                                &heap->youngPinLiveBitmap.words[pw], ~liveW,
                                memory_order_acq_rel);
                        }
                    }
                    uint8_t curAge =
                        atomic_load_explicit(&pr->age, memory_order_relaxed);
                    uint8_t nextAge =
                        curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
                    atomic_store_explicit(&pr->age, nextAge,
                                          memory_order_relaxed);
                    HelixRegionState pst =
                        (HelixRegionState)atomic_load_explicit(
                            &pr->state, memory_order_relaxed);
                    uint8_t leafPromoAge =
                        (normalPinnedPromoAge <
                         (uint8_t)HELIX_MAX_PROMOTION_AGE)
                            ? (uint8_t)HELIX_MAX_PROMOTION_AGE
                            : normalPinnedPromoAge;
                    uint32_t livePinCount = atomic_load_explicit(
                        &pr->permanentPinCount, memory_order_relaxed);
                    if (HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
                            oldActiveNow, curAge, leafPromoAge, livePinCount,
                            true)) {
                        helix_tenurePinnedYoungRegionInPlaceSTW(heap, i, pr,
                                                                pst);
                        pinTenureLeafTrans++;
                        continue;
                    }
                    if (pst == HELIX_REGION_YOUNG) {
                        HelixRegion_SetFlag(pr,
                                            HELIX_REGION_FLAG_UNCOMPACTED_SURV);
                        atomic_store_explicit(&pr->state,
                                              HELIX_REGION_YOUNG_SURVIVOR,
                                              memory_order_release);
                    }
                    remainingPinnedYoung++;
                    youngPinnedProbeKept++;
                    uint8_t bucket = (nextAge <= HELIX_MAX_PROMOTION_AGE)
                                         ? nextAge
                                         : (uint8_t)HELIX_MAX_PROMOTION_AGE;
                    size_t used = HelixRegion_UsedBytes(pr, heap->heapBase,
                                                        heap->regionShift);
                    survAgeBytes[bucket] += used;
                    survAgeRegions[bucket]++;
                }
            } else {
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[i].state, memory_order_relaxed);
                if (st == HELIX_REGION_YOUNG ||
                    st == HELIX_REGION_YOUNG_SURVIVOR) {
                    bool wasYoungPinned = HelixRegion_IsPinnedForDomain(
                        &heap->regions[i], HELIX_CYCLE_PIN_YOUNG);
                    HelixRegion_ClearCyclePinMask(&heap->regions[i],
                                                  HELIX_CYCLE_PIN_YOUNG);
                    if (st == HELIX_REGION_YOUNG_SURVIVOR) {
                        uint8_t age = atomic_load_explicit(
                            &heap->regions[i].age, memory_order_relaxed);
                        if (age >= 1U) {
                            uint8_t bucket =
                                (age <= HELIX_MAX_PROMOTION_AGE)
                                    ? age
                                    : (uint8_t)HELIX_MAX_PROMOTION_AGE;
                            size_t used = HelixRegion_UsedBytes(
                                &heap->regions[i], heap->heapBase,
                                heap->regionShift);
                            survAgeBytes[bucket] += used;
                            survAgeRegions[bucket]++;
                            if (!wasYoungPinned &&
                                !HelixRegion_HasFlagRelaxed(
                                    &heap->regions[i],
                                    HELIX_REGION_FLAG_UNCOMPACTED_SURV)) {
                                unpinnedSurvAgeBytes[bucket] += used;
                            }
                        }
                    }
                }
            }
        }
    }
    uint32_t eagerProbedRegionsThisGc = 0U;
    uint32_t eagerReclaimedRegionsThisGc = 0U;
    uint32_t eagerReclaimedSpansThisGc = 0U;
    uint32_t eagerSurvivedSpansThisGc = 0U;
    if (canYoungEagerLeaf && heap->youngEagerLeafBitmap != NULL) {
        for (uint32_t w = 0U; w < endWordLimit; w++) {
            uint64_t ebits = atomic_load_explicit(
                &heap->youngEagerLeafBitmap[w], memory_order_relaxed);
            while (ebits != 0ULL) {
                uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(ebits);
                ebits &= ebits - 1ULL;
                if (i >= committedEnd) {
                    break;
                }
                HelixRegion *head = &heap->regions[i];
                if (!HelixRegion_HasFlag(head, HELIX_REGION_FLAG_YOUNG_EAGER)) {
                    continue;
                }
                if (HelixHeap_SpanHeadId(heap, i) != i) {
                    continue;
                }
                uint32_t span = HelixHeap_SpanLength(heap, i);
                if (span == 0U || i + span > committedEnd) {
                    continue;
                }
                uint8_t headCSet = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[i],
                    memory_order_relaxed);
                if (headCSet == HELIX_CSET_YOUNG_EAGER_LEAF) {
                    eagerProbedRegionsThisGc += span;
                    // Symmetric `seq_cst` Dekker disarm across every
                    // constituent region before checking pins & `LEAF_HIT`.
                    for (uint32_t k = 0U; k < span; k++) {
                        atomic_store_explicit(
                            (_Atomic(uint8_t) *)&heap->csetTable[i + k],
                            HELIX_CSET_NONE, memory_order_seq_cst);
                    }
                    // Check constituent pins (`seq_cst`) STRICTLY BEFORE
                    // `LEAF_HIT` (`acquire`): pairs with an Unmanaged FFI
                    // thread executing `transientPin++ (sc) -> load cset (sc)
                    // -> LEAF_HIT=1 (acq_rel) -> transientPin-- (rel)` so a
                    // racing FFI call that saw `YOUNG_EAGER_LEAF` and unpinned
                    // mid-STW can never have its `LEAF_HIT` missed.
                    bool spanAlive =
                        helix_isYoungEagerSpanPinned(heap, i, span,
                                                     memory_order_seq_cst) ||
                        HelixRegion_HasFlag(head, HELIX_REGION_FLAG_LEAF_HIT);
                    for (uint32_t k = 0U; k < span; k++) {
                        HelixRegion *rk = &heap->regions[i + k];
                        HelixRegion_ClearCyclePinMask(rk,
                                                      HELIX_CYCLE_PIN_YOUNG);
                        HelixRegion_ClearFlag(rk, HELIX_REGION_FLAG_LEAF_HIT);
                    }
                    if (!spanAlive) {
                        bool freeInline =
                            (!canDeferReclaim || reclaimed < inlineTarget);
                        for (uint32_t k = 0U; k < span; k++) {
                            if (freeInline) {
                                HelixHeap_FreeRegion(heap, i + k);
                            } else {
                                heap->youngReclaimIds[deferredYoungReclaim++] =
                                    i + k;
                            }
                        }
                        reclaimed += span;
                        eagerReclaimedRegionsThisGc += span;
                        eagerReclaimedSpansThisGc++;
                        continue;
                    }
                    uint8_t curAge =
                        atomic_load_explicit(&head->age, memory_order_relaxed);
                    uint8_t nextAge =
                        curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
                    atomic_store_explicit(&head->age, nextAge,
                                          memory_order_relaxed);
                    eagerSurvivedSpansThisGc++;
                } else {
                    for (uint32_t k = 0U; k < span; k++) {
                        HelixRegion *rk = &heap->regions[i + k];
                        HelixRegion_ClearCyclePinMask(rk,
                                                      HELIX_CYCLE_PIN_YOUNG);
                        HelixRegion_ClearFlag(rk, HELIX_REGION_FLAG_LEAF_HIT);
                    }
                }
            }
        }
        uint32_t eagerSurvPm = atomic_load_explicit(
            &heap->youngEagerLeafSurvPermille, memory_order_relaxed);
        if (eagerProbedRegionsThisGc > 0U) {
            uint32_t prevBackoff = atomic_load_explicit(
                &heap->youngEagerLeafBackoff, memory_order_relaxed);
            uint32_t nextSurvPm = eagerSurvPm;
            uint32_t nextBackoff = prevBackoff;
            uint32_t nextCooldown = 0U;
            HelixPolicy_UpdateYoungEagerLeafFeedback(
                eagerSurvPm, prevBackoff, eagerProbedRegionsThisGc,
                eagerReclaimedRegionsThisGc, committedEnd, &nextSurvPm,
                &nextBackoff, &nextCooldown);
            eagerSurvPm = nextSurvPm;
            atomic_store_explicit(&heap->youngEagerLeafSurvPermille, nextSurvPm,
                                  memory_order_release);
            atomic_store_explicit(&heap->youngEagerLeafBackoff, nextBackoff,
                                  memory_order_release);
            if (nextCooldown > 0U) {
                atomic_store_explicit(&heap->youngEagerLeafCooldownArmedNs,
                                      Time_current_nanos(),
                                      memory_order_relaxed);
                atomic_store_explicit(&heap->youngEagerLeafCooldownOldGcs,
                                      nextCooldown, memory_order_release);
            }
        }
        if (eagerSurvivedSpansThisGc > 0U) {
            // Pass 2: tenure aged `YOUNG_EAGER` spans against the updated
            // cycle-exact `eagerSurvPm` (so a cache-dominated probe drops
            // `tenureAge` to `1` and tenures immediately in the same STW,
            // while open `age == 0` slots are never touched since `tenure >=
            // 1`).
            for (uint32_t w = 0U; w < endWordLimit; w++) {
                uint64_t ebits = atomic_load_explicit(
                    &heap->youngEagerLeafBitmap[w], memory_order_relaxed);
                while (ebits != 0ULL) {
                    uint32_t i = (w << 6) + (uint32_t)__builtin_ctzll(ebits);
                    ebits &= ebits - 1ULL;
                    if (i >= committedEnd) {
                        break;
                    }
                    HelixRegion *head = &heap->regions[i];
                    if (!HelixRegion_HasFlag(head,
                                             HELIX_REGION_FLAG_YOUNG_EAGER) ||
                        HelixHeap_SpanHeadId(heap, i) != i) {
                        continue;
                    }
                    uint32_t span = HelixHeap_SpanLength(heap, i);
                    if (span == 0U || i + span > committedEnd) {
                        continue;
                    }
                    uint8_t ageNow =
                        atomic_load_explicit(&head->age, memory_order_relaxed);
                    if (HelixPolicy_ShouldTenureYoungEagerLeaf(
                            ageNow, eagerCurTenuring, eagerSurvPm,
                            HelixPolicy_CompactScaleRegions(
                                committedEnd, heap->regionSize))) {
                        uint64_t tenuredBytes =
                            helix_tenureYoungEagerSpanSTW(heap, i, span);
                        if (tenuredBytes > 0ULL) {
                            // Account tenured large `YOUNG_EAGER` spans to
                            // `directOldAllocBytes` (matching Init-Young) so
                            // they never distort small-object Survivor
                            // retention (`cohortSurvOut`), `tenuringThreshold`,
                            // `youngClimber`, or Young promotion rate EWMA.
                            atomic_fetch_add_explicit(
                                &heap->directOldAllocBytes, tenuredBytes,
                                memory_order_relaxed);
                        }
                    }
                }
            }
        }
    }
    if (eagerReclaimedRegionsThisGc > 0U) {
        atomic_fetch_add_explicit(&heap->youngEagerLeafReclaimedRegions,
                                  (uint64_t)eagerReclaimedRegionsThisGc,
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(&heap->youngEagerLeafReclaimedSpans,
                                  (uint64_t)eagerReclaimedSpansThisGc,
                                  memory_order_relaxed);
    }
    // Scale-invariant wall-clock cooldown cap for multi-TB low-Old-GC-rate
    // servers: if `youngEagerLeafCooldownOldGcs > 0` has been armed for >= 10s
    // without enough Old GCs to count down, auto-expire it so a phase shift
    // back to streaming re-probes within <= 10s instead of waiting minutes.
    if (atomic_load_explicit(&heap->youngEagerLeafCooldownOldGcs,
                             memory_order_relaxed) > 0U) {
        uint64_t armedNs = atomic_load_explicit(
            &heap->youngEagerLeafCooldownArmedNs, memory_order_relaxed);
        uint64_t yNowNs = Time_current_nanos();
        if (armedNs > 0ULL && yNowNs >= armedNs &&
            (yNowNs - armedNs) >= HELIX_YOUNG_EAGER_LEAF_COOLDOWN_MAX_NS) {
            atomic_store_explicit(&heap->youngEagerLeafCooldownOldGcs, 0U,
                                  memory_order_release);
        }
    }
    if (deferredYoungReclaim > 0U) {
        HelixHeap_DeferFreeYoungBatchSTW(heap, heap->youngReclaimIds,
                                         deferredYoungReclaim, oldActiveNow);
    }
    if (scrubCount > 0U) {
        helix_scrubPinnedCSetRegionsSTW(heap, scrubIds, scrubCount);
    }
    if (scrubIds != scrubInlineIds) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, scrubIds,
                            (size_t)scrubCap * sizeof(uint32_t));
    }
    // Publish exact post-cycle pinned Young count (also guards against any
    // concurrent tryGrowLocked during evacuation).
    atomic_store_explicit(&heap->lastYoungPinnedRegions,
                          remainingPinnedYoung + emergencyPinnedYoung,
                          memory_order_release);
    atomic_store_explicit(&heap->lastYoungEmptyRegions, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

    // Update historical promotion rate (free-space estimate) and adaptive Young
    // GC pacing metrics (survival ratio, allocation velocity, cycle duration).
    uint64_t nowNs = Time_current_nanos();
    uint64_t prevYoungCount =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    uint64_t prevYoungNs = heap->lastYoungGcTimeNs;
    uint64_t burstStartNs = atomic_exchange_explicit(
        &heap->youngBurstStartNs, 0ULL, memory_order_acq_rel);
    uint64_t youngIntervalNs =
        (prevYoungCount > 0ULL && prevYoungNs > 0ULL && nowNs > prevYoungNs)
            ? (nowNs - prevYoungNs)
            : UINT64_MAX;
    uint64_t activeBurstNs = (prevYoungNs > 0ULL && nowNs > prevYoungNs)
                                 ? HelixPolicy_ActiveBurstElapsedNs(
                                       nowNs, prevYoungNs, burstStartNs,
                                       HELIX_ELASTIC_MIN_BURST_WINDOW_NS)
                                 : 0ULL;
    double elapsedSec =
        activeBurstNs > 0ULL ? ((double)activeBurstNs / 1e9) : 0.0;
    heap->lastYoungGcTimeNs = nowNs;
    HelixHeap_NoteEcoActivity(heap, nowNs, youngIntervalNs, false);
    uint64_t copiedBytes =
        atomic_load_explicit(&heap->youngEvacCopiedBytes, memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungCopiedBytes, copiedBytes,
                          memory_order_release);
    uint64_t promotedBytes =
        atomic_load_explicit(&heap->youngPromotedBytes, memory_order_relaxed);
    uint64_t totalPromotedAfter =
        atomic_load_explicit(&heap->totalPromotedBytes, memory_order_relaxed);
    if (promotedBytes > 0ULL) {
        totalPromotedAfter =
            atomic_fetch_add_explicit(&heap->totalPromotedBytes, promotedBytes,
                                      memory_order_relaxed) +
            promotedBytes;
    }
    if (elapsedSec > 1e-6) {
        double instPromo = (double)promotedBytes / elapsedSec;
        uint64_t prevDirectNs = atomic_load_explicit(
            &heap->lastDirectOldSampleNs, memory_order_acquire);
        if (prevDirectNs == 0ULL) {
            atomic_store_explicit(&heap->lastDirectOldSampleNs, nowNs,
                                  memory_order_release);
        } else if (nowNs > prevDirectNs) {
            uint64_t directOldBytes =
                (atomic_load_explicit(&heap->directOldAllocBytes,
                                      memory_order_relaxed) > 0ULL)
                    ? atomic_exchange_explicit(&heap->directOldAllocBytes, 0ULL,
                                               memory_order_acq_rel)
                    : 0ULL;
            uint64_t directBurstNs =
                (atomic_load_explicit(&heap->directOldBurstStartNs,
                                      memory_order_relaxed) != 0ULL)
                    ? atomic_exchange_explicit(&heap->directOldBurstStartNs,
                                               0ULL, memory_order_acq_rel)
                    : 0ULL;
            atomic_store_explicit(&heap->lastDirectOldSampleNs, nowNs,
                                  memory_order_release);
            if (directOldBytes > 0ULL) {
                uint64_t directActiveNs = HelixPolicy_ActiveBurstElapsedNs(
                    nowNs, prevDirectNs, directBurstNs,
                    HELIX_ELASTIC_MIN_BURST_WINDOW_NS);
                double directElapsedSec = (double)directActiveNs / 1e9;
                if (directElapsedSec > 1e-5) {
                    instPromo += (double)directOldBytes / directElapsedSec;
                }
            }
        }
        uint32_t envFreeHostPm = atomic_load_explicit(
            &heap->memCtrl.freeHostMemPermille, memory_order_relaxed);
        uint32_t holdFloorPm = HelixMemoryControl_PulseHoldFloorPermille(heap);
        uint64_t instPromoU64 = instPromo > 0.0 ? (uint64_t)instPromo : 0ULL;
        HelixPulseEnvelope promoEnv = {
            .envRateBps = atomic_load_explicit(&heap->memCtrl.promoEnvRateBps,
                                               memory_order_relaxed),
            .holdTicks = atomic_load_explicit(&heap->memCtrl.promoHoldTicks,
                                              memory_order_relaxed),
            .reserved0 = 0U};
        HelixPolicy_UpdatePulseEnvelope(&promoEnv, instPromoU64,
                                        HELIX_PULSE_DEFAULT_HOLD_TICKS,
                                        envFreeHostPm, holdFloorPm);
        atomic_store_explicit(&heap->memCtrl.promoEnvRateBps,
                              promoEnv.envRateBps, memory_order_relaxed);
        atomic_store_explicit(&heap->memCtrl.promoHoldTicks, promoEnv.holdTicks,
                              memory_order_relaxed);
        double prevRate = (double)atomic_load_explicit(&heap->promotionRateBps,
                                                       memory_order_relaxed);
        double blended = prevYoungCount == 0
                             ? instPromo
                             : (prevRate * 0.7 + instPromo * 0.3);
        uint64_t nextPromoBps = blended > 0.0 ? (uint64_t)blended : 0ULL;
        if (promoEnv.envRateBps > nextPromoBps) {
            nextPromoBps = promoEnv.envRateBps;
        }
        atomic_store_explicit(&heap->promotionRateBps, nextPromoBps,
                              memory_order_relaxed);

        uint64_t curAllocR = atomic_load_explicit(&heap->youngAllocatedRegions,
                                                  memory_order_relaxed);
        uint64_t prevAllocR = atomic_load_explicit(
            &heap->lastYoungAllocatedRegions, memory_order_relaxed);
        uint64_t deltaR =
            curAllocR >= prevAllocR ? (curAllocR - prevAllocR) : 0ULL;
        uint32_t allocHold = atomic_load_explicit(&heap->memCtrl.allocHoldTicks,
                                                  memory_order_relaxed);
        if (deltaR > 0ULL) {
            double instAllocBps =
                (double)deltaR * (double)heap->regionSize / elapsedSec;
            uint64_t instAllocU64 =
                instAllocBps > 0.0 ? (uint64_t)instAllocBps : 0ULL;
            HelixPulseEnvelope allocEnv = {
                .envRateBps = atomic_load_explicit(
                    &heap->memCtrl.allocEnvRateBps, memory_order_relaxed),
                .holdTicks = allocHold,
                .reserved0 = 0U};
            HelixPolicy_UpdatePulseEnvelope(&allocEnv, instAllocU64,
                                            HELIX_PULSE_DEFAULT_HOLD_TICKS,
                                            envFreeHostPm, holdFloorPm);
            atomic_store_explicit(&heap->memCtrl.allocEnvRateBps,
                                  allocEnv.envRateBps, memory_order_relaxed);
            atomic_store_explicit(&heap->memCtrl.allocHoldTicks,
                                  allocEnv.holdTicks, memory_order_relaxed);
            allocHold = allocEnv.holdTicks;
            double prevAllocBps = (double)atomic_load_explicit(
                &heap->youngAllocRateBps, memory_order_relaxed);
            double blendedAlloc =
                prevYoungCount == 0 ? instAllocBps
                                    : (prevAllocBps * 0.6 + instAllocBps * 0.4);
            uint64_t nextAllocBps =
                blendedAlloc > 0.0 ? (uint64_t)blendedAlloc : 0ULL;
            if (allocEnv.envRateBps > nextAllocBps) {
                nextAllocBps = allocEnv.envRateBps;
            }
            atomic_store_explicit(&heap->youngAllocRateBps, nextAllocBps,
                                  memory_order_relaxed);
        } else if (envFreeHostPm < holdFloorPm && allocHold > 0U) {
            allocHold = 0U;
            atomic_store_explicit(&heap->memCtrl.allocHoldTicks, 0U,
                                  memory_order_relaxed);
        }
        uint32_t combinedHold =
            promoEnv.holdTicks >= allocHold ? promoEnv.holdTicks : allocHold;
        atomic_store_explicit(&heap->memCtrl.pulseHoldTicks, combinedHold,
                              memory_order_relaxed);
    }
    // Always snapshot post-Young-GC Eden counter and surviving Young region
    // count inside Finish-Young STW (even for sub-microsecond intervals) so
    // `helix_isSparseSurvivorPingPong` detects zero-new-Eden Survivor loops.
    atomic_store_explicit(&heap->lastYoungAllocatedRegions,
                          atomic_load_explicit(&heap->youngAllocatedRegions,
                                               memory_order_relaxed),
                          memory_order_release);
    uint32_t postEagerR = HelixHeap_YoungEagerLeafRegions(heap);
    atomic_store_explicit(
        &heap->lastYoungPostRegions,
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
            postEagerR,
        memory_order_release);
    uint32_t instSurvPermille = 0U;
    if (csetCount > 0U) {
        uint64_t prevEwma = atomic_load_explicit(&heap->youngSurvivalPermille,
                                                 memory_order_relaxed);
        uint64_t prevPeak = atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed);
        uint64_t nextEwma = prevEwma;
        uint64_t nextPeak = prevPeak;
        uint32_t cleanLowStreak = atomic_load_explicit(
            &heap->youngCleanLowSurvStreak, memory_order_relaxed);
        uint32_t curStalled = (uint32_t)atomic_load_explicit(
            &heap->stalledMutators, memory_order_relaxed);
        HelixPolicy_UpdateYoungSurvivalMetricsElastic(
            prevYoungCount, prevEwma, prevPeak, &cleanLowStreak, curStalled,
            csetCount, heap->regionSize, copiedBytes, emergencyPinnedYoung,
            emergencyPinnedUsedBytes, &instSurvPermille, &nextEwma, &nextPeak);
        atomic_store_explicit(&heap->youngCleanLowSurvStreak, cleanLowStreak,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->youngSurvivalPermille, nextEwma,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->youngSurvivalPeakPermille, nextPeak,
                              memory_order_relaxed);

        uint64_t cohortSurvOut = 0ULL;
        for (uint8_t a = 2U; a <= (uint8_t)HELIX_MAX_PROMOTION_AGE; a++) {
            uint64_t add = (uint64_t)unpinnedSurvAgeBytes[a];
            cohortSurvOut = (UINT64_MAX - cohortSurvOut < add)
                                ? UINT64_MAX
                                : (cohortSurvOut + add);
        }
        if (cohortSurvOut > skippedUnpinnedSurvAge2PlusBytes) {
            cohortSurvOut -= skippedUnpinnedSurvAge2PlusBytes;
        } else {
            cohortSurvOut = 0ULL;
        }
        // At a threshold of 1 survivors are promoted among everything else, so
        // the cycle says nothing about how many of them lived on.
        uint64_t cohortSurvIn = 0ULL;
        if (atomic_load_explicit(&heap->tenuringThreshold,
                                 memory_order_relaxed) >= 2U) {
            cohortSurvIn = (uint64_t)csetSurvInputBytes;
            cohortSurvOut = (UINT64_MAX - cohortSurvOut < promotedBytes)
                                ? UINT64_MAX
                                : (cohortSurvOut + promotedBytes);
        }
        uint64_t prevSurvRetEwma = atomic_load_explicit(
            &heap->youngSurvRetentionPermille, memory_order_relaxed);
        uint64_t prevSurvRetPeak = atomic_load_explicit(
            &heap->youngSurvRetentionPeakPermille, memory_order_relaxed);
        uint64_t nextSurvRetEwma = prevSurvRetEwma;
        uint64_t nextSurvRetPeak = prevSurvRetPeak;
        HelixPolicy_UpdateSurvivorRetentionMetrics(
            prevSurvRetEwma, prevSurvRetPeak, heap->regionSize, cohortSurvIn,
            cohortSurvOut, emergencyPinnedYoung, &nextSurvRetEwma,
            &nextSurvRetPeak);
        atomic_store_explicit(&heap->youngSurvRetentionPermille,
                              nextSurvRetEwma, memory_order_relaxed);
        atomic_store_explicit(&heap->youngSurvRetentionPeakPermille,
                              nextSurvRetPeak, memory_order_relaxed);
    }

    // Dynamic Tenuring Threshold (age 1..maxPromotionAge):
    // - By default stay at or above HELIX_PROMOTION_AGE (2) so freshly
    //   allocated age-0 Eden objects pass through the 2-step generational
    //   filter instead of dumping directly into Old on GC #1. Two regimes
    //   lower the threshold to 1 on >= 64 compact-scale heaps:
    //   (a) Heap filling (survival >= 90% and the aged cohort survived as
    //       well): the filter finds nothing there, so objects go straight to
    //       Old until survival drops.
    //   (b) Per-age Survivor retention guard
    //   (`HelixPolicy_ApplyTenuringAgeGuard`):
    //       tracks age 1 -> 2 and age 2+ -> 3+/Old retention separately with
    //       per-cycle halving decay so high age-1 mortality cannot hide
    //       near-100% age-2+ survival. When >= 1 region of age 2+ survives at
    //       >= 75%, cap threshold to 2; when >= 1 region of age 1 -> 2
    //       survives at >= 75%, lower threshold to 1 (while passing 2 to
    //       `HelixPolicy_ComputeYoungEagerLeafTenureAge` so large pointer-free
    //       arrays keep their normal Young lifetime). Each cap holds for 8
    //       cycles, re-probes, doubles up to 128 cycles if still sticky, and
    //       resets to 0 once copying becomes worthwhile again.
    // - On ultra-small/compact heaps (< 64 compact-scale committed regions),
    //   high-survival graph-building workloads (youngSurvivalPermille >= 350),
    //   or high pooled Survivor retention (>= 75% of >= 1 region), stay at
    //   HELIX_PROMOTION_AGE (2) to prevent redundant Survivor copying.
    // - On ephemeral medium-lived workloads (>= 64 compact-scale regions,
    //   survival < 35%, retention < 75% in both buckets), smoothly climb
    //   +1/cycle up to maxPromotionAge (8) while Survivor volume stays within
    //   25% of non-Old capacity, dropping immediately when pressure or per-age
    //   retention rises.
    {
        HelixTenuringInput tIn = {0};
        _Static_assert(sizeof(tIn.survAgeBytes) == sizeof(survAgeBytes) &&
                           sizeof(tIn.unpinnedSurvAgeBytes) ==
                               sizeof(unpinnedSurvAgeBytes) &&
                           sizeof(tIn.survAgeRegions) == sizeof(survAgeRegions),
                       "HelixTenuringInput age arrays must match HelixYoungGC");
        tIn.committedEnd =
            HelixPolicy_CompactScaleRegions(committedEnd, heap->regionSize);
        tIn.regionSize = heap->regionSize;
        tIn.nonOldRegions =
            atomic_load_explicit(&heap->youngRegionCount,
                                 memory_order_relaxed) +
            HelixHeap_YoungEagerLeafRegions(heap) +
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        tIn.maxPromotionAge = HelixFramePacing_CapPromotionAge(
            heap->maxPromotionAge, HelixFramePacing_IsActive(heap, nowNs));
        tIn.curThreshold = atomic_load_explicit(&heap->tenuringThreshold,
                                                memory_order_relaxed);
        tIn.partialYoungCSet = partialYoungCSet ? 1U : 0U;
        tIn.hadFallbackPromo =
            atomic_load_explicit(&heap->youngFallbackPromoted,
                                 memory_order_relaxed)
                ? 1U
                : 0U;
        tIn.emergencyPinnedYoung = emergencyPinnedYoung;
        tIn.csetSurvInputBytes = csetSurvInputBytes;
        tIn.promotedBytes = (size_t)promotedBytes;
        tIn.youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed);
        memcpy(tIn.survAgeBytes, survAgeBytes, sizeof(tIn.survAgeBytes));
        memcpy(tIn.unpinnedSurvAgeBytes, unpinnedSurvAgeBytes,
               sizeof(tIn.unpinnedSurvAgeBytes));
        memcpy(tIn.survAgeRegions, survAgeRegions, sizeof(tIn.survAgeRegions));
        uint8_t baseThresh = HelixPolicy_ComputeNextTenuringThreshold(&tIn);
        uint8_t nextThresh = HelixPolicy_ApplyTenuringAgeGuard(
            &heap->tenuringAgeGuard, &tIn, csetSurvInputAgeBytes, baseThresh);
        if (UNLIKELY(
                atomic_load_explicit(&heap->stressMode, memory_order_relaxed) ==
                (uint8_t)HELIX_STRESS_AGGRESSIVE) &&
            tIn.maxPromotionAge >= 1U) {
            uint8_t osc = ((prevYoungCount & 1ULL) == 0ULL) ? 1U : 2U;
            if (osc > tIn.maxPromotionAge) {
                osc = tIn.maxPromotionAge;
            }
            nextThresh = osc;
            if (nextThresh != 1U) {
                heap->tenuringAgeGuard.age1CappedToOne = 0U;
            }
        }
        atomic_store_explicit(&heap->tenuringThreshold, nextThresh,
                              memory_order_release);
    }
    uint64_t cycleNs =
        nowNs > cycleStartNs ? (nowNs - cycleStartNs) : 100000ULL;
    uint64_t prevGcNs =
        atomic_load_explicit(&heap->estimatedYoungGcNs, memory_order_relaxed);
    uint64_t prevMaxGcNs =
        atomic_load_explicit(&heap->maxRecentYoungGcNs, memory_order_relaxed);
    uint64_t nextGcNs = prevYoungCount == 0
                            ? cycleNs
                            : ((prevGcNs * 6ULL + cycleNs * 4ULL) / 10ULL);
    uint64_t decayedMaxNs = (prevMaxGcNs * 85ULL) / 100ULL;
    uint64_t nextMaxNs =
        prevYoungCount == 0 ? cycleNs
                            : (cycleNs > decayedMaxNs ? cycleNs : decayedMaxNs);
    atomic_store_explicit(&heap->estimatedYoungGcNs, nextGcNs,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->maxRecentYoungGcNs, nextMaxNs,
                          memory_order_relaxed);
    if (csetCount > 0U && !heap->youngTriggerExplicit &&
        !heap->maxYoungRatioExplicit) {
        uint64_t csetBytesU64 =
            (uint64_t)csetCount * (uint64_t)heap->regionSize;
        uint32_t promoPm = 0U;
        if (csetBytesU64 > 0ULL) {
            if (promotedBytes >= csetBytesU64) {
                promoPm = 1000U;
            } else if (promotedBytes <= (UINT64_MAX / 1000ULL)) {
                promoPm = (uint32_t)((promotedBytes * 1000ULL) / csetBytesU64);
            } else {
                uint64_t denom = csetBytesU64 / 1000ULL;
                promoPm =
                    denom > 0ULL ? (uint32_t)(promotedBytes / denom) : 1000U;
            }
        }
        uint32_t pauseOvPm = 0U;
        if (prevYoungCount > 0ULL && youngIntervalNs > 0ULL &&
            youngIntervalNs != UINT64_MAX) {
            if (cycleNs >= youngIntervalNs) {
                pauseOvPm = 1000U;
            } else if (cycleNs <= (UINT64_MAX / 1000ULL)) {
                pauseOvPm = (uint32_t)((cycleNs * 1000ULL) / youngIntervalNs);
            } else {
                uint64_t denom = youngIntervalNs / 1000ULL;
                pauseOvPm = denom > 0ULL ? (uint32_t)(cycleNs / denom) : 1000U;
            }
        }
        int32_t nextOff = HelixPolicy_ClimberObserve(
            &heap->youngClimber, instSurvPermille, promoPm, pauseOvPm);
        atomic_store_explicit(&heap->youngClimberOffsetPermille, nextOff,
                              memory_order_release);
    }

    uint64_t curYoungGcCount = atomic_fetch_add_explicit(&heap->youngGcCount, 1,
                                                         memory_order_release) +
                               1ULL;
    atomic_store_explicit(&heap->lastAnyGcEndNs, nowNs, memory_order_release);
    uint64_t fyT5 = dbgTiming ? Time_current_nanos() : 0ULL;
    HelixSynchronizer_Release(callerIsMutator);

    bool switchedPostYoung = helix_enterUnmanagedForGcWork(callerIsMutator);
    HelixHeap_RebuildSpecialHashIfNeeded(heap);
    if (UNLIKELY(dbgTiming && !concurrentYoungWeak &&
                 (fyT5 - fyT0) >=
                     (diagThreshY > 0ULL ? diagThreshY : 500000ULL))) {
        uint64_t fyWeakNs =
            (fyWeakT1 >= fyWeakT0) ? (fyWeakT1 - fyWeakT0) : 0ULL;
        uint64_t fySpecNs =
            (fySpecT1 >= fySpecT0) ? (fySpecT1 - fySpecT0) : 0ULL;
        uint64_t fyTailNs = (fyT5 >= fyT4) ? (fyT5 - fyT4) : 0ULL;
        uint64_t fyWeakAndSpecNs = fyWeakNs + fySpecNs;
        uint64_t fyRecNs =
            (fyTailNs >= fyWeakAndSpecNs) ? (fyTailNs - fyWeakAndSpecNs) : 0ULL;
        if (diagThreshY > 0ULL) {
            fprintf(stderr,
                    "[HELIX_DIAG_FY] total=%.3fms evac=%.3fms rescue=%.3fms "
                    "weak=%.3fms coOld=%.3fms spec=%.3fms reclaim=%.3fms "
                    "coRun=%d emPin=%u reclaimed=%u cset=%u free0=%u "
                    "freePreRec=%u oldGrp=%d copyKB=%llu promoKB=%llu evacW=%u "
                    "evacChunks=%zu\n",
                    (double)(fyT5 - fyT0) / 1e6, (double)(fyT1 - fyT0) / 1e6,
                    (double)(fyT2 - fyT1) / 1e6, (double)fyWeakNs / 1e6,
                    (double)(fyT4 - fyT2) / 1e6, (double)fySpecNs / 1e6,
                    (double)fyRecNs / 1e6, (int)coRunningOldMark,
                    emergencyPinnedYoung, reclaimed, csetCount, freeNow,
                    freeBeforeReclaim, (int)coRunningOldGroup,
                    (unsigned long long)(copiedBytes >> 10),
                    (unsigned long long)(promotedBytes >> 10), diagFyEvacW,
                    diagFyEvacChunks);
        } else {
            GC_LOG_DEBUG("Helix Finish-Young STW slow (%.3fms): evac=%.3fms "
                         "rescue=%.3fms weak=%.3fms coOld=%.3fms spec=%.3fms "
                         "reclaim=%.3fms coRun=%d",
                         (double)(fyT5 - fyT0) / 1e6,
                         (double)(fyT1 - fyT0) / 1e6,
                         (double)(fyT2 - fyT1) / 1e6, (double)fyWeakNs / 1e6,
                         (double)(fyT4 - fyT2) / 1e6, (double)fySpecNs / 1e6,
                         (double)fyRecNs / 1e6, (int)coRunningOldMark);
        }
    } else if (UNLIKELY(dbgTiming && concurrentYoungWeak && ryT0 > 0ULL &&
                        fyT5 >= ryT0 &&
                        (fyT5 - ryT0) >=
                            (diagThreshY > 0ULL ? diagThreshY : 500000ULL))) {
        uint64_t fyWeakNs =
            (fyWeakT1 >= fyWeakT0) ? (fyWeakT1 - fyWeakT0) : 0ULL;
        uint64_t fySpecNs =
            (fySpecT1 >= fySpecT0) ? (fySpecT1 - fySpecT0) : 0ULL;
        if (diagThreshY > 0ULL) {
            fprintf(stderr,
                    "[HELIX_DIAG_RY] total=%.3fms weak=%.3fms spec=%.3fms "
                    "coRun=%d emPin=%u reclaimed=%u scrub=%u\n",
                    (double)(fyT5 - ryT0) / 1e6, (double)fyWeakNs / 1e6,
                    (double)fySpecNs / 1e6, (int)coRunningOldMark,
                    emergencyPinnedYoung, reclaimed, scrubCount);
        } else {
            GC_LOG_DEBUG("Helix Reclaim-Young STW slow (%.3fms): weak=%.3fms "
                         "spec=%.3fms coRun=%d emPin=%u reclaimed=%u scrub=%u",
                         (double)(fyT5 - ryT0) / 1e6, (double)fyWeakNs / 1e6,
                         (double)fySpecNs / 1e6, (int)coRunningOldMark,
                         emergencyPinnedYoung, reclaimed, scrubCount);
        }
    }
    if (UNLIKELY(diagThreshY > 0ULL)) {
        size_t cardsScanned = atomic_load_explicit(
            &heap->lastYoungCycleCardsScanned, memory_order_relaxed);
        uint32_t oldNow =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed);
        uint32_t freeNowPost =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        uint32_t commDiag = HelixHeap_CommittedRegions(heap);
        uint32_t permPinOld = 0U;
        for (uint32_t di = 0U; di < commDiag; di++) {
            HelixRegion *dr = &heap->regions[di];
            if (atomic_load_explicit(&dr->state, memory_order_relaxed) ==
                    HELIX_REGION_OLD &&
                atomic_load_explicit(&dr->permanentPinCount,
                                     memory_order_relaxed) > 0U) {
                permPinOld++;
            }
        }
        bool cardStorm =
            (cardsScanned >= 4096U && copiedBytes < ((uint64_t)64U << 10));
        bool pinnedOldBloat = (permPinOld >= 8U && permPinOld * 4U >= oldNow);
        bool reservePinch =
            (youngReserve > 0U && freeNowPost <= youngReserve + 8U);
        bool slowConc = (cycleNs >= 8000000ULL);
        if (heap->diagYcAll || partialYoungCSet || cardStorm ||
            pinnedOldBloat || reservePinch || slowConc) {
            fprintf(stderr,
                    "[HELIX_DIAG_YC] cycle=%.3fms cards=%zu copyKB=%llu "
                    "promoKB=%llu cset=%u partial=%d fullScan=%u pinY=%u "
                    "permPinOld=%u old=%u free=%u resY=%u survPm=%u edenW=%u "
                    "yc=%llu totalPromoKB=%llu "
                    "pinTen=%u/%u/%u/%u/%u probe=%u/%u/%u/%u "
                    "trace=%u rootW=%u/%d\n",
                    (double)cycleNs / 1e6, cardsScanned,
                    (unsigned long long)(copiedBytes >> 10),
                    (unsigned long long)(promotedBytes >> 10), csetCount,
                    (int)partialYoungCSet, youngFullScanCount,
                    remainingPinnedYoung, permPinOld, oldNow, freeNowPost,
                    youngReserve,
                    (unsigned)atomic_load_explicit(&heap->youngSurvivalPermille,
                                                   memory_order_relaxed),
                    weightedBudget.edenWeightPm,
                    (unsigned long long)curYoungGcCount,
                    (unsigned long long)(totalPromotedAfter >> 10),
                    pinTenureLeafAge, pinTenureLeafTrans, pinTenureLeafCyc,
                    pinTenureNonLeaf, pinTenureZeroPerm, youngPinnedProbeCount,
                    youngPinnedProbeReclaimed, youngPinnedProbeUnpinned,
                    youngPinnedProbeKept, youngPinnedTraceCount,
                    (unsigned)atomic_load_explicit(&heap->youngPinnedRootCount,
                                                   memory_order_relaxed),
                    (int)atomic_load_explicit(&heap->youngPinnedRootOverflow,
                                              memory_order_relaxed));
        }
    }
    if (deferredYoungReclaim > 0U) {
        HelixHeap_DrainQueuedReclaim(heap, oldActiveNow);
    }
    if (reclaimed >= 64U) {
        HelixWorkQueue_TrimFreeLists(&heap->youngWorkQueue);
    }
    HelixHeap_RefillEmergencyReserve(heap);
    if (reclaimed > 0U) {
        uint32_t freePostY =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
        uint32_t commPostY = HelixHeap_CommittedRegions(heap);
        uint32_t stripesPostY = atomic_load_explicit(
            &heap->activeYoungPool.stripeCount, memory_order_relaxed);
        uint32_t healthyFloor =
            HelixHeap_MinFreeReserveForCommitted(heap, commPostY) +
            HelixPolicy_ComputeStarvedNurseryCap(commPostY, stripesPostY);
        // While `youngGcActive == true`, `HelixOldEvac.c`'s final bookkeeping
        // cannot overlap (`youngGcBlocked + helix_waitYoungGcIdle`); re-check
        // under `regionLock` for structural mutual exclusion with Old tail.
        if (freePostY > healthyFloor &&
            (atomic_load_explicit(&heap->consecutiveZeroReclaimOldGcs,
                                  memory_order_acquire) > 0U ||
             atomic_load_explicit(&heap->consecutiveLowGainOldGcs,
                                  memory_order_acquire) > 0U)) {
            mutex_lock(&heap->regionLock);
            if (atomic_load_explicit(&heap->consecutiveZeroReclaimOldGcs,
                                     memory_order_relaxed) > 0U) {
                atomic_store_explicit(&heap->consecutiveZeroReclaimOldGcs, 0U,
                                      memory_order_release);
            }
            if (atomic_load_explicit(&heap->consecutiveLowGainOldGcs,
                                     memory_order_relaxed) > 0U) {
                atomic_store_explicit(&heap->consecutiveLowGainOldGcs, 0U,
                                      memory_order_release);
            }
            mutex_unlock(&heap->regionLock);
        }
    }
    HelixMemoryControl_OnGcCycleEnd(heap, false, cycleStartNs, nowNs,
                                    reclaimed);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(cycleStartNs, nowNs);

    if (pausedOldMark) {
        // Restore pre-rewritten non-CSet & To-Space items before waking
        // helix_workerOldMark threads (strictly outside STW).
        spliceChunkList(&heap->oldMarkYoungQueue, cleanOldYoungHead);
        spliceChunkList(&heap->satbQueue, cleanSatbHead);
        spliceChunkList(&heap->oldWeakRefQueue, cleanOldWeakHead);
        helix_resumeOldMarkWorkers(heap);
    }
    atomic_store_explicit(&heap->youngOldLiveValid, false,
                          memory_order_release);
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_release);
    atomic_store_explicit(&heap->youngGcActive, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);
    helix_leaveUnmanagedForGcWork(switchedPostYoung);

    if (!callerIsMutator) {
        HelixCollector_InvokePendingWeakRefCallback(heap, false);
    }

    GC_LOG_DEBUG("Helix Young GC #%llu: reclaimed %u/%u regions, copied %lluB, "
                 "promoted %lluB in %.2fms",
                 (unsigned long long)atomic_load(&heap->youngGcCount),
                 reclaimed, csetCount,
                 (unsigned long long)atomic_load(&heap->youngEvacCopiedBytes),
                 (unsigned long long)atomic_load(&heap->youngPromotedBytes),
                 (double)(nowNs - cycleStartNs) / 1e6);
    return true;
}

bool HelixCollector_IsSparseSurvivorPingPong(const HelixHeap *heap,
                                             uint32_t committed,
                                             uint32_t youngR, uint32_t freeR) {
    if (committed == 0U || freeR <= 2U || heap->youngTriggerExplicit ||
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed) ==
            0ULL ||
        atomic_load_explicit(&heap->stressEvacEnabled, memory_order_relaxed)) {
        return false;
    }
    uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
    if (eagerLeafR > 0U) {
        return false;
    }
    uint64_t rawOldR = (uint64_t)atomic_load_explicit(&heap->oldRegionCount,
                                                      memory_order_relaxed) +
                       (uint64_t)atomic_load_explicit(
                           &heap->humongousRegionCount, memory_order_relaxed);
    uint64_t oldR = rawOldR > (uint64_t)eagerLeafR
                        ? (rawOldR - (uint64_t)eagerLeafR)
                        : 0ULL;
    if (oldR * 2ULL < (uint64_t)committed) {
        return false;
    }
    uint32_t postSurvR =
        atomic_load_explicit(&heap->lastYoungPostRegions, memory_order_acquire);
    if (postSurvR == 0U || postSurvR > HELIX_MAX_PROMOTION_AGE) {
        return false;
    }
    uint32_t stripes = atomic_load_explicit(&heap->activeYoungPool.stripeCount,
                                            memory_order_relaxed);
    if (stripes < 1U) {
        stripes = 1U;
    }
    if ((uint64_t)youngR > (uint64_t)postSurvR + (uint64_t)stripes) {
        return false;
    }
    uint64_t curAllocR = atomic_load_explicit(&heap->youngAllocatedRegions,
                                              memory_order_acquire);
    uint64_t lastAllocR = atomic_load_explicit(&heap->lastYoungAllocatedRegions,
                                               memory_order_acquire);
    uint64_t newEdenR =
        curAllocR >= lastAllocR ? (curAllocR - lastAllocR) : 0ULL;
    // Suppress zero-net-yield Young GC loops on Old-dominated heaps (e.g.
    // multi-GB/s direct-Old medium allocations) when mutators have not yet
    // filled even one Eden region per active stripe since the previous Young GC
    // and remaining Young regions are only sparse age-stratified Survivors.
    return newEdenR <= (uint64_t)stripes;
}

bool helix_shouldTriggerYoungGC(const HelixHeap *heap, uint32_t committed,
                                uint32_t youngR, uint32_t freeR) {
    if (committed == 0U || youngR == 0U ||
        HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        return false;
    }
    if (HelixHeap_YoungEagerLeafRegions(heap) == 0U &&
        HelixCollector_IsSparseSurvivorPingPong(heap, committed, youngR,
                                                freeR)) {
        return false;
    }
    size_t explicitMaxYoung =
        HelixMemoryControl_ExplicitMaxYoungBytes(&heap->memCtrl);
    uint32_t maxYoungCapR = 0U;
    uint64_t yGcCount =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    bool largeAutoNurseryCap = false;
#if UINTPTR_MAX == UINT64_MAX
    // PITFALL: Gate `largeAutoNurseryCap` on `yGcCount > 0ULL` when
    // `explicitMaxYoung == 0U`. On cycle #0 (`yGcCount == 0ULL`), passing a
    // non-zero auto `maxYoungCapR` (2 GiB on 4-16 GiB heaps) masks
    // `HelixPolicy_ShouldTriggerYoungGC`'s `in->maxYoungCapRegions == 0U`
    // cold-start calibration guard (`autoCapBytes / 2` = 1 GiB), letting
    // Young GC #0 accumulate 2 GiB of 100%-live prefill before calibrating
    // survival and dropping `tenuringThreshold` from 2 -> 1.
    largeAutoNurseryCap =
        (!heap->maxYoungRatioExplicit && yGcCount > 0ULL &&
         (uint64_t)heap->heapMaxBytes >= ((uint64_t)4ULL << 30));
#endif
    if (explicitMaxYoung > 0U || largeAutoNurseryCap) {
        maxYoungCapR = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
            heap->heapMaxBytes, heap->regionSize, heap->regionShift,
            explicitMaxYoung,
            atomic_load_explicit(&heap->estimatedYoungGcNs,
                                 memory_order_relaxed),
            (uint32_t)atomic_load_explicit(&heap->youngSurvivalPermille,
                                           memory_order_relaxed),
            atomic_load_explicit(&heap->memCtrl.softMaxRegions,
                                 memory_order_relaxed));
    }
    if (explicitMaxYoung == 0U && !heap->maxYoungRatioExplicit &&
        HelixFramePacing_IsActiveNow(heap)) {
        uint32_t frameCapR = HelixFramePacing_ComputeMaxYoungRegions(
            heap->heapMaxBytes, committed, heap->regionSize, heap->regionShift);
        if (frameCapR > 0U &&
            (maxYoungCapR == 0U || frameCapR < maxYoungCapR)) {
            maxYoungCapR = frameCapR;
        }
    }
    HelixYoungTriggerInput in = {
        .committed = committed,
        .maxRegions = heap->maxRegions,
        .minRegions = (uint32_t)(heap->minHeapSize >> heap->regionShift),
        .regionShift = heap->regionShift,
        .regionSize = heap->regionSize,
        .heapMaxBytes = heap->heapMaxBytes,
        .youngR = youngR,
        .freeR = freeR,
        .pinnedYoung = HelixHeap_LastNonEvacuableYoungRegions(heap),
        .consecutiveYoungSkips = atomic_load_explicit(
            &heap->consecutiveYoungSkips, memory_order_relaxed),
        .youngGcCount = yGcCount,
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .youngSurvivalPeakPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed),
        .estimatedYoungGcNs = atomic_load_explicit(&heap->estimatedYoungGcNs,
                                                   memory_order_relaxed),
        .maxRecentYoungGcNs = atomic_load_explicit(&heap->maxRecentYoungGcNs,
                                                   memory_order_relaxed),
        .youngAllocRateBps = atomic_load_explicit(&heap->youngAllocRateBps,
                                                  memory_order_relaxed),
        .youngTriggerRatio = heap->youngTriggerRatio,
        .minYoungRatio = heap->minYoungRatio,
        .maxYoungRatio = heap->maxYoungRatio,
        .youngTriggerExplicit = heap->youngTriggerExplicit ? 1U : 0U,
        .maxYoungRatioExplicit = heap->maxYoungRatioExplicit ? 1U : 0U,
        .oldGcActive =
            atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed) ? 1U
                                                                           : 0U,
        .hasUsableRecycledGaps =
            HelixHeap_HasUsableRecycledGapHeadroom(heap) ? 1U : 0U,
        .stressEvacEnabled =
            atomic_load_explicit(&heap->stressEvacEnabled, memory_order_relaxed)
                ? 1U
                : 0U,
        .maxYoungCapRegions = maxYoungCapR,
        .softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl),
        .climberOffsetPermille = atomic_load_explicit(
            &heap->youngClimberOffsetPermille, memory_order_relaxed),
    };
    if (!HelixPolicy_ShouldTriggerYoungGC(&in)) {
        return false;
    }
    return !HelixCollector_ShouldSuppressProactiveTinyYoung(heap, committed,
                                                            youngR, freeR);
}

bool HelixCollector_ShouldSuppressProactiveTinyYoung(const HelixHeap *heap,
                                                     uint32_t committed,
                                                     uint32_t youngR,
                                                     uint32_t freeR) {
    if (heap == NULL || committed == 0U) {
        return false;
    }
    uint32_t pinnedY = HelixHeap_LastNonEvacuableYoungRegions(heap);
    uint32_t evacY = youngR > pinnedY ? (youngR - pinnedY) : 0U;
    uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
    uint32_t rawOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    uint32_t oldR = rawOldR > eagerLeafR ? (rawOldR - eagerLeafR) : 0U;
    uint32_t reserveR = HelixHeap_MinFreeReserveForCommitted(heap, committed);
    bool medActive =
        oldR > 0U && atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                          memory_order_relaxed) > 0ULL;
    HelixProactiveYoungGuardInput gin = {
        .committed = committed,
        .maxRegions = heap->maxRegions,
        .oldR = oldR,
        .evacY = evacY,
        .freeR = freeR,
        .reserveR = reserveR,
        .oldGcActive =
            atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed) ? 1U
                                                                           : 0U,
        .mediumSuperActive = medActive ? 1U : 0U,
        .youngTriggerExplicit = heap->youngTriggerExplicit ? 1U : 0U,
        .stressEvacEnabled =
            atomic_load_explicit(&heap->stressEvacEnabled, memory_order_relaxed)
                ? 1U
                : 0U,
        .hasYoungGcCompleted = atomic_load_explicit(&heap->youngGcCount,
                                                    memory_order_relaxed) > 0ULL
                                   ? 1U
                                   : 0U,
        .pad = {0U, 0U, 0U},
    };
    return HelixPolicy_ShouldSuppressProactiveTinyYoung(&gin);
}

void helix_servicePendingYoungDuringOld(HelixHeap *heap, bool callerIsMutator) {
    bool requested = atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                              memory_order_acq_rel);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t youngR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        HelixHeap_YoungEagerLeafRegions(heap);
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    if ((requested &&
         !HelixCollector_IsSparseSurvivorPingPong(heap, committed, youngR,
                                                  freeR) &&
         !HelixCollector_ShouldSuppressProactiveTinyYoung(heap, committed,
                                                          youngR, freeR)) ||
        helix_shouldTriggerYoungGC(heap, committed, youngR, freeR)) {
        HelixCollector_CollectYoung(heap, callerIsMutator);
    }
}

#endif // defined(SCALANATIVE_GC_HELIX)

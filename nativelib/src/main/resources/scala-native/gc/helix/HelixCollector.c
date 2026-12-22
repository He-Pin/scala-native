#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixCollectorInternal.h"

// Per-worker thread-local PLABs for GC worker evacuation.
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixAllocBuffer,
                       workerYoungPlab, {0, 0, 0, UINT32_MAX, 0});
#define workerYoungPlab SN_THREAD_LOCAL(workerYoungPlab)
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixAllocBuffer, workerOldPlab,
                       {0, 0, 0, UINT32_MAX, 0});
#define workerOldPlab SN_THREAD_LOCAL(workerOldPlab)

HELIX_INTERNAL HelixAllocBuffer *helixWorkerYoungPlab(void) {
    return &workerYoungPlab;
}
HELIX_INTERNAL HelixAllocBuffer *helixWorkerOldPlab(void) {
    return &workerOldPlab;
}

void helix_resetWorkerPlabs(HelixHeap *heap) {
    HelixHeap_RetirePlab(heap, &workerYoungPlab);
    HelixHeap_RetirePlab(heap, &workerOldPlab);
}

bool helix_shouldDeferReferenceKind(HelixHeap *heap, int32_t refKind) {
    if (refKind == 0)
        return false;
    if (refKind == RTTI_REFERENCE_KIND_SOFT) {
        return atomic_load_explicit(&heap->clearSoftReferences,
                                    memory_order_acquire);
    }
    return true; // Weak or Phantom
}

static INLINE atomic_int_fast32_t *helixCurrentEvacStripe(HelixHeap *heap,
                                                          uint32_t evacDomain) {
    // Hash stack address onto one of 64 cache-line-isolated stripes per
    // evacuation domain (works identically for mutator threads, GC workers,
    // and STW with zero TLS or rwlock dependency).
    uintptr_t sp = (uintptr_t)&heap;
    size_t idx = ((sp >> 12) ^ (sp >> 18)) & (HELIX_EVAC_COPIER_STRIPES - 1U);
    return &heap->evacCopierStripes[evacDomain][idx].count;
}

static NOINLINE void triggerEvacAbortQuiesce(HelixHeap *heap,
                                             uint32_t evacDomain) {
    mutex_lock(&heap->evacAbortLock[evacDomain]);
    if (atomic_load_explicit(&heap->evacAbortState[evacDomain],
                             memory_order_relaxed) == HELIX_EVAC_NORMAL) {
        // Phase 1: announce abort with seq_cst so every future copier entering
        // this domain's TryInstallForwarding critical section sees ABORTING
        // and skips forwarding without disturbing the sibling evacuation
        // domain.
        atomic_store_explicit(&heap->evacAbortState[evacDomain],
                              HELIX_EVAC_ABORTING, memory_order_seq_cst);
        // Phase 2: wait for every thread already inside this domain's
        // 3-instruction TryInstallForwarding critical section to finish
        // (~10ns).
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            while (atomic_load_explicit(
                       &heap->evacCopierStripes[evacDomain][i].count,
                       memory_order_seq_cst) != 0) {
                thread_yield();
            }
        }
        atomic_store_explicit(&heap->evacAbortState[evacDomain],
                              HELIX_EVAC_QUIESCED, memory_order_seq_cst);
    }
    mutex_unlock(&heap->evacAbortLock[evacDomain]);
}

static NOINLINE Object *handleEvacAbortReturn(HelixHeap *heap,
                                              uint32_t evacDomain,
                                              HelixRegion *srcRegion,
                                              Object *obj) {
    // Wait until all in-flight TryInstallForwarding CASes in this domain have
    // quiesced so if any sibling thread forwarded `obj` just before abort, we
    // observe and return `fwd` instead of exposing a forwarded shell whose
    // header helix_scrubForwardedShellsInPinnedRegionSTW will zero at STW.
    while (atomic_load_explicit(&heap->evacAbortState[evacDomain],
                                memory_order_acquire) == HELIX_EVAC_ABORTING) {
        thread_yield();
    }
    uintptr_t finalH = HelixObject_LoadHeaderAcquire(obj);
    if (HelixObject_IsForwardedWord(finalH)) {
        return HelixObject_ForwardedAddr(finalH);
    }
    uint8_t pinMask = (evacDomain == HELIX_EVAC_DOMAIN_YOUNG)
                          ? HELIX_CYCLE_PIN_YOUNG
                          : HELIX_CYCLE_PIN_OLD_GROUP;
    HelixRegion_SetCyclePinMask(srcRegion, pinMask);
    return obj;
}

HELIX_INTERNAL Object *helix_evacuateObjectImpl(HelixHeap *heap, Object *obj,
                                                HelixAllocBuffer *youngPlab,
                                                HelixAllocBuffer *oldPlab,
                                                YoungSlotCtx *youngCtx,
                                                bool inOldPhase4EvacWorker,
                                                bool *outWonCopy) {
    if (outWonCopy != NULL)
        *outWonCopy = false;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return obj;

    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return obj;

    uint32_t srcRegionId = HelixHeap_RegionIndex(heap, addr);
    // csetTable is armed/cleared strictly inside STW before safepoint release.
    uint8_t csetTag =
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[srcRegionId],
                             memory_order_relaxed);
    if (csetTag == HELIX_CSET_NONE) {
        return obj;
    }

    HelixRegion *srcRegion = &heap->regions[srcRegionId];
    size_t srcGranule = HelixHeap_GranuleIndex(heap, addr);
    if (LIKELY(atomic_load_explicit(&srcRegion->bitmapState,
                                    memory_order_acquire) == HELIX_BM_FULL)) {
        if (!HelixBitmap_Test(&heap->allocBitmap, srcGranule)) {
            return obj;
        }
    } else if (atomic_load_explicit(&heap->hasRecycledRegions,
                                    memory_order_acquire)) {
        // Verify and cache ONLY the local TLAB slice (+8 KB lookahead) in
        // allocBitmap, keeping evacuation strictly O(live TLAB slices) even on
        // 8-128 MB regions instead of walking gigabytes of dead Young objects.
        if (!HelixBitmap_Test(&heap->allocBitmap, srcGranule) &&
            !HelixHeap_VerifyAndMaterializeObjectStartInSlice(heap, srcRegionId,
                                                              obj)) {
            return obj;
        }
    }

    uint32_t evacDomain = (csetTag == HELIX_CSET_YOUNG)
                              ? HELIX_EVAC_DOMAIN_YOUNG
                              : HELIX_EVAC_DOMAIN_OLD;

    uintptr_t origHeader = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(origHeader == 0)) {
        return obj;
    }
    if (HelixObject_IsForwardedWord(origHeader)) {
        return HelixObject_ForwardedAddr(origHeader);
    }
    if (UNLIKELY(atomic_load_explicit(&heap->evacAbortState[evacDomain],
                                      memory_order_acquire) !=
                 HELIX_EVAC_NORMAL)) {
        return handleEvacAbortReturn(heap, evacDomain, srcRegion, obj);
    }
    HelixObject_AssertLockWords(obj, origHeader);
    if (HelixBitmap_Test(&heap->pinBitmap, srcGranule)) {
        return obj;
    }

    Rtti *rtti = HelixObject_RttiFromHeader(origHeader);
    if (UNLIKELY(HelixObject_IsIntrinsicPinned(rtti))) {
        return obj;
    }

    size_t size = HelixObject_SizeFromHeader(obj, origHeader);

    HelixRegionState targetState;
    uint8_t targetAge = 0;
    HelixAllocBuffer *chosenPlab = NULL;

    if (csetTag == HELIX_CSET_YOUNG) {
        uint8_t promoAge = atomic_load_explicit(&heap->tenuringThreshold,
                                                memory_order_relaxed);
        uint8_t nextAge = (uint8_t)(atomic_load_explicit(&srcRegion->age,
                                                         memory_order_relaxed) +
                                    1U);
        if (nextAge >= promoAge) {
            targetState = HELIX_REGION_OLD;
            chosenPlab = oldPlab;
        } else {
            targetState = HELIX_REGION_YOUNG_SURVIVOR;
            targetAge = nextAge;
            chosenPlab = youngPlab;
        }
    } else {
        targetState = HELIX_REGION_OLD;
        chosenPlab = oldPlab;
    }

    void *copyMem = HelixHeap_AllocCopy(heap, chosenPlab, targetState,
                                        targetAge, size, true);
    if (copyMem == NULL && targetState == HELIX_REGION_YOUNG_SURVIVOR) {
        // Fallback: promote directly to Old if survivor allocation failed.
        targetState = HELIX_REGION_OLD;
        targetAge = 0;
        chosenPlab = oldPlab;
        copyMem =
            HelixHeap_AllocCopy(heap, chosenPlab, targetState, 0, size, true);
    }

    if (UNLIKELY(copyMem == NULL)) {
        // Extreme memory exhaustion during evacuation: quiesce all in-flight
        // forwarders in this domain before returning an un-forwarded pointer
        // so no sibling thread with a non-empty PLAB can later forward `obj`.
        triggerEvacAbortQuiesce(heap, evacDomain);
        return handleEvacAbortReturn(heap, evacDomain, srcRegion, obj);
    }

    Object *copy = (Object *)copyMem;
    HelixObject_StoreHeaderRelaxed(copy, origHeader);
    if (size > sizeof(uintptr_t)) {
        memcpy((uint8_t *)copy + sizeof(uintptr_t),
               (const uint8_t *)obj + sizeof(uintptr_t),
               size - sizeof(uintptr_t));
    }
    // Release fence ensures the full copied body is visible before any thread
    // observes the forwarding pointer in obj->header.
    atomic_thread_fence(memory_order_release);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_int_fast32_t *evacStripe = helixCurrentEvacStripe(heap, evacDomain);
#endif
    bool installed = false;
    bool aborted = false;
    for (;;) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        atomic_fetch_add_explicit(evacStripe, 1, memory_order_seq_cst);
        if (UNLIKELY(atomic_load_explicit(&heap->evacAbortState[evacDomain],
                                          memory_order_seq_cst) !=
                     HELIX_EVAC_NORMAL)) {
            atomic_fetch_sub_explicit(evacStripe, 1, memory_order_release);
            aborted = true;
            break;
        }
#endif
        if (HelixObject_TryInstallForwarding(obj, &origHeader, copy)) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
            atomic_fetch_sub_explicit(evacStripe, 1, memory_order_release);
#endif
            installed = true;
            break;
        }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        atomic_fetch_sub_explicit(evacStripe, 1, memory_order_release);
#endif
        if (HelixObject_IsForwardedWord(origHeader)) {
            break;
        }
        // A mutator concurrently installed an identity hash or updated
        // lockWord in bits 0..31 without forwarding `obj`; mirror the updated
        // header into `copy` and retry forwarding installation.
        HelixObject_StoreHeaderRelaxed(copy, origHeader);
        atomic_thread_fence(memory_order_release);
    }

    if (UNLIKELY(aborted)) {
        HelixHeap_UndoCopy(heap, chosenPlab, copyMem, size);
        return handleEvacAbortReturn(heap, evacDomain, srcRegion, obj);
    }

    if (installed) {
#ifdef USES_SEPARATE_LOCKWORD
        uint32_t latestLw = Object_LockWord(obj);
        if (UNLIKELY(latestLw != 0U)) {
            __atomic_store_n(&copy->header.lockWord, latestLw,
                             __ATOMIC_RELEASE);
        }
#endif
        // Won the evacuation race: publish copy in allocBitmap.
        size_t copyGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)copy);
        HelixBitmap_SetAtomic(&heap->allocBitmap, copyGranule);
        const bool pointerFree = HelixObject_IsPointerFree(rtti);

        if (csetTag == HELIX_CSET_YOUNG) {
            if (youngCtx != NULL && youngCtx->stats != NULL) {
                youngCtx->stats->copiedBytes += size;
            } else {
                atomic_fetch_add_explicit(&heap->youngEvacCopiedBytes, size,
                                          memory_order_relaxed);
            }
            if (targetState == HELIX_REGION_OLD) {
                if (youngCtx != NULL && youngCtx->stats != NULL) {
                    youngCtx->stats->promotedBytes += size;
                } else {
                    atomic_fetch_add_explicit(&heap->youngPromotedBytes, size,
                                              memory_order_relaxed);
                }
                if (!pointerFree) {
                    // Old object may still reference Young objects: dirty its
                    // cards.
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)copy, size);
                    // Co-running: notify concurrent Old marking about promoted
                    // object.
                    if (atomic_load_explicit(&heap->oldMarkingActive,
                                             memory_order_acquire)) {
                        if (youngCtx != NULL &&
                            youngCtx->oldMarkStack != NULL) {
                            HelixLocalStack_Push(youngCtx->oldMarkStack,
                                                 (void *)copy);
                        } else {
                            void *item = (void *)copy;
                            HelixWorkQueue_PushItems(&heap->oldMarkQueue, &item,
                                                     1);
                        }
                    }
                }
            }
            if (!pointerFree) {
                // Enqueue for single-phase young traversal & child reference
                // update (fast L1 local stack for GC workers, shared queue for
                // LVB).
                if (youngCtx != NULL && youngCtx->youngStack != NULL) {
                    HelixLocalStack_Push(youngCtx->youngStack, (void *)copy);
                } else {
                    void *item = (void *)copy;
                    HelixWorkQueue_PushItems(&heap->youngWorkQueue, &item, 1);
                }
                if (UNLIKELY(helix_shouldDeferReferenceKind(
                        heap, Rtti_ReferenceKind(rtti)))) {
                    if (youngCtx != NULL && youngCtx->youngWeakStack != NULL) {
                        HelixLocalStack_Push(youngCtx->youngWeakStack,
                                             (void *)copy);
                    } else {
                        void *item = (void *)copy;
                        HelixWorkQueue_PushItems(&heap->youngWeakRefQueue,
                                                 &item, 1);
                    }
                    // Co-running Young + Old GC: if this surviving Reference
                    // was evacuated out of Young CSet before
                    // helix_workerOldMark visited it, register its To-Space
                    // copy in oldWeakRefQueue so Old WeakProc still
                    // clears/updates any Old referent.
                    if (atomic_load_explicit(&heap->oldMarkingActive,
                                             memory_order_acquire)) {
                        if (youngCtx != NULL &&
                            youngCtx->oldWeakStack != NULL) {
                            HelixLocalStack_Push(youngCtx->oldWeakStack,
                                                 (void *)copy);
                        } else {
                            void *item = (void *)copy;
                            HelixWorkQueue_PushItems(&heap->oldWeakRefQueue,
                                                     &item, 1);
                        }
                    }
                }
            }
        } else if (inOldPhase4EvacWorker) {
            if (!pointerFree) {
                // Phase 4.2 worker copy (strictly before Phase 4.3 starts) or
                // Phase 4.3 late copy (drained directly with future-group RSet
                // routing): mark `oldGroupCardSnapshot` (`HELIX_CARD_DIRTY`) so
                // Phase 4.3 updates Group-g slots & demotes future-group edges
                // ONCE and `workerOldMergeCards` preserves Old->Young as
                // `HELIX_CARD_YOUNG_ONLY` without triggering O(G) rescans.
                markCardsInByteTable(heap, heap->oldGroupCardSnapshot,
                                     (uintptr_t)copy, size);
            }
        } else if (atomic_load_explicit(&heap->phase, memory_order_relaxed) ==
                   HELIX_PHASE_OLD_EVAC_GROUP) {
            if (!pointerFree) {
                // Late mutator LVB or preemptive Young-GC copy of an Old
                // Group-g object:
                // 1) Enqueue onto oldLvbCopyQueue for Phase 4.3b/Finish-Group
                //    Old reference updating and oldGroupCardSnapshot marking.
                // 2) Dirty active cardTable & oldDeltaCards (Window A closure
                //    so subsequent preemptive Young GCs see copy's card).
                // 3) Window B closure: if HELIX_EVAC_ACTIVE_YOUNG is currently
                //    armed, push `copy` onto youngWorkQueue (and
                //    youngWeakRefQueue if deferred Reference) so Finish-Young
                //    STW drains any Young CSet pointers inside `copy` before
                //    reclaiming Young CSet regions.
                void *item = (void *)copy;
                HelixWorkQueue_PushItems(&heap->oldLvbCopyQueue, &item, 1);
                HelixBarrier_MarkCardsRange(heap, (uintptr_t)copy, size);
                if (UNLIKELY((atomic_load_explicit(
                                  (_Atomic(uint8_t)
                                       *)&scalanative_GC_helix_evac_active,
                                  memory_order_acquire) &
                              HELIX_EVAC_ACTIVE_YOUNG) != 0U)) {
                    if (youngCtx != NULL && youngCtx->youngStack != NULL) {
                        HelixLocalStack_Push(youngCtx->youngStack,
                                             (void *)copy);
                    } else {
                        void *yItem = (void *)copy;
                        HelixWorkQueue_PushItems(&heap->youngWorkQueue, &yItem,
                                                 1);
                    }
                    if (UNLIKELY(helix_shouldDeferReferenceKind(
                            heap, Rtti_ReferenceKind(rtti)))) {
                        if (youngCtx != NULL &&
                            youngCtx->youngWeakStack != NULL) {
                            HelixLocalStack_Push(youngCtx->youngWeakStack,
                                                 (void *)copy);
                        } else {
                            void *wItem = (void *)copy;
                            HelixWorkQueue_PushItems(&heap->youngWeakRefQueue,
                                                     &wItem, 1);
                        }
                    }
                }
            }
        }
        if (outWonCopy != NULL)
            *outWonCopy = true;
        return copy;
    } else {
        // Lost race to another GC or mutator thread: roll back PLAB cleanly.
        HelixHeap_UndoCopy(heap, chosenPlab, copyMem, size);
        return HelixObject_ForwardedAddr(origHeader);
    }
}

Object *HelixCollector_EvacuateObject(HelixHeap *heap, Object *obj,
                                      HelixAllocBuffer *youngPlab,
                                      HelixAllocBuffer *oldPlab) {
    return helix_evacuateObjectImpl(heap, obj, youngPlab, oldPlab, NULL, false,
                                    NULL);
}

static inline void scanSpecialWordGeneral(SpecialScanCtx *ctx, uintptr_t w) {
    HelixHeap *heap = ctx->heap;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, w);
    if (rIdx >= ctx->committed)
        return;
    HelixRegion *r = &heap->regions[rIdx];
    if (ctx->skipAboveTams &&
        w >= atomic_load_explicit(&r->tams, memory_order_acquire)) {
        return;
    }
    if (helixRootFilterSkipRegion(r, ctx->filter, ctx->filterGroupId,
                                  ctx->pinRegions, ctx->onObj != NULL)) {
        return;
    }
    Object *obj = HelixHeap_FindObjectContaining(heap, w);
    if (obj != NULL) {
        if (ctx->pinRegions) {
            uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            HelixRegion_SetCyclePinMask(
                &heap->regions[objRIdx],
                HelixRoots_CyclePinMaskForFilter(ctx->filter));
        }
        if (ctx->onObj != NULL) {
            ctx->onObj(heap, obj, ctx->userCtx);
        }
    }
}

NO_SANITIZE void helix_scanSpecialConservativeRange(void *rawCtx, void *low,
                                                    void *high) {
    SpecialScanCtx *ctx = (SpecialScanCtx *)rawCtx;
    if (high <= low)
        return;
    const uintptr_t mask = ~(sizeof(word_t) - 1);
    uint8_t *cur = (uint8_t *)((uintptr_t)low & mask);
    uint8_t *end = (uint8_t *)((uintptr_t)high & mask);
    if (end <= cur)
        return;
    ctx->scannedAnyRange = true;
    ctx->scannedBytes += (uint64_t)(end - cur);

    HelixHeap *const heap = ctx->heap;
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSpan = heap->heapMaxBytes;
    const uint32_t committed = ctx->committed;
    const uint32_t regionShift = heap->regionShift;
    HelixRegion *const regions = heap->regions;

    // Fast path for Init-Young STW (`YOUNG_ONLY + pinRegions + onObj == NULL`):
    // 8-wide 64B cache-line SIMD in-heap filtering + streaming prefetch + O(1)
    // `w < r->top` direct-pinning (avoids 64 KiB Young TLAB walks). CRITICAL
    // SOUNDNESS RULE: record `hitYoungGen` BEFORE checking
    // `HelixRegion_IsPinned(r)` so Coroutine B sharing a pinned Young region
    // with Coroutine A NEVER caches `youngCleanHandle`!
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY && ctx->pinRegions &&
        ctx->onObj == NULL && !ctx->skipAboveTams) {
        HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w, {
            uint32_t rIdx = (uint32_t)((w - heapBase) >> regionShift);
            if (rIdx >= committed)
                continue;
            HelixRegion *r = &regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
                continue;
            }
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (w >= rTop)
                continue;
            ctx->hitYoungGen = true;
            if (!HelixRegion_IsPinned(r)) {
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
            }
        });
        return;
    }

    // General 8-wide 64B cache-line SIMD conservative scan (Old Group, Final
    // Mark, Full STW).
    HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w,
                                  { scanSpecialWordGeneral(ctx, w); });
}

void helix_acquireGcCycleLock(HelixHeap *heap, bool callerIsMutator) {
    if (!callerIsMutator) {
        mutex_lock(&heap->gcCycleLock);
        return;
    }
    while (!mutex_tryLock(&heap->gcCycleLock)) {
        scalanative_GC_yield();
        thread_yield();
    }
}

void helix_waitYoungGcIdle(HelixHeap *heap, bool callerIsMutator) {
    while (atomic_load_explicit(&heap->youngGcActive, memory_order_seq_cst)) {
        if (callerIsMutator) {
            scalanative_GC_yield();
        }
        thread_yield();
    }
}

static void helix_scanObjectConservativeFieldsEx(
    HelixHeap *heap, Object *obj, uint32_t committed, bool pinRegions,
    bool allowObjectTracer, bool skipAboveTams, HelixRootFilter filter,
    int32_t filterGroupId, HelixRootObjectCallback onObj, void *userCtx,
    bool *outScannedAnyRange, bool *outHitYoungGen, uint64_t *outScannedBytes) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    SpecialScanCtx sctx = {heap,   committed,     pinRegions, skipAboveTams,
                           filter, filterGroupId, onObj,      userCtx,
                           false,  false,         0ULL};

    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            size_t limit = BlobArray_ScannableLimit(ah);
            uint8_t *start = (uint8_t *)(ah + 1);
            helix_scanSpecialConservativeRange(&sctx, start, start + limit);
        }
        if (outScannedAnyRange != NULL)
            *outScannedAnyRange = sctx.scannedAnyRange;
        if (outHitYoungGen != NULL)
            *outHitYoungGen = sctx.hitYoungGen;
        if (outScannedBytes != NULL)
            *outScannedBytes += sctx.scannedBytes;
        return;
    }

    // Raw pointer fields in refFieldOffsets second section.
    int32_t *offsets = rtti->refFieldOffsets;
    if (offsets != NULL) {
        int i = 0;
        while (offsets[i] != LAST_FIELD_OFFSET)
            i++;
        for (i++; offsets[i] != LAST_FIELD_OFFSET; i++) {
            uintptr_t w = atomic_load_explicit(
                (_Atomic(uintptr_t) *)((uint8_t *)obj + offsets[i]),
                memory_order_relaxed);
            if (HelixHeap_ContainsAddr(heap, w)) {
                uint32_t wRIdx = HelixHeap_RegionIndex(heap, w);
                if (wRIdx >= committed) {
                    continue;
                }
                HelixRegion *wr = &heap->regions[wRIdx];
                if (skipAboveTams &&
                    w >=
                        atomic_load_explicit(&wr->tams, memory_order_acquire)) {
                    continue;
                }
                if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions &&
                    onObj == NULL && !skipAboveTams) {
                    HelixRegionState wst =
                        (HelixRegionState)atomic_load_explicit(
                            &wr->state, memory_order_relaxed);
                    if (wst == HELIX_REGION_YOUNG ||
                        wst == HELIX_REGION_YOUNG_SURVIVOR) {
                        uintptr_t rTop = atomic_load_explicit(
                            &wr->top, memory_order_relaxed);
                        if (w < rTop) {
                            sctx.hitYoungGen = true;
                            if (!HelixRegion_IsPinned(wr)) {
                                HelixRegion_SetCyclePinMask(
                                    wr, HELIX_CYCLE_PIN_YOUNG);
                            }
                        }
                    }
                    continue;
                }
                if (helixRootFilterSkipRegion(wr, filter, filterGroupId,
                                              pinRegions, onObj != NULL)) {
                    continue;
                }
                Object *target = HelixHeap_FindObjectContaining(heap, w);
                if (target != NULL) {
                    if (pinRegions) {
                        uint32_t rIdx =
                            HelixHeap_RegionIndex(heap, (uintptr_t)target);
                        HelixRegion_SetCyclePinMask(
                            &heap->regions[rIdx],
                            HelixRoots_CyclePinMaskForFilter(filter));
                    }
                    if (onObj != NULL) {
                        onObj(heap, target, userCtx);
                    }
                }
            }
        }
    }

    if (allowObjectTracer &&
        UNLIKELY(Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
        GC_ObjectTracerFn *trace =
            atomic_load_explicit(&heap->objectTracer, memory_order_acquire);
        if (trace != NULL) {
            trace((void **)obj->fields, helix_scanSpecialConservativeRange,
                  &sctx);
        }
    }

    if (outScannedAnyRange != NULL)
        *outScannedAnyRange = sctx.scannedAnyRange;
    if (outHitYoungGen != NULL)
        *outHitYoungGen = sctx.hitYoungGen;
    if (outScannedBytes != NULL)
        *outScannedBytes += sctx.scannedBytes;
}

void helix_scanObjectConservativeFields(
    HelixHeap *heap, Object *obj, bool pinRegions, bool allowObjectTracer,
    bool skipAboveTams, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx) {
    helix_scanObjectConservativeFieldsEx(
        heap, obj, HelixHeap_CommittedRegions(heap), pinRegions,
        allowObjectTracer, skipAboveTams, filter, filterGroupId, onObj, userCtx,
        NULL, NULL, NULL);
}

void helix_scanSpecialEntrySTW(HelixHeap *heap, HelixSpecialEntry *entry,
                               uint32_t committed, bool pinRegions,
                               HelixRootFilter filter, int32_t filterGroupId,
                               HelixRootObjectCallback onObj, void *userCtx,
                               uint64_t *outYoungSkipped,
                               uint64_t *outScannedBytes) {
    Object *obj = entry->obj;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    if (rIdx >= committed)
        return;
    HelixRegionState st = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rIdx].state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st))
        return;
    // All registered specialObjects (BlobArrays & ObjectTracer owners)
    // publish their allocBitmap bit on registration/evacuation, enabling
    // O(1) liveness validation without walking Young TLAB slices in STW.
    if (!HelixBitmap_Test(&heap->allocBitmap,
                          HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
        return;
    }

    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    Rtti *rtti = HelixObject_RttiFromHeader(h);

    if (helixIsCacheableObjectTracerOwner(rtti)) {
        void *curHandle = (void *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
        if (curHandle == NULL) {
            // Resumed one-shot virtual thread: owns no suspended stacks and
            // has no other mutable raw Ptr fields (verified by
            // `helixIsCacheableObjectTracerOwner`).
            entry->youngCleanHandle = NULL;
            return;
        }
        // O(1) Young-clean skip for sleeping one-shot virtual threads: an
        // immutable suspended stack confirmed free of ANY Young/Survivor
        // pointers (pinned or unpinned) on a prior Init-Young STW cannot gain
        // new Young/Survivor pointers while `fields[0] == curHandle`.
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions &&
            onObj == NULL) {
            if (entry->youngCleanHandle == curHandle) {
                if (outYoungSkipped != NULL) {
                    (*outYoungSkipped)++;
                }
                return;
            }
            bool scannedAny = false;
            bool hitYoung = false;
            helix_scanObjectConservativeFieldsEx(
                heap, obj, committed, true, true, false, filter, filterGroupId,
                NULL, NULL, &scannedAny, &hitYoung, outScannedBytes);
            entry->youngCleanHandle =
                (scannedAny && !hitYoung) ? curHandle : NULL;
            return;
        }
    }

    helix_scanObjectConservativeFieldsEx(heap, obj, committed, pinRegions, true,
                                         false, filter, filterGroupId, onObj,
                                         userCtx, NULL, NULL, outScannedBytes);
}

// Update moved specialObjects (e.g. virtual-thread SuspendedStacks evacuated
// out of CSet) and prune dead unforwarded Young CSet entries BEFORE freeing
// CSet regions at STW.
void helix_updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                           bool pruneUnforwarded) {
    mutex_lock(&heap->specialObjectsLock);
    size_t writeIdx = 0;
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        HelixSpecialEntry entry = heap->specialObjects[i];
        Object *obj = entry.obj;
        if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
            continue;
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        Object *resolved = NULL;
        if (heap->csetTable[rIdx] == csetTag) {
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (HelixObject_IsForwardedWord(h)) {
                resolved = HelixObject_ForwardedAddr(h);
            } else if (!pruneUnforwarded ||
                       HelixRegion_IsPinned(&heap->regions[rIdx])) {
                resolved = obj;
            }
            // Else: unforwarded in unpinned CSet region being freed -> dead!
        } else {
            resolved = obj;
        }
        if (resolved != NULL && !helixIsResumedObjectTracerOwner(resolved)) {
            entry.obj = resolved;
            heap->specialObjects[writeIdx++] = entry;
        }
    }
    heap->specialObjectCount = writeIdx;
    HelixHeap_ShrinkSpecialObjectsLocked(heap);
    mutex_unlock(&heap->specialObjectsLock);
}

void helix_recomputeRegionPermanentPinsSTW(HelixHeap *heap, HelixRegion *r) {
    if (atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) ==
        0U) {
        return;
    }
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (top <= base) {
        atomic_store_explicit(&r->permanentPinCount, 0, memory_order_release);
        return;
    }

    size_t gStart = HelixHeap_GranuleIndex(heap, base);
    size_t gTams = HelixHeap_GranuleIndex(heap, tams);
    size_t gTop = HelixHeap_GranuleIndex(heap, top);
    if (gTams > gTop)
        gTams = gTop;

    size_t startWord = gStart >> 6;
    size_t endWord = (gTop + 63) >> 6;
    uint32_t livePinCount = 0;

    for (size_t w = startWord; w < endWord; w++) {
        uint64_t pins = atomic_load_explicit(&heap->pinBitmap.words[w],
                                             memory_order_relaxed);
        if (pins == 0)
            continue;
        size_t wordBitBase = w << 6;
        uint64_t keepMask;
        if (wordBitBase + 64 <= gTams) {
            keepMask = atomic_load_explicit(&heap->liveBitmap.words[w],
                                            memory_order_relaxed);
        } else if (wordBitBase >= gTams) {
            keepMask = ~0ULL; // Allocate-black region [tams, top)
        } else {
            unsigned split = (unsigned)(gTams - wordBitBase);
            uint64_t belowMask = (1ULL << split) - 1ULL;
            uint64_t liveW = atomic_load_explicit(&heap->liveBitmap.words[w],
                                                  memory_order_relaxed);
            keepMask = (liveW & belowMask) | ~belowMask;
        }
        uint64_t survivingPins = pins & keepMask;
        if (survivingPins != pins) {
            atomic_store_explicit(&heap->pinBitmap.words[w], survivingPins,
                                  memory_order_relaxed);
        }
        livePinCount += (uint32_t)__builtin_popcountll(survivingPins);
    }

    atomic_store_explicit(&r->permanentPinCount, livePinCount,
                          memory_order_release);
}

bool HelixCollector_IsObjectLiveAfterOldMark(HelixHeap *heap, Object *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return true;
    uintptr_t addr = (uintptr_t)obj;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (HelixRegion_IsInactiveState(st))
        return false;
    // Allocate-black: objects allocated at or above TAMS are implicitly live.
    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
    if (addr >= tams)
        return true;
    return HelixBitmap_Test(&heap->liveBitmap,
                            HelixHeap_GranuleIndex(heap, addr));
}

typedef struct RescuePinnedCSetCtx {
    uint8_t csetTag;
    bool pinnedNewRegion;
    bool keepCardDirty;
} RescuePinnedCSetCtx;

static void rescuePinnedCSetSlotVisitor(HelixHeap *heap,
                                        _Atomic(uintptr_t) *slot, Object *owner,
                                        void *rawCtx) {
    (void)owner;
    RescuePinnedCSetCtx *ctx = (RescuePinnedCSetCtx *)rawCtx;
    uintptr_t val = atomic_load_explicit(slot, memory_order_relaxed);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    if ((val & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return;
    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
    if (targetR >= HelixHeap_CommittedRegions(heap))
        return;
    if (heap->csetTable[targetR] == ctx->csetTag) {
        if (!HelixHeap_IsValidObjectStart(heap, (const Object *)val)) {
            return;
        }
        uintptr_t h = HelixObject_LoadHeaderRelaxed((Object *)val);
        if (HelixObject_IsForwardedWord(h)) {
            Object *fwd = HelixObject_ForwardedAddr(h);
            atomic_store_explicit(slot, (uintptr_t)fwd, memory_order_relaxed);
            val = (uintptr_t)fwd;
            if (!HelixHeap_ContainsAddr(heap, val))
                return;
            targetR = HelixHeap_RegionIndex(heap, val);
        } else {
            uint8_t pinMask = (ctx->csetTag == HELIX_CSET_YOUNG)
                                  ? HELIX_CYCLE_PIN_YOUNG
                                  : HELIX_CYCLE_PIN_OLD_GROUP;
            if (!HelixRegion_IsPinnedForDomain(&heap->regions[targetR],
                                               pinMask)) {
                HelixRegion_SetCyclePinMask(&heap->regions[targetR], pinMask);
                ctx->pinnedNewRegion = true;
            }
        }
    }
    if (ctx->csetTag == HELIX_CSET_OLD) {
        size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
        heap->oldDeltaCards[sc] = 1;
        HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[targetR].state, memory_order_relaxed);
        if (resSt == HELIX_REGION_YOUNG ||
            resSt == HELIX_REGION_YOUNG_SURVIVOR) {
            heap->cardTable[sc] = 1;
        }
    } else if (ctx->csetTag == HELIX_CSET_YOUNG) {
        HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[targetR].state, memory_order_relaxed);
        if (resSt == HELIX_REGION_YOUNG ||
            resSt == HELIX_REGION_YOUNG_SURVIVOR) {
            size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            heap->cardTable[sc] = 1;
        }
    }
}

static bool rescueScanGranuleRange(HelixHeap *heap, const HelixBitmap *bm,
                                   size_t gStart, size_t gEnd,
                                   uint8_t csetTag) {
    bool pinnedAny = false;
    size_t gCur = gStart;
    size_t found = 0;
    while (HelixBitmap_FindNextSet(bm, gCur, gEnd, &found)) {
        Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
        RescuePinnedCSetCtx ctx = {csetTag, false, false};
        visitObjectPreciseSlotsRange(heap, obj, 0, UINTPTR_MAX, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     rescuePinnedCSetSlotVisitor, &ctx);
        if (ctx.pinnedNewRegion) {
            pinnedAny = true;
        }
        gCur = found + 1;
    }
    return pinnedAny;
}

// Allocation-free, lock-free STW fixpoint for armed CSet regions that became
// emergency-pinned (OOM) or permanently pinned during concurrent evacuation.
// Updates references to already-forwarded peers in place and cycle-pins any
// un-forwarded peer regions so no surviving object ever points to a freed
// region — without attempting any failing AllocCopy/TryGrow calls inside STW.
void helix_rescuePinnedCSetRegionsSTW(HelixHeap *heap, uint8_t csetTag,
                                      const uint32_t *regionIds,
                                      uint32_t regionCount) {
    uint8_t pinMask = (csetTag == HELIX_CSET_YOUNG) ? HELIX_CYCLE_PIN_YOUNG
                                                    : HELIX_CYCLE_PIN_OLD_GROUP;
    uint32_t pinnedCount = 0;
    for (uint32_t k = 0; k < regionCount; k++) {
        uint32_t rIdx = regionIds != NULL ? regionIds[k] : k;
        if (heap->csetTable[rIdx] != csetTag)
            continue;
        if (HelixRegion_IsPinnedForDomain(&heap->regions[rIdx], pinMask)) {
            pinnedCount++;
        }
    }
    if (pinnedCount == 0) {
        return;
    }

    // Track which pinned CSet regions have already been scanned so each newly
    // pinned region is visited at most once during fixpoint convergence.
    // Even if every CSet region is pinned, surviving un-forwarded objects in
    // those regions may point to already-forwarded peers whose headers now hold
    // forwarding words; rewriting those slots before clearing csetTable keeps
    // the NoExposedForwardingPointer invariant 100% intact.
    bool *scanned = (bool *)calloc(regionCount, sizeof(bool));
    if (scanned == NULL)
        return;

    bool progress = true;
    while (progress) {
        progress = false;
        for (uint32_t k = 0; k < regionCount; k++) {
            if (scanned[k])
                continue;
            uint32_t rIdx = regionIds != NULL ? regionIds[k] : k;
            if (heap->csetTable[rIdx] != csetTag ||
                !HelixRegion_IsPinnedForDomain(&heap->regions[rIdx], pinMask)) {
                continue;
            }
            scanned[k] = true;
            HelixRegion *r = &heap->regions[rIdx];
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
            size_t gBase = HelixHeap_GranuleIndex(heap, base);
            size_t gTop = HelixHeap_GranuleIndex(heap, top);
            if (csetTag == HELIX_CSET_OLD) {
                // Only visit marked live objects in [base, tams) and
                // allocate-black objects in [tams, top) — never dead objects
                // whose stale fields may reference previously freed regions.
                uintptr_t tams =
                    atomic_load_explicit(&r->tams, memory_order_relaxed);
                if (tams < base)
                    tams = base;
                if (tams > top)
                    tams = top;
                size_t gTams = HelixHeap_GranuleIndex(heap, tams);
                if (rescueScanGranuleRange(heap, &heap->liveBitmap, gBase,
                                           gTams, csetTag)) {
                    progress = true;
                }
                if (rescueScanGranuleRange(heap, &heap->allocBitmap, gTams,
                                           gTop, csetTag)) {
                    progress = true;
                }
            } else {
                HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
                if (rescueScanGranuleRange(heap, &heap->allocBitmap, gBase,
                                           gTop, csetTag)) {
                    progress = true;
                }
            }
        }
    }
    free(scanned);
}

static void forkChildHealSlotVisitor(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                     Object *owner, void *ctx) {
    (void)owner;
    (void)ctx;
    uintptr_t val = atomic_load_explicit(slot, memory_order_relaxed);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
    if (targetR >= committed || heap->csetTable == NULL ||
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[targetR],
                             memory_order_relaxed) == HELIX_CSET_NONE ||
        !HelixHeap_IsValidObjectStart(heap, (const Object *)val)) {
        return;
    }
    Object *resolved = HelixObject_ResolveForwarded((Object *)val);
    if (resolved != (Object *)val) {
        atomic_store_explicit(slot, (uintptr_t)resolved, memory_order_relaxed);
    }
}

void HelixCollector_RecoverAfterForkChild(HelixHeap *heap, bool hadActiveGc,
                                          bool hadAnyCSet) {
    if (!hadActiveGc && !hadAnyCSet)
        return;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    if (hadAnyCSet) {
        // Child is strictly single-threaded: self-heal all live object slots
        // pointing to forwarded objects before scrubbing 0b11 shells.
        for (uint32_t rIdx = 0; rIdx < committed; rIdx++) {
            HelixRegion *r = &heap->regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st != HELIX_REGION_OLD && st != HELIX_REGION_YOUNG &&
                st != HELIX_REGION_YOUNG_SURVIVOR &&
                st != HELIX_REGION_HUMONGOUS_START) {
                continue;
            }
            if (st != HELIX_REGION_HUMONGOUS_START) {
                uint8_t bmState =
                    atomic_load_explicit(&r->bitmapState, memory_order_relaxed);
                if (bmState == HELIX_BM_MATERIALIZING) {
                    // Vanished parent GC worker cannot finish materializing;
                    // child has single-threaded exclusivity to restart cleanly.
                    atomic_store_explicit(&r->bitmapState,
                                          HELIX_BM_ANCHORS_ONLY,
                                          memory_order_relaxed);
                    bmState = HELIX_BM_ANCHORS_ONLY;
                }
                if (bmState != HELIX_BM_FULL) {
                    HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
                }
            }
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
            size_t gCur = HelixHeap_GranuleIndex(heap, base);
            size_t gEnd = HelixHeap_GranuleIndex(heap, top);
            size_t found = 0;
            while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                           &found)) {
                Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
                uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
                if (h != 0 && !HelixObject_IsForwardedWord(h)) {
                    visitObjectPreciseSlotsRange(
                        heap, obj, 0, UINTPTR_MAX, true,
                        HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                        forkChildHealSlotVisitor, NULL);
                }
                gCur = found + 1;
            }
        }
        // Heal remaining root tables referencing forwarded objects before
        // scrubbing 0b11 shells in former CSet regions.
        for (size_t i = 0; i < heap->specialObjectCount; i++) {
            forkChildHealSlotVisitor(
                heap, (_Atomic(uintptr_t) *)&heap->specialObjects[i].obj, NULL,
                NULL);
            heap->specialObjects[i].youngCleanHandle = NULL;
        }
        for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
            void **slots = heap->weakSlotRegions[r].slots;
            size_t count = heap->weakSlotRegions[r].count;
            for (size_t i = 0; i < count; i++) {
                forkChildHealSlotVisitor(heap, (_Atomic(uintptr_t) *)&slots[i],
                                         NULL, NULL);
            }
        }
        HelixMutatorThreads_ForEach(t) {
            for (int i = 0; i < 3; i++) {
                if (t->tlsSlots[i] != NULL) {
                    forkChildHealSlotVisitor(
                        heap, (_Atomic(uintptr_t) *)t->tlsSlots[i], NULL, NULL);
                }
            }
        }
        // Scrub forwarded 0b11 shells in every former CSet region before
        // clearing csetTable entries.
        for (uint32_t rIdx = 0; rIdx < committed; rIdx++) {
            if (heap->csetTable != NULL &&
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_relaxed) != HELIX_CSET_NONE) {
                helix_scrubForwardedShellsInPinnedRegionSTW(heap, rIdx);
            }
        }
    }
}

void helix_scrubForwardedShellsInPinnedRegionSTW(HelixHeap *heap,
                                                 uint32_t rIdx) {
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
        HELIX_BM_FULL) {
        HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
    }
    if (st == HELIX_REGION_YOUNG) {
        uint8_t curAge = atomic_load_explicit(&r->age, memory_order_relaxed);
        if (curAge == 0) {
            atomic_store_explicit(&r->age, 1U, memory_order_relaxed);
        }
        atomic_store_explicit(&r->state, HELIX_REGION_YOUNG_SURVIVOR,
                              memory_order_release);
        HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_YOUNG,
                                           HELIX_REGION_YOUNG_SURVIVOR);
    }
    // Clear allocBitmap bits and zero headers of dead forwarded shells so
    // future cycles never dereference stale forwarding pointers after To-Space
    // regions are reclaimed.
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    size_t gCur = HelixHeap_GranuleIndex(heap, base);
    size_t gEnd = HelixHeap_GranuleIndex(heap, top);
    size_t found = 0;
    while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd, &found)) {
        Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
        uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
        if (HelixObject_IsForwardedWord(h)) {
            HelixBitmap_ClearBitAtomic(&heap->allocBitmap, found);
            atomic_store_explicit((_Atomic(uintptr_t) *)&obj->header, 0,
                                  memory_order_relaxed);
        }
        gCur = found + 1;
    }
}

// Level 2 of the mutator-GC stack boundary: stays live on the stack for the
// entire GC invocation so `&stackTopMark` lies strictly below Level 1's
// prologue-spilled callee-saved registers and strictly above all collector,
// synchronizer, TLAB-retire, and root-scanner frames.
static NOINLINE NO_SANITIZE bool
helixEnterMutatorGcBody(MutatorThread *self, HelixHeap *heap,
                        HelixMutatorGcOp op, bool argBool, uint64_t argU64) {
    volatile word_t stackTopMark = 0;
    stackTopMark = (word_t)&stackTopMark;
    atomic_store_explicit(&self->gcEntryStackTop, (intptr_t)stackTopMark,
                          memory_order_release);
    bool res = false;
    switch (op) {
    case HELIX_GC_OP_YOUNG:
        res = helix_collectYoungImpl(heap, true, argU64);
        break;
    case HELIX_GC_OP_OLD:
        res = helix_collectOldImpl(heap, true, argU64);
        break;
    case HELIX_GC_OP_FULL:
        res = helix_collectFullSTWImpl(heap, true, argBool);
        break;
    case HELIX_GC_OP_FULL_OOM:
        res = helix_collectFullSTWOnOOMImpl(heap, argU64);
        break;
    }
    atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_release);
    return res;
}

// Level 1 of the mutator-GC stack boundary: captures all hardware callee-saved
// registers not spilled by this frame into `self->gcEntryRegisters` while any
// registers spilled by this frame's prologue live strictly above Level 2's
// `stackTopMark`. Clearing `gcEntryRegisters` after Level 2 returns both
// prevents sibling/tail-call optimization and scrubs stale register words.
static NOINLINE bool helixRunAsMutatorGc(HelixHeap *heap, HelixMutatorGcOp op,
                                         bool argBool, uint64_t argU64) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || atomic_load_explicit(&self->gcEntryStackTop,
                                             memory_order_relaxed) != 0) {
        switch (op) {
        case HELIX_GC_OP_YOUNG:
            return helix_collectYoungImpl(heap, self != NULL, argU64);
        case HELIX_GC_OP_OLD:
            return helix_collectOldImpl(heap, self != NULL, argU64);
        case HELIX_GC_OP_FULL:
            return helix_collectFullSTWImpl(heap, self != NULL, argBool);
        case HELIX_GC_OP_FULL_OOM:
            return helix_collectFullSTWOnOOMImpl(heap, argU64);
        }
        return false;
    }
    SpillCalleeSavedRegisters();
    RegistersCapture(self->gcEntryRegisters);
    bool res = helixEnterMutatorGcBody(self, heap, op, argBool, argU64);
    memset(&self->gcEntryRegisters, 0, sizeof(self->gcEntryRegisters));
    return res;
}

bool HelixCollector_CollectYoungIfNoFull(HelixHeap *heap, bool callerIsMutator,
                                         uint64_t expectedFullGcCount) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_YOUNG, false,
                                   expectedFullGcCount);
    }
    return helix_collectYoungImpl(heap, false, expectedFullGcCount);
}

bool HelixCollector_CollectYoung(HelixHeap *heap, bool callerIsMutator) {
    uint64_t seenFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    return HelixCollector_CollectYoungIfNoFull(heap, callerIsMutator, seenFull);
}

bool HelixCollector_CollectOldIfNoFull(HelixHeap *heap, bool callerIsMutator,
                                       uint64_t expectedFullGcCount) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_OLD, false,
                                   expectedFullGcCount);
    }
    return helix_collectOldImpl(heap, false, expectedFullGcCount);
}

bool HelixCollector_CollectOld(HelixHeap *heap, bool callerIsMutator) {
    uint64_t seenFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    return HelixCollector_CollectOldIfNoFull(heap, callerIsMutator, seenFull);
}

// =============================================================================
// Fallback Stop-The-World Full GC (uses all available CPU cores)
// =============================================================================
static void fullUpdateSlotVisitor(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                  Object *owner, void *rawCtx) {
    (void)owner;
    (void)rawCtx;
    uintptr_t val = atomic_load_explicit(slot, memory_order_relaxed);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
    if (HelixObject_IsForwardedWord(h)) {
        Object *fwd = HelixObject_ForwardedAddr(h);
        atomic_store_explicit(slot, (uintptr_t)fwd, memory_order_relaxed);
    }
}

static void markExactFullPinCallback(HelixHeap *heap, Object *obj,
                                     void *userCtx) {
    (void)userCtx;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return;
    }
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= HelixHeap_CommittedRegions(heap)) {
        return;
    }
    HelixRegionState st = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rIdx].state, memory_order_relaxed);
    if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR &&
        st != HELIX_REGION_OLD) {
        return;
    }
    size_t g = HelixHeap_GranuleIndex(heap, addr);
    HelixBitmap_SetExclusiveRelaxed(&heap->scannedBitmap, g);
}

static inline bool rttiHasConservativeFields(const Rtti *rtti) {
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        return Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE;
    }
    if (UNLIKELY(Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
        return true;
    }
    int32_t *offsets = rtti->refFieldOffsets;
    int i = 0;
    while (offsets[i] != LAST_FIELD_OFFSET) {
        i++;
    }
    return offsets[i + 1] != LAST_FIELD_OFFSET;
}

// Reuses `heap->scannedBitmap` (idle after HELIX_TASK_FULL_MARK completes) as
// an exact per-object conservative-pin bitmap so Full STW can safely evacuate
// unpinned live objects out of conservatively cycle-pinned regions while
// keeping every root/stack/waiting-stack/ObjectTracer/BlobArray/raw-Ptr target
// strictly in place. Scans `allocBitmap` live objects across ALL committed
// regions (including newly compacted To-Space copies whose `liveBitmap` bits
// are not set, where `addr >= tams`) plus `specialObjects` as defense in depth.
static void markExactConservativePinnedObjectsSTW(HelixHeap *heap) {
    uint32_t committedNow = HelixHeap_CommittedRegions(heap);
    size_t committedGranules =
        (size_t)committedNow *
        (heap->regionSize >> HELIX_ALLOC_ALIGNMENT_SHIFT);
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0, committedGranules);

    // 1. OS thread stacks, registers, waiting coroutine stacks, static roots.
    HelixRoots_ScanAll(heap, /*pinRegions=*/false, HELIX_ROOT_FILTER_ALL, -1,
                       markExactFullPinCallback, NULL);

    // 2. Live conservative heap objects (ObjectTracer SuspendedStacks,
    //    BlobArrays, and objects with raw Ptr fields in refFieldOffsets),
    //    covering both unmoved marked objects and To-Space copies moved during
    //    normal unpinned compaction (`addr >= tams` -> live without
    //    liveBitmap).
    for (uint32_t i = 0; i < committedNow; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
        if (st == HELIX_REGION_HUMONGOUS_START) {
            size_t g = HelixHeap_GranuleIndex(heap, base);
            if (HelixBitmap_Test(&heap->liveBitmap, g)) {
                Object *obj = (Object *)base;
                uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
                if (h != 0U && !HelixObject_IsForwardedWord(h) &&
                    rttiHasConservativeFields(HelixObject_RttiFromHeader(h))) {
                    helix_scanObjectConservativeFields(
                        heap, obj, /*pinRegions=*/false,
                        /*allowObjectTracer=*/true, /*skipAboveTams=*/false,
                        HELIX_ROOT_FILTER_ALL, -1, markExactFullPinCallback,
                        NULL);
                }
            }
            continue;
        }
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        size_t gCur = HelixHeap_GranuleIndex(heap, base);
        size_t gEnd = HelixHeap_GranuleIndex(heap, top);
        size_t found = 0;
        while (
            HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd, &found)) {
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            if (h != 0U && !HelixObject_IsForwardedWord(h) &&
                HelixCollector_IsObjectLiveAfterOldMark(heap, obj) &&
                rttiHasConservativeFields(HelixObject_RttiFromHeader(h))) {
                helix_scanObjectConservativeFields(
                    heap, obj, /*pinRegions=*/false,
                    /*allowObjectTracer=*/true, /*skipAboveTams=*/false,
                    HELIX_ROOT_FILTER_ALL, -1, markExactFullPinCallback, NULL);
            }
            gCur = found + 1U;
        }
    }

    // 3. Defense-in-depth over specialObjects (resolving any forwarding from
    //    normal unpinned compaction).
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        Object *raw = heap->specialObjects[i].obj;
        if (raw == NULL || !HelixHeap_ContainsPtr(heap, raw)) {
            continue;
        }
        Object *obj = HelixObject_ResolveForwarded(raw);
        if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
            continue;
        }
        if (HelixCollector_IsObjectLiveAfterOldMark(heap, obj) &&
            !helixIsResumedObjectTracerOwner(obj)) {
            helix_scanObjectConservativeFields(
                heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/true,
                /*skipAboveTams=*/false, HELIX_ROOT_FILTER_ALL, -1,
                markExactFullPinCallback, NULL);
        }
    }
}

// Sweep dead objects from surviving pinned or sparse pre-compaction regions
// during Full STW when freeRegionCount is low (e.g. conservative virtual-thread
// stack pinning on tight 4-16 MB heaps): clears dead allocBitmap bits, zeroes
// dead intervals, trims r->top, converts eligible swept regions to YOUNG
// (HELIX_BM_ANCHORS_ONLY), and publishes 512B-aligned zeroed gaps into
// heap->recycledGaps so mutators reclaim >90% of dead space without OOM.
// Bounded by BOTH `sweepBudgetBytes` (zeroing bytes) and `maxSweepRegions`
// (scanned/converted region count) per Full STW cycle to prevent O(heap) STW
// pauses on multi-GB heaps.
static uint32_t sweepAndRecyclePinnedRegionsSTW(HelixHeap *heap,
                                                uint32_t committed,
                                                size_t sweepBudgetBytes,
                                                uint32_t maxSweepRegions,
                                                uint32_t *outFreed) {
    uint32_t gapsPushed = 0U;
    uint32_t sweptRegions = 0U;
    size_t sweptZeroBytes = 0U;
    size_t minGap = heap->tlabMinRefillSize;
    for (uint32_t i = 0; i < committed; i++) {
        if (sweptZeroBytes >= sweepBudgetBytes ||
            sweptRegions >= maxSweepRegions) {
            break;
        }
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR &&
            st != HELIX_REGION_OLD) {
            continue;
        }
        uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
        uintptr_t regionEnd = base + heap->regionSize;
        uintptr_t oldTop = atomic_load_explicit(&r->top, memory_order_relaxed);
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        // Strictly restrict sweep to pre-compaction marked regions (tams ==
        // oldTop > base) so freshly populated compactPlab To-Space regions
        // (tams == base < top, allocate-black) are never touched.
        if (oldTop <= base || tams != oldTop) {
            continue;
        }
        bool isPinned = HelixRegion_IsPinned(r);
        size_t estLive =
            atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
        // Never touch dense unpinned regions (> 50% live; normal compaction
        // handles unpinned sparse regions while dense unpinned regions stay
        // intact) and never demote dense pinned OLD regions (> 75% live) to
        // YOUNG just to harvest a small tail sliver.
        if (!isPinned && estLive > heap->regionSize / 2U) {
            continue;
        }
        if (st == HELIX_REGION_OLD && estLive > (heap->regionSize * 3U) / 4U) {
            continue;
        }
        size_t used = (size_t)(oldTop - base);
        if (estLive > 0U && used <= estLive + minGap &&
            (size_t)(regionEnd - oldTop) < minGap) {
            continue;
        }
        uintptr_t oldDirtyEst =
            atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
        uintptr_t zeroEndEst = oldTop > oldDirtyEst ? oldTop : oldDirtyEst;
        if (zeroEndEst > regionEnd) {
            zeroEndEst = regionEnd;
        }
        size_t estZeroWork =
            zeroEndEst > base ? (size_t)(zeroEndEst - base) : 0U;
        if (estZeroWork > estLive) {
            estZeroWork -= estLive;
        } else {
            estZeroWork = 0U;
        }
        if (sweptZeroBytes > 0U &&
            sweptZeroBytes + estZeroWork > sweepBudgetBytes) {
            continue;
        }
        sweptRegions++;

        // Intersect allocBitmap with liveBitmap: clears both dead unmarked
        // objects and leaves already-scrubbed forwarded shells cleared.
        size_t gStart = HelixHeap_GranuleIndex(heap, base);
        size_t gEnd = HelixHeap_GranuleIndex(heap, oldTop);
        size_t wStart = gStart >> 6;
        size_t wEnd = (gEnd + 63U) >> 6;
        for (size_t w = wStart; w < wEnd; w++) {
            uint64_t a = atomic_load_explicit(&heap->allocBitmap.words[w],
                                              memory_order_relaxed);
            uint64_t l = atomic_load_explicit(&heap->liveBitmap.words[w],
                                              memory_order_relaxed);
            uint64_t kept = a & l;
            if (kept != a) {
                atomic_store_explicit(&heap->allocBitmap.words[w], kept,
                                      memory_order_relaxed);
            }
        }

        // First scan surviving objects: zero dead gaps and count reclaimable
        // aligned space.
        uintptr_t prevEnd = base;
        size_t survivingBytes = 0U;
        size_t reclaimableBytes = 0U;
        size_t gCur = gStart;
        size_t found = 0U;
        while (
            HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd, &found)) {
            uintptr_t objAddr = HelixHeap_AddrForGranule(heap, found);
            Object *obj = (Object *)objAddr;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
                HelixBitmap_ClearBitAtomic(&heap->allocBitmap, found);
                gCur = found + 1U;
                continue;
            }
            if (objAddr > prevEnd) {
                size_t holeLen = (size_t)(objAddr - prevEnd);
                memset((void *)prevEnd, 0, holeLen);
                sweptZeroBytes += holeLen;
                // Reusing previously occupied addresses inside ANCHORS_ONLY
                // regions requires `hasRecycledRegions == true` so
                // helix_evacuateObjectImpl verifies slice object starts even on
                // a tight first Full STW where zero whole regions were freed.
                atomic_store_explicit(&heap->hasRecycledRegions, true,
                                      memory_order_release);
                uintptr_t gLo =
                    Helix_AlignUp(prevEnd, HELIX_ALLOC_BITMAP_WORD_BYTES);
                uintptr_t gHi =
                    objAddr & ~(uintptr_t)(HELIX_ALLOC_BITMAP_WORD_BYTES - 1U);
                if (gHi > gLo && (size_t)(gHi - gLo) >= minGap) {
                    reclaimableBytes += (size_t)(gHi - gLo);
                }
            }
            size_t sz = Helix_AlignUp(HelixObject_SizeFromHeader(obj, h),
                                      HELIX_ALLOC_ALIGNMENT);
            survivingBytes += sz;
            prevEnd = objAddr + sz;
            if (prevEnd > oldTop) {
                prevEnd = oldTop;
            }
            gCur = found + 1U;
        }

        // If every object in this region died or was evacuated and no permanent
        // pins remain, reclaim the entire region immediately.
        if (survivingBytes == 0U &&
            atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) ==
                0U) {
            HelixRegion_SetCyclePinned(r, false);
            HelixHeap_FreeRegion(heap, i);
            if (outFreed != NULL) {
                (*outFreed)++;
            }
            continue;
        }

        uintptr_t oldDirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
        uintptr_t zeroUntil = oldTop > oldDirty ? oldTop : oldDirty;
        if (zeroUntil > regionEnd) {
            zeroUntil = regionEnd;
        }
        if (zeroUntil > prevEnd) {
            size_t tailZeroLen = (size_t)(zeroUntil - prevEnd);
            memset((void *)prevEnd, 0, tailZeroLen);
            sweptZeroBytes += tailZeroLen;
            atomic_store_explicit(&heap->hasRecycledRegions, true,
                                  memory_order_release);
        }

        uintptr_t tailStart =
            Helix_AlignUp(prevEnd, HELIX_ALLOC_BITMAP_WORD_BYTES);
        if (tailStart > regionEnd) {
            tailStart = regionEnd;
        }
        size_t tailGap =
            regionEnd > tailStart ? (size_t)(regionEnd - tailStart) : 0U;
        if (tailGap >= minGap) {
            reclaimableBytes += tailGap;
        }

        atomic_store_explicit(&r->liveBytes, survivingBytes,
                              memory_order_relaxed);
        atomic_store_explicit(&r->top, tailStart, memory_order_release);
        atomic_store_explicit(&r->dirtyLimit, tailStart, memory_order_release);

        if (reclaimableBytes < minGap) {
            continue;
        }

        // Convert swept region to YOUNG (HELIX_BM_ANCHORS_ONLY) so recycled
        // TLAB slices obey Initializing Store Elision, while existing surviving
        // pinned objects retain their exact allocBitmap start bits and
        // Full STW below dirties all active Old cards pointing into Young.
        uint32_t expectedPin = i;
        atomic_compare_exchange_strong_explicit(
            &heap->activePinnedRegionId, &expectedPin, UINT32_MAX,
            memory_order_acq_rel, memory_order_relaxed);
        if (st != HELIX_REGION_YOUNG) {
            HelixHeap_AccountRegionStateChange(heap, st, HELIX_REGION_YOUNG);
            atomic_store_explicit(&r->state, HELIX_REGION_YOUNG,
                                  memory_order_release);
        }
        atomic_store_explicit(&r->age, 0U, memory_order_relaxed);
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        atomic_store_explicit(&r->tams, base, memory_order_release);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_ANCHORS_ONLY,
                              memory_order_release);
        atomic_store_explicit(&heap->hasRecycledRegions, true,
                              memory_order_release);

        // Publish all 512B-aligned interior gaps + trailing tail gap.
        prevEnd = base;
        gCur = gStart;
        size_t gTailEnd = HelixHeap_GranuleIndex(heap, tailStart);
        while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gTailEnd,
                                       &found)) {
            uintptr_t objAddr = HelixHeap_AddrForGranule(heap, found);
            Object *obj = (Object *)objAddr;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            if (objAddr > prevEnd) {
                uintptr_t gLo =
                    Helix_AlignUp(prevEnd, HELIX_ALLOC_BITMAP_WORD_BYTES);
                uintptr_t gHi =
                    objAddr & ~(uintptr_t)(HELIX_ALLOC_BITMAP_WORD_BYTES - 1U);
                if (gHi > gLo && (size_t)(gHi - gLo) >= minGap) {
                    if (HelixHeap_PushRecycledGapSTW(heap, i, gLo, gHi)) {
                        gapsPushed++;
                    }
                }
            }
            size_t sz = Helix_AlignUp(HelixObject_SizeFromHeader(obj, h),
                                      HELIX_ALLOC_ALIGNMENT);
            prevEnd = objAddr + sz;
            gCur = found + 1U;
        }
        if (tailGap >= minGap) {
            if (HelixHeap_PushRecycledGapSTW(heap, i, tailStart, regionEnd)) {
                gapsPushed++;
            }
        }
    }
    return gapsPushed;
}

static bool collectFullSTWLocked(HelixHeap *heap, bool callerIsMutator,
                                 bool clearSoftRefs) {
    // Map liveBitmap/oldDeltaCards and spawn full-core chasing workers BEFORE
    // acquiring STW so first-time mmap/pthread_create never inflate STW pauses.
    HelixHeap_EnsureOldMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, /*useChasingThreads=*/true);

    // Block new Young GCs and wait for any in-flight concurrent Young GC to
    // complete.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerIsMutator);

    uint64_t startNs = Time_current_nanos();
    atomic_store_explicit(&heap->clearSoftReferences, clearSoftRefs,
                          memory_order_release);

    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_FULL_STW,
                          memory_order_release);
    MemoryPools_beforeCollection();
    GCHooks_markStarted();

    HelixMutatorThreads_ForEach(t) {
        HelixMutatorThread_RetireBuffers(t);
        HelixBarrier_FlushMutatorSatb(heap, t);
    }
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixHeap_ClearRecycledGaps(heap);

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    size_t committedCards = HelixHeap_CommittedCards(heap);
    size_t committedGranules = HelixHeap_CommittedGranules(heap);
    size_t committedSpans = HelixHeap_CommittedSpans(heap);

    HelixBitmap_ClearAlignedRange(&heap->liveBitmap, 0, committedGranules);
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0, committedGranules);
    memset((void *)heap->spanQueueState, 0,
           committedSpans * sizeof(*heap->spanQueueState));
    HelixWorkQueue_Clear(&heap->oldMarkQueue);
    HelixWorkQueue_Clear(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Clear(&heap->oldMarkRawYoungRoots);
    HelixSpanQueue_Clear(&heap->oldSpanQueue);
    HelixWorkQueue_Clear(&heap->satbQueue);
    HelixWorkQueue_Clear(&heap->oldWeakRefQueue);
    HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);
    memset(heap->cardTable, 0, committedCards);
    memset(heap->oldDeltaCards, 0, committedCards);
    memset(heap->oldGroupDeltaSnap, 0, committedCards);
    memset(heap->oldGroupDrainCards, 0, committedCards);
    memset(heap->oldGroupCardSnapshot, 0, committedCards);
    for (uint32_t g = 0; g < HELIX_MAX_GROUPS; g++) {
        atomic_store_explicit(&heap->lastOldGroupDeltaScans[g], 0ULL,
                              memory_order_relaxed);
    }
    atomic_store_explicit(&heap->lastOldGroupDemotedEdges, 0ULL,
                          memory_order_relaxed);

    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
            HELIX_BM_FULL) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, i);
        }
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        atomic_store_explicit(&r->tams, top, memory_order_relaxed);
        atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
        HelixRegion_SetCyclePinned(r, false);
        heap->csetTable[i] = HELIX_CSET_NONE;
    }
    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_store_explicit(&heap->oldGroupEvacActive, false,
                          memory_order_release);
    atomic_store_explicit(&heap->oldPhase4Preemptible, false,
                          memory_order_release);
    atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_release);

    // Reset all cached Young-clean VT handles before Full STW: Full STW
    // pin-aware sweep may convert surviving pinned Old regions with recycled
    // gaps back to HELIX_REGION_YOUNG, so every suspended VT must re-verify on
    // the next Young GC.
    mutex_lock(&heap->specialObjectsLock);
    HelixHeap_ResetSpecialYoungCleanHandlesLocked(heap);
    mutex_unlock(&heap->specialObjectsLock);

    // Parallel full mark using all available CPU cores (Chasing thread count).
    // Do NOT pre-scan specialObjects before marking: HELIX_TASK_FULL_MARK runs
    // ObjectTracer & conservative BlobArray/raw-pointer scanning ONLY on live
    // reachable objects with pinConservative=true, so dead virtual threads are
    // reclaimable by delimcc_oneshot.c while live VT stack targets stay pinned.
    HelixRoots_ScanOldMarkRootsSTW(heap, /*pinRegions=*/true,
                                   HELIX_ROOT_FILTER_ALL,
                                   /*useChasingThreads=*/true);

    HelixHeap_RunParallelTask(heap, HELIX_TASK_FULL_MARK, 1,
                              /*useChasingThreads=*/true);

    helix_workerOldWeakProc(heap);
    helix_processOldWeakSlotsAndSpecialsSTW(heap);
    GCHooks_markCompleted();

    // Reclaim dead humongous & completely empty regions immediately.
    uint32_t reclaimed = 0;
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            st == HELIX_REGION_HUMONGOUS_CONT)
            continue;
        helix_recomputeRegionPermanentPinsSTW(heap, r);
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            if (!HelixBitmap_Test(&heap->liveBitmap,
                                  HelixHeap_GranuleIndex(heap, base))) {
                HelixHeap_FreeHumongous(heap, i);
                reclaimed++;
            }
        } else if (st == HELIX_REGION_YOUNG ||
                   st == HELIX_REGION_YOUNG_SURVIVOR ||
                   st == HELIX_REGION_OLD) {
            if (!HelixRegion_IsPinned(r) &&
                atomic_load_explicit(&r->liveBytes, memory_order_relaxed) ==
                    0) {
                HelixHeap_FreeRegion(heap, i);
                reclaimed++;
            }
        }
    }

    // Compact remaining sparse unpinned regions if free regions or remaining
    // To-Space copy capacity exist. Clear shared allocation/copy regions FIRST
    // so compactPlab never copies into an existing sparse Old region (with
    // liveBytes > 0) that a later iteration of this loop would mark CSet!
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeOldCopyPool);
    HelixActivePool_ResetSlots(&heap->activeSurvivorCopyPool);
    HelixHeap_ResetSurvivorAgeSlots(heap);
    {
        uint32_t pinId = atomic_load_explicit(&heap->activePinnedRegionId,
                                              memory_order_relaxed);
        if (pinId != UINT32_MAX &&
            (pinId >= committed ||
             atomic_load_explicit(&heap->regions[pinId].permanentPinCount,
                                  memory_order_relaxed) == 0U)) {
            atomic_store_explicit(&heap->activePinnedRegionId, UINT32_MAX,
                                  memory_order_release);
        }
    }
    HelixAllocBuffer compactPlab = {0, 0, 0, UINT32_MAX, 0};
    uint32_t compacted = 0;
    // Two-pass sparsest-first compaction: pack <=33%-live regions first so even
    // a single free To-Space region consolidates many sparse regions instead of
    // breaking immediately once freeRegionCount hits 0 while compactPlab /
    // activeOldCopyRegionId still hold most of a region of free space.
    size_t maxLiveLimits[2] = {heap->regionSize / 3U,
                               (size_t)(heap->regionSize * 0.85)};
    for (int pass = 0; pass < 2; pass++) {
        size_t passLimit = maxLiveLimits[pass];
        for (uint32_t i = 0; i < committed; i++) {
            if (heap->csetTable[i] == HELIX_CSET_OLD) {
                continue;
            }
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if ((st != HELIX_REGION_YOUNG &&
                 st != HELIX_REGION_YOUNG_SURVIVOR && st != HELIX_REGION_OLD) ||
                HelixRegion_IsPinned(r)) {
                continue;
            }
            size_t live =
                atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
            if (live == 0 || live > passLimit) {
                continue;
            }
            // Compute actual available To-Space bytes across compactPlab,
            // activeOldCopyRegionId, and remaining free regions.
            uint32_t freeNow = atomic_load_explicit(&heap->freeRegionCount,
                                                    memory_order_relaxed);
            size_t plabRem =
                compactPlab.limit > compactPlab.cursor
                    ? (size_t)(compactPlab.limit - compactPlab.cursor)
                    : 0U;
            size_t copyRem = HelixActivePool_TotalRemainingBytes(
                heap, &heap->activeOldCopyPool);
            size_t availBytes =
                plabRem + copyRem + (size_t)freeNow * heap->regionSize;
            if (availBytes < live) {
                continue;
            }
            heap->csetTable[i] = HELIX_CSET_OLD;
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
            size_t gCur = HelixHeap_GranuleIndex(heap, base);
            size_t gEnd = HelixHeap_GranuleIndex(heap, top);
            size_t found = 0;
            while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gEnd,
                                           &found)) {
                Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
                HelixCollector_EvacuateObject(heap, obj, NULL, &compactPlab);
                gCur = found + 1;
            }
        }
    }

    // Pin-Aware Partial Evacuation: when freeRegionCount remains scarce after
    // normal unpinned compaction (e.g. tight 4-16 MB heaps with hundreds of
    // conservatively stack-pinned suspended virtual threads), identify exact
    // conservatively-referenced object granules in `scannedBitmap` and evacuate
    // unpinned live objects out of pinned regions so dead space & tails can be
    // swept cleanly below.
    uint32_t minFreeTarget = committed / 4U;
    if (minFreeTarget < 4U) {
        minFreeTarget = 4U;
    }
    uint32_t freeAfterUnpinned =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    if (freeAfterUnpinned < minFreeTarget) {
        bool hasPinnedSparse = false;
        for (uint32_t i = 0; i < committed; i++) {
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if ((st == HELIX_REGION_YOUNG ||
                 st == HELIX_REGION_YOUNG_SURVIVOR || st == HELIX_REGION_OLD) &&
                HelixRegion_IsPinned(r) &&
                atomic_load_explicit(&r->liveBytes, memory_order_relaxed) >
                    0U) {
                hasPinnedSparse = true;
                break;
            }
        }
        if (hasPinnedSparse) {
            markExactConservativePinnedObjectsSTW(heap);
            for (uint32_t i = 0; i < committed; i++) {
                if (heap->csetTable[i] == HELIX_CSET_OLD) {
                    continue;
                }
                HelixRegion *r = &heap->regions[i];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if ((st != HELIX_REGION_YOUNG &&
                     st != HELIX_REGION_YOUNG_SURVIVOR &&
                     st != HELIX_REGION_OLD) ||
                    !HelixRegion_IsPinned(r)) {
                    continue;
                }
                size_t live =
                    atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
                if (live == 0U) {
                    continue;
                }
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                size_t gCur = HelixHeap_GranuleIndex(heap, base);
                size_t gEnd = HelixHeap_GranuleIndex(heap, top);
                size_t found = 0U;
                size_t evacuatedBytes = 0U;
                while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gEnd,
                                               &found)) {
                    if (!HelixBitmap_Test(&heap->pinBitmap, found) &&
                        !HelixBitmap_Test(&heap->scannedBitmap, found)) {
                        Object *obj =
                            (Object *)HelixHeap_AddrForGranule(heap, found);
                        uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
                        if (h != 0U && !HelixObject_IsForwardedWord(h) &&
                            !HelixObject_IsIntrinsicPinned(
                                HelixObject_RttiFromHeader(h))) {
                            size_t sz = HelixObject_SizeFromHeader(obj, h);
                            uint32_t freeNow = atomic_load_explicit(
                                &heap->freeRegionCount, memory_order_relaxed);
                            size_t plabRem =
                                compactPlab.limit > compactPlab.cursor
                                    ? (size_t)(compactPlab.limit -
                                               compactPlab.cursor)
                                    : 0U;
                            size_t copyRem =
                                HelixActivePool_TotalRemainingBytes(
                                    heap, &heap->activeOldCopyPool);
                            size_t availBytes =
                                plabRem + copyRem +
                                (size_t)freeNow * heap->regionSize;
                            if (availBytes < sz) {
                                break;
                            }
                            heap->csetTable[i] = HELIX_CSET_OLD;
                            Object *evac = HelixCollector_EvacuateObject(
                                heap, obj, NULL, &compactPlab);
                            if (evac != obj) {
                                evacuatedBytes +=
                                    Helix_AlignUp(sz, HELIX_ALLOC_ALIGNMENT);
                            }
                        }
                    }
                    gCur = found + 1U;
                }
                if (evacuatedBytes > 0U) {
                    size_t newLive =
                        live > evacuatedBytes ? (live - evacuatedBytes) : 0U;
                    atomic_store_explicit(&r->liveBytes, newLive,
                                          memory_order_relaxed);
                }
            }
        }
    }
    HelixHeap_RetirePlab(heap, &compactPlab);

    // Fix all precise references in every surviving region (including any
    // emergency-pinned CSet region) and weak slots.
    uint32_t committedPostCompact = HelixHeap_CommittedRegions(heap);
    for (uint32_t i = 0; i < committedPostCompact; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            (heap->csetTable[i] == HELIX_CSET_OLD && !HelixRegion_IsPinned(r)))
            continue;
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            visitObjectPreciseSlots(heap, (Object *)base, true,
                                    fullUpdateSlotVisitor, NULL);
        } else if (st != HELIX_REGION_HUMONGOUS_CONT) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
            size_t gCur = HelixHeap_GranuleIndex(heap, base);
            size_t gEnd = HelixHeap_GranuleIndex(heap, top);
            size_t found = 0;
            while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                           &found)) {
                Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
                // Only scan live non-forwarded objects or newly evacuated
                // copies (above tams); skip forwarded shells inside partially
                // evacuated pinned regions.
                if (HelixCollector_IsObjectLiveAfterOldMark(heap, obj) &&
                    !HelixObject_IsForwardedWord(
                        HelixObject_LoadHeaderRelaxed(obj))) {
                    visitObjectPreciseSlots(heap, obj, true,
                                            fullUpdateSlotVisitor, NULL);
                    // Also fix Weak/Soft/Phantom referents.
                    if (HelixObject_SafeReferenceKind(obj) != 0) {
                        fullUpdateSlotVisitor(
                            heap, HelixObject_ReferentSlot(obj), obj, NULL);
                    }
                }
                gCur = found + 1;
            }
        }
    }
    helix_updateWeakRefsAfterGroupEvacSTW(heap);
    helix_updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_OLD, false);

    bool dbgFull = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG);
    uint32_t dbgFree = 0, dbgYoung = 0, dbgOld = 0, dbgHum = 0, dbgPinCyc = 0,
             dbgPinPerm = 0, dbgOther = 0;
    size_t dbgLiveBytes = 0;

    // Free all compacted regions and scrub forwarded shells in pinned regions.
    for (uint32_t i = 0; i < committedPostCompact; i++) {
        if (heap->csetTable[i] == HELIX_CSET_OLD) {
            heap->csetTable[i] = HELIX_CSET_NONE;
            if (!HelixRegion_IsPinned(&heap->regions[i])) {
                HelixHeap_FreeRegion(heap, i);
                compacted++;
            } else {
                helix_scrubForwardedShellsInPinnedRegionSTW(heap, i);
            }
        }
    }

    // When freeRegionCount is still low after compaction (pin-fragmented tight
    // heap), sweep dead space inside surviving pinned/sparse regions, trim
    // r->top, and publish 512B-aligned zeroed gaps into heap->recycledGaps so
    // mutators can keep allocating without OOM. Bound per-STW zeroing to
    // `max(clamp(minFreeTarget * regionSize, 16 MB, 64 MB), regionSize)` and
    // cap total swept regions to `max(sweepBudget / regionSize, 1)` so multi-GB
    // heaps never incur O(heap) STW pauses even on tail-only zero-memset scans.
    uint32_t recycledGapsAdded = 0U;
    if (atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed) <
        minFreeTarget) {
        size_t sweepBudget = (size_t)minFreeTarget * heap->regionSize;
        if (sweepBudget < (size_t)16U * 1024U * 1024U) {
            sweepBudget = (size_t)16U * 1024U * 1024U;
        }
        if (sweepBudget > (size_t)64U * 1024U * 1024U) {
            sweepBudget = (size_t)64U * 1024U * 1024U;
        }
        if (sweepBudget < heap->regionSize) {
            sweepBudget = heap->regionSize;
        }
        uint32_t maxSweepRegions = (uint32_t)(sweepBudget / heap->regionSize);
        if (maxSweepRegions < 1U) {
            maxSweepRegions = 1U;
        }
        recycledGapsAdded = sweepAndRecyclePinnedRegionsSTW(
            heap, committed, sweepBudget, maxSweepRegions, &reclaimed);
    }

    // Collect post-sweep debug telemetry and clear cycle pins.
    for (uint32_t i = 0; i < committedPostCompact; i++) {
        if (UNLIKELY(dbgFull)) {
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st == HELIX_REGION_FREE) {
                dbgFree++;
            } else if (st == HELIX_REGION_YOUNG ||
                       st == HELIX_REGION_YOUNG_SURVIVOR) {
                dbgYoung++;
            } else if (st == HELIX_REGION_OLD) {
                dbgOld++;
            } else if (st == HELIX_REGION_HUMONGOUS_START ||
                       st == HELIX_REGION_HUMONGOUS_CONT) {
                dbgHum++;
            } else {
                dbgOther++;
            }
            if (!HelixRegion_IsInactiveState(st)) {
                if (atomic_load_explicit(&r->cyclePinned,
                                         memory_order_relaxed) != 0)
                    dbgPinCyc++;
                if (atomic_load_explicit(&r->permanentPinCount,
                                         memory_order_relaxed) > 0)
                    dbgPinPerm++;
                dbgLiveBytes +=
                    atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
            }
        }
        HelixRegion_SetCyclePinned(&heap->regions[i], false);
    }

    // Dirty cards for any surviving pinned Young regions remain safe because
    // full GC cleared cardTable; re-dirty Old active prefixes (and Humongous
    // spans) conservatively only if any Young region survived in place.
    // Never dirty unallocated region tails above r->top so active-prefix Young
    // card sweeps preserve the all-zero cardSnapshot invariant.
    if (atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) >
        0) {
        for (uint32_t i = 0; i < committedPostCompact; i++) {
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st == HELIX_REGION_OLD) {
                size_t usedBytes =
                    HelixRegion_UsedBytes(r, heap->heapBase, heap->regionShift);
                size_t usedCards =
                    (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
                if (usedCards > 0) {
                    uintptr_t base =
                        HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                    size_t startC = HelixHeap_CardIndex(heap, base);
                    memset(&heap->cardTable[startC], 1, usedCards);
                }
            } else if (st == HELIX_REGION_HUMONGOUS_START ||
                       st == HELIX_REGION_HUMONGOUS_CONT) {
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                size_t startC = HelixHeap_CardIndex(heap, base);
                size_t cardsPerR = heap->regionSize >> HELIX_CARD_SHIFT;
                memset(&heap->cardTable[startC], 1, cardsPerR);
            }
        }
    }

    atomic_store_explicit(&heap->clearSoftReferences, false,
                          memory_order_release);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_IDLE, memory_order_release);
    atomic_fetch_add_explicit(&heap->fullGcCount, 1, memory_order_release);
    HelixHeap_TryShrinkTail(heap);
    helix_updateOldTriggerAfterMajorGC(heap);

    uint64_t endNs = Time_current_nanos();
    HelixHeap_RefillEmergencyReserve(heap);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(startNs, endNs);

    // Clear stale pre-Full-STW async GC requests before releasing STW so
    // background coordinators never immediately wake up and wipe freshly swept
    // recycledGaps (or run redundant Young/Old cycles) right after Full STW.
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_release);
    atomic_store_explicit(&heap->bgRequestOld, false, memory_order_release);

    HelixSynchronizer_Release(callerIsMutator);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    mutex_unlock(&heap->gcCycleLock);
    HelixHeap_DecayFreeRegionsMode(heap, true);
    HelixHeap_NotifyGcProgress(heap);

    HelixCollector_InvokePendingWeakRefCallback(heap, callerIsMutator);

    GC_LOG_DEBUG(
        "Helix Full STW GC #%llu: emptyReclaimed=%u compacted=%u gaps=%u "
        "in %.2fms (free=%u y=%u o=%u h=%u oth=%u pinCyc=%u pinPerm=%u "
        "live=%.2fMB)",
        (unsigned long long)atomic_load(&heap->fullGcCount), reclaimed,
        compacted, recycledGapsAdded, (double)(endNs - startNs) / 1e6, dbgFree,
        dbgYoung, dbgOld, dbgHum, dbgOther, dbgPinCyc, dbgPinPerm,
        (double)dbgLiveBytes / (1024.0 * 1024.0));
    return true;
}

bool helix_collectFullSTWImpl(HelixHeap *heap, bool callerIsMutator,
                              bool clearSoftRefs) {
    helix_acquireGcCycleLock(heap, callerIsMutator);
    return collectFullSTWLocked(heap, callerIsMutator, clearSoftRefs);
}

bool HelixCollector_CollectFullSTW(HelixHeap *heap, bool callerIsMutator,
                                   bool clearSoftRefs) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_FULL, clearSoftRefs, 0ULL);
    }
    return helix_collectFullSTWImpl(heap, false, clearSoftRefs);
}

bool helix_collectFullSTWOnOOMImpl(HelixHeap *heap,
                                   uint64_t expectedFullGcCount) {
    helix_acquireGcCycleLock(heap, true);
    if (atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
            expectedFullGcCount &&
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire) >
            HelixHeap_MinFreeReserveRegions(heap)) {
        mutex_unlock(&heap->gcCycleLock);
        return false;
    }
    return collectFullSTWLocked(heap, true, true);
}

bool HelixCollector_CollectFullSTWOnOOM(HelixHeap *heap,
                                        uint64_t expectedFullGcCount) {
    return helixRunAsMutatorGc(heap, HELIX_GC_OP_FULL_OOM, true,
                               expectedFullGcCount);
}

// =============================================================================
// Worker Dispatch & Triggers
// =============================================================================
void HelixCollector_ExecuteWorkerTask(HelixHeap *heap, int workerId,
                                      HelixWorkerTask task) {
    switch (task) {
    case HELIX_TASK_YOUNG_EVAC:
        helix_workerYoungEvac(heap, workerId);
        break;
    case HELIX_TASK_OLD_MARK:
        helix_workerOldMark(heap, workerId, true, /*allowObjectTracer=*/false,
                            /*pinConservative=*/false, /*isConcurrent=*/true,
                            /*isParallel=*/true);
        break;
    case HELIX_TASK_OLD_BUILD_RSET:
        helix_workerOldBuildRSet(heap, workerId);
        break;
    case HELIX_TASK_OLD_EVAC_GROUP:
        helix_workerOldEvacGroup(heap, workerId);
        break;
    case HELIX_TASK_OLD_UPDATE_REFS:
        helix_workerOldUpdateRefs(heap, workerId);
        break;
    case HELIX_TASK_OLD_DRAIN_LVB_COPIES:
        helix_workerOldDrainLvbCopies(heap);
        break;
    case HELIX_TASK_OLD_MERGE_CARDS:
        helix_workerOldMergeCards(heap, workerId);
        break;
    case HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS:
        helix_workerOldResolveYoungRoots(heap);
        break;
    case HELIX_TASK_RECLAIM_REGIONS:
        HelixHeap_WorkerReclaimRegions(heap, workerId);
        break;
    case HELIX_TASK_FULL_MARK:
        helix_workerOldMark(heap, workerId, false, /*allowObjectTracer=*/true,
                            /*pinConservative=*/true, /*isConcurrent=*/false,
                            /*isParallel=*/true);
        break;
    case HELIX_TASK_YOUNG_WEAK_PROC:
        helix_workerYoungWeakProc(heap);
        break;
    case HELIX_TASK_OLD_WEAK_PROC:
        helix_workerOldWeakProc(heap);
        break;
    case HELIX_TASK_STW_SCAN_ROOTS:
        helix_workerStwScanRoots(heap, workerId);
        break;
    case HELIX_TASK_STW_TRACE_VT_STACKS:
        helix_workerStwTraceVtStacks(heap, workerId);
        break;
    default:
        break;
    }
}

void HelixCollector_CheckTriggers(HelixHeap *heap) {
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    if (committed == 0)
        return;
    // While freshly swept recycledGaps provide usable headroom after a
    // pin-aware Full STW, let mutators consume those gaps before firing
    // proactive Young or Old collections (which clear recycledGaps at
    // Init-Young/Init-Old).
    if (UNLIKELY(HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        return;
    }

    uint32_t youngR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
    uint32_t oldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Early async pre-warm: once allocations span >= 2 regions (well ahead of
    // youngTriggerRatio), start the background coordinator so cardSnapshot and
    // normal GC workers are already warm before GC #1 triggers.
    if (UNLIKELY(youngR + oldR >= 2U &&
                 atomic_load_explicit(&heap->bgInitState,
                                      memory_order_relaxed) == 0U)) {
        HelixHeap_EnsureBgCoordinator(heap);
    }
#endif

    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    bool needYoung = helix_shouldTriggerYoungGC(heap, committed, youngR, freeR);
    uint32_t baseDyn =
        HelixCollector_ComputeBaseOldTriggerRegions(heap, committed);
    uint32_t oldMinR =
        atomic_load_explicit(&heap->oldTriggerMinRegions, memory_order_acquire);
    uint32_t effectiveOldTrigger = oldMinR > baseDyn ? oldMinR : baseDyn;
    if (effectiveOldTrigger > committed)
        effectiveOldTrigger = committed;
    bool needOld = oldR >= effectiveOldTrigger;

    if (!needYoung && !needOld)
        return;

    if (HelixHeap_EnsureBgCoordinator(heap)) {
        HelixHeap_RequestAsyncGC(heap, needYoung, needOld);
    } else {
        // Single-threaded build (or coordinator thread_create fallback): run
        // synchronously when threshold is exceeded.
        uint64_t seenFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        if (needYoung) {
            HelixCollector_CollectYoungIfNoFull(heap, true, seenFull);
        }
        if (needOld && !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
            HelixCollector_CollectOldIfNoFull(heap, true, seenFull);
        }
    }
}

void HelixCollector_CollectExplicit(HelixHeap *heap) {
    HelixCollector_CollectFullSTW(heap, true, false);
}

SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, bool, helixInWeakRefCallback,
                       false);
#define helixInWeakRefCallback SN_THREAD_LOCAL(helixInWeakRefCallback)

NOINLINE void
HelixCollector_InvokePendingWeakRefCallback(HelixHeap *heap,
                                            bool callerIsMutator) {
    if (!callerIsMutator)
        return;
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || !currentThreadInfo.isInitialized)
        return;
    if (atomic_load_explicit(&self->state, memory_order_relaxed) !=
        GC_MutatorThreadState_Managed)
        return;
    if (helixInWeakRefCallback)
        return;
    if (!atomic_load_explicit(&heap->weakRefsCollectedPending,
                              memory_order_acquire))
        return;
    if (!atomic_exchange_explicit(&heap->weakRefsCollectedPending, false,
                                  memory_order_acq_rel))
        return;
    WeakReferencesCollectedCallback cb =
        atomic_load_explicit(&heap->weakRefCallback, memory_order_acquire);
    if (cb != NULL) {
        helixInWeakRefCallback = true;
        cb();
        helixInWeakRefCallback = false;
    }
}

void helix_scanYoungRangePreciseSlots(HelixHeap *heap, uint32_t rIdx,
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
        // Advance by one granule (not to the next 512B card boundary): a
        // pin-swept HELIX_BM_ANCHORS_ONLY region can have a zeroed dead gap
        // followed by a surviving pinned object inside the same 512B card.
        size_t nextG = HelixHeap_GranuleIndex(heap, p) + 1U;
        if (nextG < curGranule) {
            nextG = curGranule;
        }
        if (nextG >= endGranule)
            break;
        haveAnchor = HelixBitmap_FindNextSet(&heap->allocBitmap, nextG,
                                             endGranule, &anchorGranule);
    }
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

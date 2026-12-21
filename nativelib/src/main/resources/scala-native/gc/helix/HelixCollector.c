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
        uint8_t nextAge = (uint8_t)(atomic_load_explicit(&srcRegion->age,
                                                         memory_order_relaxed) +
                                    1U);
        if (nextAge >= HELIX_PROMOTION_AGE) {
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
        const bool pointerFree = HelixObject_IsPointerFreeArray(rtti);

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
                // Phase 4.2 worker copy (strictly before Phase 4.3 starts):
                // mark oldDeltaCards for parallel Phase 4.3 reference updating
                // and oldGroupCardSnapshot for post-Group Old-to-Young
                // restoration & preemptive Young GC union scanning.
                markCardsInByteTable(heap, heap->oldDeltaCards, (uintptr_t)copy,
                                     size);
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

void helix_scanSpecialConservativeRange(void *rawCtx, void *low, void *high) {
    SpecialScanCtx *ctx = (SpecialScanCtx *)rawCtx;
    if (high <= low)
        return;
    const uintptr_t mask = ~(sizeof(word_t) - 1);
    uint8_t *cur = (uint8_t *)((uintptr_t)low & mask);
    uint8_t *end = (uint8_t *)((uintptr_t)high & mask);
    HelixHeap *heap = ctx->heap;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    for (; cur < end; cur += sizeof(word_t)) {
        uintptr_t w = *(uintptr_t *)cur;
        if (HelixHeap_ContainsAddr(heap, w)) {
            uint32_t rIdx = HelixHeap_RegionIndex(heap, w);
            if (rIdx >= committed)
                continue;
            HelixRegion *r = &heap->regions[rIdx];
            if (ctx->skipAboveTams &&
                w >= atomic_load_explicit(&r->tams, memory_order_acquire)) {
                continue;
            }
            if (helixRootFilterSkipRegion(r, ctx->filter, ctx->filterGroupId,
                                          ctx->pinRegions,
                                          ctx->onObj != NULL)) {
                continue;
            }
            Object *obj = HelixHeap_FindObjectContaining(heap, w);
            if (obj != NULL) {
                if (ctx->pinRegions) {
                    uint32_t objRIdx =
                        HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                    HelixRegion_SetCyclePinMask(
                        &heap->regions[objRIdx],
                        HelixRoots_CyclePinMaskForFilter(ctx->filter));
                }
                if (ctx->onObj != NULL) {
                    ctx->onObj(heap, obj, ctx->userCtx);
                }
            }
        }
    }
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

void helix_scanObjectConservativeFields(
    HelixHeap *heap, Object *obj, bool pinRegions, bool allowObjectTracer,
    bool skipAboveTams, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    SpecialScanCtx sctx = {heap,          pinRegions, skipAboveTams, filter,
                           filterGroupId, onObj,      userCtx};

    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            size_t limit = BlobArray_ScannableLimit(ah);
            uint8_t *start = (uint8_t *)(ah + 1);
            helix_scanSpecialConservativeRange(&sctx, start, start + limit);
        }
        return;
    }

    // Raw pointer fields in refFieldOffsets second section.
    int32_t *offsets = rtti->refFieldOffsets;
    int i = 0;
    while (offsets[i] != LAST_FIELD_OFFSET)
        i++;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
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
                w >= atomic_load_explicit(&wr->tams, memory_order_acquire)) {
                continue;
            }
            if (helixRootFilterSkipRegion(wr, filter, filterGroupId, pinRegions,
                                          onObj != NULL)) {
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

    if (allowObjectTracer &&
        UNLIKELY(Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
        GC_ObjectTracerFn *trace =
            atomic_load_explicit(&heap->objectTracer, memory_order_acquire);
        if (trace != NULL) {
            trace((void **)obj->fields, helix_scanSpecialConservativeRange,
                  &sctx);
        }
    }
}

void helix_scanAllSpecialObjects(HelixHeap *heap, bool pinRegions,
                                 HelixRootFilter filter, int32_t filterGroupId,
                                 HelixRootObjectCallback onObj, void *userCtx) {
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    mutex_lock(&heap->specialObjectsLock);
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        Object *obj = heap->specialObjects[i];
        if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
            continue;
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        if (rIdx >= committed)
            continue;
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &heap->regions[rIdx].state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st))
            continue;
        // All registered specialObjects (BlobArrays & ObjectTracer owners)
        // publish their allocBitmap bit on registration/evacuation, enabling
        // O(1) liveness validation without walking Young TLAB slices in STW.
        if (!HelixBitmap_Test(&heap->allocBitmap,
                              HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
            continue;
        }
        if (helixIsResumedObjectTracerOwner(obj)) {
            continue;
        }
        helix_scanObjectConservativeFields(heap, obj, pinRegions, true, false,
                                           filter, filterGroupId, onObj,
                                           userCtx);
    }
    mutex_unlock(&heap->specialObjectsLock);
}

// Update moved specialObjects (e.g. virtual-thread SuspendedStacks evacuated
// out of CSet) and prune dead unforwarded Young CSet entries BEFORE freeing
// CSet regions at STW.
void helix_updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                           bool pruneUnforwarded) {
    mutex_lock(&heap->specialObjectsLock);
    size_t writeIdx = 0;
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        Object *obj = heap->specialObjects[i];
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
            heap->specialObjects[writeIdx++] = resolved;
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
                heap, (_Atomic(uintptr_t) *)&heap->specialObjects[i], NULL,
                NULL);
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
        res = helix_collectYoungImpl(heap, true);
        break;
    case HELIX_GC_OP_OLD:
        res = helix_collectOldImpl(heap, true);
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
            return helix_collectYoungImpl(heap, self != NULL);
        case HELIX_GC_OP_OLD:
            return helix_collectOldImpl(heap, self != NULL);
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

bool HelixCollector_CollectYoung(HelixHeap *heap, bool callerIsMutator) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_YOUNG, false, 0ULL);
    }
    return helix_collectYoungImpl(heap, false);
}

bool HelixCollector_CollectOld(HelixHeap *heap, bool callerIsMutator) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_OLD, false, 0ULL);
    }
    return helix_collectOldImpl(heap, false);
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
    atomic_store_explicit(&heap->activeYoungRegionId, UINT32_MAX,
                          memory_order_release);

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
    memset(heap->oldGroupDrainCards, 0, committedCards);
    memset(heap->oldGroupCardSnapshot, 0, committedCards);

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

    // Parallel full mark using all available CPU cores (Chasing thread count).
    // Do NOT pre-scan specialObjects before marking: HELIX_TASK_FULL_MARK runs
    // ObjectTracer & conservative BlobArray/raw-pointer scanning ONLY on live
    // reachable objects with pinConservative=true, so dead virtual threads are
    // reclaimable by delimcc_oneshot.c while live VT stack targets stay pinned.
    HelixLocalStack initStack;
    HelixLocalStack_Init(&initStack, &heap->oldMarkQueue);
    HelixLocalStack initYoungStack;
    HelixLocalStack_Init(&initYoungStack, &heap->oldMarkYoungQueue);
    HelixLocalSpanQueue initSpans;
    HelixLocalSpanQueue_Init(&initSpans, &heap->oldSpanQueue);
    OldMarkRootCtx initRootCtx = {&initStack, &initYoungStack, &initSpans};
    HelixRoots_ScanAll(heap, /*pinRegions=*/true, HELIX_ROOT_FILTER_ALL, -1,
                       helix_oldMarkRootCallback, &initRootCtx);
    HelixLocalStack_Flush(&initStack);
    HelixLocalStack_Flush(&initYoungStack);
    HelixLocalSpanQueue_Flush(&initSpans);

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
    atomic_store_explicit(&heap->activeYoungRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activeOldCopyRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activeSurvivorCopyRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activePinnedRegionId, UINT32_MAX,
                          memory_order_release);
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
            size_t copyRem = 0U;
            uint32_t activeCopyId = atomic_load_explicit(
                &heap->activeOldCopyRegionId, memory_order_relaxed);
            if (activeCopyId != UINT32_MAX &&
                activeCopyId < HelixHeap_CommittedRegions(heap)) {
                uintptr_t cEnd = HelixRegion_End(
                    heap->heapBase, heap->regionShift, activeCopyId);
                uintptr_t cTop = atomic_load_explicit(
                    &heap->regions[activeCopyId].top, memory_order_relaxed);
                if (cEnd > cTop) {
                    copyRem = (size_t)(cEnd - cTop);
                }
            }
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
                // Only scan live objects or newly evacuated copies (above
                // tams).
                if (HelixCollector_IsObjectLiveAfterOldMark(heap, obj)) {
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

    // Free all compacted regions & clear cycle pins.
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
    atomic_fetch_add_explicit(&heap->fullGcCount, 1, memory_order_relaxed);
    HelixHeap_TryShrinkTail(heap);
    helix_updateOldTriggerAfterMajorGC(heap);

    uint64_t endNs = Time_current_nanos();
    HelixHeap_RefillEmergencyReserve(heap);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(startNs, endNs);

    HelixSynchronizer_Release(callerIsMutator);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    mutex_unlock(&heap->gcCycleLock);
    HelixHeap_DecayFreeRegionsMode(heap, true);
    HelixHeap_NotifyGcProgress(heap);

    HelixCollector_InvokePendingWeakRefCallback(heap, callerIsMutator);

    GC_LOG_DEBUG(
        "Helix Full STW GC #%llu: emptyReclaimed=%u compacted=%u in %.2fms "
        "(free=%u y=%u o=%u h=%u oth=%u pinCyc=%u pinPerm=%u live=%.2fMB)",
        (unsigned long long)atomic_load(&heap->fullGcCount), reclaimed,
        compacted, (double)(endNs - startNs) / 1e6, dbgFree, dbgYoung, dbgOld,
        dbgHum, dbgOther, dbgPinCyc, dbgPinPerm,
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
        helix_workerOldMark(heap, true, /*allowObjectTracer=*/false,
                            /*pinConservative=*/false, /*isConcurrent=*/true,
                            /*isParallel=*/true);
        break;
    case HELIX_TASK_OLD_BUILD_RSET:
        helix_workerOldBuildRSet(heap);
        break;
    case HELIX_TASK_OLD_EVAC_GROUP:
        helix_workerOldEvacGroup(heap);
        break;
    case HELIX_TASK_OLD_UPDATE_REFS:
        helix_workerOldUpdateRefs(heap);
        break;
    case HELIX_TASK_OLD_DRAIN_LVB_COPIES:
        helix_workerOldDrainLvbCopies(heap);
        break;
    case HELIX_TASK_OLD_MERGE_CARDS:
        helix_workerOldMergeCards(heap);
        break;
    case HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS:
        helix_workerOldResolveYoungRoots(heap);
        break;
    case HELIX_TASK_RECLAIM_REGIONS:
        HelixHeap_WorkerReclaimRegions(heap);
        break;
    case HELIX_TASK_FULL_MARK:
        helix_workerOldMark(heap, false, /*allowObjectTracer=*/true,
                            /*pinConservative=*/true, /*isConcurrent=*/false,
                            /*isParallel=*/true);
        break;
    case HELIX_TASK_YOUNG_WEAK_PROC:
        helix_workerYoungWeakProc(heap);
        break;
    case HELIX_TASK_OLD_WEAK_PROC:
        helix_workerOldWeakProc(heap);
        break;
    default:
        break;
    }
}

void HelixCollector_CheckTriggers(HelixHeap *heap) {
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    if (committed == 0)
        return;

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
        if (needYoung) {
            HelixCollector_CollectYoung(heap, true);
        }
        if (needOld) {
            HelixCollector_CollectOld(heap, true);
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
        uintptr_t nextBoundary =
            Helix_AlignUp(p + HELIX_ALLOC_ALIGNMENT, HELIX_CARD_SIZE);
        if (nextBoundary >= rangeEnd)
            break;
        size_t nextG = HelixHeap_GranuleIndex(heap, nextBoundary);
        haveAnchor = HelixBitmap_FindNextSet(&heap->allocBitmap, nextG,
                                             endGranule, &anchorGranule);
    }
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

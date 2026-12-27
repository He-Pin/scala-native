#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixRoots.h"
#include "HelixCollectorInternal.h"
#include "HelixStackWatermark.h"
#if defined(SCALANATIVE_HELIX_STACKFRAME)
#include "HelixStackFrame.h"
#endif
#include <stdatomic.h>

#define HELIX_STW_SPECIAL_BATCH 16U

// =============================================================================
// Special Objects (BlobArrays & Suspended Virtual-Thread Stacks) Scanning
// =============================================================================
static void helix_scanObjectConservativeFieldsEx(
    HelixHeap *heap, Object *obj, uint32_t committed, bool pinRegions,
    bool allowObjectTracer, bool skipAboveTams, bool trackMovableRawPtr,
    uint8_t rawPtrFollowDepth, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx,
    HelixLocalStack *rawYoungStack, bool *outScannedAnyRange,
    bool *outHitYoungGen, uint64_t *outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    ,
    HelixPreciseRootList *preciseOut
#endif
);

static inline void helixPinRawPtrFromSpecialWord(SpecialScanCtx *ctx,
                                                 HelixRegion *r, uintptr_t w,
                                                 bool *outHitYoung) {
    // Hard depth cap (= 1 hop from top-level special/suspended-stack scan) +
    // self/adjacent-word dedup guarantees O(1) recursion depth and zero stack
    // overflow even on cyclic `RAW_PTR` chains (`A -> B -> A` or `A -> A`) or
    // repeated conservative stack words pointing into the same `RAW_PTR` box.
    // Invariant: production `HELIX_REGION_FLAG_RAW_PTR` regions hold only
    // precise-field raw-pointer boxes (such as `BoxedPtr`), whose section-2
    // `rawPtr` fields are pinned directly at depth 1 without nesting.
    if (ctx->rawPtrFollowDepth >= 1U) {
        return;
    }
    uintptr_t rTop = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (w < rTop) {
        Object *bp = HelixHeap_FindObjectContainingSTW(ctx->heap, w);
        if (bp != NULL && bp != ctx->ownerObj && bp != ctx->lastRawBp) {
            ctx->lastRawBp = bp;
            helix_scanObjectConservativeFieldsEx(
                ctx->heap, bp, ctx->committed, /*pinRegions=*/true,
                /*allowObjectTracer=*/false, /*skipAboveTams=*/false,
                /*trackMovableRawPtr=*/false,
                (uint8_t)(ctx->rawPtrFollowDepth + 1U), ctx->filter,
                ctx->filterGroupId, NULL, NULL, NULL, NULL, outHitYoung,
                &ctx->scannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                ,
                NULL
#endif
            );
        }
    }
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
    if (ctx->pinRegions && ctx->onObj == NULL &&
        ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP &&
        UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
        HelixRegionState rawSt = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (!HelixRegion_IsInactiveState(rawSt)) {
            helixPinRawPtrFromSpecialWord(ctx, r, w, NULL);
        }
    }
    if (ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st)) {
            return;
        }
        // Defer unmaterialized Young regions to `rawYoungStack` outside STW;
        // materialized (`HELIX_BM_FULL`) Young/Old/Humongous regions (or
        // fallback callers with `rawYoungStack == NULL`) fall through to
        // `HelixHeap_FindObjectContaining` + `onObj` (note
        // `helixRootFilterSkipRegion` is a no-op for `OLD_MARK_DEFER_YOUNG`
        // since `pinRegions == false && hasOnObj == true`).
        if ((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
            atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                HELIX_BM_FULL &&
            ctx->rawYoungStack != NULL) {
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            if (w < tams) {
                HelixLocalStack_Push(ctx->rawYoungStack, (void *)w);
            }
            return;
        }
    } else if (helixRootFilterSkipRegion(r, ctx->filter, ctx->filterGroupId,
                                         ctx->pinRegions, ctx->onObj != NULL)) {
        return;
    }
    if (ctx->pinRegions && ctx->onObj == NULL &&
        ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        uintptr_t rTop = atomic_load_explicit(&r->top, memory_order_relaxed);
        if (w < rTop) {
            HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_OLD_GROUP);
        }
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
    // with Coroutine A NEVER caches `youngCleanHandle`, and follow any
    // stack-ephemeral `BoxedPtr` in a `HELIX_REGION_FLAG_RAW_PTR` region to
    // pin its target Young/Survivor region as well.
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY && ctx->pinRegions &&
        ctx->onObj == NULL && !ctx->skipAboveTams) {
        HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w, {
            uint32_t rIdx = (uint32_t)((w - heapBase) >> regionShift);
            if (rIdx >= committed)
                continue;
            HelixRegion *r = &regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            bool isRawPtrRegion =
                UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR));
            if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
                if (UNLIKELY(isRawPtrRegion && st == HELIX_REGION_OLD)) {
                    bool subHitYoung = false;
                    helixPinRawPtrFromSpecialWord(ctx, r, w, &subHitYoung);
                    if (subHitYoung) {
                        ctx->hitYoungGen = true;
                    }
                }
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
            if (UNLIKELY(isRawPtrRegion)) {
                helixPinRawPtrFromSpecialWord(ctx, r, w, NULL);
            }
        });
        return;
    }

    // General 8-wide 64B cache-line SIMD conservative scan (Old Group, Final
    // Mark, Full STW).
    HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w,
                                  { scanSpecialWordGeneral(ctx, w); });
}

// At STW, an object in `specialObjects` or a `HELIX_REGION_FLAG_RAW_PTR` region
// may already carry a forwarding header installed by a co-running evacuation
// domain (e.g. concurrent Old Phase 4 Group Evacuation preempted by Init-Young
// STW before Finish-Group-g STW rewrites `specialObjects`/stacks). Resolve the
// To-Space copy so its conservative `rawptr` fields and suspended VT stacks
// never miss cycle-pinning or root tracing.
static inline Object *helixResolveCrossDomainForwardedSTW(HelixHeap *heap,
                                                          Object *obj,
                                                          uint32_t committed,
                                                          uintptr_t *inoutHdr) {
    uintptr_t h = *inoutHdr;
    if (LIKELY(!HelixObject_IsForwardedWord(h))) {
        return obj;
    }
    Object *resolved =
        HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(h));
    if (UNLIKELY(resolved == NULL || !HelixHeap_ContainsPtr(heap, resolved))) {
        *inoutHdr = 0U;
        return NULL;
    }
    uint32_t resRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)resolved);
    if (UNLIKELY(resRIdx >= committed)) {
        *inoutHdr = 0U;
        return NULL;
    }
    HelixRegion *resReg = &heap->regions[resRIdx];
    HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
        &resReg->state, memory_order_relaxed);
    uintptr_t resTop = atomic_load_explicit(&resReg->top, memory_order_acquire);
    if (UNLIKELY(HelixRegion_IsInactiveState(resSt) ||
                 (uintptr_t)resolved >= resTop)) {
        *inoutHdr = 0U;
        return NULL;
    }
    *inoutHdr = HelixObject_LoadHeaderAcquire(resolved);
    return resolved;
}

static void helix_scanObjectConservativeFieldsEx(
    HelixHeap *heap, Object *obj, uint32_t committed, bool pinRegions,
    bool allowObjectTracer, bool skipAboveTams, bool trackMovableRawPtr,
    uint8_t rawPtrFollowDepth, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx,
    HelixLocalStack *rawYoungStack, bool *outScannedAnyRange,
    bool *outHitYoungGen, uint64_t *outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    ,
    HelixPreciseRootList *preciseOut
#endif
) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(!skipAboveTams && HelixObject_IsForwardedWord(h))) {
        obj = helixResolveCrossDomainForwardedSTW(heap, obj, committed, &h);
    }
    if (UNLIKELY(obj == NULL || h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    SpecialScanCtx sctx = {
        .heap = heap,
        .committed = committed,
        .pinRegions = pinRegions,
        .skipAboveTams = skipAboveTams,
        .filter = filter,
        .filterGroupId = filterGroupId,
        .onObj = onObj,
        .userCtx = userCtx,
        .rawYoungStack = rawYoungStack,
        .scannedAnyRange = false,
        .hitYoungGen = false,
        .rawPtrFollowDepth = rawPtrFollowDepth,
        .ownerObj = obj,
        .lastRawBp = NULL,
        .scannedBytes = 0ULL,
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        .preciseOut = preciseOut,
#endif
    };

    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            size_t limit = BlobArray_ScannableLimit(ah);
            uint8_t *start = (uint8_t *)(ah + 1);
#if defined(SCALANATIVE_HELIX_STACKFRAME)
            void *msSfs =
                HelixStackFrame_ResolveMultishotSliceForBlob(start, limit);
            if (msSfs != NULL) {
                bool savedPin = sctx.pinRegions;
                bool canReloc = false;
                if (savedPin) {
                    bool hasLiveCollector = (sctx.onObj != NULL);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                    if (sctx.preciseOut != NULL) {
                        hasLiveCollector = true;
                    }
#endif
                    if (hasLiveCollector) {
                        canReloc = HelixRoots_ValidateSliceRelocatableSTW(
                            (struct StackFrameSlice *)msSfs,
                            /*markPinnedOnFail=*/true, NULL);
                        if (canReloc) {
                            HelixRoots_SetSliceUnpinnedScan(
                                (struct StackFrameSlice *)msSfs, true);
                            sctx.pinRegions = false;
                        }
                    }
                }
                bool walked = scalanative_helix_multishot_sfs_scan(
                    msSfs, /*relocate=*/false,
                    helix_scanSpecialConservativeRange, &sctx);
                sctx.pinRegions = savedPin;
                if (walked) {
                    /* Still scan the small Continuation header prefix before
                     * the inline slice with the caller's original pinRegions
                     * so heap_stack_fragment / alloc_arg remain conservatively
                     * rooted. */
                    if ((uintptr_t)msSfs > (uintptr_t)start &&
                        (uintptr_t)msSfs <= (uintptr_t)(start + limit)) {
                        helix_scanSpecialConservativeRange(&sctx, start, msSfs);
                    }
                    if (outScannedAnyRange != NULL)
                        *outScannedAnyRange = sctx.scannedAnyRange;
                    if (outHitYoungGen != NULL)
                        *outHitYoungGen = sctx.hitYoungGen;
                    if (outScannedBytes != NULL)
                        *outScannedBytes += sctx.scannedBytes;
                    return;
                }
                if (canReloc) {
                    HelixRoots_SetSliceUnpinnedScan(
                        (struct StackFrameSlice *)msSfs, false);
                    StackFrameSlice_Pin((struct StackFrameSlice *)msSfs);
                }
            }
#endif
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
        if (UNLIKELY(trackMovableRawPtr &&
                     offsets[i + 1] != LAST_FIELD_OFFSET &&
                     atomic_load_explicit(&heap->oldGcActive,
                                          memory_order_acquire))) {
            HelixHeap_RegisterRawPtrOwnerForOldMark(heap, obj);
        }
        for (i++; offsets[i] != LAST_FIELD_OFFSET; i++) {
            sctx.scannedBytes += 32ULL;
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
                if (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
                    HelixRegionState wst =
                        (HelixRegionState)atomic_load_explicit(
                            &wr->state, memory_order_relaxed);
                    if (HelixRegion_IsInactiveState(wst)) {
                        continue;
                    }
                    if ((wst == HELIX_REGION_YOUNG ||
                         wst == HELIX_REGION_YOUNG_SURVIVOR) &&
                        atomic_load_explicit(&wr->bitmapState,
                                             memory_order_acquire) !=
                            HELIX_BM_FULL &&
                        rawYoungStack != NULL) {
                        uintptr_t tams = atomic_load_explicit(
                            &wr->tams, memory_order_relaxed);
                        if (w < tams) {
                            HelixLocalStack_Push(rawYoungStack, (void *)w);
                        }
                        continue;
                    }
                } else if (helixRootFilterSkipRegion(wr, filter, filterGroupId,
                                                     pinRegions,
                                                     onObj != NULL)) {
                    continue;
                }
                if (pinRegions && onObj == NULL &&
                    filter == HELIX_ROOT_FILTER_OLD_GROUP) {
                    uintptr_t rTop =
                        atomic_load_explicit(&wr->top, memory_order_relaxed);
                    if (w < rTop) {
                        HelixRegion_SetCyclePinMask(wr,
                                                    HELIX_CYCLE_PIN_OLD_GROUP);
                    }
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
        allowObjectTracer, skipAboveTams, false, 0U, filter, filterGroupId,
        onObj, userCtx, NULL, NULL, NULL, NULL
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        ,
        NULL
#endif
    );
}

void helix_scanObjectConservativeFieldsForOldMark(
    HelixHeap *heap, Object *obj, bool pinRegions, bool allowObjectTracer,
    bool skipAboveTams, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx) {
    helix_scanObjectConservativeFieldsEx(
        heap, obj, HelixHeap_CommittedRegions(heap), pinRegions,
        allowObjectTracer, skipAboveTams, true, 0U, filter, filterGroupId,
        onObj, userCtx, NULL, NULL, NULL, NULL
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        ,
        NULL
#endif
    );
}

// The first field of the owner in `entry` if a young pause has to scan the
// stacks behind it, else NULL. The checks are those of the scan below.
static void *helixHandleToScan(HelixHeap *heap, const HelixSpecialEntry *entry,
                               uint32_t committed) {
    const Object *obj = entry->obj;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return NULL;
    }
    const uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    if (rIdx >= committed ||
        HelixRegion_IsInactiveState((HelixRegionState)atomic_load_explicit(
            &heap->regions[rIdx].state, memory_order_relaxed)) ||
        !HelixBitmap_Test(&heap->allocBitmap,
                          HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
        return NULL;
    }
    const uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (h == 0 || HelixObject_IsForwardedWord(h) ||
        !helixIsCacheableObjectTracerOwner(HelixObject_RttiFromHeader(h))) {
        return NULL;
    }
    void *const handle = (void *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
    return handle == entry->youngCleanHandle ? NULL : handle;
}

// A young pause visits thousands of sleeping stacks and reads little of each,
// so it would spend most of its time waiting for memory: for the owner, for the
// record of the stack behind it and for the stack itself. Loading each of these
// for a whole batch at a time lets the waits overlap.
static void helixPrefetchSpecialEntries(HelixHeap *heap,
                                        const HelixSpecialEntry *entries,
                                        size_t count, uint32_t committed) {
    HelixPrefetchHandlesFn *const prefetch =
        atomic_load_explicit(&heap->handlePrefetcher, memory_order_acquire);
    if (prefetch == NULL) {
        return;
    }
    void *handles[HELIX_STW_SPECIAL_BATCH];
    size_t found = 0;
    for (size_t i = 0; i < count; i++) {
        if (entries[i].obj != NULL) {
            HelixSwar_PrefetchReadL1(entries[i].obj);
        }
    }
    for (size_t i = 0; i < count; i++) {
        void *const handle = helixHandleToScan(heap, &entries[i], committed);
        if (handle != NULL) {
            HelixSwar_PrefetchReadL1(handle);
            handles[found++] = handle;
        }
    }
    if (found > 0) {
        prefetch(handles, found);
    }
}

void helix_scanSpecialEntrySTW(
    HelixHeap *heap, HelixSpecialEntry *entry, uint32_t committed,
    bool pinRegions, bool isOldMarkMode, HelixRootFilter filter,
    int32_t filterGroupId, HelixRootObjectCallback onObj, void *userCtx,
    HelixLocalStack *rawYoungStack, uint64_t *outYoungSkipped,
    uint64_t *outScannedBytes, uint64_t *outDynamicTracers
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    ,
    HelixPreciseRootList *preciseOut
#endif
) {
    const bool isOldMarkSnapshot =
        (isOldMarkMode && onObj != NULL && !pinRegions);
    Object *obj = entry->obj;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        if (isOldMarkSnapshot)
            entry->oldMarkScannedHandle = NULL;
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    if (rIdx >= committed) {
        if (isOldMarkSnapshot)
            entry->oldMarkScannedHandle = NULL;
        return;
    }
    HelixRegionState st = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rIdx].state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st)) {
        if (isOldMarkSnapshot)
            entry->oldMarkScannedHandle = NULL;
        return;
    }
    // All registered specialObjects (BlobArrays & ObjectTracer owners)
    // publish their allocBitmap bit on registration/evacuation, enabling
    // O(1) liveness validation without walking Young TLAB slices in STW.
    if (!HelixBitmap_Test(&heap->allocBitmap,
                          HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
        if (isOldMarkSnapshot)
            entry->oldMarkScannedHandle = NULL;
        return;
    }

    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
        obj = helixResolveCrossDomainForwardedSTW(heap, obj, committed, &h);
    }
    if (UNLIKELY(obj == NULL || h == 0 || HelixObject_IsForwardedWord(h))) {
        if (isOldMarkSnapshot)
            entry->oldMarkScannedHandle = NULL;
        return;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    // BlobArrays use RTTI_ARRAY_SCAN_CONSERVATIVE (fixed size); only
    // variable-depth ObjectTracer owners (e.g. VT SuspendedStacks, including
    // cacheable-handle owners whose stack depth can grow on resume/suspend)
    // carry RTTI_FLAG_HAS_OBJECT_TRACER.
    if (outDynamicTracers != NULL &&
        Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
        (*outDynamicTracers)++;
    }

    if (helixIsCacheableObjectTracerOwner(rtti)) {
        void *curHandle = (void *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
        if (curHandle == NULL) {
            // Resumed one-shot virtual thread: owns no suspended stacks and
            // has no other mutable raw Ptr fields (verified by
            // `helixIsCacheableObjectTracerOwner`).
            entry->youngCleanHandle = NULL;
            entry->oldMarkScannedHandle = NULL;
            atomic_fetch_add_explicit(&heap->stwResumedSpecials, 1U,
                                      memory_order_relaxed);
            return;
        }
        // O(1) Young-clean skip for sleeping one-shot virtual threads: an
        // immutable suspended stack confirmed free of ANY Young/Survivor
        // pointers (pinned or unpinned) on a prior Init-Young STW cannot gain
        // new Young/Survivor pointers while `fields[0] == curHandle`.
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions &&
            onObj == NULL) {
            if (entry->youngCleanHandle == curHandle) {
                bool sfsDirty = false;
#if defined(SCALANATIVE_HELIX_STACKFRAME)
                sfsDirty = HelixStackFrame_ConsumeDirtyForHandle(
                    curHandle, HELIX_SF_DIRTY_YOUNG);
#endif
                if (!sfsDirty) {
                    if (outYoungSkipped != NULL) {
                        (*outYoungSkipped)++;
                    }
                    return;
                }
            } else {
#if defined(SCALANATIVE_HELIX_STACKFRAME)
                (void)HelixStackFrame_ConsumeDirtyForHandle(
                    curHandle, HELIX_SF_DIRTY_YOUNG);
#endif
            }
            bool scannedAny = false;
            bool hitYoung = false;
            helix_scanObjectConservativeFieldsEx(
                heap, obj, committed, true, true, false, false, 0U, filter,
                filterGroupId, NULL, NULL, NULL, &scannedAny, &hitYoung,
                outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                ,
                preciseOut
#endif
            );
            entry->youngCleanHandle =
                (scannedAny && !hitYoung) ? curHandle : NULL;
            return;
        }
        // Init-Old-Mark STW t=0 SATB snapshot: scan suspended VT stacks now so
        // any virtual thread resumed during Old Phase 1 Mark cannot smuggle
        // pre-TAMS Old objects out of the Yuasa snapshot when `delimcc_oneshot`
        // clears `fields[0] = NULL` without a SATB barrier. Record
        // `oldMarkScannedHandle` so dormant VTs unchanged at Final-Mark STW
        // only need an O(1) `markedIn` stamp with zero stack re-scanning.
        if (isOldMarkSnapshot) {
#if defined(SCALANATIVE_HELIX_STACKFRAME)
            (void)HelixStackFrame_ConsumeDirtyForHandle(curHandle,
                                                          HELIX_SF_DIRTY_OLD);
#endif
            bool scannedAny = false;
            helix_scanObjectConservativeFieldsEx(
                heap, obj, committed, false, true, false, false, 0U, filter,
                filterGroupId, onObj, userCtx, rawYoungStack, &scannedAny, NULL,
                outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                ,
                NULL
#endif
            );
            entry->oldMarkScannedHandle = scannedAny ? curHandle : NULL;
            return;
        }
    }

    helix_scanObjectConservativeFieldsEx(
        heap, obj, committed, pinRegions, true, false, false, 0U, filter,
        filterGroupId, onObj, userCtx, rawYoungStack, NULL, NULL,
        outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        ,
        preciseOut
#endif
    );
}

// Parallel lock-free STW pre-resolution of `specialObjects[startIdx..endIdx)`
// (`HELIX_TASK_STW_PRUNE_SPECIALS`, zero malloc inside STW): workers chase cold
// object headers & region states in disjoint 64-entry batches without holding
// `specialObjectsLock`, stamping dead/resumed entries to `NULL` and tagging
// live non-Young entries with `HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG` (bit 0) for a
// subsequent single-pass L1 sequential compaction under `specialObjectsLock`.
void helix_workerStwPruneSpecials(HelixHeap *heap, int workerId) {
    HelixStwPruneSpecialsState *st =
        (HelixStwPruneSpecialsState *)atomic_load_explicit(
            &heap->stwRootScanState, memory_order_acquire);
    if (st == NULL || st->entries == NULL) {
        return;
    }
    HelixSpecialEntry *entries = st->entries;
    const size_t endIdx = st->endIdx;
    const uint8_t csetTag = st->csetTag;
    const uint8_t pinDomainMask = st->pinDomainMask;
    const bool pruneUnforwarded = st->pruneUnforwarded;
    const bool isOldMarkPrune = st->isOldMarkPrune;
    uint64_t localUnits = 0ULL;

    for (;;) {
        size_t start = atomic_fetch_add_explicit(
            &st->cursor, HELIX_STW_PRUNE_SPECIALS_BATCH, memory_order_relaxed);
        if (start >= endIdx) {
            break;
        }
        size_t end = start + HELIX_STW_PRUNE_SPECIALS_BATCH;
        if (end > endIdx) {
            end = endIdx;
        }
        for (size_t i = start; i < end; i++) {
            if (i + 8U < end && entries[i + 8U].obj != NULL) {
                HelixSwar_PrefetchReadL1(entries[i + 8U].obj);
            }
            Object *obj = entries[i].obj;
            if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
                entries[i].obj = NULL;
                continue;
            }
            Object *resolved = NULL;
            if (isOldMarkPrune) {
                if (HelixCollector_IsObjectLiveAfterOldMark(heap, obj)) {
                    resolved = obj;
                }
            } else {
                uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                if (heap->csetTable[rIdx] == csetTag) {
                    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                    if (HelixObject_IsForwardedWord(h)) {
                        resolved = HelixObject_ForwardedAddr(h);
                    } else if (!pruneUnforwarded ||
                               HelixRegion_IsPinnedForDomain(
                                   &heap->regions[rIdx], pinDomainMask)) {
                        resolved = obj;
                    }
                } else {
                    resolved = obj;
                }
            }
            if (resolved != NULL &&
                !helixIsResumedObjectTracerOwner(resolved)) {
                if (isOldMarkPrune) {
                    entries[i].oldMarkScannedHandle = NULL;
                }
                uint32_t dstR =
                    HelixHeap_RegionIndex(heap, (uintptr_t)resolved);
                HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[dstR].state, memory_order_relaxed);
                uintptr_t tagged = (uintptr_t)resolved |
                                   (!isYoungRegionState(dstSt)
                                        ? HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG
                                        : (uintptr_t)0U);
                entries[i].obj = (Object *)tagged;
            } else {
                entries[i].obj = NULL;
            }
        }
        localUnits += (uint64_t)(end - start);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localUnits, 0ULL, 0ULL);
}

#if defined(SCALANATIVE_HELIX_STACKFRAME)
// Update the references in the saved stack frames that a live entry owns. Runs
// on one thread, also after a parallel prune, because entries can share a stack
// whose dirty flag may only be consumed once.
static void helixRelocateSpecialStackFramesSTW(HelixHeap *heap,
                                               HelixSpecialEntry *entry,
                                               uint8_t csetTag) {
    Object *obj = entry->obj;
    uintptr_t header = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(header == 0 || HelixObject_IsForwardedWord(header))) {
        return;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(header);
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY) &&
        Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
        ArrayHeader *ah = (ArrayHeader *)obj;
        void *msSfs = HelixStackFrame_ResolveMultishotSliceForBlob(
            (uint8_t *)(ah + 1), BlobArray_ScannableLimit(ah));
        if (msSfs != NULL) {
            (void)HelixRoots_RelocateStackFrameSliceSTW(
                heap, (struct StackFrameSlice *)msSfs, csetTag, NULL, NULL);
        }
        return;
    }
    if (!helixIsCacheableObjectTracerOwner(rtti)) {
        return;
    }
    void *curHandle = (void *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
    if (curHandle == NULL) {
        return;
    }
    // Clean slices hold no Young or Survivor pointers, so a young collection
    // can skip them. They may still refer to Old objects that an old collection
    // moved, so that one visits all of them.
    if (csetTag == HELIX_CSET_YOUNG) {
        bool dirty = HelixStackFrame_ConsumeDirtyForHandle(
            curHandle, HELIX_SF_DIRTY_YOUNG);
        if (entry->youngCleanHandle == curHandle && !dirty) {
            return;
        }
        // The flag was consumed without a new scan for Young and Survivor
        // pointers, so the next young collection has to scan again.
        entry->youngCleanHandle = NULL;
    }
    HelixRoots_RelocateOneshotChainSTW(heap, curHandle, csetTag);
}
#endif

// Update moved specialObjects (e.g. virtual-thread SuspendedStacks evacuated
// out of CSet) and prune dead unforwarded Young CSet entries BEFORE freeing
// CSet regions at STW.
void helix_updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                           bool pruneUnforwarded,
                                           uint8_t pinDomainMask) {
    size_t flushed = HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
    helix_mutex_lock(&heap->specialObjectsLock);
    size_t oldCount = heap->specialObjectCount;
    HelixSpecialEntry *snapEntries = heap->specialObjects;
    if (oldCount == 0U || snapEntries == NULL) {
        heap->specialOldPrefix = 0U;
        heap->specialObjectCount = 0U;
        if (heap->specialObjectHashSynced != 0U) {
            heap->specialObjectHashSynced = SIZE_MAX;
        }
        atomic_store_explicit(&heap->specialObjectCountHint, 0U,
                              memory_order_relaxed);
        helix_mutex_unlock(&heap->specialObjectsLock);
        return;
    }
    bool hashValid =
        (heap->specialObjectHash != NULL && heap->specialObjectHashCap > 0U &&
         heap->specialObjectHashSynced == oldCount);
    bool skipOldPrefix =
        (csetTag == HELIX_CSET_YOUNG && heap->specialOldPrefix > 0U &&
         heap->specialOldPrefix <= oldCount &&
         atomic_load_explicit(&heap->stwResumedSpecials,
                              memory_order_relaxed) == 0U);
    size_t startIdx = skipOldPrefix ? heap->specialOldPrefix : 0U;
    size_t writeIdx = startIdx;
    size_t newOldPrefix = startIdx;

    bool useIncrementalHash =
        (skipOldPrefix && startIdx < oldCount && hashValid &&
         (oldCount - startIdx) <= (startIdx * 2U + 64U));
    if (useIncrementalHash) {
        for (size_t i = startIdx; i < oldCount; i++) {
            HelixHeap_SpecialHashDeleteLocked(heap, snapEntries[i].obj);
        }
    }

    size_t spanLen = oldCount - startIdx;
    if (spanLen >= HELIX_STW_PRUNE_SPECIALS_MIN &&
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire) >
            0) {
        HelixStwPruneSpecialsState pst;
        pst.entries = snapEntries;
        pst.endIdx = oldCount;
        atomic_init(&pst.cursor, startIdx);
        pst.csetTag = csetTag;
        pst.pinDomainMask = pinDomainMask;
        pst.pruneUnforwarded = pruneUnforwarded;
        pst.isOldMarkPrune = false;
        size_t workUnits =
            (spanLen + (HELIX_STW_PRUNE_SPECIALS_BATCH * 4U) - 1U) /
            (HELIX_STW_PRUNE_SPECIALS_BATCH * 4U);
        // Release `specialObjectsLock` across parallel header/forwarding
        // resolution so all workers scan disjoint slices lock-free, then
        // re-acquire strictly for sequential L1 array compaction & hash update.
        helix_mutex_unlock(&heap->specialObjectsLock);
        atomic_store_explicit(&heap->stwRootScanState, (void *)&pst,
                              memory_order_release);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_PRUNE_SPECIALS,
                                     workUnits, spanLen >= 2048U);
        atomic_store_explicit(&heap->stwRootScanState, NULL,
                              memory_order_release);
        helix_mutex_lock(&heap->specialObjectsLock);

        for (size_t i = startIdx; i < oldCount; i++) {
            HelixSpecialEntry entry = snapEntries[i];
            uintptr_t raw = (uintptr_t)entry.obj;
            if (raw == 0U) {
                continue;
            }
            bool isNonYoung = (raw & HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG) != 0U;
            entry.obj = (Object *)(raw & ~HELIX_SPECIAL_PRUNE_NON_YOUNG_TAG);
#if defined(SCALANATIVE_HELIX_STACKFRAME)
            helixRelocateSpecialStackFramesSTW(heap, &entry, csetTag);
#endif
            if (isNonYoung) {
                if (writeIdx > newOldPrefix) {
                    snapEntries[writeIdx] = snapEntries[newOldPrefix];
                    snapEntries[newOldPrefix] = entry;
                } else {
                    snapEntries[writeIdx] = entry;
                }
                newOldPrefix++;
                writeIdx++;
            } else {
                snapEntries[writeIdx++] = entry;
            }
        }
    } else {
        for (size_t i = startIdx; i < oldCount; i++) {
            HelixSpecialEntry entry = snapEntries[i];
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
                           HelixRegion_IsPinnedForDomain(&heap->regions[rIdx],
                                                         pinDomainMask)) {
                    resolved = obj;
                }
                // Else: unforwarded in unpinned CSet region being freed ->
                // dead!
            } else {
                resolved = obj;
            }
            if (resolved != NULL &&
                !helixIsResumedObjectTracerOwner(resolved)) {
                entry.obj = resolved;
#if defined(SCALANATIVE_HELIX_STACKFRAME)
                helixRelocateSpecialStackFramesSTW(heap, &entry, csetTag);
#endif
                uint32_t dstR =
                    HelixHeap_RegionIndex(heap, (uintptr_t)resolved);
                HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[dstR].state, memory_order_relaxed);
                bool isNonYoung = !isYoungRegionState(dstSt);
                if (isNonYoung) {
                    if (writeIdx > newOldPrefix) {
                        snapEntries[writeIdx] = snapEntries[newOldPrefix];
                        snapEntries[newOldPrefix] = entry;
                    } else {
                        snapEntries[writeIdx] = entry;
                    }
                    newOldPrefix++;
                    writeIdx++;
                } else {
                    snapEntries[writeIdx++] = entry;
                }
            }
        }
    }
    heap->specialOldPrefix = newOldPrefix;
    heap->specialObjectCount = writeIdx;

    if (useIncrementalHash) {
        size_t suffixLen = writeIdx - startIdx;
        if ((writeIdx + heap->specialObjectHashTombstones + suffixLen + 1U) *
                2U <=
            heap->specialObjectHashCap) {
            // Re-insert [startIdx..writeIdx) BEFORE shrinking
            // specialObjects, deduplicating any forwarded entry also
            // buffered in specialBuf during concurrent Young GC.
            size_t outIdx = startIdx;
            for (size_t i = startIdx; i < newOldPrefix; i++) {
                HelixSpecialEntry e = heap->specialObjects[i];
                if (HelixHeap_SpecialHashInsertIfAbsentNoRehashLocked(
                        heap, e.obj, outIdx)) {
                    if (outIdx != i) {
                        heap->specialObjects[outIdx] = e;
                    }
                    outIdx++;
                }
            }
            size_t finalOldPrefix = outIdx;
            for (size_t i = newOldPrefix; i < writeIdx; i++) {
                HelixSpecialEntry e = heap->specialObjects[i];
                if (HelixHeap_SpecialHashInsertIfAbsentNoRehashLocked(
                        heap, e.obj, outIdx)) {
                    if (outIdx != i) {
                        heap->specialObjects[outIdx] = e;
                    }
                    outIdx++;
                }
            }
            heap->specialOldPrefix = finalOldPrefix;
            heap->specialObjectCount = outIdx;
            heap->specialObjectHashSynced = outIdx;
        } else {
            HelixHeap_RebuildSpecialHashLocked(heap);
        }
    } else if (skipOldPrefix && startIdx == oldCount && hashValid &&
               flushed == 0U) {
        // Zero Young suffix entries examined and no mutator buffers flushed;
        // hash table already matches.
    } else if (!skipOldPrefix || startIdx < oldCount || flushed > 0U) {
        HelixHeap_RebuildSpecialHashLocked(heap);
    } else {
        heap->specialObjectHashSynced = SIZE_MAX;
    }
    HelixHeap_ShrinkSpecialObjectsLocked(heap);
    atomic_store_explicit(&heap->specialObjectCountHint,
                          heap->specialObjectCount, memory_order_relaxed);
    helix_mutex_unlock(&heap->specialObjectsLock);
}

// =============================================================================
// Parallel STW Work-Stealing Root & Special-Object Scan
// =============================================================================
static inline MutatorThread *stealNextMutator(atomic_uintptr_t *cursor) {
    uintptr_t cur = atomic_load_explicit(cursor, memory_order_relaxed);
    while (cur != 0U) {
        MutatorThread *t = (MutatorThread *)cur;
        uintptr_t next = (uintptr_t)t->next;
        if (atomic_compare_exchange_weak_explicit(cursor, &cur, next,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            return t;
        }
    }
    return NULL;
}

static inline HelixRootNode *stealNextCustomRoot(atomic_uintptr_t *cursor) {
    uintptr_t cur = atomic_load_explicit(cursor, memory_order_relaxed);
    while (cur != 0U) {
        HelixRootNode *node = (HelixRootNode *)cur;
        uintptr_t next = (uintptr_t)node->next;
        if (atomic_compare_exchange_weak_explicit(cursor, &cur, next,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            return node;
        }
    }
    return NULL;
}

void helix_workerStwScanRoots(HelixHeap *heap, int workerId) {
    HelixStwRootScanState *st = (HelixStwRootScanState *)atomic_load_explicit(
        &heap->stwRootScanState, memory_order_acquire);
    if (st == NULL) {
        return;
    }

    HelixLocalStack markStack = {0};
    HelixLocalStack markYoungStack = {0};
    HelixSpanLocal markSpans = {0};
    HelixLiveBytesCache markLiveCache;
    HelixLiveBytesCache_Init(&markLiveCache);
    OldMarkRootCtx markRootCtx = {&markStack, &markYoungStack, &markSpans,
                                  &markLiveCache};
    HelixLocalStack rawYoungStack = {0};
    HelixLocalStack *rawYoungPtr = NULL;
    HelixRootObjectCallback onRoot = NULL;
    void *userCtx = NULL;

    if (st->isOldMarkMode) {
        HelixLocalStack_Init(&markStack, &heap->oldMarkQueue);
        HelixLocalStack_Init(&markYoungStack, &heap->oldMarkYoungQueue);
        HelixSpanLocal_Init(&markSpans, heap->oldSpanRing);
        onRoot = helix_oldMarkRootCallback;
        userCtx = &markRootCtx;
        if (st->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
            HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
            rawYoungPtr = &rawYoungStack;
        }
    }

#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixPreciseRootList localPrecise;
    bool collectPrecise = (st->preciseOut != NULL && !st->isOldMarkMode);
    if (collectPrecise) {
        HelixPreciseRootList_Init(&localPrecise);
    }
    HelixRootScanCtx ctx = {.heap = heap,
                            .committed = st->committed,
                            .pinRegions = st->pinRegions,
                            .filter = st->filter,
                            .filterGroupId = st->filterGroupId,
                            .onRoot = onRoot,
                            .userCtx = userCtx,
                            .rawYoungStack = rawYoungPtr,
                            .useYoungBits = st->useYoungBits,
                            .youngBits = st->youngBits,
                            .scannedBytes = 0ULL,
                            .preciseOut = collectPrecise ? &localPrecise : NULL,
                            .spPreciseDeferred = 0,
                            .spPrecisePinned = 0};
#else
    HelixRootScanCtx ctx = {.heap = heap,
                            .committed = st->committed,
                            .pinRegions = st->pinRegions,
                            .filter = st->filter,
                            .filterGroupId = st->filterGroupId,
                            .onRoot = onRoot,
                            .userCtx = userCtx,
                            .rawYoungStack = rawYoungPtr,
                            .useYoungBits = st->useYoungBits,
                            .youngBits = st->youngBits,
                            .scannedBytes = 0ULL};
#endif

    uint64_t localWorkUnits = 0ULL;
    const bool hasChunkedRanges = (st->rangeChunkCount > 0U);

    // 0. Steal 32 KiB chunks split from deep mutator stacks & large custom root
    //    ranges first so even a single 256 KiB recursive stack fans out across
    //    all warm GC workers at t = 0.
    if (hasChunkedRanges) {
        for (;;) {
            size_t idx = atomic_fetch_add_explicit(&st->rangeChunkCursor, 1U,
                                                   memory_order_relaxed);
            if (idx >= st->rangeChunkCount) {
                break;
            }
            HelixStwRangeChunk ch = st->rangeChunks[idx];
            if (ch.high > ch.low) {
                if (ch.isCustomRoot) {
                    HelixRoots_ScanCustomRootRange(&ctx, ch.low, ch.high);
                } else {
                    size_t words = ((uintptr_t)ch.high - (uintptr_t)ch.low) /
                                   sizeof(word_t);
                    HelixRoots_ScanConservativeRange(&ctx, (word_t **)ch.low,
                                                     words, sizeof(word_t));
                }
                localWorkUnits += 4U; // 32 KiB chunk = 4 x 8 KiB units
            }
        }
    }

    // 1. Steal mutator thread stacks & registers lock-free (zero malloc).
    MutatorThread *thread;
    while ((thread = stealNextMutator(&st->mutatorCursor)) != NULL) {
        HelixRoots_ScanThreadStackWithChunking(&ctx, thread, hasChunkedRanges);
        localWorkUnits++;
    }

    // 2. Steal custom root ranges lock-free (coordinator holds
    // customRoots.lock). Weight custom roots by scanned byte span (8 KiB/unit,
    // matching mutator stack scale) so hundreds of tiny 8-byte global
    // singletons do not distort workIF.
    size_t localCustomBytes = 0U;
    HelixRootNode *rootNode;
    while ((rootNode = stealNextCustomRoot(&st->customRootCursor)) != NULL) {
        if (rootNode->high > rootNode->low) {
            size_t bytes = (uintptr_t)rootNode->high - (uintptr_t)rootNode->low;
            if (hasChunkedRanges && bytes > HELIX_STW_RANGE_CHUNK_BYTES &&
                (((uintptr_t)rootNode->low &
                  (uintptr_t)(sizeof(word_t) - 1U)) == 0U)) {
                continue;
            }
            HelixRoots_ScanCustomRootRange(&ctx, rootNode->low, rootNode->high);
            localCustomBytes += bytes;
        }
    }
    if (localCustomBytes > 0U) {
        localWorkUnits += (uint64_t)((localCustomBytes + 8191U) / 8192U);
    }

    // 3. Steal specialObjects (BlobArrays, BoxedPtrs & SuspendedStacks VT
    //    stacks) lock-free in disjoint batches of 16 via `st->specialCursor`
    //    (`specialObjectsLock` was already released after snapshotting
    //    `specialEntries`). Accumulate scanned bytes per worker and charge at
    //    4 KiB/unit (`HELIX_STW_SPECIAL_EST_BYTES`) so tiny BoxedPtr batches do
    //    not suffer per-batch ceiling inflation while 4 KiB VT stacks preserve
    //    1 unit/VT.
    uint64_t localYoungSkipped = 0ULL;
    uint64_t localDynamicTracers = 0ULL;
    uint64_t localSpecialBytes = 0ULL;
    uint64_t localZeroSpecialBatches = 0ULL;
    HelixSpecialEntry *specialEntries = st->specialEntries;
    if (st->scanSpecials && specialEntries != NULL) {
        for (;;) {
            size_t start = atomic_fetch_add_explicit(&st->specialCursor,
                                                     HELIX_STW_SPECIAL_BATCH,
                                                     memory_order_relaxed);
            if (start >= st->specialCount) {
                break;
            }
            size_t end = start + HELIX_STW_SPECIAL_BATCH;
            if (end > st->specialCount) {
                end = st->specialCount;
            }
            uint64_t bytesBefore = ctx.scannedBytes;
            if (st->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
                helixPrefetchSpecialEntries(heap, &specialEntries[start],
                                            end - start, st->committed);
            }
            for (size_t i = start; i < end; i++) {
                if (i + 4U < end && specialEntries[i + 4U].obj != NULL) {
                    HelixSwar_PrefetchReadNT(specialEntries[i + 4U].obj);
                }
                helix_scanSpecialEntrySTW(
                    heap, &specialEntries[i], st->committed, st->pinRegions,
                    st->isOldMarkMode, st->filter, st->filterGroupId,
                    st->isOldMarkMode ? onRoot : NULL,
                    st->isOldMarkMode ? userCtx : NULL,
                    st->isOldMarkMode ? rawYoungPtr : NULL, &localYoungSkipped,
                    &ctx.scannedBytes, &localDynamicTracers
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                    ,
                    collectPrecise ? &localPrecise : NULL
#endif
                );
            }
            uint64_t batchBytes = ctx.scannedBytes - bytesBefore;
            if (batchBytes > 0ULL) {
                localSpecialBytes += batchBytes;
            } else {
                localZeroSpecialBatches++;
            }
        }
        if (localSpecialBytes > 0ULL) {
            localWorkUnits +=
                (localSpecialBytes + HELIX_STW_SPECIAL_EST_BYTES - 1ULL) /
                HELIX_STW_SPECIAL_EST_BYTES;
        }
        localWorkUnits += localZeroSpecialBatches / 16ULL;
    }

    // 4. Coordinator-only GCHooks dynamic root scan (waiting coroutine stacks).
    if (workerId == HELIX_WORKER_ID_COORDINATOR ||
        workerId == HELIX_WORKER_ID_FALLBACK) {
        GCHooks_scanDynamicRoots(HelixRoots_DynamicRootScanAdapter, &ctx);
    }

    if (localYoungSkipped > 0ULL) {
        atomic_fetch_add_explicit(&st->specialYoungSkipped, localYoungSkipped,
                                  memory_order_relaxed);
    }
    if (localDynamicTracers > 0ULL) {
        atomic_fetch_add_explicit(&st->dynamicTracerCount, localDynamicTracers,
                                  memory_order_relaxed);
    }
    if (ctx.scannedBytes > 0ULL) {
        atomic_fetch_add_explicit(&st->totalScannedBytes, ctx.scannedBytes,
                                  memory_order_relaxed);
    }
    if (st->isOldMarkMode) {
        HelixLiveBytesCache_Flush(heap, &markLiveCache);
        HelixLocalStack_Flush(&markStack);
        HelixLocalStack_Flush(&markYoungStack);
        HelixSpanLocal_Flush(&markSpans);
        if (rawYoungPtr != NULL) {
            HelixLocalStack_Flush(rawYoungPtr);
        }
    }
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    if (collectPrecise) {
        if (localPrecise.count > 0) {
            while (atomic_flag_test_and_set_explicit(&st->preciseLock,
                                                     memory_order_acquire)) {
                // spin briefly at worker exit
            }
            const bool added =
                HelixPreciseRootList_Append(st->preciseOut, &localPrecise);
            atomic_flag_clear_explicit(&st->preciseLock, memory_order_release);
            for (size_t i = 0; !added && i < localPrecise.count; i++) {
                // Out of memory: the objects stay where they are.
                const Object *obj = localPrecise.items[i].obj;
                if (obj == NULL) {
                    continue;
                }
                uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                if (objRIdx < st->committed) {
                    HelixRegion_SetCyclePinMask(
                        &heap->regions[objRIdx],
                        HelixRoots_CyclePinMaskForFilter(st->filter));
                }
            }
        }
        HelixPreciseRootList_Destroy(&localPrecise);
    }
#endif
    HelixHeap_RecordWorkerMetrics(heap, workerId, localWorkUnits,
                                  ctx.scannedBytes, 0ULL);
}

static void runStwRootScanParallel(HelixHeap *heap, bool pinRegions,
                                   bool scanSpecials, bool isOldMarkMode,
                                   HelixRootFilter filter,
                                   int32_t filterGroupId,
                                   bool useChasingThreads,
                                   void *preciseOutOpt) {
    atomic_thread_fence(memory_order_seq_cst);
    // Prime stackOverflowGuards.h's TU-local non-atomic `stackGuardPages()`
    // static cache inside HelixRoots.c (where HelixRoots_ScanThreadStack runs)
    // once on the coordinator before waking parallel STW workers.
    HelixRoots_PrimeStackGuardCache();
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        atomic_fetch_add_explicit(&heap->youngRootScans, 1U,
                                  memory_order_relaxed);
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint64_t youngBits[HELIX_YOUNG_BITSET_WORDS];
    bool useYoungBits = (filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                         committed <= HELIX_YOUNG_BITSET_MAX_REGIONS);
    if (useYoungBits) {
        HelixRoots_BuildReadOnlyYoungBits(heap, committed, youngBits);
    }

    size_t mutatorCount = 0U;
    HelixMutatorThreads_ForEach(t) {
        (void)t;
        mutatorCount++;
    }

    HelixSpecialEntry *specialEntries = NULL;
    size_t specialCount = 0U;
    if (scanSpecials) {
        HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
        atomic_store_explicit(&heap->stwResumedSpecials, 0U,
                              memory_order_relaxed);
        // Snapshot `(specialObjects, specialObjectCount)` and immediately
        // release `specialObjectsLock` before waking parallel STW workers (all
        // mutators & GC workers are parked at STW).
        helix_mutex_lock(&heap->specialObjectsLock);
        specialEntries = heap->specialObjects;
        specialCount = heap->specialObjectCount;
        helix_mutex_unlock(&heap->specialObjectsLock);
    }
    mutex_lock(&heap->customRoots.lock);
    size_t customCount = 0U;
    size_t customBytes = 0U;
    for (HelixRootNode *it = heap->customRoots.head; it != NULL;
         it = it->next) {
        customCount++;
        if (it->high > it->low) {
            customBytes += (uintptr_t)it->high - (uintptr_t)it->low;
        }
    }

    HelixStwRootScanState st;
    st.committed = committed;
    st.pinRegions = pinRegions;
    st.scanSpecials = scanSpecials;
    st.isOldMarkMode = isOldMarkMode;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    st.preciseOut = (HelixPreciseRootList *)preciseOutOpt;
    atomic_flag_clear_explicit(&st.preciseLock, memory_order_relaxed);
#else
    (void)preciseOutOpt;
#endif
    st.filter = filter;
    st.filterGroupId = filterGroupId;
    st.useYoungBits = useYoungBits;
    st.youngBits = useYoungBits ? youngBits : NULL;
    st.specialEntries = specialEntries;
    atomic_init(&st.mutatorCursor, (uintptr_t)helixMutatorThreads);
    atomic_init(&st.customRootCursor, (uintptr_t)heap->customRoots.head);
    atomic_init(&st.specialCursor, 0U);
    st.specialCount = specialCount;
    atomic_init(&st.rangeChunkCursor, 0U);
    st.rangeChunkCount = 0U;
    atomic_init(&st.specialYoungSkipped, 0ULL);
    atomic_init(&st.totalScannedBytes, 0ULL);
    atomic_init(&st.dynamicTracerCount, 0ULL);

    // Split any deep mutator stack or custom root range (> 32 KiB) into
    // 32 KiB stealable chunks when warm helper workers exist (zero malloc).
    size_t chunkedStackBytes = 0U;
    if (atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire) >
        0) {
        bool overflow = false;
        HelixMutatorThreads_ForEach(t) {
            size_t avail = HELIX_STW_MAX_RANGE_CHUNKS - st.rangeChunkCount;
            size_t added = HelixRoots_CollectLargeThreadStackChunks(
                t, &st.rangeChunks[st.rangeChunkCount], avail,
                &chunkedStackBytes);
            if (added == SIZE_MAX) {
                overflow = true;
                break;
            }
            st.rangeChunkCount += added;
        }
        if (!overflow) {
            for (HelixRootNode *it = heap->customRoots.head; it != NULL;
                 it = it->next) {
                if (it->high <= it->low)
                    continue;
                uintptr_t lo = (uintptr_t)it->low;
                uintptr_t hi = (uintptr_t)it->high;
                if ((lo & (uintptr_t)(sizeof(word_t) - 1U)) != 0U) {
                    continue;
                }
                size_t bytes = hi - lo;
                if (bytes <= HELIX_STW_RANGE_CHUNK_BYTES)
                    continue;
                size_t need = (bytes + HELIX_STW_RANGE_CHUNK_BYTES - 1U) /
                                  HELIX_STW_RANGE_CHUNK_BYTES +
                              1U;
                if (st.rangeChunkCount + need > HELIX_STW_MAX_RANGE_CHUNKS) {
                    overflow = true;
                    break;
                }
                const uintptr_t wordMask = ~(uintptr_t)(sizeof(word_t) - 1U);
                for (uintptr_t p = lo; p < hi;) {
                    uintptr_t cEnd;
                    if (hi - p <= HELIX_STW_RANGE_CHUNK_BYTES) {
                        cEnd = hi;
                    } else {
                        cEnd = (p + HELIX_STW_RANGE_CHUNK_BYTES) & wordMask;
                        if (cEnd <= p) {
                            cEnd = hi;
                        }
                    }
                    st.rangeChunks[st.rangeChunkCount].low = (void *)p;
                    st.rangeChunks[st.rangeChunkCount].high = (void *)cEnd;
                    st.rangeChunks[st.rangeChunkCount].isCustomRoot = true;
                    st.rangeChunkCount++;
                    p = cEnd;
                }
            }
        }
        if (overflow) {
            st.rangeChunkCount = 0U;
            chunkedStackBytes = 0U;
        }
    }

    size_t specialBatches =
        scanSpecials ? ((specialCount + HELIX_STW_SPECIAL_BATCH - 1U) /
                        HELIX_STW_SPECIAL_BATCH)
                     : 0U;
    // Self-calibrating Roofline STW wakeup gate: 1 worker scans ~128 KiB of
    // root slots in ~30-40 us (matching OS condvar wakeup latency).
    // - When `specialObjects` has not changed since the last calibrated scan
    //   (`lastStwRootScanBytes > 0` — eagerly reset to 0 on any registration/
    //   re-registration, on any dynamic ObjectTracer owner, and on Full STW),
    //   use measured scanned bytes so hundreds of tiny fixed-size BlobArrays
    //   stay single-threaded.
    // - Otherwise fall back immediately to the conservative 4 KiB/special
    //   estimate for immediate multi-core fanout with zero 1-cycle lag.
    size_t baseBytes = mutatorCount * HELIX_STW_MUTATOR_EST_BYTES +
                       chunkedStackBytes + customBytes;
    size_t prevScanBytes =
        atomic_load_explicit(&heap->lastStwRootScanBytes, memory_order_relaxed);
    size_t prevSpecialCount =
        atomic_load_explicit(&heap->lastStwSpecialCount, memory_order_relaxed);
    size_t prevMutatorCount =
        atomic_load_explicit(&heap->lastStwMutatorCount, memory_order_relaxed);
    size_t estScanBytes;
    if (scanSpecials && prevScanBytes > 0U &&
        specialCount <= prevSpecialCount &&
        mutatorCount <= prevMutatorCount + 4U) {
        estScanBytes = baseBytes > prevScanBytes ? baseBytes : prevScanBytes;
    } else {
        estScanBytes = baseBytes + specialCount * HELIX_STW_SPECIAL_EST_BYTES;
    }
    size_t workUnits = (estScanBytes + HELIX_STW_ROOT_WAKEUP_BYTES - 1U) /
                       HELIX_STW_ROOT_WAKEUP_BYTES;
    size_t maxStealable =
        mutatorCount + specialBatches + customCount + st.rangeChunkCount;
    if (workUnits > maxStealable) {
        workUnits = maxStealable;
    }
    if (workUnits == 0U && maxStealable > 0U) {
        workUnits = 1U;
    }

    // Inside STW all mutators are parked (zero mutator contention): burst to
    // all hardware cores whenever scanning >= 1024 specialObjects (thousands
    // of parked virtual threads) to slash STW root-scan latency.
    bool stwBurst =
        useChasingThreads || (scanSpecials && specialCount >= 1024U);
    atomic_store_explicit(&heap->stwRootScanState, (void *)&st,
                          memory_order_release);
    HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_SCAN_ROOTS, workUnits,
                                 stwBurst);
    atomic_store_explicit(&heap->stwRootScanState, NULL, memory_order_release);

    if (scanSpecials) {
        uint64_t skippedNow =
            atomic_load_explicit(&st.specialYoungSkipped, memory_order_relaxed);
        uint64_t dynamicTracersNow =
            atomic_load_explicit(&st.dynamicTracerCount, memory_order_relaxed);
        uint64_t measuredBytes =
            atomic_load_explicit(&st.totalScannedBytes, memory_order_relaxed);
        // Only calibrate from unskipped scans containing fixed-size specials
        // (no variable-depth ObjectTracer / VT stacks) on full/young-only
        // filters so neither VT Epoch Young-clean-skip nor mid-cycle VT stack
        // depth growth can under-provision a subsequent STW root scan.
        if (dynamicTracersNow > 0ULL) {
            atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&heap->lastStwSpecialCount, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&heap->lastStwMutatorCount, 0U,
                                  memory_order_relaxed);
        } else if (skippedNow == 0ULL && measuredBytes > 0ULL &&
                   filterGroupId < 0 &&
                   (filter == HELIX_ROOT_FILTER_ALL ||
                    filter == HELIX_ROOT_FILTER_YOUNG_ONLY)) {
            atomic_store_explicit(&heap->lastStwRootScanBytes,
                                  (size_t)measuredBytes, memory_order_relaxed);
            atomic_store_explicit(&heap->lastStwSpecialCount, specialCount,
                                  memory_order_relaxed);
            atomic_store_explicit(&heap->lastStwMutatorCount, mutatorCount,
                                  memory_order_relaxed);
        }
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
            atomic_store_explicit(&heap->lastStwSpecialYoungSkipped, skippedNow,
                                  memory_order_release);
        }
    }
    mutex_unlock(&heap->customRoots.lock);
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
#define HELIX_RELOCATE_PREFETCH 8U
#define HELIX_RELOCATE_BATCH 64U
// Slots that are worth one more worker; fewer take less time than a wake-up.
#define HELIX_RELOCATE_SLOTS_PER_WORKER 256U

// Moves the objects of a batch of slots at a time and updates the slots. Any
// number of workers may run it on the same state.
HELIX_INTERNAL void helix_workerStwRelocateRoots(HelixHeap *heap) {
    HelixStwRelocateState *st = (HelixStwRelocateState *)atomic_load_explicit(
        &heap->stwRelocateState, memory_order_acquire);
    if (st == NULL) {
        return;
    }
    const HelixPreciseRootSlot *const items = st->roots->items;
    const size_t count = st->roots->count;
    HelixYoungPlabSet rootYoungPlabs;
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        rootYoungPlabs.byAge[a] = (HelixAllocBuffer){0, 0, 0, UINT32_MAX, 0};
    }
    HelixAllocBuffer rootOldPlab = {0, 0, 0, UINT32_MAX, 0};
    // Copies are queued a chunk at a time instead of one by one under a lock.
    HelixLocalStack youngStack;
    HelixLocalStack_Init(&youngStack, &heap->youngWorkQueue);
    YoungSlotCtx youngCtx = {.youngStack = &youngStack};
    size_t forwarded = 0;
    for (;;) {
        size_t i = atomic_fetch_add_explicit(&st->cursor, HELIX_RELOCATE_BATCH,
                                             memory_order_relaxed);
        if (i >= count) {
            break;
        }
        const size_t batchEnd =
            count - i > HELIX_RELOCATE_BATCH ? i + HELIX_RELOCATE_BATCH : count;
        for (; i < batchEnd; i++) {
            const HelixPreciseRootSlot *entry = &items[i];
            // Slots of many parked stacks point to objects all over the heap.
            if (i + HELIX_RELOCATE_PREFETCH < batchEnd) {
                __builtin_prefetch(items[i + HELIX_RELOCATE_PREFETCH].obj, 1);
                __builtin_prefetch(items[i + HELIX_RELOCATE_PREFETCH].slot, 1);
            }
            if (entry->slot == NULL || entry->obj == NULL) {
                continue;
            }
            // Several entries can name the same slot. Once it is updated the
            // others skip it, and workers that update it at the same time
            // store the same address.
            if ((uintptr_t)__atomic_load_n(entry->slot, __ATOMIC_RELAXED) !=
                entry->origWord) {
                continue;
            }
            uint32_t rIdx = HelixHeap_RegionIndex(
                heap, entry->isDerived ? entry->origBase : entry->origWord);
            uint8_t cset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_relaxed);
            if (cset != HELIX_CSET_YOUNG && cset != HELIX_CSET_OLD) {
                continue;
            }
            // A stack that sleeps from one pause to the next is likely to
            // sleep on. With its objects in the Old generation at once, the
            // next pauses neither move them again nor scan the stack.
            youngCtx.promote = entry->isAsleep;
            Object *fwd = helix_evacuateObjectImpl(
                heap, entry->obj,
                cset == HELIX_CSET_YOUNG ? &rootYoungPlabs : NULL, &rootOldPlab,
                NULL, &youngCtx, st->inOldPhase4EvacWorker, true, NULL);
            if (fwd != entry->obj) {
                uintptr_t moved = (uintptr_t)fwd;
                if (entry->isDerived) {
                    moved += entry->origWord - entry->origBase;
                }
                __atomic_store_n(entry->slot, (void *)moved, __ATOMIC_RELAXED);
                forwarded++;
            }
        }
    }
    HelixLocalStack_Flush(&youngStack);
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        HelixHeap_RetirePlab(heap, &rootYoungPlabs.byAge[a]);
    }
    HelixHeap_RetirePlab(heap, &rootOldPlab);
    atomic_fetch_add_explicit(&st->forwarded, forwarded, memory_order_relaxed);
}

size_t HelixRoots_RelocatePreciseRootSlotsSTW(HelixHeap *heap,
                                              HelixPreciseRootList *roots,
                                              bool inOldPhase4EvacWorker) {
    if (roots == NULL || roots->count == 0) {
        return 0;
    }
    HelixStwRelocateState st = {.roots = roots,
                                .inOldPhase4EvacWorker = inOldPhase4EvacWorker};
    atomic_init(&st.cursor, 0U);
    atomic_init(&st.forwarded, 0U);
    atomic_store_explicit(&heap->stwRelocateState, (void *)&st,
                          memory_order_release);
    const size_t workUnits = roots->count / HELIX_RELOCATE_SLOTS_PER_WORKER;
    if (workUnits > 1U) {
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_RELOCATE_ROOTS,
                                     workUnits, /*useChasingThreads=*/true);
    } else {
        helix_workerStwRelocateRoots(heap);
    }
    atomic_store_explicit(&heap->stwRelocateState, NULL, memory_order_release);
    const size_t forwarded =
        atomic_load_explicit(&st.forwarded, memory_order_relaxed);
    HelixRoots_RecordRelocateStats(roots->count, forwarded,
                                   inOldPhase4EvacWorker ? 1 : 0);
    return forwarded;
}

void HelixRoots_ScanAllAndSpecialsSTWCollectPrecise(
    HelixHeap *heap, bool pinRegions, HelixRootFilter filter,
    int32_t filterGroupId, HelixPreciseRootList *preciseOut) {
    runStwRootScanParallel(heap, pinRegions, /*scanSpecials=*/true,
                           /*isOldMarkMode=*/false, filter, filterGroupId,
                           false, preciseOut);
}
#endif

void HelixRoots_ScanAllAndSpecialsSTW(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId) {
    runStwRootScanParallel(heap, pinRegions, /*scanSpecials=*/true,
                           /*isOldMarkMode=*/false, filter, filterGroupId,
                           false, NULL);
}

void HelixRoots_ScanOldMarkRootsSTW(HelixHeap *heap, bool pinRegions,
                                    bool scanSpecials, HelixRootFilter filter,
                                    bool useChasingThreads) {
    runStwRootScanParallel(heap, pinRegions, scanSpecials,
                           /*isOldMarkMode=*/true, filter, -1,
                           useChasingThreads, NULL);
}

#endif // defined(SCALANATIVE_GC_HELIX)

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixRoots.h"
#include "HelixCollectorInternal.h"
#include "HelixStackWatermark.h"
#include <stdatomic.h>

#define HELIX_STW_SPECIAL_BATCH 64U

// =============================================================================
// Special Objects (BlobArrays & Suspended Virtual-Thread Stacks) Scanning
// =============================================================================
static void helix_scanObjectConservativeFieldsEx(
    HelixHeap *heap, Object *obj, uint32_t committed, bool pinRegions,
    bool allowObjectTracer, bool skipAboveTams, bool trackMovableRawPtr,
    bool deferAllOldMarkRoots, uint8_t rawPtrFollowDepth,
    uint8_t pinnedTenureAge, HelixRootFilter filter, int32_t filterGroupId,
    const uint64_t *groupBits, uintptr_t *seenWords,
    HelixRootObjectCallback onObj, void *userCtx,
    HelixLocalStack *rawYoungStack, HelixDeferredRootsWriter *deferredOldWriter,
    bool recordOldPins, bool *outScannedAnyRange, bool *outHitYoungGen,
    uint32_t *outYoungPinR0, uint32_t *outYoungPinR1, bool *outYoungPinOverflow,
    uint32_t *outOldPinR, bool *outOldPinOverflow, uint64_t *outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    ,
    HelixPreciseRootList *preciseOut
#endif
);

static inline void helixSpecialRecordYoungPinnedRootWordSTW(SpecialScanCtx *ctx,
                                                            HelixHeap *heap,
                                                            uintptr_t w) {
    if (ctx->seenWords != NULL) {
        size_t slot = ((size_t)(w >> HELIX_ALLOC_ALIGNMENT_SHIFT) ^
                       (size_t)(w >> (HELIX_ALLOC_ALIGNMENT_SHIFT + 8U))) &
                      (HELIX_STW_OLD_MARK_SEEN_SLOTS - 1U);
        if (ctx->seenWords[slot] == w) {
            return;
        }
        ctx->seenWords[slot] = w;
    }
    HelixHeap_RecordYoungPinnedRootWordSTW(heap, w);
}

static inline void helixRecordOldPinRegion(SpecialScanCtx *ctx, uint32_t rIdx) {
    if (ctx->oldPinOverflow) {
        return;
    }
    uint8_t n = ctx->oldPinCount;
    for (uint8_t k = 0U; k < n; k++) {
        if (ctx->oldPinR[k] == rIdx) {
            return;
        }
    }
    if (n < HELIX_SPECIAL_OLD_PIN_CACHE_CAP) {
        ctx->oldPinR[n] = rIdx;
        ctx->oldPinCount = (uint8_t)(n + 1U);
    } else {
        ctx->oldPinOverflow = true;
    }
}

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
                /*trackMovableRawPtr=*/false, /*deferAllOldMarkRoots=*/false,
                (uint8_t)(ctx->rawPtrFollowDepth + 1U), 0U, ctx->filter,
                ctx->filterGroupId, ctx->groupBits, NULL, NULL, NULL, NULL,
                NULL, false, NULL, outHitYoung, NULL, NULL, NULL, NULL, NULL,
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
        ctx->filter != HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG &&
        UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
        HelixRegionState rawSt = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (!HelixRegion_IsInactiveState(rawSt)) {
            bool rawHitYoung = false;
            helixPinRawPtrFromSpecialWord(
                ctx, r, w,
                (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) ? &rawHitYoung
                                                              : NULL);
            if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
                ctx->youngPinOverflow = true;
                if (rawHitYoung) {
                    ctx->hitYoungGen = true;
                }
            }
        }
    }
    if (ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        if (ctx->seenWords != NULL) {
            size_t slot = ((size_t)(w >> HELIX_ALLOC_ALIGNMENT_SHIFT) ^
                           (size_t)(w >> (HELIX_ALLOC_ALIGNMENT_SHIFT + 8U))) &
                          (HELIX_STW_OLD_MARK_SEEN_SLOTS - 1U);
            if (ctx->seenWords[slot] == w) {
                return;
            }
            ctx->seenWords[slot] = w;
        }
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st)) {
            return;
        }
        // Defer pre-TAMS root words to `rawYoungStack` for parallel resolution
        // immediately after STW release while `youngGcBlocked == true` keeps
        // all pre-TAMS regions fixed. When shadow checkmark verification is
        // active (`!deferAllOldMarkRoots`), only unmaterialized Young regions
        // are deferred so `CheckmarkFilterPostInitRootsSTW` sees BM_FULL roots
        // eagerly in `liveBitmap`.
        if (ctx->rawYoungStack != NULL &&
            (ctx->deferAllOldMarkRoots ||
             ((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
              atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                  HELIX_BM_FULL))) {
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            if (w < tams) {
                HelixLocalStack_Push(ctx->rawYoungStack, (void *)w);
            }
            return;
        }
        if (!ctx->pinRegions && (w & ~HELIX_ALLOC_ALIGNMENT_MASK) == 0U &&
            HelixBitmap_TestRelaxed(&heap->liveBitmap,
                                    HelixHeap_GranuleIndex(heap, w))) {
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
            if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                UNLIKELY(HelixRegion_HasFlag(&heap->regions[objRIdx],
                                             HELIX_REGION_FLAG_YOUNG_EAGER))) {
                objRIdx = HelixHeap_SpanHeadId(heap, objRIdx);
                ctx->hitYoungGen = true;
                ctx->youngPinOverflow = true;
            }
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
    // 8-wide 64B cache-line SIMD in-heap filtering + L1 region-bitmap prefilter
    // (`youngRegionBitmap | rawPtrRegionBitmap`) + O(1) `w < r->top` pinning.
    // PITFALL: MUST filter with `(youngRegionBitmap | rawPtrRegionBitmap)`
    // (which INCLUDES already-pinned Young/Survivor regions) and NEVER with
    // `stwYoungRootBitmap` (which skips pinned regions): Coroutine B sharing a
    // pinned Young region with Coroutine A MUST still record `hitYoungGen`,
    // `youngPinR0/R1`, and `HELIX_REGION_FLAG_YOUNG_VT_PIN` so it NEVER falsely
    // skips replaying that pin on subsequent Init-Young STWs. Also follow any
    // stack-ephemeral `BoxedPtr` in a `HELIX_REGION_FLAG_RAW_PTR` region to pin
    // its target Young/Survivor (forcing `youngPinOverflow = true` so RawPtr
    // indirections always take the full scan).
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY && ctx->pinRegions &&
        ctx->onObj == NULL && !ctx->skipAboveTams) {
        const atomic_uint_fast64_t *const youngBmp = heap->youngRegionBitmap;
        const atomic_uint_fast64_t *const rawBmp = heap->rawPtrRegionBitmap;
        const atomic_uint_fast64_t *const eagerBmp =
            (HelixHeap_YoungEagerLeafRegions(heap) > 0U)
                ? heap->youngEagerLeafBitmap
                : NULL;
        const bool useYoungOrRawBmp = (youngBmp != NULL && rawBmp != NULL);
        HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w, {
            uint32_t rIdx = (uint32_t)((w - heapBase) >> regionShift);
            if (rIdx >= committed)
                continue;
            if (LIKELY(useYoungOrRawBmp)) {
                size_t wi = (size_t)rIdx >> 6;
                uint64_t bits =
                    atomic_load_explicit(&youngBmp[wi], memory_order_relaxed) |
                    atomic_load_explicit(&rawBmp[wi], memory_order_relaxed) |
                    (eagerBmp != NULL ? atomic_load_explicit(
                                            &eagerBmp[wi], memory_order_relaxed)
                                      : 0ULL);
                if (((bits >> (rIdx & 63u)) & 1ULL) == 0ULL) {
                    continue;
                }
            }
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
                        ctx->youngPinOverflow = true;
                    }
                } else if (UNLIKELY(HelixRegion_HasFlag(
                               r, HELIX_REGION_FLAG_YOUNG_EAGER))) {
                    uintptr_t rTop =
                        atomic_load_explicit(&r->top, memory_order_relaxed);
                    if (w < rTop) {
                        uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                        HelixRegion *hr = &regions[headId];
                        if ((atomic_load_explicit(&hr->cyclePinned,
                                                  memory_order_relaxed) &
                             HELIX_CYCLE_PIN_YOUNG) == 0U) {
                            HelixRegion_SetCyclePinMask(hr,
                                                        HELIX_CYCLE_PIN_YOUNG);
                        }
                        ctx->hitYoungGen = true;
                        ctx->youngPinOverflow = true;
                    }
                }
                continue;
            }
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (w >= rTop)
                continue;
            if ((atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) &
                 HELIX_CYCLE_PIN_YOUNG) == 0U) {
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
            }
            if (!isRawPtrRegion &&
                HelixHeap_ShouldCaptureYoungPinnedRootSTW(heap, r)) {
                helixSpecialRecordYoungPinnedRootWordSTW(ctx, heap, w);
            }
            if (UNLIKELY(isRawPtrRegion)) {
                ctx->hitYoungGen = true;
                ctx->youngPinOverflow = true;
                helixPinRawPtrFromSpecialWord(ctx, r, w, NULL);
            } else {
                if (ctx->pinnedTenureAge > 0U) {
                    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_YOUNG_VT_PIN);
                }
                uint8_t rAge =
                    atomic_load_explicit(&r->age, memory_order_relaxed);
                uint32_t permPins = atomic_load_explicit(&r->permanentPinCount,
                                                         memory_order_relaxed);
                bool isYoungLeafProbeable =
                    HelixHeap_HasYoungPinProbeBitmap(heap) &&
                    HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
                if (!HelixPolicy_WillPinnedRegionTenureThisStw(
                        false, rAge, ctx->pinnedTenureAge,
                        isYoungLeafProbeable ? 0U : permPins, false)) {
                    ctx->hitYoungGen = true;
                    if (ctx->youngPinR0 == UINT32_MAX ||
                        ctx->youngPinR0 == rIdx) {
                        ctx->youngPinR0 = rIdx;
                    } else if (ctx->youngPinR1 == UINT32_MAX ||
                               ctx->youngPinR1 == rIdx) {
                        ctx->youngPinR1 = rIdx;
                    } else {
                        ctx->youngPinOverflow = true;
                    }
                }
            }
        });
        return;
    }

    // Fast path for Init-Group-g STW (`OLD_GROUP + pinRegions + onObj ==
    // NULL`): 8-wide 64B cache-line SIMD in-heap filtering + L1 `groupBits`
    // prefilter skips 99%+ of non-group pointers on dormant VT stacks with zero
    // `HelixRegion` descriptor misses.
    if (ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP && ctx->pinRegions &&
        ctx->onObj == NULL && !ctx->skipAboveTams) {
        const uint64_t *const groupBits = ctx->groupBits;
        const int32_t targetGroupId = ctx->filterGroupId;
        HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w, {
            uint32_t rIdx = (uint32_t)((w - heapBase) >> regionShift);
            if (rIdx >= committed)
                continue;
            if (LIKELY(groupBits != NULL &&
                       ((groupBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) ==
                           0ULL)) {
                continue;
            }
            HelixRegion *r = &regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR) &&
                         !HelixRegion_IsInactiveState(st))) {
                helixPinRawPtrFromSpecialWord(ctx, r, w, NULL);
            }
            if (st != HELIX_REGION_OLD ||
                atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                    targetGroupId ||
                HelixRegion_StaysInOldGroup(r)) {
                continue;
            }
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (w < rTop) {
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_OLD_GROUP);
            }
        });
        return;
    }

    // Fast path for Init-Old-Mark STW (`OLD_MARK_DEFER_YOUNG` without shadow
    // checkmark): 8-wide 64B cache-line SIMD filtering for BOTH plain-root
    // (`deferAllOldMarkRoots`, e.g. Young owners) AND per-owner deferred Old
    // owners (`deferredOldWriter != NULL`, e.g. 20k Old SuspendedStacks).
    // - Deferred Old/Humongous pre-TAMS words go to
    //   `HelixDeferredRoots_NoteRawOldWord` for concurrent resolution during
    //   Phase 1 Mark (eliminating ~150k random `FindObjectContaining` /
    //   `liveBitmap` DRAM misses inside STW while preserving dead-VT reclaim).
    // - Pre-TAMS Young/Survivor words go to `rawYoungStack` for parallel
    //   post-STW resolution while `youngGcBlocked == true`.
    // PITFALL: When `ctx->recordOldPins` is true, record EVERY active touched
    // region (OLD/YOUNG/SURVIVOR, setting `oldPinOverflow = true` on RAW_PTR or
    // >6 distinct regions) STRICTLY BEFORE any worker-wide `seenWords` dedup!
    // Otherwise VT #2 sharing an Old region with VT #1 would omit that region
    // from VT #2's `oldPinR[]` cache and under-pin Group `g` if VT #1 later
    // resumed.
    if (ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG &&
        !ctx->pinRegions && !ctx->skipAboveTams && ctx->rawYoungStack != NULL &&
        (ctx->deferAllOldMarkRoots || ctx->deferredOldWriter != NULL)) {
        HelixDeferredRootsWriter *const deferredWriter = ctx->deferredOldWriter;
        uintptr_t *const seenWords =
            (deferredWriter != NULL) ? NULL : ctx->seenWords;
        HelixLocalStack *const rawStack = ctx->rawYoungStack;
        const bool recordOldPins = ctx->recordOldPins;
        HELIX_SIMD_FOR_EACH_HEAP_WORD(cur, end, heapBase, heapSpan, w, {
            uint32_t rIdx = (uint32_t)((w - heapBase) >> regionShift);
            if (rIdx >= committed)
                continue;
            HelixRegion *r = &regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (HelixRegion_IsInactiveState(st))
                continue;
            if (recordOldPins) {
                if (UNLIKELY(
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
                    ctx->oldPinOverflow = true;
                } else if (st == HELIX_REGION_OLD || st == HELIX_REGION_YOUNG ||
                           st == HELIX_REGION_YOUNG_SURVIVOR) {
                    helixRecordOldPinRegion(ctx, rIdx);
                }
            }
            if (seenWords != NULL) {
                size_t slot =
                    ((size_t)(w >> HELIX_ALLOC_ALIGNMENT_SHIFT) ^
                     (size_t)(w >> (HELIX_ALLOC_ALIGNMENT_SHIFT + 8U))) &
                    (HELIX_STW_OLD_MARK_SEEN_SLOTS - 1U);
                if (seenWords[slot] == w) {
                    continue;
                }
                seenWords[slot] = w;
            }
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            if (w >= tams)
                continue;
            if (deferredWriter != NULL &&
                (st == HELIX_REGION_OLD || st == HELIX_REGION_HUMONGOUS_START ||
                 st == HELIX_REGION_HUMONGOUS_CONT)) {
                HelixDeferredRoots_NoteRawOldWord(heap, w, deferredWriter);
            } else {
                HelixLocalStack_Push(rawStack, (void *)w);
            }
        });
        return;
    }

    // General 8-wide 64B cache-line SIMD conservative scan (Final Mark, Full
    // STW, Checkmark Init-Mark).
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
    bool deferAllOldMarkRoots, uint8_t rawPtrFollowDepth,
    uint8_t pinnedTenureAge, HelixRootFilter filter, int32_t filterGroupId,
    const uint64_t *groupBits, uintptr_t *seenWords,
    HelixRootObjectCallback onObj, void *userCtx,
    HelixLocalStack *rawYoungStack, HelixDeferredRootsWriter *deferredOldWriter,
    bool recordOldPins, bool *outScannedAnyRange, bool *outHitYoungGen,
    uint32_t *outYoungPinR0, uint32_t *outYoungPinR1, bool *outYoungPinOverflow,
    uint32_t *outOldPinR, bool *outOldPinOverflow, uint64_t *outScannedBytes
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
        .deferAllOldMarkRoots = deferAllOldMarkRoots,
        .filter = filter,
        .filterGroupId = filterGroupId,
        .onObj = onObj,
        .userCtx = userCtx,
        .rawYoungStack = rawYoungStack,
        .deferredOldWriter = deferredOldWriter,
        .groupBits = groupBits,
        .seenWords = seenWords,
        .scannedAnyRange = false,
        .hitYoungGen = false,
        .youngPinOverflow = false,
        .recordOldPins = recordOldPins,
        .oldPinOverflow = false,
        .oldPinCount = 0U,
        .rawPtrFollowDepth = rawPtrFollowDepth,
        .pinnedTenureAge = pinnedTenureAge,
        .youngPinR0 = UINT32_MAX,
        .youngPinR1 = UINT32_MAX,
        .oldPinR = {UINT32_MAX, UINT32_MAX, UINT32_MAX, UINT32_MAX, UINT32_MAX,
                    UINT32_MAX},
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
            helix_scanSpecialConservativeRange(&sctx, start, start + limit);
        }
        if (outScannedAnyRange != NULL)
            *outScannedAnyRange = sctx.scannedAnyRange;
        if (outHitYoungGen != NULL)
            *outHitYoungGen = sctx.hitYoungGen;
        if (outYoungPinR0 != NULL)
            *outYoungPinR0 = sctx.youngPinR0;
        if (outYoungPinR1 != NULL)
            *outYoungPinR1 = sctx.youngPinR1;
        if (outYoungPinOverflow != NULL)
            *outYoungPinOverflow = sctx.youngPinOverflow;
        if (outOldPinR != NULL) {
            for (uint32_t k = 0U; k < HELIX_SPECIAL_OLD_PIN_CACHE_CAP; k++) {
                outOldPinR[k] = sctx.oldPinR[k];
            }
        }
        if (outOldPinOverflow != NULL)
            *outOldPinOverflow = sctx.oldPinOverflow;
        if (outScannedBytes != NULL)
            *outScannedBytes += sctx.scannedBytes;
        return;
    }

    // Raw pointer fields in refFieldOffsets second section (or O(1) inline
    // `fields[0]` fast path for `RTTI_FLAG_SINGLE_RAW_PTR_AT_0` classes such as
    // `scala.scalanative.unsafe.Ptr`, avoiding `refFieldOffsets` chase).
    int32_t singleOff[2] = {(int32_t)sizeof(ObjectHeader), LAST_FIELD_OFFSET};
    const int32_t *rawOffs = NULL;
    if (LIKELY(HelixObject_HasSingleRawPtrAt0(rtti))) {
        rawOffs = singleOff;
    } else if (rtti->refFieldOffsets != NULL) {
        const int32_t *offsets = rtti->refFieldOffsets;
        int i = 0;
        while (offsets[i] != LAST_FIELD_OFFSET)
            i++;
        rawOffs = &offsets[i + 1];
    }
    if (rawOffs != NULL) {
        if (UNLIKELY(trackMovableRawPtr && rawOffs[0] != LAST_FIELD_OFFSET &&
                     atomic_load_explicit(&heap->oldGcActive,
                                          memory_order_acquire))) {
            HelixHeap_RegisterRawPtrOwnerForOldMark(heap, obj);
        }
        for (int i = 0; rawOffs[i] != LAST_FIELD_OFFSET; i++) {
            sctx.scannedBytes += 32ULL;
            uintptr_t w = atomic_load_explicit(
                (_Atomic(uintptr_t) *)((uint8_t *)obj + rawOffs[i]),
                memory_order_relaxed);
            if (HelixHeap_ContainsAddr(heap, w)) {
                // PITFALL: Do NOT set `sctx.oldPinOverflow = true` before
                // `HelixHeap_ContainsAddr(heap, w)`! `SuspendedStacks` places
                // its off-heap `fields[0]` (`capturedStackBuf` handle) in
                // `refFieldOffsets`'s second section; unconditionally flagging
                // overflow here would disable `oldPinHandle` caching for 100%
                // of dormant virtual threads. For cacheable owners
                // (`helixIsCacheableObjectTracerOwner`), `fields[0]` is the
                // sole section-2 raw pointer field, so an off-heap `w` cannot
                // turn into an in-heap pointer while `fields[0] ==
                // oldPinHandle`.
                sctx.oldPinOverflow = true;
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
                if (pinRegions && onObj == NULL &&
                    filter != HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG &&
                    UNLIKELY(
                        HelixRegion_HasFlag(wr, HELIX_REGION_FLAG_RAW_PTR))) {
                    HelixRegionState rawSt =
                        (HelixRegionState)atomic_load_explicit(
                            &wr->state, memory_order_relaxed);
                    if (!HelixRegion_IsInactiveState(rawSt)) {
                        bool rawHitYoung = false;
                        helixPinRawPtrFromSpecialWord(
                            &sctx, wr, w,
                            (filter == HELIX_ROOT_FILTER_YOUNG_ONLY)
                                ? &rawHitYoung
                                : NULL);
                        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
                            sctx.youngPinOverflow = true;
                            if (rawHitYoung) {
                                sctx.hitYoungGen = true;
                            }
                        }
                    }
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
                            sctx.youngPinOverflow = true;
                            // A permanent pin is not enough: this collection
                            // takes back a leaf region that has nothing else
                            // once it finds no object in it alive, and no one
                            // else follows this word.
                            if ((atomic_load_explicit(&wr->cyclePinned,
                                                      memory_order_relaxed) &
                                 HELIX_CYCLE_PIN_YOUNG) == 0U) {
                                HelixRegion_SetCyclePinMask(
                                    wr, HELIX_CYCLE_PIN_YOUNG);
                            }
                            if (HelixHeap_ShouldCaptureYoungPinnedRootSTW(heap,
                                                                          wr)) {
                                helixSpecialRecordYoungPinnedRootWordSTW(
                                    &sctx, heap, w);
                            }
                        }
                    } else if (!HelixRegion_IsInactiveState(wst) &&
                               UNLIKELY(HelixRegion_HasFlag(
                                   wr, HELIX_REGION_FLAG_YOUNG_EAGER))) {
                        uintptr_t rTop = atomic_load_explicit(
                            &wr->top, memory_order_relaxed);
                        if (w < rTop) {
                            uint32_t headId = HelixHeap_SpanHeadId(heap, wRIdx);
                            HelixRegion *hr = &heap->regions[headId];
                            sctx.hitYoungGen = true;
                            sctx.youngPinOverflow = true;
                            if ((atomic_load_explicit(&hr->cyclePinned,
                                                      memory_order_relaxed) &
                                 HELIX_CYCLE_PIN_YOUNG) == 0U) {
                                HelixRegion_SetCyclePinMask(
                                    hr, HELIX_CYCLE_PIN_YOUNG);
                            }
                        }
                    }
                    continue;
                }
                if (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
                    if (seenWords != NULL) {
                        size_t slot =
                            ((size_t)(w >> HELIX_ALLOC_ALIGNMENT_SHIFT) ^
                             (size_t)(w >>
                                      (HELIX_ALLOC_ALIGNMENT_SHIFT + 8U))) &
                            (HELIX_STW_OLD_MARK_SEEN_SLOTS - 1U);
                        if (seenWords[slot] == w) {
                            continue;
                        }
                        seenWords[slot] = w;
                    }
                    HelixRegionState wst =
                        (HelixRegionState)atomic_load_explicit(
                            &wr->state, memory_order_relaxed);
                    if (HelixRegion_IsInactiveState(wst)) {
                        continue;
                    }
                    if (deferredOldWriter != NULL && !pinRegions &&
                        !skipAboveTams && rawYoungStack != NULL) {
                        uintptr_t tams = atomic_load_explicit(
                            &wr->tams, memory_order_relaxed);
                        if (w < tams) {
                            if (wst == HELIX_REGION_OLD ||
                                wst == HELIX_REGION_HUMONGOUS_START ||
                                wst == HELIX_REGION_HUMONGOUS_CONT) {
                                HelixDeferredRoots_NoteRawOldWord(
                                    heap, w, deferredOldWriter);
                            } else {
                                HelixLocalStack_Push(rawYoungStack, (void *)w);
                            }
                        }
                        continue;
                    }
                    if (rawYoungStack != NULL &&
                        (deferAllOldMarkRoots ||
                         ((wst == HELIX_REGION_YOUNG ||
                           wst == HELIX_REGION_YOUNG_SURVIVOR) &&
                          atomic_load_explicit(&wr->bitmapState,
                                               memory_order_acquire) !=
                              HELIX_BM_FULL))) {
                        uintptr_t tams = atomic_load_explicit(
                            &wr->tams, memory_order_relaxed);
                        if (w < tams) {
                            HelixLocalStack_Push(rawYoungStack, (void *)w);
                        }
                        continue;
                    }
                    if (!pinRegions &&
                        (w & ~HELIX_ALLOC_ALIGNMENT_MASK) == 0U &&
                        HelixBitmap_TestRelaxed(
                            &heap->liveBitmap,
                            HelixHeap_GranuleIndex(heap, w))) {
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
                        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                            UNLIKELY(HelixRegion_HasFlag(
                                &heap->regions[rIdx],
                                HELIX_REGION_FLAG_YOUNG_EAGER))) {
                            rIdx = HelixHeap_SpanHeadId(heap, rIdx);
                            sctx.hitYoungGen = true;
                            sctx.youngPinOverflow = true;
                        }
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
    if (outYoungPinR0 != NULL)
        *outYoungPinR0 = sctx.youngPinR0;
    if (outYoungPinR1 != NULL)
        *outYoungPinR1 = sctx.youngPinR1;
    if (outYoungPinOverflow != NULL)
        *outYoungPinOverflow = sctx.youngPinOverflow;
    if (outOldPinR != NULL) {
        for (uint32_t k = 0U; k < HELIX_SPECIAL_OLD_PIN_CACHE_CAP; k++) {
            outOldPinR[k] = sctx.oldPinR[k];
        }
    }
    if (outOldPinOverflow != NULL)
        *outOldPinOverflow = sctx.oldPinOverflow;
    if (outScannedBytes != NULL)
        *outScannedBytes += sctx.scannedBytes;
}

void helix_scanObjectConservativeFields(
    HelixHeap *heap, Object *obj, bool pinRegions, bool allowObjectTracer,
    bool skipAboveTams, HelixRootFilter filter, int32_t filterGroupId,
    HelixRootObjectCallback onObj, void *userCtx) {
    helix_scanObjectConservativeFieldsEx(
        heap, obj, HelixHeap_CommittedRegions(heap), pinRegions,
        allowObjectTracer, skipAboveTams, false, false, 0U, 0U, filter,
        filterGroupId, NULL, NULL, onObj, userCtx, NULL, NULL, false, NULL,
        NULL, NULL, NULL, NULL, NULL, NULL, NULL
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
        allowObjectTracer, skipAboveTams, true, false, 0U, 0U, filter,
        filterGroupId, NULL, NULL, onObj, userCtx, NULL, NULL, false, NULL,
        NULL, NULL, NULL, NULL, NULL, NULL, NULL
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        ,
        NULL
#endif
    );
}

// The first field of the owner in `entry` if this STW root scan has to walk the
// stacks behind it, else NULL. When `skipYoungClean` is true (Init-Young STW)
// or `skipOldGroupCached` is true (Init-Group-g STW), entries whose cached
// `youngCleanHandle` / `oldPinHandle` matches are excluded without touching
// `allocBitmap`, `.rodata` RTTI, or cold suspended stacks.
static void *helixHandleToScan(HelixHeap *heap, const HelixSpecialEntry *entry,
                               uint32_t committed, bool skipYoungClean,
                               bool skipOldGroupCached) {
    const Object *obj = entry->obj;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return NULL;
    }
    const uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    if (rIdx >= committed ||
        HelixRegion_IsInactiveState((HelixRegionState)atomic_load_explicit(
            &heap->regions[rIdx].state, memory_order_relaxed))) {
        return NULL;
    }
    void *cachedSkipHandle =
        skipYoungClean ? entry->youngCleanHandle
                       : (skipOldGroupCached ? entry->oldPinHandle : NULL);
    if (cachedSkipHandle != NULL &&
        LIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                    memory_order_relaxed) == HELIX_CSET_NONE)) {
        const uintptr_t fastHdr = HelixObject_LoadHeaderAcquire(obj);
        if (LIKELY(fastHdr != 0U && !HelixObject_IsForwardedWord(fastHdr))) {
            void *const curHandle = (void *)atomic_load_explicit(
                (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
            if (LIKELY(curHandle == cachedSkipHandle)) {
                return NULL;
            }
        }
    }
    if (!HelixBitmap_Test(&heap->allocBitmap,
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
    return (cachedSkipHandle != NULL && handle == cachedSkipHandle) ? NULL
                                                                    : handle;
}

// A pause that visits thousands of sleeping stacks reads little of each, so it
// would spend most of its time waiting on memory: for the owner, for the record
// of the stack behind it, and for the stack itself. Loading each level for a
// bounded batch lets those waits overlap in the CPU's fill buffers.
static void helixPrefetchSpecialEntries(HelixHeap *heap,
                                        const HelixSpecialEntry *entries,
                                        size_t count, uint32_t committed,
                                        bool skipYoungClean,
                                        bool skipOldGroupCached) {
    HelixPrefetchHandlesFn *const prefetch =
        atomic_load_explicit(&heap->handlePrefetcher, memory_order_acquire);
    if (prefetch == NULL || count == 0U) {
        return;
    }
    void *handles[HELIX_STW_SPECIAL_BATCH];
    for (size_t off = 0U; off < count; off += HELIX_STW_SPECIAL_BATCH) {
        size_t chunk = count - off;
        if (chunk > HELIX_STW_SPECIAL_BATCH) {
            chunk = HELIX_STW_SPECIAL_BATCH;
        }
        size_t found = 0U;
        for (size_t i = 0U; i < chunk; i++) {
            if (entries[off + i].obj != NULL) {
                HelixSwar_PrefetchReadL1(entries[off + i].obj);
            }
        }
        for (size_t i = 0U; i < chunk; i++) {
            void *const handle =
                helixHandleToScan(heap, &entries[off + i], committed,
                                  skipYoungClean, skipOldGroupCached);
            if (handle != NULL) {
                HelixSwar_PrefetchReadL1(handle);
                handles[found++] = handle;
            }
        }
        if (found > 0U) {
            prefetch(handles, found);
        }
    }
}

// Replay one cached non-RawPtr Young/Survivor pinned region slot for a dormant
// one-shot virtual thread without re-walking its immutable stack.
// PITFALL: Require `st == HELIX_REGION_YOUNG_SURVIVOR` strictly (never fresh
// age-0 `HELIX_REGION_YOUNG`) because every region pinned on a prior Init-Young
// STW transitions `YOUNG -> YOUNG_SURVIVOR` (or tenures to `OLD`) before STW
// releases; any unexpected state (FREE/RECLAIMING/recycled YOUNG/RAW_PTR)
// forces a safe fallback to full conservative stack scanning. Also clear the
// slot immediately on the exact cycle `WillPinnedRegionTenureThisStw` returns
// true so a later Old GC -> FREE -> fresh YOUNG reallocation on the same region
// ID can never be spuriously pinned.
static inline bool helixReplayCachedYoungPinSlotSTW(HelixHeap *heap,
                                                    uint32_t committed,
                                                    uint8_t pinnedTenureAge,
                                                    uint32_t *slotRegId) {
    uint32_t rId = *slotRegId;
    if (LIKELY(rId == UINT32_MAX)) {
        return true;
    }
    if (UNLIKELY(rId >= committed)) {
        *slotRegId = UINT32_MAX;
        return false;
    }
    HelixRegion *r = &heap->regions[rId];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (st == HELIX_REGION_YOUNG_SURVIVOR) {
        if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
            return false;
        }
        if ((atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) &
             HELIX_CYCLE_PIN_YOUNG) == 0U) {
            HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
        }
        if (!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
            HelixRegion_SetFlag(r, HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN);
        }
        if (pinnedTenureAge > 0U) {
            HelixRegion_SetFlag(r, HELIX_REGION_FLAG_YOUNG_VT_PIN);
        }
        uint8_t rAge = atomic_load_explicit(&r->age, memory_order_relaxed);
        uint32_t permPins =
            atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed);
        bool isYoungLeafProbeable =
            HelixHeap_HasYoungPinProbeBitmap(heap) &&
            HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
        if (HelixPolicy_WillPinnedRegionTenureThisStw(
                false, rAge, pinnedTenureAge,
                isYoungLeafProbeable ? 0U : permPins, false)) {
            *slotRegId = UINT32_MAX;
        }
        return true;
    }
    if (st == HELIX_REGION_OLD &&
        !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER)) {
        *slotRegId = UINT32_MAX;
        return true;
    }
    return false;
}

static inline bool helixReplayCachedYoungPinsSTW(HelixHeap *heap,
                                                 uint32_t committed,
                                                 uint8_t pinnedTenureAge,
                                                 HelixSpecialEntry *entry) {
    if (LIKELY(entry->youngPinR0 == UINT32_MAX &&
               entry->youngPinR1 == UINT32_MAX)) {
        return true;
    }
    if (!helixReplayCachedYoungPinSlotSTW(heap, committed, pinnedTenureAge,
                                          &entry->youngPinR0) ||
        !helixReplayCachedYoungPinSlotSTW(heap, committed, pinnedTenureAge,
                                          &entry->youngPinR1)) {
        return false;
    }
    if (entry->youngPinR0 == UINT32_MAX && entry->youngPinR1 != UINT32_MAX) {
        entry->youngPinR0 = entry->youngPinR1;
        entry->youngPinR1 = UINT32_MAX;
    }
    return true;
}

// Replay up to 6 cached non-RawPtr active region IDs recorded at Init-Old-Mark
// for a dormant one-shot virtual thread during Init-Group-g STW without reading
// its cold suspended stack.
// PITFALL: If any cached region `rId` has acquired `HELIX_REGION_FLAG_RAW_PTR`
// since Init-Old-Mark (checked via L1 `rawPtrRegionBitmap` and region flag),
// return `false` immediately so the caller falls back to full conservative
// stack scanning with exact `w` for `helixPinRawPtrFromSpecialWord`.
static inline bool helixReplayCachedOldGroupPinsSTW(
    HelixHeap *heap, uint32_t committed, int32_t filterGroupId,
    const uint64_t *groupBits, const HelixSpecialEntry *entry) {
    const atomic_uint_fast64_t *const rawBmp = heap->rawPtrRegionBitmap;
    for (uint32_t k = 0U; k < HELIX_SPECIAL_OLD_PIN_CACHE_CAP; k++) {
        uint32_t rId = entry->oldPinR[k];
        if (rId == UINT32_MAX) {
            break;
        }
        if (UNLIKELY(rId >= committed)) {
            return false;
        }
        if (UNLIKELY(rawBmp != NULL &&
                     ((atomic_load_explicit(&rawBmp[rId >> 6],
                                            memory_order_relaxed) >>
                       (rId & 63u)) &
                      1ULL) != 0ULL)) {
            return false;
        }
        if (LIKELY(groupBits != NULL &&
                   ((groupBits[rId >> 6] >> (rId & 63u)) & 1ULL) == 0ULL)) {
            continue;
        }
        HelixRegion *r = &heap->regions[rId];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR) &&
                     !HelixRegion_IsInactiveState(st))) {
            return false;
        }
        if (st == HELIX_REGION_OLD &&
            atomic_load_explicit(&r->groupId, memory_order_relaxed) ==
                filterGroupId &&
            !HelixRegion_StaysInOldGroup(r)) {
            HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_OLD_GROUP);
        }
    }
    return true;
}

void helix_scanSpecialEntrySTW(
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
) {
    const bool isOldMarkSnapshot =
        (isOldMarkMode && onObj != NULL && !pinRegions);
    Object *obj = entry->obj;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        if (isOldMarkSnapshot) {
            entry->oldMarkScannedHandle = NULL;
            HelixSpecialEntry_ClearOldPinCache(entry);
        }
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    if (rIdx >= committed) {
        if (isOldMarkSnapshot) {
            entry->oldMarkScannedHandle = NULL;
            HelixSpecialEntry_ClearOldPinCache(entry);
        }
        return;
    }
    HelixRegionState st = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rIdx].state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st)) {
        if (isOldMarkSnapshot) {
            entry->oldMarkScannedHandle = NULL;
            HelixSpecialEntry_ClearOldPinCache(entry);
        }
        return;
    }
    // O(1) fast path for dormant one-shot virtual threads with a cached
    // non-NULL `youngCleanHandle`: `youngCleanHandle` is only populated for
    // verified cacheable ObjectTracer owners and invalidated/pruned before any
    // region reclamation or Full STW. When `csetTable[rIdx] == HELIX_CSET_NONE`
    // and the unforwarded header + `fields[0]` handle match, either skip
    // immediately (`youngPinR0/R1 == UINT32_MAX`) or replay up to 2 cached
    // Young/Survivor region pins in O(1) without touching `allocBitmap`,
    // `.rodata` RTTI, or the cold suspended stack.
    void *cachedYoungClean = entry->youngCleanHandle;
    if (cachedYoungClean != NULL && filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
        pinRegions && onObj == NULL && !isOldMarkMode &&
        LIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                    memory_order_relaxed) == HELIX_CSET_NONE)) {
        if (cachedYoungClean == HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN) {
            // O(1) zero-deref skip for immutable single-raw-ptr owners
            // (`RTTI_FLAG_IMMUTABLE_RAW_PTR_FIELDS |
            // RTTI_FLAG_SINGLE_RAW_PTR_AT_0`):
            // - `youngPinR0 == UINT32_MAX` (permanently-null `w == 0` sentinel)
            //   is strictly valid for tenured `inOldPrefix` non-Young owners so
            //   pre-constructor Young windows stay 100% sound.
            // - `youngPinR0 < committed` (observed non-zero in-heap immutable
            //   pointer targeting an active non-`YOUNG_EAGER`, non-`RAW_PTR`
            //   Old/Humongous region) applies to BOTH Young and Old owners and
            //   re-verifies `tr->state` & `tr->regionFlags` in O(1) without
            //   touching `obj` or `allocBitmap`.
            uint32_t cachedTargetR = entry->youngPinR0;
            if (cachedTargetR == UINT32_MAX) {
                if (LIKELY(inOldPrefix && !isYoungRegionState(st))) {
                    if (outYoungSkipped != NULL) {
                        (*outYoungSkipped)++;
                    }
                    return;
                }
            } else if (LIKELY(cachedTargetR < committed)) {
                HelixRegion *tr = &heap->regions[cachedTargetR];
                HelixRegionState tst = (HelixRegionState)atomic_load_explicit(
                    &tr->state, memory_order_relaxed);
                uint32_t tFlags = atomic_load_explicit(&tr->regionFlags,
                                                       memory_order_relaxed);
                if ((tst == HELIX_REGION_OLD ||
                     tst == HELIX_REGION_HUMONGOUS_START ||
                     tst == HELIX_REGION_HUMONGOUS_CONT) &&
                    (tFlags & (HELIX_REGION_FLAG_YOUNG_EAGER |
                               HELIX_REGION_FLAG_RAW_PTR)) == 0U) {
                    if (outYoungSkipped != NULL) {
                        (*outYoungSkipped)++;
                    }
                    return;
                }
            }
            HelixSpecialEntry_ClearYoungCache(entry);
        } else {
            uintptr_t fastHdr = HelixObject_LoadHeaderAcquire(obj);
            if (LIKELY(fastHdr != 0U &&
                       !HelixObject_IsForwardedWord(fastHdr))) {
                void *curHandle = (void *)atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&obj->fields[0],
                    memory_order_acquire);
                if (LIKELY(curHandle == cachedYoungClean)) {
                    if (LIKELY(helixReplayCachedYoungPinsSTW(
                            heap, committed, pinnedTenureAge, entry))) {
                        if (outDynamicTracers != NULL) {
                            (*outDynamicTracers)++;
                        }
                        if (outYoungSkipped != NULL) {
                            (*outYoungSkipped)++;
                        }
                        return;
                    }
                    HelixSpecialEntry_ClearYoungCache(entry);
                }
            }
        }
    }
    // O(1) fast path for dormant one-shot virtual threads during Init-Group-g
    // STW: replay up to 6 cached non-RawPtr active region IDs recorded at
    // Init-Old-Mark against `groupBits` without touching `allocBitmap`,
    // `.rodata` RTTI, or the cold suspended stack.
    void *cachedOldPin = entry->oldPinHandle;
    if (cachedOldPin != NULL && filter == HELIX_ROOT_FILTER_OLD_GROUP &&
        pinRegions && onObj == NULL && !isOldMarkMode &&
        LIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                    memory_order_relaxed) == HELIX_CSET_NONE)) {
        uintptr_t fastHdr = HelixObject_LoadHeaderAcquire(obj);
        if (LIKELY(fastHdr != 0U && !HelixObject_IsForwardedWord(fastHdr))) {
            void *curHandle = (void *)atomic_load_explicit(
                (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
            if (LIKELY(curHandle == cachedOldPin)) {
                if (LIKELY(helixReplayCachedOldGroupPinsSTW(
                        heap, committed, filterGroupId, groupBits, entry))) {
                    if (outDynamicTracers != NULL) {
                        (*outDynamicTracers)++;
                    }
                    if (outYoungSkipped != NULL) {
                        (*outYoungSkipped)++;
                    }
                    return;
                }
                HelixSpecialEntry_ClearOldPinCache(entry);
            }
        }
    }
    // All registered specialObjects (BlobArrays & ObjectTracer owners)
    // publish their allocBitmap bit on registration/evacuation, enabling
    // O(1) liveness validation without walking Young TLAB slices in STW.
    if (!HelixBitmap_Test(&heap->allocBitmap,
                          HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
        if (isOldMarkSnapshot) {
            entry->oldMarkScannedHandle = NULL;
            HelixSpecialEntry_ClearOldPinCache(entry);
        }
        return;
    }

    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
        obj = helixResolveCrossDomainForwardedSTW(heap, obj, committed, &h);
    }
    if (UNLIKELY(obj == NULL || h == 0 || HelixObject_IsForwardedWord(h))) {
        if (isOldMarkSnapshot) {
            entry->oldMarkScannedHandle = NULL;
            HelixSpecialEntry_ClearOldPinCache(entry);
        }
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

    const bool defers = isOldMarkSnapshot && deferred != NULL &&
                        HelixDeferredRoots_BeginOwner(heap, obj, deferred);
    if (defers) {
        onObj = HelixDeferredRoots_NoteCallback;
        userCtx = deferred;
    }
    // PITFALL: When `defers` is true (`HelixDeferredRoots_BeginOwner` armed
    // `onObj = HelixDeferredRoots_NoteCallback`), Old referents of this Old
    // special object MUST be recorded in the per-owner deferred table rather
    // than pushed as unconditional plain roots onto `rawYoungStack` (which
    // would keep abandoned self-referencing continuations/blobs alive until
    // Full STW). Pass `deferredOldWriter = deferred` (when
    // `deferAllOldMarkRoots` is enabled, i.e., non-checkmark mode) so the
    // 8-wide SIMD fast path still avoids STW `FindObjectContaining` /
    // `liveBitmap` DRAM misses by recording raw pre-TAMS Old words into the
    // per-owner deferred table (`HelixDeferredRoots_NoteRawOldWord`), while
    // passing `NULL` for worker-wide `seenWords` so distinct Old owners each
    // record their own deferred notes.
    const bool deferThisEntryAll = deferAllOldMarkRoots && !defers;
    HelixDeferredRootsWriter *const deferredOldWriter =
        (defers && deferAllOldMarkRoots) ? deferred : NULL;
    uintptr_t *const entrySeenWords = defers ? NULL : seenWords;

    if (helixIsCacheableObjectTracerOwner(rtti)) {
        if (UNLIKELY(!atomic_load_explicit(&heap->hasCacheableTracerSpecials,
                                           memory_order_relaxed))) {
            atomic_store_explicit(&heap->hasCacheableTracerSpecials, true,
                                  memory_order_relaxed);
        }
        void *curHandle = (void *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_acquire);
        if (curHandle == NULL) {
            // Resumed one-shot virtual thread: owns no suspended stacks and
            // has no other mutable raw Ptr fields (verified by
            // `helixIsCacheableObjectTracerOwner`).
            HelixSpecialEntry_ClearAllCaches(entry);
            atomic_fetch_add_explicit(&heap->stwResumedSpecials, 1U,
                                      memory_order_relaxed);
            if (inOldPrefix) {
                atomic_fetch_add_explicit(&heap->stwResumedOldPrefixSpecials,
                                          1U, memory_order_relaxed);
            }
            return;
        }
        // O(1) Young-clean / Young-pin-cache replay for sleeping one-shot
        // virtual threads: an immutable suspended stack confirmed free of
        // Young/Survivor pointers (or touching <= 2 non-RawPtr Young/Survivor
        // regions) on a prior Init-Young STW cannot gain new Young pointers
        // while `fields[0] == curHandle`.
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions &&
            onObj == NULL) {
            if (entry->youngCleanHandle == curHandle) {
                if (LIKELY(helixReplayCachedYoungPinsSTW(
                        heap, committed, pinnedTenureAge, entry))) {
                    if (outYoungSkipped != NULL) {
                        (*outYoungSkipped)++;
                    }
                    return;
                }
                HelixSpecialEntry_ClearYoungCache(entry);
            }
            bool scannedAny = false;
            bool hitYoung = false;
            uint32_t pinR0 = UINT32_MAX;
            uint32_t pinR1 = UINT32_MAX;
            bool pinOverflow = false;
            helix_scanObjectConservativeFieldsEx(
                heap, obj, committed, true, true, false, false, false, 0U,
                pinnedTenureAge, filter, filterGroupId, NULL, NULL, NULL, NULL,
                NULL, NULL, false, &scannedAny, &hitYoung, &pinR0, &pinR1,
                &pinOverflow, NULL, NULL, outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                ,
                preciseOut
#endif
            );
            if (scannedAny && !pinOverflow) {
                entry->youngCleanHandle = curHandle;
                entry->youngPinR0 = hitYoung ? pinR0 : UINT32_MAX;
                entry->youngPinR1 = hitYoung ? pinR1 : UINT32_MAX;
            } else {
                HelixSpecialEntry_ClearYoungCache(entry);
            }
            return;
        }
        // Init-Old-Mark STW t=0 SATB snapshot: scan suspended VT stacks now so
        // any virtual thread resumed during Old Phase 1 Mark cannot smuggle
        // pre-TAMS Old objects out of the Yuasa snapshot when `delimcc_oneshot`
        // clears `fields[0] = NULL` without a SATB barrier. Record
        // `oldMarkScannedHandle` (for O(1) Final-Mark `markedIn` stamping) and
        // `oldPinHandle` / `oldPinR[0..5]` (for O(1) Init-Group-g pin replay).
        if (isOldMarkSnapshot) {
            bool scannedAny = false;
            uint32_t oldPins[HELIX_SPECIAL_OLD_PIN_CACHE_CAP];
            bool oldPinOverflow = false;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
            // A later evacuation can update the references in the frames of a
            // suspended stack, which then point into other regions. And the
            // scan of an Old group must collect them instead of pinning what
            // they point to.
            const bool canRecordOldPins = false;
#else
            const bool canRecordOldPins =
                (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG &&
                 !pinRegions && rawYoungStack != NULL && deferAllOldMarkRoots);
#endif
            helix_scanObjectConservativeFieldsEx(
                heap, obj, committed, false, true, false, false,
                deferThisEntryAll, 0U, 0U, filter, filterGroupId, NULL,
                entrySeenWords, onObj, userCtx, rawYoungStack,
                deferredOldWriter, canRecordOldPins, &scannedAny, NULL, NULL,
                NULL, NULL, oldPins, &oldPinOverflow, outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
                ,
                NULL
#endif
            );
            if (defers) {
                HelixDeferredRoots_EndOwner(heap, deferred);
            }
            entry->oldMarkScannedHandle = scannedAny ? curHandle : NULL;
            if (scannedAny && canRecordOldPins && !oldPinOverflow) {
                entry->oldPinHandle = curHandle;
                for (uint32_t k = 0U; k < HELIX_SPECIAL_OLD_PIN_CACHE_CAP;
                     k++) {
                    entry->oldPinR[k] = oldPins[k];
                }
                if (outOldPinPopulated != NULL) {
                    (*outOldPinPopulated)++;
                }
            } else {
                HelixSpecialEntry_ClearOldPinCache(entry);
            }
            return;
        }
    }

    // Fast path for single-field raw-pointer owners (e.g. `BoxedPtr`) during
    // Init-Young STW: read `obj->fields[0]` directly from the already-resident
    // L1 cache line (zero `refFieldOffsets` chase), short-circuit off-heap and
    // pure Old/Humongous targets, and cache
    // `HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN` for `inOldPrefix` immutable owners.
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions && onObj == NULL &&
        !isOldMarkMode && HelixObject_HasSingleRawPtrAt0(rtti) &&
        !Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
        uintptr_t w = atomic_load_explicit(
            (_Atomic(uintptr_t) *)&obj->fields[0], memory_order_relaxed);
        if (!HelixHeap_ContainsAddr(heap, w)) {
            if (w == 0U && inOldPrefix && !isYoungRegionState(st) &&
                HelixObject_HasImmutableRawPtrFields(rtti)) {
                entry->youngCleanHandle = HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN;
                entry->youngPinR0 = UINT32_MAX;
                entry->youngPinR1 = UINT32_MAX;
            }
            if (outScannedBytes != NULL) {
                *outScannedBytes += 32ULL;
            }
            return;
        }
        uint32_t wRIdx = HelixHeap_RegionIndex(heap, w);
        if (wRIdx >= committed) {
            if (outScannedBytes != NULL) {
                *outScannedBytes += 32ULL;
            }
            return;
        }
        HelixRegion *wr = &heap->regions[wRIdx];
        HelixRegionState wst = (HelixRegionState)atomic_load_explicit(
            &wr->state, memory_order_relaxed);
        uint32_t wFlags =
            atomic_load_explicit(&wr->regionFlags, memory_order_relaxed);
        if ((wst == HELIX_REGION_OLD || wst == HELIX_REGION_HUMONGOUS_START ||
             wst == HELIX_REGION_HUMONGOUS_CONT) &&
            (wFlags & (HELIX_REGION_FLAG_YOUNG_EAGER |
                       HELIX_REGION_FLAG_RAW_PTR)) == 0U) {
            if (HelixObject_HasImmutableRawPtrFields(rtti) &&
                (wst != HELIX_REGION_OLD ||
                 w < atomic_load_explicit(&wr->top, memory_order_relaxed))) {
                entry->youngCleanHandle = HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN;
                entry->youngPinR0 = wRIdx;
                entry->youngPinR1 = UINT32_MAX;
            }
            if (outScannedBytes != NULL) {
                *outScannedBytes += 32ULL;
            }
            return;
        }
    }

    helix_scanObjectConservativeFieldsEx(
        heap, obj, committed, pinRegions, true, false, false, deferThisEntryAll,
        0U, 0U, filter, filterGroupId, groupBits, entrySeenWords, onObj,
        userCtx, rawYoungStack, deferredOldWriter, false, NULL, NULL, NULL,
        NULL, NULL, NULL, NULL, outScannedBytes
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        ,
        preciseOut
#endif
    );
    if (defers) {
        HelixDeferredRoots_EndOwner(heap, deferred);
    }
}

// Single-header-read prune & pre-cache classification for surviving
// `specialObjects[]` entries during Finish-Young / Final-Mark / Finish-Group
// STW. Returns `true` to keep `resolved` (pre-caching
// `HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN` when `resolved` is an immutable
// single-raw-ptr owner targeting a non-`YOUNG_EAGER`, non-`RAW_PTR`
// Old/Humongous region), or `false` to prune resumed VT tracers and permanently
// off-heap immutable raw-ptr owners.
static inline bool
helixKeepAndPreCacheSpecialPruneSTW(HelixHeap *heap, uint32_t committed,
                                    const Object *resolved,
                                    HelixSpecialEntry *entry) {
    if (entry->youngCleanHandle == HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN) {
        return true;
    }
    uintptr_t h = HelixObject_LoadHeaderAcquire(resolved);
    if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
        return true;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (helixIsCacheableObjectTracerOwner(rtti)) {
        return atomic_load_explicit((_Atomic(uintptr_t) *)&resolved->fields[0],
                                    memory_order_acquire) != 0U;
    }
    if (HelixObject_HasSingleRawPtrAt0(rtti) &&
        HelixObject_HasImmutableRawPtrFields(rtti) &&
        !Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
        uintptr_t w = atomic_load_explicit(
            (_Atomic(uintptr_t) *)&resolved->fields[0], memory_order_acquire);
        if (w != 0U) {
            if (!HelixHeap_ContainsAddr(heap, w)) {
                return false;
            }
            uint32_t wRIdx = HelixHeap_RegionIndex(heap, w);
            if (LIKELY(wRIdx < committed)) {
                HelixRegion *wr = &heap->regions[wRIdx];
                HelixRegionState wst = (HelixRegionState)atomic_load_explicit(
                    &wr->state, memory_order_relaxed);
                uint32_t wFlags = atomic_load_explicit(&wr->regionFlags,
                                                       memory_order_relaxed);
                if ((wst == HELIX_REGION_OLD ||
                     wst == HELIX_REGION_HUMONGOUS_START ||
                     wst == HELIX_REGION_HUMONGOUS_CONT) &&
                    (wFlags & (HELIX_REGION_FLAG_YOUNG_EAGER |
                               HELIX_REGION_FLAG_RAW_PTR)) == 0U &&
                    (wst != HELIX_REGION_OLD ||
                     w < atomic_load_explicit(&wr->top,
                                              memory_order_relaxed))) {
                    entry->youngCleanHandle =
                        HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN;
                    entry->youngPinR0 = wRIdx;
                    entry->youngPinR1 = UINT32_MAX;
                }
            }
        }
    }
    return true;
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
    const uint32_t committed = HelixHeap_CommittedRegions(heap);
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
            if (i + 8U < end && entries[i + 8U].obj != NULL &&
                entries[i + 8U].youngCleanHandle !=
                    HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN) {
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
                } else if (UNLIKELY(csetTag == HELIX_CSET_YOUNG &&
                                    HelixHeap_IsYoungPinnedCSet(
                                        heap->csetTable[rIdx]))) {
                    if (!pruneUnforwarded ||
                        HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) ||
                        HelixBitmap_Test(
                            &heap->youngPinLiveBitmap,
                            HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
                        resolved = obj;
                    }
                } else if (UNLIKELY(
                               csetTag == HELIX_CSET_YOUNG &&
                               pruneUnforwarded &&
                               heap->csetTable[rIdx] == HELIX_CSET_NONE &&
                               isYoungRegionState(
                                   (HelixRegionState)atomic_load_explicit(
                                       &heap->regions[rIdx].state,
                                       memory_order_relaxed)) &&
                               atomic_load_explicit(
                                   &heap->regions[rIdx].bitmapState,
                                   memory_order_acquire) == HELIX_BM_FULL &&
                               !HelixBitmap_Test(&heap->allocBitmap,
                                                 HelixHeap_GranuleIndex(
                                                     heap, (uintptr_t)obj)))) {
                    resolved = NULL;
                } else {
                    resolved = obj;
                }
            }
            if (resolved != NULL &&
                helixKeepAndPreCacheSpecialPruneSTW(heap, committed, resolved,
                                                    &entries[i])) {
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

// Update moved specialObjects (e.g. virtual-thread SuspendedStacks evacuated
// out of CSet) and prune dead unforwarded Young CSet entries BEFORE freeing
// CSet regions at STW.
void helix_updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                           bool pruneUnforwarded,
                                           uint8_t pinDomainMask) {
    size_t flushed = HelixHeap_FlushAllMutatorSpecialBufsSTWEx(heap, true);
    helix_mutex_lock(&heap->specialObjectsLock);
    size_t oldCount = heap->specialObjectCount;
    HelixSpecialEntry *snapEntries = heap->specialObjects;
    if (oldCount == 0U || snapEntries == NULL) {
        heap->specialOldPrefix = 0U;
        heap->specialObjectCount = 0U;
        if (heap->specialObjectHashSynced != 0U) {
            heap->specialObjectHashSynced = SIZE_MAX;
        }
        atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, false,
                              memory_order_release);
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
         heap->specialOldPrefix == heap->stwInitYoungSpecialOldPrefix &&
         atomic_load_explicit(&heap->stwResumedOldPrefixSpecials,
                              memory_order_relaxed) == 0U);
    if (csetTag != HELIX_CSET_YOUNG) {
        heap->stwInitYoungSpecialOldPrefix = SIZE_MAX;
    }
    size_t startIdx = skipOldPrefix ? heap->specialOldPrefix : 0U;
    size_t writeIdx = startIdx;
    size_t newOldPrefix = startIdx;

    bool useIncrementalHash =
        (skipOldPrefix && hashValid &&
         HelixPolicy_CanUseIncrementalSpecialHash(
             startIdx, oldCount, heap->specialObjectHashTombstones,
             heap->specialObjectHashCap));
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
        const uint32_t committed = HelixHeap_CommittedRegions(heap);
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
            } else if (UNLIKELY(csetTag == HELIX_CSET_YOUNG &&
                                HelixHeap_IsYoungPinnedCSet(
                                    heap->csetTable[rIdx]))) {
                if (!pruneUnforwarded ||
                    HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) ||
                    HelixBitmap_Test(
                        &heap->youngPinLiveBitmap,
                        HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
                    resolved = obj;
                }
            } else if (UNLIKELY(csetTag == HELIX_CSET_YOUNG &&
                                pruneUnforwarded &&
                                heap->csetTable[rIdx] == HELIX_CSET_NONE &&
                                isYoungRegionState(
                                    (HelixRegionState)atomic_load_explicit(
                                        &heap->regions[rIdx].state,
                                        memory_order_relaxed)) &&
                                atomic_load_explicit(
                                    &heap->regions[rIdx].bitmapState,
                                    memory_order_acquire) == HELIX_BM_FULL &&
                                !HelixBitmap_Test(&heap->allocBitmap,
                                                  HelixHeap_GranuleIndex(
                                                      heap, (uintptr_t)obj)))) {
                resolved = NULL;
            } else {
                resolved = obj;
            }
            if (resolved != NULL && helixKeepAndPreCacheSpecialPruneSTW(
                                        heap, committed, resolved, &entry)) {
                entry.obj = resolved;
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
        // After deleting `[startIdx..oldCount)`, live hash slots equal
        // `startIdx` and re-inserting `writeIdx - startIdx` entries yields at
        // most `writeIdx + specialObjectHashTombstones` occupied/tombstone
        // slots (never double-counting `suffixLen`).
        size_t halfCap = heap->specialObjectHashCap >> 1U;
        if (halfCap > 1U && writeIdx <= (halfCap - 1U) &&
            heap->specialObjectHashTombstones <= (halfCap - 1U) - writeIdx) {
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
            atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, false,
                                  memory_order_release);
        } else {
            heap->specialObjectHashSynced = SIZE_MAX;
            atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, true,
                                  memory_order_release);
        }
    } else if (skipOldPrefix && startIdx == oldCount && hashValid &&
               flushed == 0U) {
        // Zero Young suffix entries examined and no mutator buffers flushed;
        // hash table already matches.
    } else {
        // O(1) inside STW: defer full `specialObjectHash` rebuild & dedup to
        // `HelixHeap_RebuildSpecialHashIfNeeded` outside
        // `HelixSynchronizer_Release` (or on next concurrent special-object
        // registration).
        heap->specialObjectHashSynced = SIZE_MAX;
        atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, true,
                              memory_order_release);
    }
    HelixHeap_ShrinkSpecialObjectsLocked(heap);
    atomic_store_explicit(&heap->specialObjectCountHint,
                          heap->specialObjectCount, memory_order_relaxed);
    helix_mutex_unlock(&heap->specialObjectsLock);
}

// =============================================================================
// Parallel STW Work-Stealing Root & Special-Object Scan
// =============================================================================
// What a scan of a stopped thread reads is rarely in a cache, so workers take
// several threads at a time and ask for that memory early.
static inline uint32_t stealMutators(atomic_uintptr_t *cursor, uint32_t want,
                                     MutatorThread **batch) {
    uintptr_t cur = atomic_load_explicit(cursor, memory_order_relaxed);
    while (cur != 0U) {
        uint32_t count = 0U;
        MutatorThread *t = (MutatorThread *)cur;
        do {
            batch[count++] = t;
            t = t->next;
        } while (t != NULL && count < want);
        if (atomic_compare_exchange_weak_explicit(cursor, &cur, (uintptr_t)t,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            return count;
        }
    }
    return 0U;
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
    HelixDeferredRootsWriter deferred;
    HelixDeferredRootsWriter *deferredPtr = NULL;
    uintptr_t seenWordsBuf[HELIX_STW_OLD_MARK_SEEN_SLOTS];
    uintptr_t *seenWordsPtr = NULL;

    if (st->isOldMarkMode) {
        HelixLocalStack_Init(&markStack, &heap->oldMarkQueue);
        HelixLocalStack_Init(&markYoungStack, &heap->oldMarkYoungQueue);
        HelixSpanLocal_Init(&markSpans, heap->oldSpanRing);
        onRoot = helix_oldMarkRootCallback;
        userCtx = &markRootCtx;
        HelixDeferredRootsWriter_Init(&deferred, onRoot, userCtx);
        deferredPtr = &deferred;
        if (st->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
            HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
            rawYoungPtr = &rawYoungStack;
            if (st->deferAllOldMarkRoots) {
                memset(seenWordsBuf, 0, sizeof(seenWordsBuf));
                seenWordsPtr = seenWordsBuf;
            }
        }
    } else if (st->filter == HELIX_ROOT_FILTER_YOUNG_ONLY && st->pinRegions &&
               heap->youngPinnedRootCaptureActive) {
        memset(seenWordsBuf, 0, sizeof(seenWordsBuf));
        seenWordsPtr = seenWordsBuf;
    }

    const uint64_t *const groupBits =
        (st->filter == HELIX_ROOT_FILTER_OLD_GROUP && st->useYoungBits)
            ? st->youngBits
            : NULL;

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
                            .deferAllOldMarkRoots = st->deferAllOldMarkRoots,
                            .seenWords = seenWordsPtr,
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
                            .deferAllOldMarkRoots = st->deferAllOldMarkRoots,
                            .seenWords = seenWordsPtr,
                            .scannedBytes = 0ULL};
#endif

    uint64_t localWorkUnits = 0ULL;
    uint64_t localStackBytes = 0ULL;
    uint64_t localCustomScannedBytes = 0ULL;
    uint64_t localDynBytes = 0ULL;
    uint64_t localDynNs = 0ULL;
    const bool hasChunkedRanges = (st->rangeChunkCount > 0U);

    // -1. Coordinator-only GCHooks dynamic root scan (waiting coroutine stacks
    //     & in-flight exception roots): run FIRST (longest-processing-time
    //     first) so parallel helper workers immediately race into Steps 0-3 at
    //     t = 0 instead of finishing early and stalling at the STW barrier
    //     while the coordinator runs this serial scan alone.
    if (workerId == HELIX_WORKER_ID_COORDINATOR ||
        workerId == HELIX_WORKER_ID_FALLBACK) {
        uint64_t b0 = ctx.scannedBytes;
        uint64_t tDyn0 =
            UNLIKELY(st->diagBreakdown) ? Time_current_nanos() : 0ULL;
        GCHooks_scanDynamicRoots(HelixRoots_DynamicRootScanAdapter, &ctx);
        if (UNLIKELY(st->diagBreakdown)) {
            uint64_t tDyn1 = Time_current_nanos();
            localDynNs = tDyn1 >= tDyn0 ? (tDyn1 - tDyn0) : 0ULL;
        }
        localDynBytes = ctx.scannedBytes - b0;
    }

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
                uint64_t b0 = ctx.scannedBytes;
                if (ch.isCustomRoot) {
                    HelixRoots_ScanCustomRootRange(&ctx, ch.low, ch.high);
                    localCustomScannedBytes += (ctx.scannedBytes - b0);
                } else {
                    size_t words = ((uintptr_t)ch.high - (uintptr_t)ch.low) /
                                   sizeof(word_t);
                    HelixRoots_ScanConservativeRange(&ctx, (word_t **)ch.low,
                                                     words, sizeof(word_t));
#ifdef SN_ASAN
                    HelixRoots_ScanAsanFakeFrames(&ctx, ch.low, ch.high,
                                                  ch.asanFakeStack);
#endif
                    localStackBytes += (ctx.scannedBytes - b0);
                }
                localWorkUnits += 4U; // 32 KiB chunk = 4 x 8 KiB units
            }
        }
    }

    // 1. Steal mutator thread stacks & registers lock-free (zero malloc).
    {
        uint64_t b0 = ctx.scannedBytes;
        MutatorThread *batch[HELIX_THREAD_BATCH];
        uint32_t count;
        while ((count = stealMutators(&st->mutatorCursor, st->mutatorBatch,
                                      batch)) != 0U) {
            if (count > 1U) {
                HelixRoots_PrefetchThreads(batch, count);
            }
            for (uint32_t i = 0U; i < count; i++) {
                HelixRoots_ScanThreadStackWithChunking(&ctx, batch[i],
                                                       hasChunkedRanges);
            }
            localWorkUnits += count;
        }
        localStackBytes += (ctx.scannedBytes - b0);
    }

    // 2. Steal custom root ranges lock-free (coordinator holds
    // customRoots.lock). Weight custom roots by scanned byte span (8 KiB/unit,
    // matching mutator stack scale) so hundreds of tiny 8-byte global
    // singletons do not distort workIF.
    size_t localCustomBytes = 0U;
    {
        uint64_t b0 = ctx.scannedBytes;
        HelixRootNode *rootNode;
        while ((rootNode = stealNextCustomRoot(&st->customRootCursor)) !=
               NULL) {
            void *effHigh = HelixRoots_EffectiveCustomRootEnd(rootNode->low,
                                                              rootNode->high);
            if (effHigh > rootNode->low) {
                size_t bytes = (uintptr_t)effHigh - (uintptr_t)rootNode->low;
                if (hasChunkedRanges && bytes > HELIX_STW_RANGE_CHUNK_BYTES &&
                    (((uintptr_t)rootNode->low &
                      (uintptr_t)(sizeof(word_t) - 1U)) == 0U)) {
                    continue;
                }
                HelixRoots_ScanCustomRootRange(&ctx, rootNode->low, effHigh);
                localCustomBytes += bytes;
            }
        }
        localCustomScannedBytes += (ctx.scannedBytes - b0);
    }
    if (localCustomBytes > 0U) {
        localWorkUnits += (uint64_t)((localCustomBytes + 8191U) / 8192U);
    }

    // 3. Steal specialObjects (BlobArrays, BoxedPtrs & SuspendedStacks VT
    //    stacks) lock-free via adaptive prefix/suffix batches: 64-entry chunks
    //    across the fast-skipped `[0..specialOldPrefix)` prefix and 16-entry
    //    chunks across the active `[specialOldPrefix..specialCount)` suffix to
    //    eliminate multi-worker tail skew without straddling the boundary.
    uint64_t localYoungSkipped = 0ULL;
    uint64_t localOldPinPopulated = 0ULL;
    uint64_t localDynamicTracers = 0ULL;
    uint64_t localSpecialBytes = 0ULL;
    uint64_t localZeroSpecialBatches = 0ULL;
    HelixSpecialEntry *specialEntries = st->specialEntries;
    const bool isYoungCleanFilter =
        (st->filter == HELIX_ROOT_FILTER_YOUNG_ONLY && st->pinRegions &&
         !st->isOldMarkMode);
    const bool isOldGroupPinFilter =
        (st->filter == HELIX_ROOT_FILTER_OLD_GROUP && st->pinRegions &&
         !st->isOldMarkMode);
    const bool useBatchHandlePrefetch =
        (atomic_load_explicit(&heap->handlePrefetcher, memory_order_acquire) !=
         NULL) &&
        (isYoungCleanFilter || st->isOldMarkMode || isOldGroupPinFilter);
    const bool hasCacheableTracers = atomic_load_explicit(
        &heap->hasCacheableTracerSpecials, memory_order_relaxed);
    if (st->scanSpecials && specialEntries != NULL) {
        for (;;) {
            size_t cur =
                atomic_load_explicit(&st->specialCursor, memory_order_relaxed);
            size_t start;
            size_t end;
            for (;;) {
                if (cur >= st->specialCount) {
                    start = st->specialCount;
                    end = st->specialCount;
                    break;
                }
                size_t step = HelixPolicy_ComputeStwSpecialBatch(
                    cur, st->specialOldPrefix, st->specialCount);
                if (step == 0U) {
                    start = st->specialCount;
                    end = st->specialCount;
                    break;
                }
                end = cur + step;
                if (atomic_compare_exchange_weak_explicit(
                        &st->specialCursor, &cur, end, memory_order_relaxed,
                        memory_order_relaxed)) {
                    start = cur;
                    break;
                }
            }
            if (start >= st->specialCount) {
                break;
            }
            uint64_t bytesBefore = ctx.scannedBytes;
            if (useBatchHandlePrefetch) {
                helixPrefetchSpecialEntries(
                    heap, &specialEntries[start], end - start, st->committed,
                    isYoungCleanFilter, isOldGroupPinFilter);
            }
            for (size_t i = start; i < end; i++) {
                if (!useBatchHandlePrefetch) {
                    // Stage-1 prefetch (12 entries ahead): bring owner header
                    // and allocBitmap cache line into L1 before scanning
                    // (skipping `HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN` entries
                    // that never touch `obj` or `allocBitmap`).
                    if (i + 12U < end) {
                        void *ych12 = specialEntries[i + 12U].youngCleanHandle;
                        bool immSkip12 =
                            isYoungCleanFilter &&
                            ych12 == HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN;
                        Object *p12 =
                            immSkip12 ? NULL : specialEntries[i + 12U].obj;
                        if (p12 != NULL && HelixHeap_ContainsPtr(heap, p12)) {
                            HelixSwar_PrefetchReadL1(p12);
                            bool skip12 =
                                (isYoungCleanFilter && ych12 != NULL) ||
                                (isOldGroupPinFilter &&
                                 specialEntries[i + 12U].oldPinHandle != NULL);
                            if (!skip12) {
                                size_t g12 = HelixHeap_GranuleIndex(
                                    heap, (uintptr_t)p12);
                                HelixSwar_PrefetchReadL1(
                                    &heap->allocBitmap.words[g12 >> 6]);
                            }
                        }
                    }
                    // Stage-2 prefetch (4 entries ahead): strictly gated on
                    // `hasCacheableTracers` so non-VT programs never execute
                    // synchronous `allocBitmap`/`header`/`rtti` DRAM reads 4
                    // entries ahead just to check for `SuspendedStacks`.
                    if (hasCacheableTracers && i + 4U < end) {
                        bool skip4 =
                            (isYoungCleanFilter &&
                             specialEntries[i + 4U].youngCleanHandle != NULL) ||
                            (isOldGroupPinFilter &&
                             specialEntries[i + 4U].oldPinHandle != NULL);
                        if (!skip4) {
                            Object *p4 = specialEntries[i + 4U].obj;
                            if (p4 != NULL && HelixHeap_ContainsPtr(heap, p4)) {
                                uint32_t r4 =
                                    HelixHeap_RegionIndex(heap, (uintptr_t)p4);
                                if (r4 < st->committed &&
                                    !HelixRegion_IsInactiveState(
                                        (HelixRegionState)atomic_load_explicit(
                                            &heap->regions[r4].state,
                                            memory_order_relaxed)) &&
                                    HelixBitmap_TestRelaxed(
                                        &heap->allocBitmap,
                                        HelixHeap_GranuleIndex(
                                            heap, (uintptr_t)p4))) {
                                    uintptr_t h4 =
                                        HelixObject_LoadHeaderAcquire(p4);
                                    if (LIKELY(
                                            h4 != 0U &&
                                            !HelixObject_IsForwardedWord(h4)) &&
                                        helixIsCacheableObjectTracerOwner(
                                            HelixObject_RttiFromHeader(h4))) {
                                        void *hnd4 =
                                            (void *)atomic_load_explicit(
                                                (_Atomic(uintptr_t) *)&p4
                                                    ->fields[0],
                                                memory_order_relaxed);
                                        if (hnd4 != NULL) {
                                            HelixSwar_PrefetchReadL1(hnd4);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                helix_scanSpecialEntrySTW(
                    heap, &specialEntries[i], i < st->specialOldPrefix,
                    st->committed, st->pinRegions, st->isOldMarkMode,
                    st->deferAllOldMarkRoots, st->filter, st->filterGroupId,
                    st->pinnedTenureAge, groupBits, seenWordsPtr,
                    st->isOldMarkMode ? onRoot : NULL,
                    st->isOldMarkMode ? userCtx : NULL,
                    st->isOldMarkMode ? rawYoungPtr : NULL, &localYoungSkipped,
                    &localOldPinPopulated, &ctx.scannedBytes,
                    &localDynamicTracers, deferredPtr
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

    if (localYoungSkipped > 0ULL) {
        atomic_fetch_add_explicit(&st->specialYoungSkipped, localYoungSkipped,
                                  memory_order_relaxed);
    }
    if (localOldPinPopulated > 0ULL) {
        atomic_fetch_add_explicit(&st->oldPinPopulated, localOldPinPopulated,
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
    if (UNLIKELY(st->diagBreakdown)) {
        if (localStackBytes > 0ULL) {
            atomic_fetch_add_explicit(&st->stackScannedBytes, localStackBytes,
                                      memory_order_relaxed);
        }
        if (localCustomScannedBytes > 0ULL) {
            atomic_fetch_add_explicit(&st->customScannedBytes,
                                      localCustomScannedBytes,
                                      memory_order_relaxed);
        }
        if (localSpecialBytes > 0ULL) {
            atomic_fetch_add_explicit(&st->specialScannedBytes,
                                      localSpecialBytes, memory_order_relaxed);
        }
        if (localDynBytes > 0ULL) {
            atomic_fetch_add_explicit(&st->dynScannedBytes, localDynBytes,
                                      memory_order_relaxed);
        }
        if (localDynNs > 0ULL) {
            atomic_fetch_add_explicit(&st->dynRootNs, localDynNs,
                                      memory_order_relaxed);
        }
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
                if (objRIdx >= st->committed) {
                    continue;
                }
                HelixRegion *const r = &heap->regions[objRIdx];
                HelixRegion_SetCyclePinMask(
                    r, HelixRoots_CyclePinMaskForFilter(st->filter));
                if (st->filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                    HelixHeap_ShouldCaptureYoungPinnedRootSTW(heap, r)) {
                    HelixHeap_RecordYoungPinnedRootWordSTW(heap,
                                                           (uintptr_t)obj);
                }
            }
        }
        HelixPreciseRootList_Destroy(&localPrecise);
    }
#endif
    HelixHeap_RecordWorkerMetrics(heap, workerId, localWorkUnits,
                                  ctx.scannedBytes, 0ULL);
}

static void
runStwRootScanParallel(HelixHeap *heap, bool pinRegions, bool scanSpecials,
                       bool isOldMarkMode, HelixRootFilter filter,
                       int32_t filterGroupId, uint8_t pinnedTenureAge,
                       bool useChasingThreads, void *preciseOutOpt) {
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
    uint64_t stackYoungBits[HELIX_YOUNG_BITSET_WORDS];
    uint64_t *youngBitsBuf = NULL;
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY ||
        (filter == HELIX_ROOT_FILTER_OLD_GROUP && pinRegions &&
         !isOldMarkMode)) {
        if (LIKELY(heap->stwYoungRootBitmap != NULL &&
                   committed <= heap->maxRegions)) {
            youngBitsBuf = heap->stwYoungRootBitmap;
        } else if (committed <= HELIX_YOUNG_BITSET_MAX_REGIONS) {
            youngBitsBuf = stackYoungBits;
        }
    }
    bool useYoungBits = (youngBitsBuf != NULL);
    if (useYoungBits) {
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
            HelixRoots_BuildReadOnlyYoungBits(heap, committed, youngBitsBuf);
        } else if (!HelixRoots_BuildReadOnlyOldGroupBits(
                       heap, committed, filterGroupId, youngBitsBuf)) {
            // Zero unpinned Group-g candidate regions and zero RAW_PTR regions:
            // nothing can be newly pinned in Group g.
            return;
        }
    }

    HelixSpecialEntry *specialEntries = NULL;
    size_t specialCount = 0U;
    size_t specialOldPrefix = 0U;
    // PITFALL: Snapshot `prevResumedSpecials` BEFORE clearing
    // `stwResumedSpecials` to 0 below so `ComputeEffectiveStwSpecialCount`
    // sees the prior STW's resumed-VT count instead of always reading 0.
    uint64_t prevResumedSpecials = (uint64_t)atomic_load_explicit(
        &heap->stwResumedSpecials, memory_order_relaxed);
    if (scanSpecials) {
        HelixHeap_FlushAllMutatorSpecialBufsSTWEx(heap, true);
        atomic_store_explicit(&heap->stwResumedSpecials, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->stwResumedOldPrefixSpecials, 0U,
                              memory_order_relaxed);
        // Snapshot `(specialObjects, specialObjectCount, specialOldPrefix)` and
        // immediately release `specialObjectsLock` before waking parallel STW
        // workers (all mutators & GC workers are parked at STW).
        helix_mutex_lock(&heap->specialObjectsLock);
        specialEntries = heap->specialObjects;
        specialCount = heap->specialObjectCount;
        specialOldPrefix = heap->specialOldPrefix;
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
            heap->stwInitYoungSpecialOldPrefix = specialOldPrefix;
        }
        helix_mutex_unlock(&heap->specialObjectsLock);
    }
    mutex_lock(&heap->customRoots.lock);
    size_t customCount = 0U;
    size_t customBytes = 0U;
    for (HelixRootNode *it = heap->customRoots.head; it != NULL;
         it = it->next) {
        void *effHigh = HelixRoots_EffectiveCustomRootEnd(it->low, it->high);
        if (effHigh > it->low) {
            customCount++;
            customBytes += (uintptr_t)effHigh - (uintptr_t)it->low;
        }
    }

    HelixStwRootScanState st;
    st.committed = committed;
    st.pinRegions = pinRegions;
    st.scanSpecials = scanSpecials;
    st.isOldMarkMode = isOldMarkMode;
    st.deferAllOldMarkRoots =
        (isOldMarkMode && filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG &&
         !pinRegions &&
         !atomic_load_explicit(&heap->checkmarkEnabled, memory_order_relaxed));
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    st.preciseOut = (HelixPreciseRootList *)preciseOutOpt;
    atomic_flag_clear_explicit(&st.preciseLock, memory_order_relaxed);
#else
    (void)preciseOutOpt;
#endif
    st.filter = filter;
    st.filterGroupId = filterGroupId;
    st.pinnedTenureAge = pinnedTenureAge;
    st.useYoungBits = useYoungBits;
    st.youngBits = youngBitsBuf;
    st.specialEntries = specialEntries;
    atomic_init(&st.mutatorCursor, (uintptr_t)helixMutatorThreads);
    atomic_init(&st.customRootCursor, (uintptr_t)heap->customRoots.head);
    atomic_init(&st.specialCursor, 0U);
    st.specialCount = specialCount;
    st.specialOldPrefix = specialOldPrefix;
    atomic_init(&st.rangeChunkCursor, 0U);
    st.rangeChunkCount = 0U;
    atomic_init(&st.specialYoungSkipped, 0ULL);
    atomic_init(&st.oldPinPopulated, 0ULL);
    atomic_init(&st.totalScannedBytes, 0ULL);
    atomic_init(&st.dynamicTracerCount, 0ULL);
    st.diagBreakdown = UNLIKELY(HelixSynchronizer_DiagSlowStwNs() > 0ULL);
    atomic_init(&st.stackScannedBytes, 0ULL);
    atomic_init(&st.customScannedBytes, 0ULL);
    atomic_init(&st.specialScannedBytes, 0ULL);
    atomic_init(&st.dynScannedBytes, 0ULL);
    atomic_init(&st.dynRootNs, 0ULL);

    // Measure exact mutator stack byte spans (eliminating blind 8 KiB/thread
    // wakeup inflation on shallow-stack thread pools) and simultaneously split
    // deep stacks / large custom root ranges (> 32 KiB) into 32 KiB stealable
    // chunks when warm helper workers exist (zero malloc).
    size_t mutatorCount = 0U;
    size_t actualStackBytes = 0U;
    size_t largestStackBytes = 0U;
    const size_t helpers =
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire);
    bool hasHelpers = helpers > 0U;
    bool overflow = false;
    MutatorThread *nextThread = helixMutatorThreads;
    MutatorThread *sized[HELIX_THREAD_BATCH];
    uint32_t sizedCount = 0U;
    for (uint32_t i = 0U;; i++) {
        if (i == sizedCount) {
            i = 0U;
            sizedCount = HelixRoots_NextThreads(&nextThread, sized);
            if (sizedCount == 0U) {
                break;
            }
        }
        MutatorThread *t = sized[i];
        const size_t bytesBefore = actualStackBytes;
        mutatorCount++;
        if (hasHelpers && !overflow) {
            size_t avail = HELIX_STW_MAX_RANGE_CHUNKS - st.rangeChunkCount;
            size_t added = HelixRoots_CollectLargeThreadStackChunks(
                t, &st.rangeChunks[st.rangeChunkCount], avail, NULL,
                &actualStackBytes);
            if (added == SIZE_MAX) {
                overflow = true;
            } else {
                st.rangeChunkCount += added;
            }
        } else {
            (void)HelixRoots_CollectLargeThreadStackChunks(t, NULL, 0U, NULL,
                                                           &actualStackBytes);
        }
        if (actualStackBytes - bytesBefore > largestStackBytes) {
            largestStackBytes = actualStackBytes - bytesBefore;
        }
    }
    if (hasHelpers && !overflow) {
        for (HelixRootNode *it = heap->customRoots.head; it != NULL;
             it = it->next) {
            void *effHigh =
                HelixRoots_EffectiveCustomRootEnd(it->low, it->high);
            if (effHigh <= it->low)
                continue;
            uintptr_t lo = (uintptr_t)it->low;
            uintptr_t hi = (uintptr_t)effHigh;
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
#ifdef SN_ASAN
                st.rangeChunks[st.rangeChunkCount].asanFakeStack = NULL;
#endif
                st.rangeChunks[st.rangeChunkCount].isCustomRoot = true;
                st.rangeChunkCount++;
                p = cEnd;
            }
        }
    }
    if (overflow) {
        st.rangeChunkCount = 0U;
    }

    // Even a batch of the deepest stacks must be a small part of the work, or
    // one worker could end up with all deep stacks.
    const size_t threadsPerShare =
        largestStackBytes == 0U
            ? 0U
            : actualStackBytes / largestStackBytes / (8U * (1U + helpers));
    st.mutatorBatch = threadsPerShare >= HELIX_THREAD_BATCH
                          ? HELIX_THREAD_BATCH
                          : (uint32_t)(threadsPerShare + 1U);

    size_t specialBatches =
        scanSpecials ? ((specialCount + HELIX_STW_SPECIAL_BATCH - 1U) /
                        HELIX_STW_SPECIAL_BATCH)
                     : 0U;
    size_t prevScanBytes =
        atomic_load_explicit(&heap->lastStwRootScanBytes, memory_order_relaxed);
    size_t prevSpecialCount =
        atomic_load_explicit(&heap->lastStwSpecialCount, memory_order_relaxed);
    size_t maxStealable =
        mutatorCount + specialBatches + customCount + st.rangeChunkCount;
    const bool isYoungCachePass =
        (scanSpecials && filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions &&
         !isOldMarkMode);
    const bool isOldGroupCachePass =
        (scanSpecials && filter == HELIX_ROOT_FILTER_OLD_GROUP && pinRegions &&
         !isOldMarkMode);
    uint64_t prevCacheSkipped = 0ULL;
    if (isYoungCachePass) {
        prevCacheSkipped = atomic_load_explicit(
            &heap->lastStwSpecialYoungSkipped, memory_order_acquire);
    } else if (isOldGroupCachePass) {
        prevCacheSkipped = atomic_load_explicit(
            &heap->lastStwSpecialOldGroupSkipped, memory_order_acquire);
    }
    size_t effSpecialCount = HelixPolicy_ComputeEffectiveStwSpecialCount(
        specialCount, prevCacheSkipped, prevResumedSpecials,
        isYoungCachePass || isOldGroupCachePass);
    size_t workUnits = HelixPolicy_ComputeStwRootWorkUnits(
        actualStackBytes, customBytes, effSpecialCount, prevScanBytes,
        prevSpecialCount, maxStealable, scanSpecials,
        HELIX_STW_ROOT_WAKEUP_BYTES, HELIX_STW_SPECIAL_EST_BYTES);

    // Inside STW all mutators are parked (zero mutator contention): burst to
    // all hardware cores whenever effective unskipped specials >= 1024, OS
    // mutator count >= 64, scanned stack+custom bytes >= 256 KiB, or
    // workUnits >= 16 (avoiding cold chasing-helper futex join tails on tiny
    // quiet pauses and cached dormant-VT sweeps).
    bool stwBurst = HelixPolicy_ShouldBurstStwRoots(
        useChasingThreads, scanSpecials, effSpecialCount, mutatorCount,
        actualStackBytes, customBytes, workUnits);
    atomic_store_explicit(&heap->stwRootScanState, (void *)&st,
                          memory_order_release);
    HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_SCAN_ROOTS, workUnits,
                                 stwBurst);
    atomic_store_explicit(&heap->stwRootScanState, NULL, memory_order_release);
    if (isOldMarkMode) {
        uint32_t initMarkW = atomic_load_explicit(
            &heap->taskSkewReports[HELIX_TASK_STW_SCAN_ROOTS].lastWorkerCount,
            memory_order_acquire);
        atomic_store_explicit(&heap->lastOldInitMarkStwWorkers, initMarkW,
                              memory_order_release);
    }

    if (UNLIKELY(st.diagBreakdown)) {
        atomic_store_explicit(
            &heap->lastStwDiagStackBytes,
            atomic_load_explicit(&st.stackScannedBytes, memory_order_relaxed),
            memory_order_relaxed);
        atomic_store_explicit(
            &heap->lastStwDiagCustomBytes,
            atomic_load_explicit(&st.customScannedBytes, memory_order_relaxed),
            memory_order_relaxed);
        atomic_store_explicit(
            &heap->lastStwDiagSpecialBytes,
            atomic_load_explicit(&st.specialScannedBytes, memory_order_relaxed),
            memory_order_relaxed);
        atomic_store_explicit(
            &heap->lastStwDiagDynBytes,
            atomic_load_explicit(&st.dynScannedBytes, memory_order_relaxed),
            memory_order_relaxed);
        atomic_store_explicit(
            &heap->lastStwDiagDynNs,
            atomic_load_explicit(&st.dynRootNs, memory_order_relaxed),
            memory_order_relaxed);
    }

    // Every root scan sees all mutators, so this holds whatever was skipped or
    // however deep the stacks of virtual threads were.
    atomic_store_explicit(&heap->lastStwMutatorCount, mutatorCount,
                          memory_order_relaxed);
    if (scanSpecials) {
        uint64_t skippedNow =
            atomic_load_explicit(&st.specialYoungSkipped, memory_order_relaxed);
        uint64_t oldPinPopulatedNow =
            atomic_load_explicit(&st.oldPinPopulated, memory_order_relaxed);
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
        } else if (skippedNow == 0ULL && measuredBytes > 0ULL &&
                   filterGroupId < 0 &&
                   (filter == HELIX_ROOT_FILTER_ALL ||
                    filter == HELIX_ROOT_FILTER_YOUNG_ONLY)) {
            atomic_store_explicit(&heap->lastStwRootScanBytes,
                                  (size_t)measuredBytes, memory_order_relaxed);
            atomic_store_explicit(&heap->lastStwSpecialCount, specialCount,
                                  memory_order_relaxed);
        }
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
            atomic_store_explicit(&heap->lastStwSpecialYoungSkipped, skippedNow,
                                  memory_order_release);
        } else if (isOldGroupCachePass) {
            atomic_store_explicit(&heap->lastStwSpecialOldGroupSkipped,
                                  skippedNow, memory_order_release);
        } else if (isOldMarkMode && !pinRegions) {
            // Seed Group-0 with the exact count of `oldPinHandle` caches just
            // populated during Init-Old-Mark so even the first Init-Group-0
            // avoids a wasteful chasing-thread burst join tail.
            atomic_store_explicit(&heap->lastStwSpecialOldGroupSkipped,
                                  oldPinPopulatedNow, memory_order_release);
        }
    }
    mutex_unlock(&heap->customRoots.lock);
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
#define HELIX_RELOCATE_PREFETCH 8U
#define HELIX_RELOCATE_BATCH 64U
// Slots that are worth one more worker; fewer take less time than a wake-up.
#define HELIX_RELOCATE_SLOTS_PER_WORKER 256U

// Slots farther apart than this belong to different stacks: no frame is this
// large, and mapped thread stacks are farther apart.
#define HELIX_RELOCATE_STACK_GAP ((uintptr_t)256 * 1024)

// Continue behind the cache line of the last copy, so that the next object
// shares no line with it. The gap is unused memory like the tail of a slice.
static inline void helixPlabNextCacheLine(HelixAllocBuffer *plab) {
    const uintptr_t next = Helix_AlignUp(plab->cursor, HELIX_CACHE_LINE_SIZE);
    plab->cursor = next < plab->limit ? next : plab->limit;
}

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
    uintptr_t lastSlot = 0;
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
            if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(cset))) {
                // Stays where it is, but what is not known to be alive in the
                // region goes. The slot was noted before another root pinned
                // the region.
                (void)HelixCollector_MarkYoungPinnedObject(
                    heap, entry->obj,
                    HelixHeap_RegionIndex(heap, (uintptr_t)entry->obj),
                    &youngStack, true);
                continue;
            }
            if (cset != HELIX_CSET_YOUNG && cset != HELIX_CSET_OLD) {
                continue;
            }
            // A stack that sleeps from one pause to the next is likely to
            // sleep on. With its objects in the Old generation at once, the
            // next pauses neither move them again nor scan the stack.
            youngCtx.promote = entry->isAsleep;
            // Objects that two threads keep in locals are often written all
            // the time, such as the size of a buffer. They were allocated
            // apart; copied side by side they would share a cache line and
            // slow both threads down.
            const uintptr_t slot = (uintptr_t)entry->slot;
            const uintptr_t distance =
                slot > lastSlot ? slot - lastSlot : lastSlot - slot;
            if (distance > HELIX_RELOCATE_STACK_GAP && !entry->isAsleep) {
                for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
                    helixPlabNextCacheLine(&rootYoungPlabs.byAge[a]);
                }
                helixPlabNextCacheLine(&rootOldPlab);
            }
            lastSlot = slot;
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
    int32_t filterGroupId, uint8_t pinnedTenureAge,
    HelixPreciseRootList *preciseOut) {
    runStwRootScanParallel(heap, pinRegions, /*scanSpecials=*/true,
                           /*isOldMarkMode=*/false, filter, filterGroupId,
                           pinnedTenureAge, false, preciseOut);
}
#endif

void HelixRoots_ScanAllAndSpecialsSTWEx(HelixHeap *heap, bool pinRegions,
                                        HelixRootFilter filter,
                                        int32_t filterGroupId,
                                        uint8_t pinnedTenureAge) {
    runStwRootScanParallel(heap, pinRegions, /*scanSpecials=*/true,
                           /*isOldMarkMode=*/false, filter, filterGroupId,
                           pinnedTenureAge, false, NULL);
}

void HelixRoots_ScanAllAndSpecialsSTW(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId) {
    HelixRoots_ScanAllAndSpecialsSTWEx(heap, pinRegions, filter, filterGroupId,
                                       0U);
}

void HelixRoots_ScanOldMarkRootsSTW(HelixHeap *heap, bool pinRegions,
                                    bool scanSpecials, HelixRootFilter filter,
                                    bool useChasingThreads) {
    runStwRootScanParallel(heap, pinRegions, scanSpecials,
                           /*isOldMarkMode=*/true, filter, -1, 0U,
                           useChasingThreads, NULL);
}

#endif // defined(SCALANATIVE_GC_HELIX)

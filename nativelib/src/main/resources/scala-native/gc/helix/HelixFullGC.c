#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollectorInternal.h"
#include "HelixVerify.h"

// =============================================================================
// Fallback Stop-The-World Full GC (uses all available CPU cores)
// =============================================================================
static void fullUpdateSlotVisitor(HelixHeap *heap, void *slot, bool isWide,
                                  Object *owner, void *rawCtx) {
    (void)owner;
    (void)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_relaxed);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
    if (HelixObject_IsForwardedWord(h)) {
        Object *fwd = HelixObject_ForwardedAddr(h);
        HelixSlot_Store(slot, isWide, (uintptr_t)fwd, memory_order_relaxed);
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
                    HelixObject_HasConservativeFields(
                        HelixObject_RttiFromHeader(h))) {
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
                HelixObject_HasConservativeFields(
                    HelixObject_RttiFromHeader(h))) {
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
    bool convertedNonYoungToYoung = false;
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
        if (HelixRegion_IsSuperRegion(r)) {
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
        size_t w = wStart;
        for (; w + 8U <= wEnd; w += 8U) {
            (void)HelixSimd_IntersectBitmap8STW(&heap->allocBitmap.words[w],
                                                &heap->liveBitmap.words[w]);
        }
        for (; w < wEnd; w++) {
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
                atomic_store_explicit(&heap->oldReclaimedEver, true,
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
        // or transient pins remain, reclaim the entire region immediately.
        if (survivingBytes == 0U && !HelixRegion_IsExplicitlyPinned(r)) {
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
            atomic_store_explicit(&heap->oldReclaimedEver, true,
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
        if (atomic_load_explicit(&r->tams, memory_order_relaxed) > tailStart) {
            atomic_store_explicit(&r->tams, tailStart, memory_order_release);
        }
        atomic_store_explicit(&r->dirtyLimit, tailStart, memory_order_release);

        if (reclaimableBytes < minGap) {
            continue;
        }

        // Convert swept region to YOUNG (HELIX_BM_ANCHORS_ONLY) so recycled
        // TLAB slices obey Initializing Store Elision, while existing surviving
        // pinned objects retain their exact allocBitmap start bits and
        // Full STW below dirties all active Old cards pointing into Young.
        HelixActivePool_ClearRegion(&heap->activePinnedPool, i);
        HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_LEAF |
                                     HELIX_REGION_FLAG_LEAF_HIT |
                                     HELIX_REGION_FLAG_UNCOMPACTED_SURV);
        atomic_store_explicit(&r->age, 0U, memory_order_relaxed);
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        atomic_store_explicit(&r->tams, base, memory_order_release);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_ANCHORS_ONLY,
                              memory_order_release);
        helixUpdateRegionBitmaps(
            heap, i, HELIX_REGION_YOUNG,
            atomic_load_explicit(&r->regionFlags, memory_order_relaxed));
        if (st != HELIX_REGION_YOUNG) {
            if (st != HELIX_REGION_YOUNG_SURVIVOR) {
                convertedNonYoungToYoung = true;
            }
            HelixHeap_AccountRegionStateChange(heap, st, HELIX_REGION_YOUNG);
            atomic_store_explicit(&r->state, HELIX_REGION_YOUNG,
                                  memory_order_release);
        }
        atomic_store_explicit(&heap->hasRecycledRegions, true,
                              memory_order_release);
        atomic_store_explicit(&heap->oldReclaimedEver, true,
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
    if (convertedNonYoungToYoung) {
        // Any specialObject residing in an OLD region converted back to YOUNG
        // must no longer be skipped by Finish-Young's `specialOldPrefix`.
        helix_mutex_lock(&heap->specialObjectsLock);
        heap->specialOldPrefix = 0U;
        helix_mutex_unlock(&heap->specialObjectsLock);
    }
    return gapsPushed;
}

static inline uint8_t helixFullLoadCSet(const HelixHeap *heap, uint32_t rIdx) {
    return atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                memory_order_acquire);
}

// Symmetric Store-Buffer Dekker pair with concurrent Unmanaged `pin_scoped` /
// `pin_raw_ptr` (`AddTransientPin(seq_cst) -> load(csetTable, seq_cst)`):
// publish `HELIX_CSET_OLD` with `seq_cst` BEFORE re-checking explicit pin
// counts with `seq_cst`. On conflict, disarm with `seq_cst` and return false
// so Full STW skips the region without evacuating or freeing it.
static inline bool helixFullArmRegionDekkerSTW(HelixHeap *heap, uint32_t rIdx,
                                               bool allowPermanentPin) {
    HelixRegion *r = &heap->regions[rIdx];
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                          HELIX_CSET_OLD, memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&r->transientPinCount,
                                      memory_order_seq_cst) > 0U ||
                 (!allowPermanentPin &&
                  atomic_load_explicit(&r->permanentPinCount,
                                       memory_order_seq_cst) > 0U))) {
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                              HELIX_CSET_NONE, memory_order_seq_cst);
        return false;
    }
    return true;
}

static inline bool helixFullArmSpanDekkerSTW(HelixHeap *heap, uint32_t startId,
                                             uint32_t span) {
    for (uint32_t k = 0U; k < span; k++) {
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[startId + k],
                              HELIX_CSET_OLD, memory_order_seq_cst);
    }
    for (uint32_t k = 0U; k < span; k++) {
        HelixRegion *rk = &heap->regions[startId + k];
        if (UNLIKELY(atomic_load_explicit(&rk->transientPinCount,
                                          memory_order_seq_cst) > 0U ||
                     atomic_load_explicit(&rk->permanentPinCount,
                                          memory_order_seq_cst) > 0U)) {
            for (uint32_t j = 0U; j < span; j++) {
                atomic_store_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[startId + j],
                    HELIX_CSET_NONE, memory_order_seq_cst);
            }
            return false;
        }
    }
    return true;
}

// Acquire exclusive ownership of `fullStwPinGate` inside Full STW (strictly
// after `HelixSynchronizer_AcquireBlocking` while holding only `gcCycleLock`,
// never `regionLock` or `specialObjectsLock`). Setting the writer bit blocks
// any new Unmanaged `pin` / `pin_raw_ptr` / `pin_scoped` call from entering
// during Full STW compaction while draining any in-flight non-blocking
// Unmanaged pinners to 0 in bounded nanoseconds (zero deadlock, zero livelock).
static inline void helixFullAcquirePinGateWriteSTW(HelixHeap *heap) {
    atomic_fetch_or_explicit(&heap->fullStwPinGate,
                             HELIX_FULL_STW_PIN_GATE_WRITER,
                             memory_order_seq_cst);
    while (UNLIKELY(
        atomic_load_explicit(&heap->fullStwPinGate, memory_order_acquire) !=
        HELIX_FULL_STW_PIN_GATE_WRITER)) {
        Helix_CpuPause();
    }
}

static inline void helixFullReleasePinGateWriteSTW(HelixHeap *heap) {
    atomic_fetch_and_explicit(&heap->fullStwPinGate,
                              ~HELIX_FULL_STW_PIN_GATE_WRITER,
                              memory_order_release);
}

// Disarm `csetTable[rIdx]` with `seq_cst` BEFORE re-checking
// `HelixRegion_IsPinned` (with a `seq_cst` fence) and freeing or scrubbing
// forwarded shells in pinned regions.
static inline bool helixFullDisarmAndReclaimCSetRegionSTW(HelixHeap *heap,
                                                          uint32_t rIdx) {
    if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                             memory_order_relaxed) != HELIX_CSET_OLD) {
        return false;
    }
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                          HELIX_CSET_NONE, memory_order_seq_cst);
    atomic_thread_fence(memory_order_seq_cst);
    if (!HelixRegion_IsPinned(&heap->regions[rIdx])) {
        HelixHeap_FreeRegion(heap, rIdx);
        return true;
    }
    helix_scrubForwardedShellsInPinnedRegionSTW(heap, rIdx);
    return false;
}

static void fullUpdateAllSurvivingRefsSTW(HelixHeap *heap,
                                          uint32_t committedCount) {
    for (uint32_t i = 0; i < committedCount; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            (helixFullLoadCSet(heap, i) == HELIX_CSET_OLD &&
             !HelixRegion_IsPinned(r)))
            continue;
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            if (atomic_load_explicit(&r->top, memory_order_acquire) <= base) {
                continue;
            }
            Object *hObj = (Object *)base;
            visitObjectPreciseSlots(heap, hObj, true, fullUpdateSlotVisitor,
                                    NULL);
            // Match the ordinary surviving-object path below so Reference
            // subclasses placed in a Humongous region (e.g. small embedded
            // micro-regions or large Reference subclasses) update their
            // ReferentSlot consistently in both debug and release builds.
            if (UNLIKELY(HelixObject_SafeReferenceKind(hObj) != 0)) {
                fullUpdateSlotVisitor(heap, HelixObject_ReferentSlot(hObj),
                                      false, hObj, NULL);
            }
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
                // copies (addr >= tams); skip forwarded shells inside partially
                // evacuated pinned regions.
                if (HelixCollector_IsObjectLiveAfterOldMark(heap, obj) &&
                    !HelixObject_IsForwardedWord(
                        HelixObject_LoadHeaderRelaxed(obj))) {
                    visitObjectPreciseSlots(heap, obj, true,
                                            fullUpdateSlotVisitor, NULL);
                    if (HelixObject_SafeReferenceKind(obj) != 0) {
                        fullUpdateSlotVisitor(heap,
                                              HelixObject_ReferentSlot(obj),
                                              false, obj, NULL);
                    }
                }
                gCur = found + 1;
            }
        }
    }
    const uint8_t fullPinMask =
        (uint8_t)(HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    helix_updateWeakRefsAfterGroupEvacSTW(heap, fullPinMask);
    helix_updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_OLD, true,
                                          fullPinMask);
    HelixStableRef_UpdateForwardedSTW(heap, HELIX_CSET_OLD, fullPinMask);
}

static void propagateSuperRegionPinsSTW(HelixHeap *heap, uint32_t committed) {
    for (uint32_t i = 0U; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        if (atomic_load_explicit(&r->state, memory_order_relaxed) !=
                HELIX_REGION_OLD ||
            !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
            continue;
        }
        uint32_t span = r->humongousSpan;
        if (span < 2U || span > HELIX_MEDIUM_SUPER_SPAN ||
            i + span > committed) {
            continue;
        }
        bool unitValid = true;
        bool anyPin = false;
        for (uint32_t k = 0U; k < span; k++) {
            HelixRegion *rk = &heap->regions[i + k];
            if (atomic_load_explicit(&rk->state, memory_order_relaxed) !=
                    HELIX_REGION_OLD ||
                (k > 0U &&
                 !HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_SUPER_CONT))) {
                unitValid = false;
                break;
            }
            if (HelixRegion_IsPinned(rk)) {
                anyPin = true;
            }
        }
        if (unitValid && anyPin) {
            for (uint32_t k = 0U; k < span; k++) {
                HelixRegion_SetCyclePinMask(&heap->regions[i + k],
                                            HELIX_CYCLE_PIN_OLD_GROUP);
            }
        }
    }
}

static HELIX_COLD bool
collectFullSTWLocked(HelixHeap *heap, bool callerIsMutator, bool clearSoftRefs,
                     uint32_t minRegionsNeeded, bool isOomRecovery) {
    // Map liveBitmap/oldDeltaCards and spawn full-core chasing workers BEFORE
    // acquiring STW so first-time mmap/pthread_create never inflate STW pauses.
    HelixHeap_EnsureOldMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, /*useChasingThreads=*/true);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixRoots_PrepareStackMap(callerIsMutator);
#endif

    // Block new Young GCs and wait for any in-flight concurrent Young GC to
    // complete.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, callerIsMutator);

    uint64_t startNs = Time_current_nanos();
    atomic_store_explicit(&heap->clearSoftReferences, clearSoftRefs,
                          memory_order_release);

    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_FULL_STW,
                          memory_order_seq_cst);
    helixFullAcquirePinGateWriteSTW(heap);
    assert(atomic_load_explicit(&heap->unmanagedEvacInFlight,
                                memory_order_acquire) == 0U);
    MemoryPools_beforeCollection();
    GCHooks_markStarted();
    uint64_t preFullExtBytes =
        atomic_load_explicit(&heap->externalMemoryBytes, memory_order_acquire);
    uint64_t preFullRelEpoch = atomic_load_explicit(
        &heap->externalMemoryReleaseEpoch, memory_order_acquire);

    HelixMutatorThreads_ForEach(t) {
        HelixMutatorThread_RetireBuffersEx(t, false);
        HelixBarrier_FlushMutatorSatb(heap, t);
        t->oldLvbBuf.count = 0U;
        t->youngLvbBuf.count = 0U;
        t->lvbPendingMask = 0U;
    }
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);
    HelixActivePool_ResetSlots(&heap->activeRawPtrPool);
    HelixHeap_TenureAllYoungEagerLeafSTW(heap);
    HelixHeap_ClearRecycledGaps(heap);
    (void)HelixVerify_FlushQuarantine(heap);
    mutex_lock(&heap->regionLock);
    HelixHeap_DrainHotFreeMagLocked(heap);
    mutex_unlock(&heap->regionLock);

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    size_t committedCards = HelixHeap_CommittedCards(heap);
    size_t committedGranules = HelixHeap_CommittedGranules(heap);
    size_t committedSpans = HelixHeap_CommittedSpans(heap);

    atomic_store_explicit(&heap->oldLiveBitmapValid, false,
                          memory_order_release);
    HelixBitmap_ClearAlignedRange(&heap->liveBitmap, 0, committedGranules);
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0, committedGranules);
    memset((void *)heap->spanQueueState, 0,
           committedSpans * sizeof(*heap->spanQueueState));
    HelixWorkQueue_Clear(&heap->oldMarkQueue);
    HelixWorkQueue_Clear(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Clear(&heap->oldMarkRawYoungRoots);
    HelixArraySliceQueue_Clear(&heap->oldMarkArraySliceQueue);
    HelixArraySliceQueue_Clear(&heap->youngEvacArraySliceQueue);
    HelixSpanRingPool_Clear(heap->oldSpanRing);
    HelixWorkQueue_Clear(&heap->satbQueue);
    HelixWorkQueue_Clear(&heap->oldWeakRefQueue);
    HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);
    memset(heap->cardTable, 0, committedCards);
    memset(heap->oldDeltaCards, 0, committedCards);
    memset(heap->oldGroupDeltaSnap, 0, committedCards);
    size_t committedBundleWords = (((committedCards + 63U) >> 6) + 63U) >> 6;
    if (heap->oldDeltaBundle.words != NULL && committedBundleWords > 0U) {
        size_t wCap = committedBundleWords < heap->oldDeltaBundle.wordCount
                          ? committedBundleWords
                          : heap->oldDeltaBundle.wordCount;
        memset((void *)heap->oldDeltaBundle.words, 0, wCap * sizeof(uint64_t));
    }
    if (heap->oldGroupDeltaBundleSnap.words != NULL &&
        committedBundleWords > 0U) {
        size_t wCap =
            committedBundleWords < heap->oldGroupDeltaBundleSnap.wordCount
                ? committedBundleWords
                : heap->oldGroupDeltaBundleSnap.wordCount;
        memset((void *)heap->oldGroupDeltaBundleSnap.words, 0,
               wCap * sizeof(uint64_t));
    }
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
        HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_LEAF_HIT |
                                     HELIX_REGION_FLAG_HAS_FORWARDED);
        HelixRegion_SetCyclePinned(r, false);
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                              HELIX_CSET_NONE, memory_order_release);
    }
    atomic_store_explicit(&heap->activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->activeOldGroupToSpaceReserve, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->youngAssistOpen, false, memory_order_release);
    atomic_store_explicit(&heap->oldMarkAssistOpen, false,
                          memory_order_release);
    atomic_store_explicit(&heap->oldEvacAssistOpen, false,
                          memory_order_release);
    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_store_explicit(&heap->oldGroupEvacActive, false,
                          memory_order_release);
    atomic_store_explicit(&heap->oldGroupSnapYoungConsumed, false,
                          memory_order_release);
    atomic_store_explicit(&heap->oldGroupPhase43Started, false,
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
    HelixHeap_DrainPendingSpecialChunks(heap);
    helix_mutex_lock(&heap->specialObjectsLock);
    HelixHeap_ResetSpecialYoungCleanHandlesLocked(heap);
    helix_mutex_unlock(&heap->specialObjectsLock);

    // Parallel full mark using all available CPU cores (Chasing thread count).
    // Do NOT pre-scan specialObjects before marking: HELIX_TASK_FULL_MARK runs
    // ObjectTracer & conservative BlobArray/raw-pointer scanning ONLY on live
    // reachable objects with pinConservative=true, so dead virtual threads are
    // reclaimable by delimcc_oneshot.c while live VT stack targets stay pinned.
    HelixRoots_ScanOldMarkRootsSTW(heap, /*pinRegions=*/true,
                                   /*scanSpecials=*/false,
                                   HELIX_ROOT_FILTER_ALL,
                                   /*useChasingThreads=*/true);
    HelixStableRef_MarkRootsSTW(heap);

    HelixHeap_RunParallelTask(heap, HELIX_TASK_FULL_MARK, 1,
                              /*useChasingThreads=*/true);
    assert(heap->oldSpanRing == NULL ||
           HelixSpanRingPool_IsEmpty(heap->oldSpanRing));
    assert(HelixWorkQueue_IsEmpty(&heap->oldMarkQueue));
    assert(HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue));
    assert(HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue) == 0U);

    helix_workerOldWeakProc(heap);
    helix_processOldWeakSlotsAndSpecialsSTW(heap);
    GCHooks_markCompleted();

    // Populate exact `r->liveBytes` for zero-deref marked `OLD_LEAF` regions
    // AFTER weak/special processing completes (so any soft/special referent in
    // an `OLD_LEAF` region marked during weak processing is accounted before
    // empty-region reclamation and compaction inspect `r->liveBytes`).
    HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES,
                              committed, /*useChasingThreads=*/true);
    HelixVerify_PrintRttiHistogramSTW(heap, "Full-STW");

    // Refresh permanent pin counts uniformly for every active region (including
    // `SUPER_CONT` members) BEFORE empty-region reclamation, pin propagation,
    // and compaction so no constituent region ever carries stale pin state.
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        helix_recomputeRegionPermanentPinsSTW(heap, r);
    }
    atomic_store_explicit(&heap->permPinOldNewSinceMajorGc, 0U,
                          memory_order_release);

    // Reclaim dead humongous & completely empty regions immediately.
    uint32_t reclaimed = 0;
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            st == HELIX_REGION_HUMONGOUS_CONT)
            continue;
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            if (atomic_load_explicit(&r->top, memory_order_acquire) <= base) {
                continue;
            }
            if (!HelixRegion_HasTransientPin(r) &&
                !HelixBitmap_Test(&heap->liveBitmap,
                                  HelixHeap_GranuleIndex(heap, base))) {
                HelixHeap_FreeHumongous(heap, i);
                reclaimed++;
            }
        } else if (st == HELIX_REGION_YOUNG ||
                   st == HELIX_REGION_YOUNG_SURVIVOR ||
                   st == HELIX_REGION_OLD) {
            if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT)) {
                continue;
            }
            if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
                uint32_t span = r->humongousSpan;
                if (span < 2U || span > HELIX_MEDIUM_SUPER_SPAN ||
                    i + span > committed) {
                    continue;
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
                        atomic_load_explicit(&rk->liveBytes,
                                             memory_order_relaxed) != 0U) {
                        allEmpty = false;
                        break;
                    }
                }
                if (allEmpty) {
                    for (uint32_t k = 0U; k < span; k++) {
                        HelixHeap_FreeRegion(heap, i + k);
                    }
                    reclaimed += span;
                }
            } else if (!HelixRegion_IsPinned(r) &&
                       atomic_load_explicit(&r->liveBytes,
                                            memory_order_relaxed) == 0) {
                HelixHeap_FreeRegion(heap, i);
                reclaimed++;
            }
        }
    }
    HelixVerify_MaybeExplainConfiguredRegionSTW(heap, "Full-STW");

    // Compact remaining sparse unpinned regions if free regions or remaining
    // To-Space copy capacity exist. Clear shared allocation/copy regions FIRST
    // so compactPlab never copies into an existing sparse Old region (with
    // liveBytes > 0) that a later iteration of this loop would mark CSet!
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);
    HelixActivePool_ResetSlots(&heap->activeRawPtrPool);
    HelixActivePool_ResetSlots(&heap->activeOldCopyPool);
    HelixActivePool_ResetSlots(&heap->activeOldLeafCopyPool);
    HelixActivePool_ResetSlots(&heap->activeSurvivorCopyPool);
    HelixMediumPool_Reset(&heap->activeMediumPool);
    HelixMediumPool_Reset(&heap->activeMediumLeafPool);
    HelixHeap_ResetSurvivorAgeSlots(heap);
    propagateSuperRegionPinsSTW(heap, committed);
    HelixActivePool_PruneUnpinnedSlotsSTW(&heap->activePinnedPool, heap,
                                          committed);
    HelixAllocBuffer compactPlab = {0, 0, 0, UINT32_MAX, 0};
    HelixAllocBuffer compactLeafPlab = {0, 0, 0, UINT32_MAX, 0};
    uint32_t compacted = 0;
    uint32_t minFreeTarget = committed / 4U;
    if (minFreeTarget < 4U) {
        minFreeTarget = 4U;
    }
    // Bootstrap compaction when freeRegionCount == 0 (e.g. tight 16 MB heap
    // filled with sparse unpinned regions): temporarily borrow the untouched
    // emergency reserve region as a To-Space seed so iterative compaction can
    // consolidate sparse regions and reclaim whole regions
    // (`HelixHeap_RefillEmergencyReserve` refills `emergencyRegionId` before
    // releasing STW).
    if (atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed) ==
        0U) {
        uint32_t emId = atomic_exchange_explicit(
            &heap->emergencyRegionId, UINT32_MAX, memory_order_acq_rel);
        if (emId != UINT32_MAX && emId < committed) {
            atomic_store_explicit(&heap->emergencyClaimed, true,
                                  memory_order_release);
            HelixHeap_FreeRegion(heap, emId);
        }
    }

    // Helper lambda-style iterative compaction: pack <=33%-live regions first,
    // then <=85%-live regions. When starting from a single borrowed To-Space
    // region (free=0..1), ~50%-live regions double free headroom each round
    // (1 -> 2 -> 4 -> 8 -> 16 -> 32 -> 64 -> 128), so allow up to 8 rounds
    // (exiting immediately once `freeRegionCount >= minFreeTarget` or
    // `roundFreed == 0`) while skipping freshly packed To-Space copy regions
    // (which have liveBytes == 0 and tams == base).
    size_t maxLiveLimits[2] = {heap->regionSize / 3U,
                               (size_t)(heap->regionSize * 0.85)};
    for (int compactRound = 0; compactRound < 8; compactRound++) {
        if (compactRound > 0 &&
            atomic_load_explicit(&heap->freeRegionCount,
                                 memory_order_relaxed) >= minFreeTarget) {
            break;
        }
        // Reset Old evac abort state at the start of every round so a prior
        // round's PLAB-quantization abort (which pinned its single failing
        // source region) never poisons subsequent rounds after free space
        // expands.
        atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                              HELIX_EVAC_NORMAL, memory_order_release);
        uint32_t roundMarked = 0U;
        bool roundAborted = false;
        for (int pass = 0; pass < 2 && !roundAborted; pass++) {
            size_t passLimit = maxLiveLimits[pass];
            for (uint32_t i = 0; i < committed; i++) {
                if (atomic_load_explicit(
                        &heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                        memory_order_acquire) != HELIX_EVAC_NORMAL) {
                    roundAborted = true;
                    break;
                }
                if (helixFullLoadCSet(heap, i) == HELIX_CSET_OLD) {
                    continue;
                }
                HelixRegion *r = &heap->regions[i];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if ((st != HELIX_REGION_YOUNG &&
                     st != HELIX_REGION_YOUNG_SURVIVOR &&
                     st != HELIX_REGION_OLD) ||
                    HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT) ||
                    HelixRegion_IsPinned(r)) {
                    continue;
                }
                if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
                    uint32_t span = r->humongousSpan;
                    if (span < 2U || span > HELIX_MEDIUM_SUPER_SPAN ||
                        i + span > committed) {
                        continue;
                    }
                    bool unitOk = true;
                    size_t sumLive = 0U;
                    for (uint32_t k = 0U; k < span; k++) {
                        HelixRegion *rk = &heap->regions[i + k];
                        if (helixFullLoadCSet(heap, i + k) == HELIX_CSET_OLD ||
                            atomic_load_explicit(&rk->state,
                                                 memory_order_relaxed) !=
                                HELIX_REGION_OLD ||
                            (k > 0U && !HelixRegion_HasFlag(
                                           rk, HELIX_REGION_FLAG_SUPER_CONT)) ||
                            HelixRegion_IsPinned(rk)) {
                            unitOk = false;
                            break;
                        }
                        sumLive += atomic_load_explicit(&rk->liveBytes,
                                                        memory_order_relaxed);
                    }
                    if (!unitOk || sumLive == 0U ||
                        sumLive > passLimit * (size_t)span) {
                        continue;
                    }
                    bool isLeafSrc =
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
                    HelixMediumSuperPool *targetMed =
                        isLeafSrc ? &heap->activeMediumLeafPool
                                  : &heap->activeMediumPool;
                    size_t medRem =
                        HelixMediumPool_MaxSlotRemainingBytes(targetMed);
                    uint32_t freeNow = atomic_load_explicit(
                        &heap->freeRegionCount, memory_order_relaxed);
                    if (medRem < sumLive &&
                        (freeNow < span ||
                         !HelixHeap_HasContiguousFreeRunEx(heap, span, true))) {
                        continue;
                    }
                    if (!helixFullArmSpanDekkerSTW(heap, i, span)) {
                        continue;
                    }
                    roundMarked += span;
                    for (uint32_t k = 0U; k < span && !roundAborted; k++) {
                        HelixRegion *rk = &heap->regions[i + k];
                        uintptr_t baseK = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, i + k);
                        uintptr_t topK = atomic_load_explicit(
                            &rk->top, memory_order_relaxed);
                        size_t gCur = HelixHeap_GranuleIndex(heap, baseK);
                        size_t gEnd = HelixHeap_GranuleIndex(heap, topK);
                        size_t found = 0U;
                        while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur,
                                                       gEnd, &found)) {
                            Object *obj =
                                (Object *)HelixHeap_AddrForGranule(heap, found);
                            helix_evacuateObjectImpl(
                                heap, obj, NULL, &compactPlab, &compactLeafPlab,
                                NULL, false, true, NULL);
                            if (UNLIKELY(atomic_load_explicit(
                                             &heap->evacAbortState
                                                  [HELIX_EVAC_DOMAIN_OLD],
                                             memory_order_acquire) !=
                                         HELIX_EVAC_NORMAL)) {
                                roundAborted = true;
                                break;
                            }
                            gCur = found + 1U;
                        }
                    }
                    if (roundAborted) {
                        // Unconditionally pin every constituent of this
                        // partially-evacuated super-region so no un-forwarded
                        // tail region can ever be freed after the abort.
                        for (uint32_t k = 0U; k < span; k++) {
                            HelixRegion_SetCyclePinMask(
                                &heap->regions[i + k],
                                HELIX_CYCLE_PIN_OLD_GROUP);
                        }
                        break;
                    }
                    continue;
                }
                size_t live =
                    atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
                if (live == 0 || live > passLimit) {
                    continue;
                }
                bool isLeafSrc = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
                uint32_t freeNow = atomic_load_explicit(&heap->freeRegionCount,
                                                        memory_order_relaxed);
                size_t normPlabRem =
                    compactPlab.limit > compactPlab.cursor
                        ? (size_t)(compactPlab.limit - compactPlab.cursor)
                        : 0U;
                size_t leafPlabRem =
                    compactLeafPlab.limit > compactLeafPlab.cursor
                        ? (size_t)(compactLeafPlab.limit -
                                   compactLeafPlab.cursor)
                        : 0U;
                size_t normPoolRem = HelixActivePool_TotalRemainingBytes(
                    heap, &heap->activeOldCopyPool);
                size_t leafPoolRem = HelixActivePool_TotalRemainingBytes(
                    heap, &heap->activeOldLeafCopyPool);
                size_t normOpen = normPlabRem + normPoolRem;
                size_t leafOpen = leafPlabRem + leafPoolRem;
                size_t freeBytes = (size_t)freeNow * heap->regionSize;
                // Only split a mixed non-leaf region across BOTH normal and
                // OLD_LEAF copy pools when there is headroom for both pools;
                // under 1-free-region OOM pressure, pack into `compactPlab`
                // directly so compaction always frees regions without aborting.
                bool useLeafPlab =
                    isLeafSrc || leafOpen >= live || freeNow >= 2U;
                size_t availBytes;
                if (isLeafSrc) {
                    availBytes = leafOpen + freeBytes;
                } else if (useLeafPlab) {
                    size_t minOpen = normOpen < leafOpen ? normOpen : leafOpen;
                    size_t worstFree =
                        (normOpen < live && leafOpen < live && freeNow > 0U)
                            ? ((size_t)(freeNow - 1U) * heap->regionSize)
                            : freeBytes;
                    availBytes = minOpen + worstFree;
                } else {
                    availBytes = normOpen + freeBytes;
                }
                if (availBytes < live) {
                    continue;
                }
                if (!helixFullArmRegionDekkerSTW(heap, i,
                                                 /*allowPermanentPin=*/false)) {
                    continue;
                }
                roundMarked++;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                size_t gCur = HelixHeap_GranuleIndex(heap, base);
                size_t gEnd = HelixHeap_GranuleIndex(heap, top);
                size_t found = 0;
                while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gEnd,
                                               &found)) {
                    Object *obj =
                        (Object *)HelixHeap_AddrForGranule(heap, found);
                    helix_evacuateObjectImpl(heap, obj, NULL, &compactPlab,
                                             useLeafPlab ? &compactLeafPlab
                                                         : NULL,
                                             NULL, false, true, NULL);
                    if (UNLIKELY(
                            atomic_load_explicit(
                                &heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                memory_order_acquire) != HELIX_EVAC_NORMAL)) {
                        roundAborted = true;
                        break;
                    }
                    gCur = found + 1;
                }
                if (roundAborted) {
                    break;
                }
            }
        }
        if (roundMarked == 0U) {
            break;
        }
        HelixHeap_RetirePlab(heap, &compactPlab);
        HelixHeap_RetirePlab(heap, &compactLeafPlab);

        // Fix all precise references in every surviving region (including
        // freshly allocated copy regions where addr >= tams) and weak/special
        // tables, then free all unpinned CSet regions so the next round sees
        // expanded free To-Space immediately.
        uint32_t committedRound = HelixHeap_CommittedRegions(heap);
        if (roundAborted) {
            propagateSuperRegionPinsSTW(heap, committedRound);
        }
        fullUpdateAllSurvivingRefsSTW(heap, committedRound);

        uint32_t roundFreed = 0U;
        for (uint32_t i = 0; i < committedRound; i++) {
            if (helixFullDisarmAndReclaimCSetRegionSTW(heap, i)) {
                compacted++;
                roundFreed++;
            }
        }
        if (roundFreed == 0U) {
            break;
        }
    }

    // Contiguous-Span Defragmentation for multi-region Humongous OOM recovery:
    // Normal compaction skips >85%-live dense regions, which can leave a half-
    // empty heap unable to satisfy a `span >= 2` contiguous allocation even
    // after Full STW. Select the lowest-live-byte movable window of length
    // `minRegionsNeeded` (scanning high-to-low to preserve LAFF tail shrink),
    // temporarily hold its already-FREE slots as RESERVED, evacuate only the
    // non-free dense regions in that window outside it, update all surviving
    // references, and restore the window into one guaranteed contiguous run.
    if (minRegionsNeeded > 1U && minRegionsNeeded <= committed &&
        !HelixHeap_HasContiguousFreeRunEx(heap, minRegionsNeeded, true)) {
        uint32_t freeNowSpan =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        size_t normPoolRemSpan =
            HelixActivePool_TotalRemainingBytes(heap, &heap->activeOldCopyPool);
        uint32_t bestStart = UINT32_MAX;
        size_t bestWinLive = SIZE_MAX;
        uint32_t bestWinNonFree = UINT32_MAX;
        int64_t s = (int64_t)committed - (int64_t)minRegionsNeeded;
        while (s >= 0) {
            uint32_t winFree = 0U;
            uint32_t winNonFree = 0U;
            size_t winLive = 0U;
            int64_t obstacle = -1;
            for (int64_t k = (int64_t)minRegionsNeeded - 1; k >= 0; k--) {
                uint32_t rIdx = (uint32_t)(s + k);
                HelixRegion *r = &heap->regions[rIdx];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if (st == HELIX_REGION_FREE) {
                    winFree++;
                    continue;
                }
                uintptr_t rBase =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
                uintptr_t rTams =
                    atomic_load_explicit(&r->tams, memory_order_relaxed);
                size_t rLive =
                    atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
                bool movable =
                    (st == HELIX_REGION_YOUNG ||
                     st == HELIX_REGION_YOUNG_SURVIVOR ||
                     st == HELIX_REGION_OLD) &&
                    !HelixRegion_IsPinned(r) &&
                    !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD |
                                                HELIX_REGION_FLAG_SUPER_CONT) &&
                    rTams > rBase && rLive > 0U;
                if (!movable) {
                    obstacle = (int64_t)rIdx;
                    break;
                }
                winNonFree++;
                winLive += rLive;
            }
            if (obstacle >= 0) {
                s = obstacle - (int64_t)minRegionsNeeded;
                continue;
            }
            if (winNonFree > 0U) {
                uint32_t outsideFree =
                    (freeNowSpan > winFree) ? (freeNowSpan - winFree) : 0U;
                size_t minNeededRegs =
                    (winLive + heap->regionSize - 1U) >> heap->regionShift;
                size_t availOutBytes =
                    normPoolRemSpan + (size_t)outsideFree * heap->regionSize;
                if (outsideFree >= minNeededRegs + 1U &&
                    availOutBytes >= winLive + heap->regionSize) {
                    if (winLive < bestWinLive ||
                        (winLive == bestWinLive &&
                         winNonFree < bestWinNonFree)) {
                        bestStart = (uint32_t)s;
                        bestWinLive = winLive;
                        bestWinNonFree = winNonFree;
                    }
                }
            }
            s--;
        }
        if (bestStart != UINT32_MAX) {
            atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                  HELIX_EVAC_NORMAL, memory_order_release);
            for (uint32_t k = 0U; k < minRegionsNeeded; k++) {
                uint32_t rIdx = bestStart + k;
                if (atomic_load_explicit(&heap->regions[rIdx].state,
                                         memory_order_relaxed) ==
                    HELIX_REGION_FREE) {
                    (void)helix_holdFreeRegionSTW(heap, rIdx);
                }
            }
            bool defragAborted = false;
            uint32_t defragMarked = 0U;
            for (uint32_t k = 0U; k < minRegionsNeeded && !defragAborted; k++) {
                uint32_t rIdx = bestStart + k;
                HelixRegion *r = &heap->regions[rIdx];
                if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
                    HELIX_REGION_RESERVED) {
                    continue;
                }
                if (!helixFullArmRegionDekkerSTW(heap, rIdx,
                                                 /*allowPermanentPin=*/false)) {
                    break;
                }
                defragMarked++;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                size_t gCur = HelixHeap_GranuleIndex(heap, base);
                size_t gEnd = HelixHeap_GranuleIndex(heap, top);
                size_t found = 0U;
                while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gEnd,
                                               &found)) {
                    Object *obj =
                        (Object *)HelixHeap_AddrForGranule(heap, found);
                    helix_evacuateObjectImpl(heap, obj, NULL, &compactPlab,
                                             NULL, NULL, false, true, NULL);
                    if (UNLIKELY(
                            atomic_load_explicit(
                                &heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                memory_order_acquire) != HELIX_EVAC_NORMAL)) {
                        defragAborted = true;
                        break;
                    }
                    gCur = found + 1U;
                }
            }
            HelixHeap_RetirePlab(heap, &compactPlab);
            HelixHeap_RetirePlab(heap, &compactLeafPlab);
            if (defragMarked > 0U) {
                uint32_t committedDefrag = HelixHeap_CommittedRegions(heap);
                fullUpdateAllSurvivingRefsSTW(heap, committedDefrag);
            }
            for (uint32_t k = 0U; k < minRegionsNeeded; k++) {
                uint32_t rIdx = bestStart + k;
                if (helixFullLoadCSet(heap, rIdx) == HELIX_CSET_OLD) {
                    if (helixFullDisarmAndReclaimCSetRegionSTW(heap, rIdx)) {
                        compacted++;
                    }
                } else if (atomic_load_explicit(&heap->regions[rIdx].state,
                                                memory_order_relaxed) ==
                           HELIX_REGION_RESERVED) {
                    helix_releaseHeldFreeRegionSTW(heap, rIdx);
                }
            }
            atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                  HELIX_EVAC_NORMAL, memory_order_release);
        }
    }

    // Pin-Aware Partial Evacuation: when freeRegionCount remains scarce after
    // normal unpinned compaction (e.g. tight 4-16 MB heaps with hundreds of
    // conservatively stack-pinned suspended virtual threads), identify exact
    // conservatively-referenced object granules in `scannedBitmap` and evacuate
    // unpinned live objects out of pinned regions so dead space & tails can be
    // swept cleanly below.
    uint32_t freeAfterUnpinned =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    bool didPartialPinnedEvac = false;
    if (freeAfterUnpinned < minFreeTarget) {
        bool hasPinnedSparse = false;
        for (uint32_t i = 0; i < committed; i++) {
            HelixRegion *r = &heap->regions[i];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if ((st == HELIX_REGION_YOUNG ||
                 st == HELIX_REGION_YOUNG_SURVIVOR || st == HELIX_REGION_OLD) &&
                !HelixRegion_IsSuperRegion(r) &&
                !HelixRegion_HasTransientPin(r) && HelixRegion_IsPinned(r) &&
                atomic_load_explicit(&r->liveBytes, memory_order_relaxed) >
                    0U) {
                hasPinnedSparse = true;
                break;
            }
        }
        if (hasPinnedSparse) {
            atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                  HELIX_EVAC_NORMAL, memory_order_release);
            markExactConservativePinnedObjectsSTW(heap);
            bool pinnedEvacAborted = false;
            for (uint32_t i = 0; i < committed && !pinnedEvacAborted; i++) {
                if (helixFullLoadCSet(heap, i) == HELIX_CSET_OLD) {
                    continue;
                }
                HelixRegion *r = &heap->regions[i];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if ((st != HELIX_REGION_YOUNG &&
                     st != HELIX_REGION_YOUNG_SURVIVOR &&
                     st != HELIX_REGION_OLD) ||
                    HelixRegion_IsSuperRegion(r) ||
                    HelixRegion_HasTransientPin(r) ||
                    !HelixRegion_IsPinned(r)) {
                    continue;
                }
                size_t live =
                    atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
                if (live == 0U) {
                    continue;
                }
                // Arm `csetTable[i] = HELIX_CSET_OLD (seq_cst)` BEFORE
                // scanning `pinBitmap` so concurrent Unmanaged `pin_scoped` /
                // `pin_raw_ptr` observes the CSet via Dekker `seq_cst`
                // handshake instead of pinning a granule concurrently being
                // evacuated.
                if (!helixFullArmRegionDekkerSTW(heap, i,
                                                 /*allowPermanentPin=*/true)) {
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
                            Rtti *oRtti = HelixObject_RttiFromHeader(h);
                            bool objLeaf = HelixObject_IsPointerFree(oRtti);
                            size_t sz = HelixObject_SizeFromHeader(obj, h);
                            uint32_t freeNow = atomic_load_explicit(
                                &heap->freeRegionCount, memory_order_relaxed);
                            HelixAllocBuffer *checkPlab =
                                objLeaf ? &compactLeafPlab : &compactPlab;
                            size_t plabRem =
                                checkPlab->limit > checkPlab->cursor
                                    ? (size_t)(checkPlab->limit -
                                               checkPlab->cursor)
                                    : 0U;
                            size_t copyRem =
                                HelixActivePool_TotalRemainingBytes(
                                    heap, objLeaf ? &heap->activeOldLeafCopyPool
                                                  : &heap->activeOldCopyPool);
                            size_t availBytes =
                                plabRem + copyRem +
                                (size_t)freeNow * heap->regionSize;
                            if (availBytes < sz) {
                                break;
                            }
                            Object *evac = helix_evacuateObjectImpl(
                                heap, obj, NULL, &compactPlab, &compactLeafPlab,
                                NULL, false, true, NULL);
                            if (evac != obj) {
                                evacuatedBytes +=
                                    Helix_AlignUp(sz, HELIX_ALLOC_ALIGNMENT);
                                didPartialPinnedEvac = true;
                            } else if (UNLIKELY(
                                           atomic_load_explicit(
                                               &heap->evacAbortState
                                                    [HELIX_EVAC_DOMAIN_OLD],
                                               memory_order_acquire) !=
                                           HELIX_EVAC_NORMAL)) {
                                pinnedEvacAborted = true;
                                break;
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
                } else {
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[i],
                        HELIX_CSET_NONE, memory_order_seq_cst);
                }
            }
        }
    }
    HelixHeap_RetirePlab(heap, &compactPlab);
    HelixHeap_RetirePlab(heap, &compactLeafPlab);

    uint32_t committedPostCompact = HelixHeap_CommittedRegions(heap);
    if (didPartialPinnedEvac) {
        fullUpdateAllSurvivingRefsSTW(heap, committedPostCompact);
    }

    bool dbgFull = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG);
    uint32_t dbgFree = 0, dbgYoung = 0, dbgOld = 0, dbgHum = 0, dbgPinCyc = 0,
             dbgPinPerm = 0, dbgOther = 0;
    size_t dbgLiveBytes = 0;

    // Clear any remaining CSet tags and scrub forwarded shells in pinned
    // regions.
    for (uint32_t i = 0; i < committedPostCompact; i++) {
        if (helixFullDisarmAndReclaimCSetRegionSTW(heap, i)) {
            compacted++;
        }
    }

    // When freeRegionCount is still scarce (<= reserve + 4 regions) after
    // compaction (pin-fragmented tight heap), sweep dead space inside
    // surviving pinned/sparse regions, trim r->top, and publish 512B-aligned
    // zeroed gaps into heap->recycledGaps so mutators can keep allocating
    // without OOM. Bound per-STW zeroing to `max(clamp(sweepFreeTarget *
    // regionSize, 16 MB, 64 MB), regionSize)` and cap total swept regions to
    // `max(sweepBudget / regionSize, 1)` so multi-GB heaps never incur O(heap)
    // STW pauses, while keeping pinned Old regions intact when plenty of clean
    // free regions already exist.
    uint32_t sweepFreeTarget = HelixHeap_MinFreeReserveRegions(heap) + 4U;
    if (sweepFreeTarget < 4U) {
        sweepFreeTarget = 4U;
    }
    if (sweepFreeTarget > minFreeTarget) {
        sweepFreeTarget = minFreeTarget;
    }
    uint32_t recycledGapsAdded = 0U;
    if (atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed) <
        sweepFreeTarget) {
        size_t sweepBudget = (size_t)sweepFreeTarget * heap->regionSize;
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
                if (HelixRegion_IsExplicitlyPinned(r))
                    dbgPinPerm++;
                dbgLiveBytes +=
                    atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
            }
        }
        HelixRegion_ClearFlag(&heap->regions[i], HELIX_REGION_FLAG_LEAF_HIT);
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
            if (st == HELIX_REGION_OLD &&
                !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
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
            } else if (st == HELIX_REGION_HUMONGOUS_START) {
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, i);
                if (atomic_load_explicit(&r->top, memory_order_acquire) >
                        base &&
                    HelixBitmap_Test(&heap->allocBitmap,
                                     HelixHeap_GranuleIndex(heap, base))) {
                    Object *hObj = (Object *)base;
                    uintptr_t hh = HelixObject_LoadHeaderAcquire(hObj);
                    if (hh != 0U && !HelixObject_IsForwardedWord(hh) &&
                        !HelixObject_IsPointerFree(
                            HelixObject_RttiFromHeader(hh))) {
                        size_t hBytes = HelixObject_SizeFromHeader(hObj, hh);
                        size_t usedCards =
                            (hBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
                        size_t maxSpanCards =
                            ((size_t)(r->humongousSpan > 0U ? r->humongousSpan
                                                            : 1U) *
                             heap->regionSize) >>
                            HELIX_CARD_SHIFT;
                        if (usedCards > maxSpanCards) {
                            usedCards = maxSpanCards;
                        }
                        if (usedCards > 0U) {
                            size_t startC = HelixHeap_CardIndex(heap, base);
                            memset(&heap->cardTable[startC], 1, usedCards);
                        }
                    }
                }
            }
        }
    }

    atomic_store_explicit(&heap->clearSoftReferences, false,
                          memory_order_release);
    atomic_store_explicit(&heap->youngEagerLeafSurvPermille, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->youngEagerLeafBackoff, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->youngEagerLeafCooldownOldGcs, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->youngEagerLeafCooldownArmedNs, 0ULL,
                          memory_order_release);
    atomic_store_explicit(&heap->lastYoungPinnedRegions, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->lastYoungEmptyRegions, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->lastYoungAllocatedRegions,
                          atomic_load_explicit(&heap->youngAllocatedRegions,
                                               memory_order_relaxed),
                          memory_order_release);
    atomic_store_explicit(
        &heap->lastYoungPostRegions,
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed),
        memory_order_release);
    atomic_store_explicit(&heap->youngBurstStartNs, 0ULL, memory_order_release);
    atomic_store_explicit(&heap->directOldBurstStartNs, 0ULL,
                          memory_order_release);
    atomic_store_explicit(&heap->memCtrl.pulseHoldTicks, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->memCtrl.promoHoldTicks, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->memCtrl.allocHoldTicks, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->memCtrl.allocEnvRateBps, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->memCtrl.promoEnvRateBps, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->memCtrl.piIntegralPermille, 0,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->youngFallbackPromoted, false,
                          memory_order_release);
    atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwSpecialCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwMutatorCount, 0U, memory_order_relaxed);
    // Clear `scannedBitmap` across pre-shrink `committedGranules` strictly
    // BEFORE `HelixHeap_TryShrinkTail` can lower `committedRegions`, so no
    // stale bits from Young/Survivor Green Tea spans or conservative pin marks
    // ever survive in `[newCommitted, oldCommitted)` across a later `TryGrow`.
    if (heap->scannedBitmap.words != NULL) {
        HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0U,
                                      HelixHeap_CommittedGranules(heap));
    }
    HelixHeap_TryShrinkTail(heap);
    if (HelixPolicy_CompactScaleRegions(HelixHeap_CommittedRegions(heap),
                                        heap->regionSize) < 64U) {
        uint8_t minAge = (heap->maxPromotionAge < (uint8_t)HELIX_PROMOTION_AGE)
                             ? heap->maxPromotionAge
                             : (uint8_t)HELIX_PROMOTION_AGE;
        if (minAge < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
            minAge = (uint8_t)HELIX_MIN_PROMOTION_AGE;
        }
        if (minAge > heap->maxPromotionAge) {
            minAge = heap->maxPromotionAge;
        }
        atomic_store_explicit(&heap->tenuringThreshold, minAge,
                              memory_order_release);
        HelixPolicy_TenuringAgeGuardInit(&heap->tenuringAgeGuard);
    }
    helix_updateOldTriggerAfterMajorGC(heap, false);

    uint64_t endNs = Time_current_nanos();
    atomic_store_explicit(&heap->directOldAllocBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastDirectOldSampleNs, endNs,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastAnyGcEndNs, endNs, memory_order_release);
    atomic_fetch_add_explicit(&heap->fullGcCount, 1, memory_order_release);
    HelixHeap_RefillEmergencyReserve(heap);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(startNs, endNs);

    // Clear stale pre-Full-STW async GC requests before releasing STW so
    // background coordinators never immediately wake up and wipe freshly swept
    // recycledGaps (or run redundant Young/Old cycles) right after Full STW.
    // Always flip `oldReclaimedEver` whenever `oldLiveBitmapValid` is enabled
    // so subsequent Young GCs that skip dead pre-TAMS Old objects cannot leave
    // unverified stale pointers if `oldLiveBitmapValid` is later cleared.
    atomic_store_explicit(&heap->oldReclaimedEver, true, memory_order_release);
    atomic_store_explicit(&heap->oldLiveBitmapValid, true,
                          memory_order_release);
    atomic_store_explicit(&heap->consecutiveYoungSkips, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_relaxed);
    if (reclaimed > 0U || compacted > 0U) {
        atomic_store_explicit(&heap->consecutiveZeroReclaimOldGcs, 0U,
                              memory_order_release);
        atomic_store_explicit(&heap->consecutiveLowGainOldGcs, 0U,
                              memory_order_release);
    }
    HelixHeap_CompleteExternalMemoryGcCycle(heap, preFullExtBytes,
                                            preFullRelEpoch);
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_release);
    atomic_store_explicit(&heap->bgRequestOld, false, memory_order_release);

    // Keep heap->phase == HELIX_PHASE_FULL_STW across Release so STW pause
    // telemetry records `full_stw` accurately before resetting to IDLE under
    // gcCycleLock + youngGcBlocked.
    HelixVerify_CheckSTW(heap, HELIX_VERIFY_FULL_STW, HELIX_CSET_NONE, 0U);
    HelixSynchronizer_Release(callerIsMutator);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_IDLE, memory_order_release);
    helixFullReleasePinGateWriteSTW(heap);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    mutex_unlock(&heap->gcCycleLock);
    HelixHeap_RebuildSpecialHashIfNeeded(heap);
    if (!isOomRecovery) {
        HelixHeap_DecayFreeRegionsMode(heap, true);
    }
    HelixHeap_NotifyGcProgress(heap);

    if (!callerIsMutator) {
        HelixCollector_InvokePendingWeakRefCallback(heap, false);
    }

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
    return collectFullSTWLocked(heap, callerIsMutator, clearSoftRefs, 0U,
                                false);
}

static bool helix_hasFullOomHeadroomLocked(HelixHeap *heap,
                                           uint64_t expectedFullGcCount,
                                           uint32_t minRegionsNeeded) {
    if (minRegionsNeeded <= 1U) {
        return atomic_load_explicit(&heap->freeRegionCount,
                                    memory_order_acquire) >
                   HelixHeap_EffectiveMutatorMinFree(heap) ||
               (atomic_load_explicit(&heap->fullGcCount,
                                     memory_order_acquire) !=
                    expectedFullGcCount &&
                HelixHeap_HasUsableRecycledGapHeadroom(heap));
    }
    return HelixHeap_HasContiguousFreeRunEx(heap, minRegionsNeeded, false) ||
           atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
               expectedFullGcCount;
}

bool helix_collectFullSTWOnOOMImpl(HelixHeap *heap,
                                   uint64_t expectedFullGcCount,
                                   uint32_t minRegionsNeeded) {
    helix_acquireGcCycleLock(heap, true);
    // Fast abort if an in-flight concurrent Old GC or sibling Full STW already
    // restored sufficient free headroom while this thread waited for
    // `gcCycleLock`.
    if (helix_hasFullOomHeadroomLocked(heap, expectedFullGcCount,
                                       minRegionsNeeded)) {
        mutex_unlock(&heap->gcCycleLock);
        return false;
    }
    // Block new Young GCs and drain any in-flight concurrent Young GC BEFORE
    // committing to Full STW: while Young GC holds a transient
    // `activeYoungToSpaceReserve`, `freeRegionCount` may temporarily sit below
    // `EffectiveMutatorMinFree` and jump cleanly above reserve once
    // Finish-Young reclaims its CSet.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    helix_waitYoungGcIdle(heap, true);
    if (helix_hasFullOomHeadroomLocked(heap, expectedFullGcCount,
                                       minRegionsNeeded)) {
        atomic_store_explicit(&heap->youngGcBlocked, false,
                              memory_order_release);
        mutex_unlock(&heap->gcCycleLock);
        HelixHeap_NotifyGcProgress(heap);
        return false;
    }
    return collectFullSTWLocked(heap, true, true, minRegionsNeeded, true);
}

#endif // defined(SCALANATIVE_GC_HELIX)

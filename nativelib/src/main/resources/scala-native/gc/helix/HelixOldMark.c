#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixCollectorInternal.h"
#include "stackOverflowGuards.h"

static void enterOldMarkWorker(HelixHeap *heap) {
    helix_mutex_lock(&heap->oldMarkPauseLock);
    while (atomic_load_explicit(&heap->oldMarkPauseRequested,
                                memory_order_acquire)) {
        helix_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    heap->oldMarkActiveWorkers++;
    helix_mutex_unlock(&heap->oldMarkPauseLock);
}

static void leaveOldMarkWorker(HelixHeap *heap) {
    helix_mutex_lock(&heap->oldMarkPauseLock);
    heap->oldMarkActiveWorkers--;
    helix_cond_broadcast(&heap->oldMarkPauseCond);
    helix_mutex_unlock(&heap->oldMarkPauseLock);
}

static void parkOldMarkWorker(HelixHeap *heap, HelixLocalStack *stack,
                              HelixLocalStack *youngStack,
                              HelixLocalStack *weakStack,
                              HelixLocalSpanQueue *localSpans) {
    // Flush worker-private chunks to shared queues so Finish-Young STW sees
    // and rewrites every in-flight Young CSet reference.
    HelixLocalStack_Flush(stack);
    HelixLocalStack_Flush(youngStack);
    HelixLocalStack_Flush(weakStack);
    if (localSpans != NULL) {
        HelixLocalSpanQueue_Flush(localSpans);
    }
    helix_mutex_lock(&heap->oldMarkPauseLock);
    heap->oldMarkPausedWorkers++;
    helix_cond_broadcast(&heap->oldMarkPauseCond);
    while (atomic_load_explicit(&heap->oldMarkPauseRequested,
                                memory_order_acquire)) {
        helix_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    heap->oldMarkPausedWorkers--;
    helix_mutex_unlock(&heap->oldMarkPauseLock);
}

void helix_pauseOldMarkWorkers(HelixHeap *heap) {
    helix_mutex_lock(&heap->oldMarkPauseLock);
    atomic_store_explicit(&heap->oldMarkPauseRequested, true,
                          memory_order_release);
    while (heap->oldMarkPausedWorkers < heap->oldMarkActiveWorkers) {
        helix_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    helix_mutex_unlock(&heap->oldMarkPauseLock);
}

void helix_resumeOldMarkWorkers(HelixHeap *heap) {
    helix_mutex_lock(&heap->oldMarkPauseLock);
    atomic_store_explicit(&heap->oldMarkPauseRequested, false,
                          memory_order_release);
    helix_cond_broadcast(&heap->oldMarkPauseCond);
    helix_mutex_unlock(&heap->oldMarkPauseLock);
}

// =============================================================================
// Phase Implementation: Group-wise Concurrent Old GC
// with Green Tea 8 KiB Page-Centric + SIMD Marking
// =============================================================================

static INLINE void helixEnqueueOldSpan(HelixHeap *heap, uint32_t spanId,
                                       size_t granule,
                                       HelixLocalSpanQueue *localSpans) {
    // Packed Green Tea representative+hit state machine:
    // - IDLE -> SINGLE|rep: record 10-bit granule offset and enqueue spanId.
    // - SINGLE -> MULTI:    second hit arrived while queued/scanning; upgrade
    //                       to MULTI so consumer runs full SIMD diff sweep.
    // - MULTI:              already batching; liveBitmap seq_cst bit is visible
    //                       to consumer's Dekker re-check.
    uint16_t cur = atomic_load_explicit(&heap->spanQueueState[spanId],
                                        memory_order_seq_cst);
    for (;;) {
        uint16_t st = cur & HELIX_SPAN_STATE_MASK;
        if (st == HELIX_SPAN_STATE_MULTI) {
            return;
        }
        if (st == HELIX_SPAN_STATE_IDLE) {
            uint16_t desired = HELIX_SPAN_STATE_SINGLE |
                               (uint16_t)(granule & HELIX_SPAN_REP_MASK);
            if (atomic_compare_exchange_weak_explicit(
                    &heap->spanQueueState[spanId], &cur, desired,
                    memory_order_seq_cst, memory_order_seq_cst)) {
                if (localSpans != NULL) {
                    HelixLocalSpanQueue_Push(localSpans, spanId);
                } else {
                    HelixSpanQueue_PushOne(&heap->oldSpanQueue, spanId);
                }
                return;
            }
        } else {
            // st == HELIX_SPAN_STATE_SINGLE
            if (atomic_compare_exchange_weak_explicit(
                    &heap->spanQueueState[spanId], &cur, HELIX_SPAN_STATE_MULTI,
                    memory_order_seq_cst, memory_order_seq_cst)) {
                return;
            }
        }
    }
}

static INLINE Object *markObjectLiveResolve(HelixHeap *heap, Object *obj,
                                            HelixLocalStack *stack,
                                            HelixLocalStack *youngStack,
                                            HelixLocalStack *oldWeakStack,
                                            HelixLocalSpanQueue *localSpans,
                                            bool verifiedObjectStart) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return NULL;
    uintptr_t rawAddr = (uintptr_t)obj;
    if ((rawAddr & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return NULL;
    uint32_t rawRIdx = HelixHeap_RegionIndex(heap, rawAddr);
    // SATB Allocate-Black: objects at or above TAMS are implicitly live and
    // may belong to active mutator TLABs; return before reading header or
    // allocBitmap.
    if (rawRIdx >= HelixHeap_CommittedRegions(heap) ||
        rawAddr >= atomic_load_explicit(&heap->regions[rawRIdx].tams,
                                        memory_order_acquire))
        return obj;

    // Green Tea Page-Centric Fast Path for HELIX_REGION_OLD:
    // Old regions never move during Old Phase 1 Mark (or Full STW Mark) and
    // always have HELIX_BM_FULL allocBitmap below TAMS. Record the hit in
    // liveBitmap and enqueue the 8 KiB span via pure address arithmetic with
    // ZERO target object header or RTTI dereference.
    HelixRegionState rawSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rawRIdx].state, memory_order_relaxed);
    if (LIKELY(rawSt == HELIX_REGION_OLD)) {
        if (UNLIKELY(atomic_load_explicit(&heap->regions[rawRIdx].bitmapState,
                                          memory_order_acquire) !=
                     HELIX_BM_FULL)) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, rawRIdx);
        }
        size_t granule = HelixHeap_GranuleIndex(heap, rawAddr);
        if (HelixBitmap_TestRelaxed(&heap->liveBitmap, granule)) {
            return obj;
        }
        if (!verifiedObjectStart &&
            !HelixBitmap_TestRelaxed(&heap->allocBitmap, granule))
            return NULL;
        if (HelixBitmap_SetAtomicSeqCst(&heap->liveBitmap, granule)) {
            uint32_t spanId = HelixHeap_SpanIndex(heap, rawAddr);
            helixEnqueueOldSpan(heap, spanId, granule, localSpans);
        }
        return obj;
    }

    size_t rawGranule = HelixHeap_GranuleIndex(heap, rawAddr);
    if (!verifiedObjectStart &&
        !HelixHeap_IsValidRetiredObjectStart(heap, rawRIdx, obj))
        return NULL;

    Object *rawObj = obj;
    Object *fwd = HelixObject_ResolveForwarded(rawObj);
    if (UNLIKELY(fwd != rawObj)) {
        // `rawObj` (pre-TAMS) was already evacuated by a co-running Young GC
        // before ResolveForwarded. Deduplicate via `rawObj`'s liveBitmap bit
        // and enqueue the To-Space copy `fwd` (even when `fwd` is post-TAMS
        // Survivor/Old) so outgoing pre-TAMS Old / pinned-Young edges
        // (including conservative raw-pointer fields) are never dropped.
        if (HelixHeap_ContainsPtr(heap, fwd) &&
            !HelixBitmap_TestRelaxed(&heap->liveBitmap, rawGranule) &&
            HelixBitmap_SetAtomic(&heap->liveBitmap, rawGranule)) {
            uintptr_t fh = HelixObject_LoadHeaderAcquire(fwd);
            if (fh != 0U && !HelixObject_IsForwardedWord(fh) &&
                !HelixObject_IsPointerFree(HelixObject_RttiFromHeader(fh))) {
                uint32_t fwdR = HelixHeap_RegionIndex(heap, (uintptr_t)fwd);
                if (fwdR < HelixHeap_CommittedRegions(heap)) {
                    HelixRegionState fwdSt =
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[fwdR].state, memory_order_relaxed);
                    HelixLocalStack *dstStack =
                        (youngStack != NULL && isYoungRegionState(fwdSt))
                            ? youngStack
                            : stack;
                    HelixLocalStack_Push(dstStack, (void *)fwd);
                }
            }
        }
        return fwd;
    }

    if (HelixBitmap_TestRelaxed(&heap->liveBitmap, rawGranule)) {
        return rawObj;
    }

    uint32_t rIdx = rawRIdx;
    size_t granule = rawGranule;

    if (HelixBitmap_SetAtomic(&heap->liveBitmap, granule)) {
        uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
        if (h == 0)
            return obj;
        if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
            // Forwarded mid-mark by a co-running Young GC after
            // ResolveForwarded: enqueue the To-Space copy so its outgoing
            // pre-TAMS Old/pinned-Young edges are never dropped.
            Object *midFwd =
                HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(h));
            if (HelixHeap_ContainsPtr(heap, midFwd)) {
                uintptr_t fh = HelixObject_LoadHeaderAcquire(midFwd);
                if (fh != 0U && !HelixObject_IsForwardedWord(fh) &&
                    !HelixObject_IsPointerFree(
                        HelixObject_RttiFromHeader(fh))) {
                    uint32_t fwdR =
                        HelixHeap_RegionIndex(heap, (uintptr_t)midFwd);
                    if (fwdR < HelixHeap_CommittedRegions(heap)) {
                        HelixRegionState fwdSt =
                            (HelixRegionState)atomic_load_explicit(
                                &heap->regions[fwdR].state,
                                memory_order_relaxed);
                        HelixLocalStack *dstStack =
                            (youngStack != NULL && isYoungRegionState(fwdSt))
                                ? youngStack
                                : stack;
                        HelixLocalStack_Push(dstStack, (void *)midFwd);
                    }
                }
                return midFwd;
            }
            return obj;
        }
        HelixObject_AssertLockWords(obj, h);
        size_t size = HelixObject_SizeFromHeader(obj, h);
        atomic_fetch_add_explicit(&heap->regions[rIdx].liveBytes, size,
                                  memory_order_relaxed);
        Rtti *rtti = HelixObject_RttiFromHeader(h);
        if (HelixObject_IsPointerFree(rtti)) {
            return obj;
        }
        HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[rIdx].state, memory_order_relaxed);
        HelixLocalStack *dstStack =
            (youngStack != NULL && isYoungRegionState(dstSt)) ? youngStack
                                                              : stack;
        HelixLocalStack_Push(dstStack, (void *)obj);

        if (UNLIKELY(helix_shouldDeferReferenceKind(
                heap, Rtti_ReferenceKind(rtti)))) {
            if (oldWeakStack != NULL) {
                HelixLocalStack_Push(oldWeakStack, (void *)obj);
            } else {
                void *item = (void *)obj;
                HelixWorkQueue_PushItems(&heap->oldWeakRefQueue, &item, 1);
            }
        }
    }
    return obj;
}

void helix_markObjectLive(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                          HelixLocalStack *youngStack,
                          HelixLocalStack *oldWeakStack,
                          HelixLocalSpanQueue *localSpans,
                          bool verifiedObjectStart) {
    (void)markObjectLiveResolve(heap, obj, stack, youngStack, oldWeakStack,
                                localSpans, verifiedObjectStart);
}

void helix_oldMarkRootCallback(HelixHeap *heap, Object *obj, void *ctx) {
    OldMarkRootCtx *rctx = (OldMarkRootCtx *)ctx;
    // obj was already verified as an exact object start by
    // HelixHeap_FindObjectContaining; avoid materializing whole Young regions
    // inside Init-Mark STW.
    helix_markObjectLive(heap, obj, rctx->stack, rctx->youngStack, NULL,
                         rctx->spans, true);
}

static INLINE void oldMarkProcessRef(HelixHeap *heap, void *slot, uintptr_t val,
                                     HelixLocalStack *stack,
                                     HelixLocalStack *youngStack,
                                     HelixLocalStack *weakStack,
                                     HelixLocalSpanQueue *localSpans,
                                     bool recordCRDT, uint32_t srcRegion) {
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    if (UNLIKELY((val & (HELIX_ALLOC_ALIGNMENT - 1)) != 0))
        return;

    uint32_t targetRIdx = HelixHeap_RegionIndex(heap, val);
    if (UNLIKELY(targetRIdx >= HelixHeap_CommittedRegions(heap)))
        return;
    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[targetRIdx].state, memory_order_relaxed);

    if (LIKELY(targetSt == HELIX_REGION_OLD)) {
        // Fast Old-to-Old/Young-to-Old path: Old objects never move during
        // Phase 1 Mark, so zero ResolveForwarded / header dereference is needed
        // for either marking or CRDT piggybacking.
        if (val < atomic_load_explicit(&heap->regions[targetRIdx].tams,
                                       memory_order_acquire)) {
            if (UNLIKELY(atomic_load_explicit(
                             &heap->regions[targetRIdx].bitmapState,
                             memory_order_acquire) != HELIX_BM_FULL)) {
                HelixHeap_EnsureRegionBitmapMaterialized(heap, targetRIdx);
            }
            size_t granule = HelixHeap_GranuleIndex(heap, val);
            if (!HelixBitmap_TestRelaxed(&heap->liveBitmap, granule) &&
                LIKELY(HelixBitmap_TestRelaxed(&heap->allocBitmap, granule)) &&
                HelixBitmap_SetAtomicSeqCst(&heap->liveBitmap, granule)) {
                uint32_t spanId = HelixHeap_SpanIndex(heap, val);
                helixEnqueueOldSpan(heap, spanId, granule, localSpans);
            }
        }
        if (recordCRDT && srcRegion != targetRIdx && srcRegion != UINT32_MAX) {
            size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            HelixCRDT_Record(&heap->crdt, srcCard, targetRIdx);
        }
        return;
    }

    // SATB Allocate-Black: non-OLD objects at or above TAMS (or in inactive
    // regions) are implicitly live and may belong to active mutator TLABs.
    // Validate object-start boundaries BEFORE calling ResolveForwarded so a
    // stale reference slot inside a conservatively-marked dead object pointing
    // into a recycled region's payload can never dereference a fake `0b11`
    // forwarding word. Passing `(Object *)val` directly to
    // `helix_markObjectLive(..., true)` also preserves pre-ResolveForwarded
    // Path A forwarding to post-TAMS Survivor/Old copies.
    if (HelixRegion_IsInactiveState(targetSt) ||
        targetSt == HELIX_REGION_HUMONGOUS_CONT ||
        val >= atomic_load_explicit(&heap->regions[targetRIdx].tams,
                                    memory_order_acquire)) {
        return;
    }

    if (!HelixHeap_IsValidRetiredObjectStart(heap, targetRIdx,
                                             (const Object *)val)) {
        return;
    }

    // Resolve forwarding ONCE inside `markObjectLiveResolve` and reuse the
    // returned target directly for CRDT piggybacking (no second header load).
    Object *target = markObjectLiveResolve(
        heap, (Object *)val, stack, youngStack, weakStack, localSpans, true);

    // CRDT Piggyback: record outgoing cross-region
    // reference at 512B card granularity while marking.
    if (recordCRDT && srcRegion != UINT32_MAX && target != NULL &&
        HelixHeap_ContainsPtr(heap, target)) {
        uint32_t dstRegion = HelixHeap_RegionIndex(heap, (uintptr_t)target);
        if (srcRegion != dstRegion) {
            size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            HelixCRDT_Record(&heap->crdt, srcCard, dstRegion);
        }
    }
}

static INLINE void oldMarkVisitObjectPrecise(
    HelixHeap *heap, Object *obj, Rtti *rtti, bool includeSoftReferent,
    HelixLocalStack *stack, HelixLocalStack *youngStack,
    HelixLocalStack *weakStack, HelixLocalSpanQueue *localSpans,
    bool recordCRDT, uint32_t srcRegion, bool isParallel) {
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            size_t len = (size_t)ah->length;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
            _Atomic(uint32_t) *elems = (_Atomic(uint32_t) *)(ah + 1);
            size_t i = 0;
            for (; i + 4 <= len; i += 4) {
                uint32_t encs[4];
#if defined(HELIX_SIMD_TSAN)
                encs[0] = atomic_load_explicit(&elems[i], memory_order_acquire);
                encs[1] =
                    atomic_load_explicit(&elems[i + 1], memory_order_acquire);
                encs[2] =
                    atomic_load_explicit(&elems[i + 2], memory_order_acquire);
                encs[3] =
                    atomic_load_explicit(&elems[i + 3], memory_order_acquire);
#else
                encs[0] = atomic_load_explicit(&elems[i], memory_order_relaxed);
                encs[1] =
                    atomic_load_explicit(&elems[i + 1], memory_order_relaxed);
                encs[2] =
                    atomic_load_explicit(&elems[i + 2], memory_order_relaxed);
                encs[3] =
                    atomic_load_explicit(&elems[i + 3], memory_order_relaxed);
#endif
                uint32_t mask = HelixSimd_InHeapMask4Compressed(encs);
                while (mask != 0U) {
                    unsigned k = HelixSwar_Ctz32(mask);
                    mask = HelixSwar_ClearLowestBit32(mask);
                    uintptr_t val = HelixCompressed_DecodeHeap(encs[k]);
                    oldMarkProcessRef(heap, (void *)&elems[i + k], val, stack,
                                      youngStack, weakStack, localSpans,
                                      recordCRDT, srcRegion);
                }
                if (isParallel && UNLIKELY((i & 252U) == 252U)) {
                    if (localSpans->pushChunk != NULL &&
                        localSpans->pushChunk->count >= 8U &&
                        HelixSpanQueue_ChunkCount(localSpans->shared) == 0U) {
                        HelixLocalSpanQueue_Publish(localSpans);
                    }
                    HelixLocalStack_ShareHalf(youngStack);
                    HelixLocalStack_ShareHalf(stack);
                }
            }
            for (; i < len; i++) {
                uint32_t enc =
                    atomic_load_explicit(&elems[i], memory_order_acquire);
                if (HelixCompressed_IsHeapEnc(enc)) {
                    oldMarkProcessRef(heap, (void *)&elems[i],
                                      HelixCompressed_DecodeHeap(enc), stack,
                                      youngStack, weakStack, localSpans,
                                      recordCRDT, srcRegion);
                }
            }
#else
            _Atomic(uintptr_t) *elems = (_Atomic(uintptr_t) *)(ah + 1);
            uintptr_t heapBase = heap->heapBase;
            size_t heapSize = heap->heapMaxBytes;
            size_t i = 0;
            for (; i + 4 <= len; i += 4) {
                uintptr_t vals[4];
#if defined(HELIX_SIMD_TSAN)
                vals[0] = atomic_load_explicit(&elems[i], memory_order_acquire);
                vals[1] =
                    atomic_load_explicit(&elems[i + 1], memory_order_acquire);
                vals[2] =
                    atomic_load_explicit(&elems[i + 2], memory_order_acquire);
                vals[3] =
                    atomic_load_explicit(&elems[i + 3], memory_order_acquire);
#else
                vals[0] = atomic_load_explicit(&elems[i], memory_order_relaxed);
                vals[1] =
                    atomic_load_explicit(&elems[i + 1], memory_order_relaxed);
                vals[2] =
                    atomic_load_explicit(&elems[i + 2], memory_order_relaxed);
                vals[3] =
                    atomic_load_explicit(&elems[i + 3], memory_order_relaxed);
#endif
                uint32_t mask = HelixSimd_InHeapMask4(vals, heapBase, heapSize);
                while (mask != 0U) {
                    unsigned k = (unsigned)__builtin_ctz(mask);
                    mask &= mask - 1U;
                    oldMarkProcessRef(heap, (void *)&elems[i + k], vals[k],
                                      stack, youngStack, weakStack, localSpans,
                                      recordCRDT, srcRegion);
                }
                // Mid-array work-stealing pulse every 256 slots: expose
                // newly discovered spans/objects to idle workers immediately
                // instead of hoarding up to 60 spans (480 KiB) in one chunk.
                if (isParallel && UNLIKELY((i & 252U) == 252U)) {
                    if (localSpans->pushChunk != NULL &&
                        localSpans->pushChunk->count >= 8U &&
                        HelixSpanQueue_ChunkCount(localSpans->shared) == 0U) {
                        HelixLocalSpanQueue_Publish(localSpans);
                    }
                    HelixLocalStack_ShareHalf(youngStack);
                    HelixLocalStack_ShareHalf(stack);
                }
            }
            for (; i < len; i++) {
                uintptr_t val =
                    atomic_load_explicit(&elems[i], memory_order_acquire);
                if (val != 0) {
                    oldMarkProcessRef(heap, (void *)&elems[i], val, stack,
                                      youngStack, weakStack, localSpans,
                                      recordCRDT, srcRegion);
                }
            }
#endif
        }
        return;
    }

    int32_t *offsets = rtti->refFieldOffsets;
    for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
        int32_t rawOff = offsets[i];
        bool isWide = (rawOff & HELIX_REF_OFFSET_WIDE_BIT) != 0;
        size_t byteOff = (size_t)(rawOff & ~HELIX_REF_OFFSET_WIDE_BIT);
        void *slot = (void *)((uintptr_t)obj + byteOff);
        uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
        if (val != 0) {
            oldMarkProcessRef(heap, slot, val, stack, youngStack, weakStack,
                              localSpans, recordCRDT, srcRegion);
        }
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    if (UNLIKELY(refKind == RTTI_REFERENCE_KIND_SOFT && includeSoftReferent)) {
        void *slot = HelixObject_ReferentSlot(obj);
        uintptr_t val = HelixSlot_Load(slot, false, memory_order_acquire);
        if (val != 0) {
            oldMarkProcessRef(heap, slot, val, stack, youngStack, weakStack,
                              localSpans, recordCRDT, srcRegion);
        }
    }
}

static INLINE size_t scanOldMarkObject(
    HelixHeap *heap, uintptr_t objAddr, uint32_t rIdx, HelixLocalStack *stack,
    HelixLocalStack *youngStack, HelixLocalStack *weakStack,
    HelixLocalSpanQueue *localSpans, OldMarkRootCtx *rootCtx, bool recordCRDT,
    bool allowObjectTracer, bool pinConservative, bool isConcurrent,
    bool isParallel) {
    Object *obj = (Object *)objAddr;
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return 0;
    HelixObject_AssertLockWords(obj, h);
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    size_t sz = HelixObject_SizeFromHeader(obj, h);
    if (HelixObject_IsPointerFree(rtti)) {
        return sz;
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    bool deferRef = helix_shouldDeferReferenceKind(heap, refKind);
    if (UNLIKELY(deferRef)) {
        HelixLocalStack_Push(weakStack, (void *)obj);
    }

    oldMarkVisitObjectPrecise(heap, obj, rtti, !deferRef, stack, youngStack,
                              weakStack, localSpans, recordCRDT, rIdx,
                              isParallel);
    helix_scanObjectConservativeFields(
        heap, obj, pinConservative, allowObjectTracer, isConcurrent,
        HELIX_ROOT_FILTER_ALL, -1, helix_oldMarkRootCallback, rootCtx);
    return sz;
}

static void sweepOldSpan(HelixHeap *heap, uint32_t spanId,
                         HelixLocalStack *stack, HelixLocalStack *youngStack,
                         HelixLocalStack *weakStack,
                         HelixLocalSpanQueue *localSpans, bool recordCRDT,
                         bool allowObjectTracer, bool pinConservative,
                         bool isConcurrent, bool isParallel,
                         uint64_t *outObjsScanned, uint64_t *outBytesScanned) {
    size_t firstWord = ((size_t)spanId) * HELIX_SPAN_WORDS;
    const _Atomic(uint64_t) *seenWords = &heap->liveBitmap.words[firstWord];
    uint64_t *scannedWords = (uint64_t *)&heap->scannedBitmap.words[firstWord];
    uintptr_t spanBase = HelixHeap_AddrForSpan(heap, spanId);
    uint32_t rIdx = HelixHeap_RegionIndex(heap, spanBase);
    OldMarkRootCtx rootCtx = {stack, youngStack, localSpans};

    // Green Tea representative+hit single-object fast path:
    // If only one object hit this 8 KiB span (state == SINGLE|rep), scan that
    // single object directly without touching the 128B liveBitmap, 128B
    // scannedBitmap, or 128B Dekker re-check. If no concurrent second hit
    // upgraded state to MULTI during scanning, CAS(SINGLE -> IDLE) finishes
    // the span in O(1).
    uint16_t stWord = atomic_load_explicit(&heap->spanQueueState[spanId],
                                           memory_order_acquire);
    if ((stWord & HELIX_SPAN_STATE_MASK) == HELIX_SPAN_STATE_SINGLE) {
        size_t rep = (size_t)(stWord & HELIX_SPAN_REP_MASK);
        size_t wIdx = rep >> 6;
        uint64_t bit = 1ULL << (rep & 63U);
        if (LIKELY((scannedWords[wIdx] & bit) == 0ULL)) {
            scannedWords[wIdx] |= bit;
            uintptr_t objAddr =
                spanBase + (rep << HELIX_BITMAP_GRANULARITY_SHIFT);
            size_t sz = scanOldMarkObject(
                heap, objAddr, rIdx, stack, youngStack, weakStack, localSpans,
                &rootCtx, recordCRDT, allowObjectTracer, pinConservative,
                isConcurrent, isParallel);
            if (sz > 0) {
                atomic_fetch_add_explicit(&heap->regions[rIdx].liveBytes, sz,
                                          memory_order_relaxed);
                *outObjsScanned += 1ULL;
                *outBytesScanned += (uint64_t)sz;
            }
        }
        uint16_t expected = stWord;
        if (LIKELY(atomic_compare_exchange_strong_explicit(
                &heap->spanQueueState[spanId], &expected, HELIX_SPAN_STATE_IDLE,
                memory_order_seq_cst, memory_order_acquire))) {
            return;
        }
        // A concurrent hit upgraded SINGLE -> MULTI while we scanned `rep`;
        // fall through to the full SIMD diff sweep below (which skips `rep`
        // since its scannedBitmap bit is already set).
    }

    uint64_t diff[HELIX_SPAN_WORDS];
    uint64_t localScanned[HELIX_SPAN_WORDS];

    if (LIKELY(HelixSimd_SpanDiffAndMark(seenWords, scannedWords, diff,
                                         localScanned))) {
        size_t localLiveBytes = 0;

        for (size_t w = 0; w < HELIX_SPAN_WORDS; w++) {
            uint64_t word = diff[w];
            while (word != 0ULL) {
                unsigned bit = (unsigned)__builtin_ctzll(word);
                word &= word - 1ULL;
                if (word != 0ULL) {
                    unsigned nextBit = (unsigned)__builtin_ctzll(word);
                    uintptr_t nextAddr =
                        spanBase + (((w << 6) | (size_t)nextBit)
                                    << HELIX_BITMAP_GRANULARITY_SHIFT);
                    __builtin_prefetch((const void *)nextAddr, 0, 1);
                }
                uintptr_t objAddr =
                    spanBase + (((w << 6) | (size_t)bit)
                                << HELIX_BITMAP_GRANULARITY_SHIFT);
                size_t objSz = scanOldMarkObject(
                    heap, objAddr, rIdx, stack, youngStack, weakStack,
                    localSpans, &rootCtx, recordCRDT, allowObjectTracer,
                    pinConservative, isConcurrent, isParallel);
                localLiveBytes += objSz;
                if (objSz > 0U) {
                    *outObjsScanned += 1ULL;
                    *outBytesScanned += (uint64_t)objSz;
                }
            }
        }

        if (localLiveBytes > 0) {
            atomic_fetch_add_explicit(&heap->regions[rIdx].liveBytes,
                                      localLiveBytes, memory_order_relaxed);
        }
    }

    // Release span ownership and perform Dekker post-release check against
    // stack-local `localScanned` (never touching shared scannedBitmap after
    // release so another worker owning the span cannot race under TSan).
    // If a producer raced in after our IDLE store and transitioned the span to
    // SINGLE|rep2 while an earlier object from our MULTI phase is still
    // pending, we MUST upgrade SINGLE|rep2 -> MULTI so the queued consumer runs
    // the full SIMD diff sweep instead of scanning only `rep2`.
    atomic_store_explicit(&heap->spanQueueState[spanId], HELIX_SPAN_STATE_IDLE,
                          memory_order_seq_cst);
    atomic_thread_fence(memory_order_seq_cst);
    if (UNLIKELY(HelixSimd_SpanHasPending(seenWords, localScanned))) {
        uint16_t cur = atomic_load_explicit(&heap->spanQueueState[spanId],
                                            memory_order_acquire);
        for (;;) {
            uint16_t st = cur & HELIX_SPAN_STATE_MASK;
            if (st == HELIX_SPAN_STATE_MULTI) {
                break;
            }
            if (st == HELIX_SPAN_STATE_IDLE) {
                if (atomic_compare_exchange_weak_explicit(
                        &heap->spanQueueState[spanId], &cur,
                        HELIX_SPAN_STATE_MULTI, memory_order_acq_rel,
                        memory_order_acquire)) {
                    HelixLocalSpanQueue_Push(localSpans, spanId);
                    break;
                }
            } else {
                // st == HELIX_SPAN_STATE_SINGLE
                if (atomic_compare_exchange_weak_explicit(
                        &heap->spanQueueState[spanId], &cur,
                        HELIX_SPAN_STATE_MULTI, memory_order_acq_rel,
                        memory_order_acquire)) {
                    break;
                }
            }
        }
    }
}

// Resolve deferred unmaterialized Young/Survivor root words captured by
// Init-Old-Mark STW (HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) in parallel
// outside STW while `youngGcBlocked == true` keeps Young regions fixed and
// pre-TAMS headers immutable.
void helix_workerOldResolveYoungRoots(HelixHeap *heap) {
    HelixLocalStack stack;
    HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
    HelixLocalStack youngStack;
    HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
    HelixLocalStack weakStack;
    HelixLocalStack_Init(&weakStack, &heap->oldWeakRefQueue);
    HelixLocalSpanQueue localSpans;
    HelixLocalSpanQueue_Init(&localSpans, &heap->oldSpanQueue);

    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(&heap->oldMarkRawYoungRoots)) !=
           NULL) {
        for (size_t i = 0; i < chunk->count; i++) {
            uintptr_t word = (uintptr_t)chunk->items[i];
            Object *obj = HelixHeap_FindObjectContaining(heap, word);
            if (obj != NULL) {
                helix_markObjectLive(heap, obj, &stack, &youngStack, &weakStack,
                                     &localSpans, true);
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->oldMarkRawYoungRoots, chunk);
    }

    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixLocalStack_Flush(&weakStack);
    HelixLocalSpanQueue_Flush(&localSpans);
}

void helix_workerOldMark(HelixHeap *heap, int workerId, bool recordCRDT,
                         bool allowObjectTracer, bool pinConservative,
                         bool isConcurrent, bool isParallel) {
    if (isConcurrent) {
        enterOldMarkWorker(heap);
    }
    if (isParallel) {
        atomic_fetch_add_explicit(&heap->oldMarkWorkingWorkers, 1,
                                  memory_order_acq_rel);
    }
    HelixLocalStack stack;
    HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
    HelixLocalStack youngStack;
    HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
    HelixLocalStack weakStack;
    HelixLocalStack_Init(&weakStack, &heap->oldWeakRefQueue);
    HelixLocalSpanQueue localSpans;
    HelixLocalSpanQueue_Init(&localSpans, &heap->oldSpanQueue);
    OldMarkRootCtx rootCtx = {&stack, &youngStack, &localSpans};
    uint64_t localWorkUnits = 0ULL;
    uint64_t localBytesScanned = 0ULL;
    uint64_t localStallSpins = 0ULL;
    uint32_t localSpansSwept = 0U;

    for (;;) {
        if (isConcurrent &&
            UNLIKELY(atomic_load_explicit(&heap->oldMarkPauseRequested,
                                          memory_order_acquire))) {
            parkOldMarkWorker(heap, &stack, &youngStack, &weakStack,
                              &localSpans);
        }
        // Guarantee bounded monotonic forward progress (>= 256 objects or >= 2
        // 8 KiB spans, ~20 us) before honoring preemption so back-to-back
        // co-running Young GC bursts can never starve Old Phase 1 marking.
        if (isConcurrent &&
            (localWorkUnits >= 256ULL || localSpansSwept >= 2U) &&
            UNLIKELY(atomic_load_explicit(&heap->oldMarkPreemptRequested,
                                          memory_order_acquire))) {
            atomic_store_explicit(&heap->taskSlicePreempted, true,
                                  memory_order_release);
            // Flush thread-local queues BEFORE decrementing active-worker count
            // so sibling idle workers can never observe workingWorkers == 0
            // while newly discovered children remain buffered locally.
            HelixLocalStack_Flush(&stack);
            HelixLocalStack_Flush(&youngStack);
            HelixLocalStack_Flush(&weakStack);
            HelixLocalSpanQueue_Flush(&localSpans);
            if (isParallel) {
                atomic_fetch_sub_explicit(&heap->oldMarkWorkingWorkers, 1,
                                          memory_order_acq_rel);
            }
            break;
        }

        // 1. Drain Young-only queue eagerly first so oldMarkYoungQueue stays
        // near-empty for sub-ms co-running Finish-Young STW, then drain
        // Old/Humongous/promoted object queue.
        Object *obj = (Object *)HelixLocalStack_Pop(&youngStack);
        if (obj == NULL) {
            obj = (Object *)HelixLocalStack_Pop(&stack);
        }
        if (obj != NULL) {
            for (;;) {
                obj = HelixObject_ResolveForwarded(obj);
                if (!HelixHeap_ContainsPtr(heap, obj))
                    break;
                uintptr_t hCheck = HelixObject_LoadHeaderAcquire(obj);
                if (UNLIKELY(hCheck == 0))
                    break;
                if (UNLIKELY(HelixObject_IsForwardedWord(hCheck)))
                    continue;
                Rtti *rtti = HelixObject_RttiFromHeader(hCheck);
                localWorkUnits++;
                localBytesScanned +=
                    (uint64_t)HelixObject_SizeFromHeader(obj, hCheck);
                bool includeSoft = !helix_shouldDeferReferenceKind(
                    heap, Rtti_ReferenceKind(rtti));
                uint32_t srcRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                oldMarkVisitObjectPrecise(heap, obj, rtti, includeSoft, &stack,
                                          &youngStack, &weakStack, &localSpans,
                                          recordCRDT, srcRIdx, isParallel);
                helix_scanObjectConservativeFields(
                    heap, obj, pinConservative, allowObjectTracer, isConcurrent,
                    HELIX_ROOT_FILTER_ALL, -1, helix_oldMarkRootCallback,
                    &rootCtx);
                if (UNLIKELY(HelixObject_IsForwardedWord(
                        HelixObject_LoadHeaderAcquire(obj)))) {
                    // Forwarded mid-scan by co-running Young GC: re-visit
                    // To-Space copy once to guarantee completeness.
                    continue;
                }
                break;
            }
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalSpanQueue_ShareHalf(&localSpans);
            }
            continue;
        }

        // 2. Pop oldest 8 KiB Old span from FIFO queue and linearly sweep it
        // with SIMD bitmap diffing.
        uint32_t spanId = 0U;
        if (HelixLocalSpanQueue_Pop(&localSpans, &spanId)) {
            sweepOldSpan(heap, spanId, &stack, &youngStack, &weakStack,
                         &localSpans, recordCRDT, allowObjectTracer,
                         pinConservative, isConcurrent, isParallel,
                         &localWorkUnits, &localBytesScanned);
            localSpansSwept++;
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalSpanQueue_ShareHalf(&localSpans);
            }
            continue;
        }

        // 3. Drain SATB pre-write queue.
        HelixWorkChunk *satb = HelixWorkQueue_PopChunk(&heap->satbQueue);
        if (satb != NULL) {
            for (size_t i = 0; i < satb->count; i++) {
                helix_markObjectLive(heap, (Object *)satb->items[i], &stack,
                                     &youngStack, &weakStack, &localSpans,
                                     false);
            }
            localWorkUnits += (uint64_t)satb->count;
            HelixWorkQueue_RecycleChunk(&heap->satbQueue, satb);
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalSpanQueue_ShareHalf(&localSpans);
            }
            continue;
        }

        // 4. Multi-core active-worker termination rendezvous: flush any
        // remaining local items and stay alive while sibling workers are still
        // fanning out spans/objects.
        if (!isParallel) {
            break;
        }
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixLocalSpanQueue_Flush(&localSpans);
        if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) > 0U ||
            HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) > 0U ||
            HelixSpanQueue_ChunkCount(&heap->oldSpanQueue) > 0U ||
            HelixWorkQueue_ChunkCount(&heap->satbQueue) > 0U) {
            continue;
        }

        atomic_fetch_sub_explicit(&heap->oldMarkWorkingWorkers, 1,
                                  memory_order_acq_rel);
        bool resumed = false;
        for (;;) {
            if (isConcurrent &&
                UNLIKELY(atomic_load_explicit(&heap->oldMarkPauseRequested,
                                              memory_order_acquire))) {
                parkOldMarkWorker(heap, &stack, &youngStack, &weakStack,
                                  &localSpans);
            }
            if (isConcurrent &&
                UNLIKELY(atomic_load_explicit(&heap->oldMarkPreemptRequested,
                                              memory_order_acquire))) {
                atomic_store_explicit(&heap->taskSlicePreempted, true,
                                      memory_order_release);
                break;
            }
            if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) > 0U ||
                HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) > 0U ||
                HelixSpanQueue_ChunkCount(&heap->oldSpanQueue) > 0U ||
                HelixWorkQueue_ChunkCount(&heap->satbQueue) > 0U) {
                atomic_fetch_add_explicit(&heap->oldMarkWorkingWorkers, 1,
                                          memory_order_acq_rel);
                resumed = true;
                break;
            }
            if (atomic_load_explicit(&heap->oldMarkWorkingWorkers,
                                     memory_order_acquire) == 0) {
                if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) == 0U &&
                    HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) == 0U &&
                    HelixSpanQueue_ChunkCount(&heap->oldSpanQueue) == 0U &&
                    HelixWorkQueue_ChunkCount(&heap->satbQueue) == 0U) {
                    break;
                }
                atomic_fetch_add_explicit(&heap->oldMarkWorkingWorkers, 1,
                                          memory_order_acq_rel);
                resumed = true;
                break;
            }
            localStallSpins++;
            if (isConcurrent && (localStallSpins & 255U) == 255U) {
                thread_yield();
            } else {
                Helix_CpuPause();
            }
        }
        if (!resumed) {
            break;
        }
    }

    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixLocalStack_Flush(&weakStack);
    HelixLocalSpanQueue_Flush(&localSpans);
    HelixHeap_RecordWorkerMetrics(heap, workerId, localWorkUnits,
                                  localBytesScanned, localStallSpins);
    if (isConcurrent) {
        leaveOldMarkWorker(heap);
    }
}

// Zero-byte scan callback used in Final-Mark STW for dormant one-shot virtual
// thread SuspendedStacks already captured in Init-Old-Mark STW's t=0 SATB
// snapshot: lets `delimcc_oneshot`'s `scanCapturedStacks` stamp
// `slot->markedIn = scalanative_GC_mark_cycle()` without re-walking the stack.
static void helix_noopScanRange(void *rawCtx, void *low, void *high) {
    (void)rawCtx;
    (void)low;
    (void)high;
}

// Run ObjectTracer callbacks (e.g. virtual-thread SuspendedStacks) in parallel
// strictly during STW so delimcc_oneshot.c never races with concurrent
// markCycle updates while scaling to tens of thousands of sleeping coroutines.
void helix_workerStwTraceVtStacks(HelixHeap *heap, int workerId) {
    HelixStwTraceVtState *st = (HelixStwTraceVtState *)atomic_load_explicit(
        &heap->stwRootScanState, memory_order_acquire);
    if (st == NULL || st->trace == NULL) {
        return;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    HelixLocalStack stack;
    HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
    HelixLocalStack youngStack;
    HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
    HelixLocalSpanQueue spans;
    HelixLocalSpanQueue_Init(&spans, &heap->oldSpanQueue);
    OldMarkRootCtx rootCtx = {&stack, &youngStack, &spans};

    uint64_t localWorkUnits = 0ULL;
    uint64_t localBytesScanned = 0ULL;
    uint64_t localVtSkipped = 0ULL;
    const size_t batch = 16U;
    for (;;) {
        size_t start = atomic_fetch_add_explicit(&st->specialCursor, batch,
                                                 memory_order_relaxed);
        if (start >= st->specialCount) {
            break;
        }
        size_t end = start + batch;
        if (end > st->specialCount) {
            end = st->specialCount;
        }
        for (size_t i = start; i < end; i++) {
            if (i + 4U < end && heap->specialObjects[i + 4U].obj != NULL) {
                HelixSwar_PrefetchReadNT(heap->specialObjects[i + 4U].obj);
            }
            HelixSpecialEntry *entry = &heap->specialObjects[i];
            Object *obj = entry->obj;
            if (obj == NULL ||
                HelixHeap_FindObjectContainingSTW(heap, (uintptr_t)obj) != obj)
                continue;
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, obj) ||
                helixIsResumedObjectTracerOwner(obj))
                continue;
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (HelixObject_IsForwardedWord(h))
                continue;
            Rtti *rtti = HelixObject_RttiFromHeader(h);
            if (Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
                if (helixIsCacheableObjectTracerOwner(rtti)) {
                    void *curHandle = (void *)atomic_load_explicit(
                        (_Atomic(uintptr_t) *)&obj->fields[0],
                        memory_order_acquire);
                    if (curHandle != NULL &&
                        entry->oldMarkScannedHandle == curHandle) {
                        st->trace((void **)obj->fields, helix_noopScanRange,
                                  NULL);
                        localVtSkipped++;
                        continue;
                    }
                    SpecialScanCtx sctx = {
                        .heap = heap,
                        .committed = committed,
                        .pinRegions = false,
                        .skipAboveTams = false,
                        .filter = HELIX_ROOT_FILTER_ALL,
                        .filterGroupId = -1,
                        .onObj = helix_oldMarkRootCallback,
                        .userCtx = &rootCtx,
                        .rawYoungStack = NULL,
                        .scannedAnyRange = false,
                        .hitYoungGen = false,
                        .scannedBytes = 0ULL,
                    };
                    st->trace((void **)obj->fields,
                              helix_scanSpecialConservativeRange, &sctx);
                    localBytesScanned += sctx.scannedBytes;
                    if (curHandle != NULL && sctx.scannedAnyRange) {
                        entry->oldMarkScannedHandle = curHandle;
                    }
                    continue;
                }
                SpecialScanCtx sctx = {
                    .heap = heap,
                    .committed = committed,
                    .pinRegions = false,
                    .skipAboveTams = false,
                    .filter = HELIX_ROOT_FILTER_ALL,
                    .filterGroupId = -1,
                    .onObj = helix_oldMarkRootCallback,
                    .userCtx = &rootCtx,
                    .rawYoungStack = NULL,
                    .scannedAnyRange = false,
                    .hitYoungGen = false,
                    .scannedBytes = 0ULL,
                };
                st->trace((void **)obj->fields,
                          helix_scanSpecialConservativeRange, &sctx);
                localBytesScanned += sctx.scannedBytes;
            }
        }
        localWorkUnits += (uint64_t)(end - start);
    }

    if (localVtSkipped > 0ULL) {
        atomic_fetch_add_explicit(&st->vtSkipped, localVtSkipped,
                                  memory_order_relaxed);
    }
    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixLocalSpanQueue_Flush(&spans);
    HelixHeap_RecordWorkerMetrics(heap, workerId, localWorkUnits,
                                  localBytesScanned, 0ULL);
}

void helix_traceLiveVirtualThreadStacksSTW(HelixHeap *heap, bool recordCRDT) {
    GC_ObjectTracerFn *trace =
        atomic_load_explicit(&heap->objectTracer, memory_order_acquire);
    if (trace == NULL) {
        atomic_store_explicit(&heap->lastOldFinalMarkVtSkipped, 0ULL,
                              memory_order_release);
        return;
    }

    // Prime stackOverflowGuards.h / scalanative_page_size() lazy static caches
    // once on the coordinator before waking parallel STW VT-tracing helpers.
    (void)stackGuardPages();

    // Fixpoint loop handles suspended virtual threads referencing other
    // suspended virtual threads.
    bool progress = true;
    bool firstPass = true;
    uint64_t firstPassSkipped = 0ULL;
    while (progress) {
        progress = false;
        mutex_lock(&heap->specialObjectsLock);
        size_t count = heap->specialObjectCount;
        if (count > 0U) {
            HelixStwTraceVtState st;
            st.trace = trace;
            st.specialCount = count;
            atomic_init(&st.specialCursor, 0U);
            atomic_init(&st.vtSkipped, 0ULL);
            size_t workUnits = (count + 15U) / 16U;
            atomic_store_explicit(&heap->stwRootScanState, (void *)&st,
                                  memory_order_release);
            HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_TRACE_VT_STACKS,
                                         workUnits, false);
            atomic_store_explicit(&heap->stwRootScanState, NULL,
                                  memory_order_release);
            if (firstPass) {
                firstPassSkipped =
                    atomic_load_explicit(&st.vtSkipped, memory_order_relaxed);
            }
        }
        mutex_unlock(&heap->specialObjectsLock);
        firstPass = false;
        if (!HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) ||
            !HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) ||
            !HelixSpanQueue_IsEmpty(&heap->oldSpanQueue)) {
            progress = true;
            helix_workerOldMark(heap, HELIX_WORKER_ID_FALLBACK, recordCRDT,
                                /*allowObjectTracer=*/true,
                                /*pinConservative=*/false,
                                /*isConcurrent=*/false,
                                /*isParallel=*/false);
        }
    }
    atomic_store_explicit(&heap->lastOldFinalMarkVtSkipped, firstPassSkipped,
                          memory_order_release);
}

// Phase 3: Group-wise Remembered Set Build via CRDT
typedef struct BuildRSetCardCtx {
    size_t cardIdx;
    uint32_t srcRegion;
} BuildRSetCardCtx;

static void buildRSetOverflowSlotVisitor(HelixHeap *heap, void *slot,
                                         bool isWide, Object *owner,
                                         void *rawCtx) {
    (void)owner;
    BuildRSetCardCtx *ctx = (BuildRSetCardCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    Object *target = HelixObject_ResolveForwarded((Object *)val);
    if (!HelixHeap_ContainsPtr(heap, target))
        return;
    uint32_t dstRegion = HelixHeap_RegionIndex(heap, (uintptr_t)target);
    if (dstRegion == ctx->srcRegion)
        return;
    int8_t dstGroup = atomic_load_explicit(&heap->regions[dstRegion].groupId,
                                           memory_order_acquire);
    if (dstGroup >= 0) {
        // Record intra-group cross-region edges too (dstGroup == srcGroup):
        // if srcRegion is skipped at Init-Group-g due to stack/permanent
        // pinning while dstRegion is evacuated, Phase 4.3 must still update
        // references from srcRegion into dstRegion. Evacuated regions in
        // csetTable == HELIX_CSET_OLD are skipped in O(1) by
        // helix_workerOldUpdateRefs.
        HelixBitmap_SetAtomic(&heap->groupRSets[dstGroup], ctx->cardIdx);
    }
}

void helix_workerOldBuildRSet(HelixHeap *heap, int workerId) {
    const size_t totalCards = heap->taskLimit;
    const uint32_t cardsPerRegionShift = heap->regionShift - HELIX_CARD_SHIFT;
    const size_t cardsPerRegion = (size_t)1U << cardsPerRegionShift;
    const size_t fineBatch = HELIX_CARD_FINE_BATCH;
    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint64_t localCardsScanned = 0ULL;
    uint64_t localCasRetries = 0ULL;

    // Two-Gear CAS cursor on `heap->taskCursor`:
    //   - Fast Gear 1: skips contiguous Inactive / Young / empty-TAMS runs in
    //     1 CAS without touching CRDT DRAM.
    //   - Fast Gear 2: skips unallocated tails above r->top (preserving any
    //     post-TAMS WeakRef CRDT entries recorded during Old WeakProc).
    //   - Fine Gear: bounded 64-card (32 KiB) slices so dense CRDT-overflow
    //     Humongous arrays distribute evenly across all GC workers.
    for (;;) {
        size_t cur =
            atomic_load_explicit(&heap->taskCursor, memory_order_relaxed);
        if (cur >= totalCards)
            break;

        uint32_t srcRegion = (uint32_t)(cur >> cardsPerRegionShift);
        size_t regionBaseCard = (size_t)srcRegion << cardsPerRegionShift;
        size_t regionEndCard = regionBaseCard + cardsPerRegion;
        if (regionEndCard > totalCards)
            regionEndCard = totalCards;

        if (UNLIKELY(srcRegion >= committed)) {
            atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, totalCards, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        HelixRegion *sr = &heap->regions[srcRegion];
        HelixRegionState srcSt = (HelixRegionState)atomic_load_explicit(
            &sr->state, memory_order_acquire);
        uintptr_t regionBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, srcRegion);
        uintptr_t scanLimit =
            atomic_load_explicit(&sr->tams, memory_order_acquire);

        // Guard BEFORE HelixCRDT_Load so concurrent Young GC reclamation
        // never races with CRDT reads.
        if (HelixRegion_IsInactiveState(srcSt) || srcSt == HELIX_REGION_YOUNG ||
            srcSt == HELIX_REGION_YOUNG_SURVIVOR || scanLimit <= regionBase) {
            uint32_t nextR = srcRegion + 1U;
            while (nextR < committed) {
                HelixRegion *nr = &heap->regions[nextR];
                HelixRegionState nst = (HelixRegionState)atomic_load_explicit(
                    &nr->state, memory_order_acquire);
                uintptr_t nBase =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, nextR);
                uintptr_t nTams =
                    atomic_load_explicit(&nr->tams, memory_order_acquire);
                if (!HelixRegion_IsInactiveState(nst) &&
                    nst != HELIX_REGION_YOUNG &&
                    nst != HELIX_REGION_YOUNG_SURVIVOR && nTams > nBase) {
                    break;
                }
                nextR++;
            }
            size_t skipTarget = (size_t)nextR << cardsPerRegionShift;
            if (skipTarget > totalCards)
                skipTarget = totalCards;
            atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, skipTarget, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        size_t activeEnd = regionEndCard;
        if (srcSt != HELIX_REGION_HUMONGOUS_START &&
            srcSt != HELIX_REGION_HUMONGOUS_CONT) {
            uintptr_t rTop =
                atomic_load_explicit(&sr->top, memory_order_acquire);
            size_t usedBytes =
                (rTop > regionBase) ? (size_t)(rTop - regionBase) : 0U;
            size_t usedCards =
                (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
            size_t topCard = regionBaseCard + usedCards;
            if (topCard < activeEnd)
                activeEnd = topCard;
        }

        if (cur >= activeEnd) {
            atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, regionEndCard, memory_order_relaxed,
                memory_order_relaxed);
            continue;
        }

        size_t sliceEnd = cur + fineBatch;
        if (sliceEnd > activeEnd)
            sliceEnd = activeEnd;
        if (!atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, sliceEnd, memory_order_relaxed,
                memory_order_relaxed)) {
            localCasRetries++;
            continue;
        }
        localCardsScanned += (uint64_t)(sliceEnd - cur);

        for (size_t c = cur; c < sliceEnd; c++) {
            uint32_t entry = HelixCRDT_Load(&heap->crdt, c);
            if (entry == 0) {
                // No outgoing cross-region refs in this card: skip!
                continue;
            }
            if (entry != HELIX_CRDT_OVERFLOW) {
                // Fast path: translate up to 2 recorded region IDs directly to
                // group-wise remembered sets WITHOUT scanning the card!
                // Include intra-group cross-region targets (g == srcGroup,
                // r != srcRegion) so regions pinned out of Group g at
                // Init-Group-g still have their references into evacuated peers
                // updated in Phase 4.3.
                uint16_t lane0 = (uint16_t)(entry & 0xFFFFU);
                uint16_t lane1 = (uint16_t)(entry >> 16);
                if (lane0 != HELIX_CRDT_LANE_EMPTY) {
                    uint32_t r0 = (uint32_t)(lane0 - 1U);
                    if (r0 < committed && r0 != srcRegion) {
                        int8_t g0 = atomic_load_explicit(
                            &heap->regions[r0].groupId, memory_order_acquire);
                        if (g0 >= 0) {
                            HelixBitmap_SetAtomic(&heap->groupRSets[g0], c);
                        }
                    }
                }
                if (lane1 != HELIX_CRDT_LANE_EMPTY) {
                    uint32_t r1 = (uint32_t)(lane1 - 1U);
                    if (r1 < committed && r1 != srcRegion) {
                        int8_t g1 = atomic_load_explicit(
                            &heap->regions[r1].groupId, memory_order_acquire);
                        if (g1 >= 0) {
                            HelixBitmap_SetAtomic(&heap->groupRSets[g1], c);
                        }
                    }
                }
            } else {
                // Slow path (-1 overflow): scan this card clamped to the
                // region's Phase 1 TAMS (already loaded above).
                BuildRSetCardCtx ctx = {c, srcRegion};
                scanCardPreciseSlots(heap, c, scanLimit, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     buildRSetOverflowSlotVisitor, &ctx);
            }
        }
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localCardsScanned,
                                  localCardsScanned * (uint64_t)HELIX_CARD_SIZE,
                                  localCasRetries);
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

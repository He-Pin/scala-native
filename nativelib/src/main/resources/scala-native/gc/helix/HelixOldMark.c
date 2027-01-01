#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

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
                              HelixSpanLocal *localSpans) {
    // Flush worker-private chunks to shared queues so Finish-Young STW sees
    // and rewrites every in-flight Young CSet reference.
    HelixLocalStack_Flush(stack);
    HelixLocalStack_Flush(youngStack);
    HelixLocalStack_Flush(weakStack);
    if (localSpans != NULL) {
        HelixSpanLocal_Flush(localSpans);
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

void helix_pauseOldMarkWorkers(HelixHeap *heap)
    HELIX_EXCLUDES(heap->oldMarkPauseLock) {
    helix_mutex_lock(&heap->oldMarkPauseLock);
    atomic_store_explicit(&heap->oldMarkPauseRequested, true,
                          memory_order_seq_cst);
    while (heap->oldMarkPausedWorkers < heap->oldMarkActiveWorkers) {
        helix_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    helix_mutex_unlock(&heap->oldMarkPauseLock);
    // Drain any in-flight bounded mutator OldMark assist slice (~15 us max)
    // before preRewriteOldQueueOutsideSTW inspects Old Mark queues.
    uint32_t spins = 0U;
    while (atomic_load_explicit(&heap->oldMarkAssistInFlight,
                                memory_order_seq_cst) > 0) {
        if (spins < 256U) {
            spins++;
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

void helix_resumeOldMarkWorkers(HelixHeap *heap)
    HELIX_EXCLUDES(heap->oldMarkPauseLock) {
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

static inline INLINE void helixEnqueueOldSpan(HelixHeap *heap, uint32_t spanId,
                                              size_t granule,
                                              HelixSpanLocal *localSpans) {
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
                    HelixSpanLocal_Push(localSpans, spanId);
                } else {
                    HelixSpanRingPool_PushOne(heap->oldSpanRing, spanId);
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

// Green Tea 8 KiB span eligibility:
// - Always active for `HELIX_REGION_OLD` (both concurrent Old Phase 1 Mark and
//   Full STW Mark).
// - Also active for `HELIX_REGION_YOUNG` and `HELIX_REGION_YOUNG_SURVIVOR`
//   STRICTLY inside `HELIX_PHASE_FULL_STW` (where `gcCycleLock` +
//   `helix_waitYoungGcIdle` + prior `Finish` forwarded-shell scrubbing
//   guarantee zero `0b11` headers, `HELIX_BM_FULL`, and `tams == top`).
//   NEVER returns true for Young/Survivor during concurrent Old Phase 1 Mark so
//   co-running Young GC evacuation keeps full control over `oldMarkYoungQueue`.
static inline INLINE bool helixRegionUsesGreenTeaSpan(const HelixHeap *heap,
                                                      HelixRegionState st) {
    if (LIKELY(st == HELIX_REGION_OLD)) {
        return true;
    }
    if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
        return false;
    }
    return atomic_load_explicit(&heap->phase, memory_order_relaxed) ==
           HELIX_PHASE_FULL_STW;
}

// 1-bit-per-region cache-isolated Green Tea membership check (512 regions per
// 64B line, isolated from per-region `liveBytes` & `top` updates):
// - Fast path: `oldRegionBitmap` hit returns immediately with ZERO
// `heap->phase`
//   load.
// - Full STW fallback: only when `oldRegionBitmap` is 0 does it check whether
//   `HELIX_PHASE_FULL_STW` is active and the region is in `youngRegionBitmap`.
static inline INLINE bool helixRegionInGreenTeaBitmap(const HelixHeap *heap,
                                                      uint32_t rIdx) {
    uint32_t w = rIdx >> 6;
    uint64_t bit = 1ULL << (rIdx & 63U);
    if (LIKELY((atomic_load_explicit(&heap->oldRegionBitmap[w],
                                     memory_order_relaxed) &
                bit) != 0ULL)) {
        return true;
    }
    return UNLIKELY(atomic_load_explicit(&heap->phase, memory_order_relaxed) ==
                    HELIX_PHASE_FULL_STW) &&
           heap->youngRegionBitmap != NULL &&
           (atomic_load_explicit(&heap->youngRegionBitmap[w],
                                 memory_order_relaxed) &
            bit) != 0ULL;
}

static inline INLINE Object *
markObjectLiveResolve(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                      HelixLocalStack *youngStack,
                      HelixLocalStack *oldWeakStack, HelixSpanLocal *localSpans,
                      HelixLiveBytesCache *liveCache,
                      bool verifiedObjectStart) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return NULL;
    uintptr_t rawAddr = (uintptr_t)obj;
    if ((rawAddr & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return NULL;
    uint32_t rawRIdx = HelixHeap_RegionIndex(heap, rawAddr);
    if (UNLIKELY(rawRIdx >= HelixHeap_CommittedRegions(heap)))
        return obj;
    size_t rawGranule = HelixHeap_GranuleIndex(heap, rawAddr);
    const bool rawAlreadyMarked =
        LIKELY(heap->liveBitmap.words != NULL) &&
        HelixBitmap_TestRelaxed(&heap->liveBitmap, rawGranule);
    if (rawAlreadyMarked && LIKELY(heap->oldRegionBitmap != NULL) &&
        helixRegionInGreenTeaBitmap(heap, rawRIdx)) {
        return obj;
    }
    // SATB Allocate-Black: objects at or above TAMS are implicitly live and
    // may belong to active mutator TLABs; return before reading header or
    // allocBitmap.
    if (rawAddr >= atomic_load_explicit(&heap->regions[rawRIdx].tams,
                                        memory_order_acquire))
        return obj;

    // Green Tea Page-Centric Fast Path for HELIX_REGION_OLD:
    // Old regions never move during Old Phase 1 Mark (or Full STW Mark) and
    // always have HELIX_BM_FULL allocBitmap below TAMS.
    // - OLD_LEAF (`space-data`): zero object-header deref, zero spanQueueState,
    //   zero oldSpanQueue push — just mark liveBitmap and stamp LEAF_HIT so
    //   post-Final-Mark `HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES` sums liveBytes
    //   sequentially.
    // - Pointer-bearing OLD: record hit in liveBitmap (`seq_cst`) and enqueue
    //   the 8 KiB span via pure address arithmetic.
    HelixRegionState rawSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rawRIdx].state, memory_order_acquire);
    if (LIKELY(helixRegionUsesGreenTeaSpan(heap, rawSt))) {
        if (UNLIKELY(atomic_load_explicit(&heap->regions[rawRIdx].bitmapState,
                                          memory_order_acquire) !=
                     HELIX_BM_FULL)) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, rawRIdx);
        }
        size_t granule = rawGranule;
        if (rawAlreadyMarked) {
            return obj;
        }
        if (!verifiedObjectStart &&
            !HelixBitmap_TestRelaxed(&heap->allocBitmap, granule))
            return NULL;
        if (HelixRegion_HasFlagRelaxed(&heap->regions[rawRIdx],
                                       HELIX_REGION_FLAG_LEAF)) {
            if (HelixBitmap_SetAtomic(&heap->liveBitmap, granule)) {
                HelixRegion_SetFlag(&heap->regions[rawRIdx],
                                    HELIX_REGION_FLAG_LEAF_HIT);
            }
            return obj;
        }
        if (HelixBitmap_SetAtomicSeqCst(&heap->liveBitmap, granule)) {
            uint32_t spanId = HelixHeap_SpanIndex(heap, rawAddr);
            helixEnqueueOldSpan(heap, spanId, granule, localSpans);
        }
        return obj;
    }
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
        HelixLiveBytesCache_Add(heap, liveCache, rIdx, size);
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
                          HelixSpanLocal *localSpans,
                          HelixLiveBytesCache *liveCache,
                          bool verifiedObjectStart) {
    (void)markObjectLiveResolve(heap, obj, stack, youngStack, oldWeakStack,
                                localSpans, liveCache, verifiedObjectStart);
}

void helix_oldMarkRootCallback(HelixHeap *heap, Object *obj, void *ctx) {
    OldMarkRootCtx *rctx = (OldMarkRootCtx *)ctx;
    // obj was already verified as an exact object start by
    // HelixHeap_FindObjectContaining; avoid materializing whole Young regions
    // inside Init-Mark STW.
    helix_markObjectLive(heap, obj, rctx->stack, rctx->youngStack, NULL,
                         rctx->spans, rctx->liveCache, true);
}

// Register-resident 1-card CRDT deduplication cache eliminating ~80% of
// redundant atomic CRDT loads/CASes across sibling slots on the same 512B card.
typedef struct HelixCrdtCache {
    size_t lastCard;
    uint32_t reg0;
    uint32_t reg1;
    bool overflowed;
    uint64_t localOverflows;
} HelixCrdtCache;

static inline void helixCrdtCacheFlush(HelixHeap *heap, HelixCrdtCache *cache) {
    if (cache != NULL && cache->localOverflows > 0ULL) {
        atomic_fetch_add_explicit(&heap->crdtOverflowCards,
                                  cache->localOverflows, memory_order_relaxed);
        cache->localOverflows = 0ULL;
    }
}

static inline INLINE void helixCrdtRecordCached(HelixHeap *heap,
                                                HelixCrdtCache *cache,
                                                size_t srcCard,
                                                uint32_t dstRegion) {
    if (cache != NULL) {
        if (srcCard == cache->lastCard) {
            if (cache->overflowed || dstRegion == cache->reg0 ||
                dstRegion == cache->reg1) {
                return;
            }
            if (cache->reg1 == UINT32_MAX) {
                cache->reg1 = dstRegion;
            } else {
                cache->overflowed = true;
            }
        } else {
            cache->lastCard = srcCard;
            cache->reg0 = dstRegion;
            cache->reg1 = UINT32_MAX;
            cache->overflowed = false;
        }
    }
    if (UNLIKELY(HelixCRDT_Record(&heap->crdt, srcCard, dstRegion))) {
        if (cache != NULL) {
            cache->localOverflows++;
        } else {
            atomic_fetch_add_explicit(&heap->crdtOverflowCards, 1ULL,
                                      memory_order_relaxed);
        }
    }
}

static inline void
oldMarkProcessRef(HelixHeap *heap, void *slot, uintptr_t val,
                  HelixLocalStack *stack, HelixLocalStack *youngStack,
                  HelixLocalStack *weakStack, HelixSpanLocal *localSpans,
                  HelixLiveBytesCache *liveCache, HelixCrdtCache *crdtCache,
                  bool recordCRDT, uint32_t srcRegion) {
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    if (UNLIKELY((val & (HELIX_ALLOC_ALIGNMENT - 1)) != 0))
        return;

    uint32_t targetRIdx = HelixHeap_RegionIndex(heap, val);
    if (UNLIKELY(targetRIdx >= HelixHeap_CommittedRegions(heap)))
        return;

    size_t granule = HelixHeap_GranuleIndex(heap, val);
    // Test L1d-prefetched `liveBitmap` FIRST, then confirm `oldRegionBitmap`
    // (formally proven equivalent in `HelixGreenTeaFastPath.{lean,tla}`):
    // - Unique / first-time edges (`alreadyMarked == false`) touch neither
    //   `oldRegionBitmap` nor a second `liveBitmap` load below, avoiding any
    //   static branch-bias penalty on 0%-duplicate tree workloads (`T1`).
    // - Duplicate Old edges (`alreadyMarked == true`) verify `oldRegionBitmap`
    //   from L1d and bypass the 64B `HelixRegion` descriptor (`state`, `tams`,
    //   `bitmapState`, `regionFlags`) and `allocBitmap` completely.
    const bool alreadyMarked =
        LIKELY(heap->liveBitmap.words != NULL) &&
        HelixBitmap_TestRelaxed(&heap->liveBitmap, granule);
    if (alreadyMarked &&
        LIKELY(heap->oldRegionBitmap != NULL &&
               helixRegionInGreenTeaBitmap(heap, targetRIdx))) {
        if (recordCRDT && srcRegion != targetRIdx && srcRegion != UINT32_MAX) {
            size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            helixCrdtRecordCached(heap, crdtCache, srcCard, targetRIdx);
        }
        return;
    }

    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[targetRIdx].state, memory_order_acquire);

    if (LIKELY(helixRegionUsesGreenTeaSpan(heap, targetSt))) {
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
            if (!alreadyMarked &&
                LIKELY(HelixBitmap_TestRelaxed(&heap->allocBitmap, granule))) {
                if (HelixRegion_HasFlagRelaxed(&heap->regions[targetRIdx],
                                               HELIX_REGION_FLAG_LEAF)) {
                    if (HelixBitmap_SetAtomic(&heap->liveBitmap, granule)) {
                        HelixRegion_SetFlag(&heap->regions[targetRIdx],
                                            HELIX_REGION_FLAG_LEAF_HIT);
                    }
                } else if (HelixBitmap_SetAtomicSeqCst(&heap->liveBitmap,
                                                       granule)) {
                    uint32_t spanId = HelixHeap_SpanIndex(heap, val);
                    helixEnqueueOldSpan(heap, spanId, granule, localSpans);
                }
            }
        }
        if (recordCRDT && targetSt == HELIX_REGION_OLD &&
            srcRegion != targetRIdx && srcRegion != UINT32_MAX) {
            size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            helixCrdtRecordCached(heap, crdtCache, srcCard, targetRIdx);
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
    Object *target =
        markObjectLiveResolve(heap, (Object *)val, stack, youngStack, weakStack,
                              localSpans, liveCache, true);

    // CRDT Piggyback: record outgoing cross-region references ONLY when the
    // post-resolve target resides in `HELIX_REGION_OLD`. Young/Survivor and
    // Humongous regions can never be assigned to an Old evacuation group (and
    // in-place Young->OLD tenuring is forbidden while `oldGcActive`, whereas
    // co-running Young->OLD promotions explicitly dirty `oldDeltaCards`), so
    // filtering non-OLD targets eliminates bogus `HELIX_CRDT_OVERFLOW` card
    // scans during Phase 3 `OLD_BUILD_RSET`.
    if (recordCRDT && srcRegion != UINT32_MAX && target != NULL &&
        HelixHeap_ContainsPtr(heap, target)) {
        uint32_t dstRegion = HelixHeap_RegionIndex(heap, (uintptr_t)target);
        if (srcRegion != dstRegion &&
            (HelixRegionState)atomic_load_explicit(
                &heap->regions[dstRegion].state, memory_order_acquire) ==
                HELIX_REGION_OLD) {
            size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            helixCrdtRecordCached(heap, crdtCache, srcCard, dstRegion);
        }
    }
}

// Wave K4 (ISMM '07 / MMTk edge-FIFO read-intent prefetch):
// Green Tea Old marking never dereferences Old object headers; random DRAM
// stalls are cache misses on `liveBitmap.words` and `spanQueueState`.
// Read-intent prefetch 6 edges ahead hides DRAM latency (bringing cold lines
// straight into MESI Exclusive for silent E->M upgrade on first mark) while
// preserving `HelixBitmap_SetAtomicSeqCst`'s test-and-test-and-set read-only
// Shared state on already-marked objects and `MULTI` spans (zero cross-core
// RFO ping-pong under multi-core fan-out).
static inline INLINE void helixOldMarkPrefetchInHeapEdge(const HelixHeap *heap,
                                                         uintptr_t pfAddr,
                                                         bool hasLiveBm,
                                                         bool hasSpanState) {
    if (hasLiveBm) {
        size_t pfG = HelixHeap_GranuleIndex(heap, pfAddr);
        HelixSwar_PrefetchReadL1(&heap->liveBitmap.words[pfG >> 6]);
    }
    if (hasSpanState) {
        uint32_t pfSpan = HelixHeap_SpanIndex(heap, pfAddr);
        HelixSwar_PrefetchReadL1(&heap->spanQueueState[pfSpan]);
    }
}

#define HELIX_OLD_MARK_EDGE_BUF_CAP 64U
#define HELIX_OLD_MARK_EDGE_BUF_FLUSH 48U

typedef struct HelixOldMarkEdgeBuf {
    void *slots[HELIX_OLD_MARK_EDGE_BUF_CAP];
    uintptr_t vals[HELIX_OLD_MARK_EDGE_BUF_CAP];
    uint32_t count;
} HelixOldMarkEdgeBuf;

static NOINLINE void helixOldMarkEdgeBufDrain(
    HelixHeap *heap, HelixOldMarkEdgeBuf *buf, HelixLocalStack *stack,
    HelixLocalStack *youngStack, HelixLocalStack *weakStack,
    HelixSpanLocal *localSpans, HelixLiveBytesCache *liveCache,
    HelixCrdtCache *crdtCache, bool recordCRDT, uint32_t srcRegion) {
    uint32_t n = buf->count;
    if (n == 0U) {
        return;
    }
    const bool hasLiveBm = (heap->liveBitmap.words != NULL);
    const bool hasSpanState = (heap->spanQueueState != NULL);
    for (uint32_t j = 0U; j < n; j++) {
        if (j + 6U < n) {
            helixOldMarkPrefetchInHeapEdge(heap, buf->vals[j + 6U], hasLiveBm,
                                           hasSpanState);
        }
        oldMarkProcessRef(heap, buf->slots[j], buf->vals[j], stack, youngStack,
                          weakStack, localSpans, liveCache, crdtCache,
                          recordCRDT, srcRegion);
    }
    buf->count = 0U;
}

static inline void helixOldMarkEdgeBufPushInHeap(
    HelixHeap *heap, HelixOldMarkEdgeBuf *buf, void *slot, uintptr_t val,
    HelixLocalStack *stack, HelixLocalStack *youngStack,
    HelixLocalStack *weakStack, HelixSpanLocal *localSpans,
    HelixLiveBytesCache *liveCache, HelixCrdtCache *crdtCache, bool recordCRDT,
    uint32_t srcRegion) {
    uint32_t idx = buf->count;
    buf->slots[idx] = slot;
    buf->vals[idx] = val;
    idx++;
    buf->count = idx;
    if (UNLIKELY(idx >= HELIX_OLD_MARK_EDGE_BUF_CAP)) {
        helixOldMarkEdgeBufDrain(heap, buf, stack, youngStack, weakStack,
                                 localSpans, liveCache, crdtCache, recordCRDT,
                                 srcRegion);
    }
}

static inline void helixOldMarkEdgeBufPush(
    HelixHeap *heap, HelixOldMarkEdgeBuf *buf, void *slot, uintptr_t val,
    HelixLocalStack *stack, HelixLocalStack *youngStack,
    HelixLocalStack *weakStack, HelixSpanLocal *localSpans,
    HelixLiveBytesCache *liveCache, HelixCrdtCache *crdtCache, bool recordCRDT,
    uint32_t srcRegion) {
    if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
        return;
    }
    helixOldMarkEdgeBufPushInHeap(heap, buf, slot, val, stack, youngStack,
                                  weakStack, localSpans, liveCache, crdtCache,
                                  recordCRDT, srcRegion);
}

static NOINLINE void oldMarkVisitArrayRange(
    HelixHeap *heap, ArrayHeader *ah, size_t startIdx, size_t endIdx,
    HelixLocalStack *stack, HelixLocalStack *youngStack,
    HelixLocalStack *weakStack, HelixSpanLocal *localSpans,
    HelixLiveBytesCache *liveCache, HelixCrdtCache *crdtCache,
    HelixOldMarkEdgeBuf *edgeBuf, bool recordCRDT, uint32_t srcRegion,
    bool isConcurrent, bool isParallel) {
    const bool hasLiveBm = (heap->liveBitmap.words != NULL);
    const bool hasSpanState = (heap->spanQueueState != NULL);
    const memory_order slotOrder =
        isConcurrent ? memory_order_acquire : memory_order_relaxed;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    _Atomic(uint32_t) *elems = (_Atomic(uint32_t) *)(ah + 1);
    size_t i = startIdx;
#if !defined(HELIX_SIMD_TSAN)
    const uintptr_t heapDecodeBase = scalanative_GC_helix_heap_decode_base;
    uintptr_t ptrBuf[64];
    size_t idxBuf[64];
    size_t bufCount = 0U;
    size_t iter16 = 0U;

    // 16-slot (64B cache-line) SIMD filter -> `ptrBuf[64]` edge-FIFO pipeline:
    // decodes up to 4 full cache lines of compressed refs branchlessly,
    // issuing 6-slot read-intent prefetches on `liveBitmap` and
    // `spanQueueState` before marking. Disabled under TSan (`HELIX_SIMD_TSAN`)
    // so per-slot `memory_order_acquire` loads below establish exact shadow
    // vector-clock edges without relying on standalone acquire fences.
    for (; i + 16U <= endIdx; i += 16U) {
        uint32_t encs[16];
        for (size_t k = 0U; k < 16U; k++) {
            encs[k] = atomic_load_explicit(&elems[i + k], memory_order_relaxed);
        }
        size_t added = HelixSimd_FilterHeapRefs16Compressed(
            encs, heapDecodeBase, HELIX_COMPRESSED_SHIFT, ptrBuf + bufCount,
            idxBuf + bufCount, i);
        if (added > 0U) {
            if (isConcurrent) {
                atomic_thread_fence(memory_order_acquire);
            }
            bufCount += added;
        }
        if (bufCount >= 48U) {
            for (size_t j = 0U; j < bufCount; j++) {
                if (j + 6U < bufCount) {
                    helixOldMarkPrefetchInHeapEdge(heap, ptrBuf[j + 6U],
                                                   hasLiveBm, hasSpanState);
                }
                oldMarkProcessRef(heap, (void *)&elems[idxBuf[j]], ptrBuf[j],
                                  stack, youngStack, weakStack, localSpans,
                                  liveCache, crdtCache, recordCRDT, srcRegion);
            }
            bufCount = 0U;
        }
        if (isParallel && UNLIKELY((++iter16 & 15U) == 0U)) {
            HelixSpanLocal_ShareIfIdle(localSpans);
            HelixLocalStack_ShareHalf(youngStack);
            HelixLocalStack_ShareHalf(stack);
        }
    }
    if (bufCount > 0U) {
        if (edgeBuf != NULL) {
            for (size_t j = 0U; j < bufCount; j++) {
                helixOldMarkEdgeBufPushInHeap(
                    heap, edgeBuf, (void *)&elems[idxBuf[j]], ptrBuf[j], stack,
                    youngStack, weakStack, localSpans, liveCache, crdtCache,
                    recordCRDT, srcRegion);
            }
        } else {
            for (size_t j = 0U; j < bufCount; j++) {
                if (j + 6U < bufCount) {
                    helixOldMarkPrefetchInHeapEdge(heap, ptrBuf[j + 6U],
                                                   hasLiveBm, hasSpanState);
                }
                oldMarkProcessRef(heap, (void *)&elems[idxBuf[j]], ptrBuf[j],
                                  stack, youngStack, weakStack, localSpans,
                                  liveCache, crdtCache, recordCRDT, srcRegion);
            }
        }
    }
    for (; i + 4U <= endIdx; i += 4U) {
        uint32_t encs[4];
        encs[0] = atomic_load_explicit(&elems[i], memory_order_relaxed);
        encs[1] = atomic_load_explicit(&elems[i + 1], memory_order_relaxed);
        encs[2] = atomic_load_explicit(&elems[i + 2], memory_order_relaxed);
        encs[3] = atomic_load_explicit(&elems[i + 3], memory_order_relaxed);
        uint32_t mask = HelixSimd_InHeapMask4Compressed(encs);
        if (mask != 0U) {
            if (isConcurrent) {
                atomic_thread_fence(memory_order_acquire);
            }
            while (mask != 0U) {
                unsigned k = HelixSwar_Ctz32(mask);
                mask = HelixSwar_ClearLowestBit32(mask);
                uintptr_t val = HelixCompressed_DecodeHeap(encs[k]);
                if (edgeBuf != NULL) {
                    helixOldMarkEdgeBufPushInHeap(
                        heap, edgeBuf, (void *)&elems[i + k], val, stack,
                        youngStack, weakStack, localSpans, liveCache, crdtCache,
                        recordCRDT, srcRegion);
                } else {
                    oldMarkProcessRef(heap, (void *)&elems[i + k], val, stack,
                                      youngStack, weakStack, localSpans,
                                      liveCache, crdtCache, recordCRDT,
                                      srcRegion);
                }
            }
            if (edgeBuf != NULL &&
                edgeBuf->count >= HELIX_OLD_MARK_EDGE_BUF_FLUSH) {
                helixOldMarkEdgeBufDrain(heap, edgeBuf, stack, youngStack,
                                         weakStack, localSpans, liveCache,
                                         crdtCache, recordCRDT, srcRegion);
            }
        }
    }
#else
    (void)hasLiveBm;
    (void)hasSpanState;
    (void)isParallel;
#endif
    for (; i < endIdx; i++) {
        uint32_t enc = atomic_load_explicit(&elems[i], slotOrder);
        if (HelixCompressed_IsHeapEnc(enc)) {
            uintptr_t val = HelixCompressed_DecodeHeap(enc);
            if (edgeBuf != NULL) {
                helixOldMarkEdgeBufPushInHeap(heap, edgeBuf, (void *)&elems[i],
                                              val, stack, youngStack, weakStack,
                                              localSpans, liveCache, crdtCache,
                                              recordCRDT, srcRegion);
            } else {
                oldMarkProcessRef(heap, (void *)&elems[i], val, stack,
                                  youngStack, weakStack, localSpans, liveCache,
                                  crdtCache, recordCRDT, srcRegion);
            }
        }
    }
    if (edgeBuf != NULL && edgeBuf->count >= HELIX_OLD_MARK_EDGE_BUF_FLUSH) {
        helixOldMarkEdgeBufDrain(heap, edgeBuf, stack, youngStack, weakStack,
                                 localSpans, liveCache, crdtCache, recordCRDT,
                                 srcRegion);
    }
#else
    _Atomic(uintptr_t) *elems = (_Atomic(uintptr_t) *)(ah + 1);
    size_t i = startIdx;
#if !defined(HELIX_SIMD_TSAN)
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSize = heap->heapMaxBytes;
    uintptr_t ptrBuf[64];
    size_t idxBuf[64];
    size_t bufCount = 0U;
    size_t iter8 = 0U;

    // 8-slot (full 64B cache-line) SIMD filter -> `ptrBuf[64]` / cross-object
    // `edgeBuf` pipeline for 64-bit wide references.
    for (; i + 8U <= endIdx; i += 8U) {
        uintptr_t vals[8];
        for (size_t k = 0U; k < 8U; k++) {
            vals[k] = atomic_load_explicit(&elems[i + k], memory_order_relaxed);
        }
        size_t added = HelixSimd_FilterHeapRefs8(
            vals, heapBase, heapSize, ptrBuf + bufCount, idxBuf + bufCount, i);
        if (added > 0U) {
            if (isConcurrent) {
                atomic_thread_fence(memory_order_acquire);
            }
            bufCount += added;
        }
        if (bufCount >= 48U) {
            for (size_t j = 0U; j < bufCount; j++) {
                if (j + 6U < bufCount) {
                    helixOldMarkPrefetchInHeapEdge(heap, ptrBuf[j + 6U],
                                                   hasLiveBm, hasSpanState);
                }
                oldMarkProcessRef(heap, (void *)&elems[idxBuf[j]], ptrBuf[j],
                                  stack, youngStack, weakStack, localSpans,
                                  liveCache, crdtCache, recordCRDT, srcRegion);
            }
            bufCount = 0U;
        }
        if (isParallel && UNLIKELY((++iter8 & 31U) == 0U)) {
            HelixSpanLocal_ShareIfIdle(localSpans);
            HelixLocalStack_ShareHalf(youngStack);
            HelixLocalStack_ShareHalf(stack);
        }
    }
    if (bufCount > 0U) {
        if (edgeBuf != NULL) {
            for (size_t j = 0U; j < bufCount; j++) {
                helixOldMarkEdgeBufPushInHeap(
                    heap, edgeBuf, (void *)&elems[idxBuf[j]], ptrBuf[j], stack,
                    youngStack, weakStack, localSpans, liveCache, crdtCache,
                    recordCRDT, srcRegion);
            }
        } else {
            for (size_t j = 0U; j < bufCount; j++) {
                if (j + 6U < bufCount) {
                    helixOldMarkPrefetchInHeapEdge(heap, ptrBuf[j + 6U],
                                                   hasLiveBm, hasSpanState);
                }
                oldMarkProcessRef(heap, (void *)&elems[idxBuf[j]], ptrBuf[j],
                                  stack, youngStack, weakStack, localSpans,
                                  liveCache, crdtCache, recordCRDT, srcRegion);
            }
        }
    }
    for (; i + 4U <= endIdx; i += 4U) {
        uintptr_t vals[4];
        vals[0] = atomic_load_explicit(&elems[i], memory_order_relaxed);
        vals[1] = atomic_load_explicit(&elems[i + 1], memory_order_relaxed);
        vals[2] = atomic_load_explicit(&elems[i + 2], memory_order_relaxed);
        vals[3] = atomic_load_explicit(&elems[i + 3], memory_order_relaxed);
        uint32_t mask = HelixSimd_InHeapMask4(vals, heapBase, heapSize);
        if (mask != 0U) {
            if (isConcurrent) {
                atomic_thread_fence(memory_order_acquire);
            }
            while (mask != 0U) {
                unsigned k = HelixSwar_Ctz32(mask);
                mask = HelixSwar_ClearLowestBit32(mask);
                if (edgeBuf != NULL) {
                    helixOldMarkEdgeBufPushInHeap(
                        heap, edgeBuf, (void *)&elems[i + k], vals[k], stack,
                        youngStack, weakStack, localSpans, liveCache, crdtCache,
                        recordCRDT, srcRegion);
                } else {
                    oldMarkProcessRef(heap, (void *)&elems[i + k], vals[k],
                                      stack, youngStack, weakStack, localSpans,
                                      liveCache, crdtCache, recordCRDT,
                                      srcRegion);
                }
            }
            if (edgeBuf != NULL &&
                edgeBuf->count >= HELIX_OLD_MARK_EDGE_BUF_FLUSH) {
                helixOldMarkEdgeBufDrain(heap, edgeBuf, stack, youngStack,
                                         weakStack, localSpans, liveCache,
                                         crdtCache, recordCRDT, srcRegion);
            }
        }
    }
#else
    (void)hasLiveBm;
    (void)hasSpanState;
    (void)isParallel;
#endif
    for (; i < endIdx; i++) {
        uintptr_t val = atomic_load_explicit(&elems[i], slotOrder);
        if (val != 0) {
            if (edgeBuf != NULL) {
                helixOldMarkEdgeBufPush(heap, edgeBuf, (void *)&elems[i], val,
                                        stack, youngStack, weakStack,
                                        localSpans, liveCache, crdtCache,
                                        recordCRDT, srcRegion);
            } else {
                oldMarkProcessRef(heap, (void *)&elems[i], val, stack,
                                  youngStack, weakStack, localSpans, liveCache,
                                  crdtCache, recordCRDT, srcRegion);
            }
        }
    }
    if (edgeBuf != NULL && edgeBuf->count >= HELIX_OLD_MARK_EDGE_BUF_FLUSH) {
        helixOldMarkEdgeBufDrain(heap, edgeBuf, stack, youngStack, weakStack,
                                 localSpans, liveCache, crdtCache, recordCRDT,
                                 srcRegion);
    }
#endif
}

// Visits precise reference fields and returns true iff `obj` carries either a
// conservative array payload (`RTTI_ARRAY_SCAN_CONSERVATIVE`) or a non-empty
// raw-pointer second section (`offsets[i + 1] != LAST_FIELD_OFFSET`), allowing
// 99.9% of ordinary objects to skip the cross-TU conservative scan call.
static inline bool oldMarkVisitObjectPrecise(
    HelixHeap *heap, Object *obj, Rtti *rtti, bool includeSoftReferent,
    HelixLocalStack *stack, HelixLocalStack *youngStack,
    HelixLocalStack *weakStack, HelixSpanLocal *localSpans,
    HelixLiveBytesCache *liveCache, HelixCrdtCache *crdtCache,
    HelixOldMarkEdgeBuf *edgeBuf, bool recordCRDT, uint32_t srcRegion,
    bool isConcurrent, bool isParallel, bool sliceLargeArrays,
    size_t *outLocalArrayEnd) {
    const memory_order slotOrder =
        isConcurrent ? memory_order_acquire : memory_order_relaxed;
    if (outLocalArrayEnd != NULL) {
        *outLocalArrayEnd = SIZE_MAX;
    }
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        int32_t arrayScan = Rtti_ArrayScan(rtti);
        if (arrayScan == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            size_t len = (size_t)ah->length;
            size_t localEnd = len;
            // Card-aligned binary strip-mining for huge Old/Humongous Object[]
            // (never Young arrays, keeping Finish-Young STW zero-cleanup).
            // Enabled for both parallel workers and bounded mutator assist so
            // scanning a span containing a huge array header stays <25us TTSP.
            if (sliceLargeArrays &&
                UNLIKELY(len > HELIX_ARRAY_SLICE_THRESHOLD) &&
                len <= (size_t)UINT32_MAX && srcRegion != UINT32_MAX) {
                HelixRegionState srcSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[srcRegion].state, memory_order_relaxed);
                if (srcSt == HELIX_REGION_OLD ||
                    srcSt == HELIX_REGION_HUMONGOUS_START ||
                    helixRegionUsesGreenTeaSpan(heap, srcSt)) {
                    HelixArraySlice rem = {
                        .array = (void *)obj,
                        .startIdx = (uint32_t)HELIX_ARRAY_SLICE_THRESHOLD,
                        .endIdx = (uint32_t)len,
                        .srcRegion = srcRegion,
                        .flags = recordCRDT ? HELIX_ARRAY_SLICE_FLAG_CRDT : 0U,
                    };
                    HelixArraySliceQueue_Push(&heap->oldMarkArraySliceQueue,
                                              rem);
                    localEnd = HELIX_ARRAY_SLICE_THRESHOLD;
                    if (outLocalArrayEnd != NULL) {
                        *outLocalArrayEnd = localEnd;
                    }
                }
            }
            oldMarkVisitArrayRange(heap, ah, 0U, localEnd, stack, youngStack,
                                   weakStack, localSpans, liveCache, crdtCache,
                                   edgeBuf, recordCRDT, srcRegion, isConcurrent,
                                   isParallel);
            return false;
        }
        return arrayScan == RTTI_ARRAY_SCAN_CONSERVATIVE;
    }

    int32_t flags = rtti->rt.flags;
    bool hasRawPtrSection = false;
    if (LIKELY(HelixRtti_HasInlineRefMap(flags))) {
        uint32_t mask = HelixRtti_InlineRefSlotMask(flags);
        uintptr_t base = (uintptr_t)obj + sizeof(ObjectHeader);
#if defined(HELIX_SIMD_TSAN)
        while (mask != 0U) {
            unsigned k = HelixSwar_Ctz32(mask);
            mask &= mask - 1U;
            void *slot = (void *)(base + (size_t)k * sizeof(HelixRef_t));
            uintptr_t val = HelixSlot_Load(slot, false, slotOrder);
            if (val != 0) {
                if (edgeBuf != NULL) {
                    helixOldMarkEdgeBufPush(heap, edgeBuf, slot, val, stack,
                                            youngStack, weakStack, localSpans,
                                            liveCache, crdtCache, recordCRDT,
                                            srcRegion);
                } else {
                    oldMarkProcessRef(heap, slot, val, stack, youngStack,
                                      weakStack, localSpans, liveCache,
                                      crdtCache, recordCRDT, srcRegion);
                }
            }
        }
#else
        if ((mask & 0x0FU) == 0x0FU) {
            // Compiler `RuntimeTypeInformation.scala` sets bits 0..3 iff 4
            // non-overlapping strong `HelixRef_t` fields occupy `[base, base +
            // 4 * sizeof(HelixRef_t))` contiguously with zero padding and zero
            // primitive fields.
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
            uint32_t enc4 = 0U;
            bool hit4 = false;
            if ((mask & 0x10U) != 0U) {
                assert((size_t)rtti->size >=
                       sizeof(ObjectHeader) + 5U * sizeof(HelixRef_t));
                enc4 = atomic_load_explicit(&slots[4], memory_order_relaxed);
                hit4 = HelixCompressed_IsHeapEnc(enc4);
            }
            if ((hit != 0U) || hit4) {
                if (isConcurrent) {
                    atomic_thread_fence(memory_order_acquire);
                }
                while (hit != 0U) {
                    unsigned k = HelixSwar_Ctz32(hit);
                    hit = HelixSwar_ClearLowestBit32(hit);
                    uintptr_t val = HelixCompressed_DecodeHeap(encs[k]);
                    void *slot = (void *)&slots[k];
                    if (edgeBuf != NULL) {
                        helixOldMarkEdgeBufPushInHeap(
                            heap, edgeBuf, slot, val, stack, youngStack,
                            weakStack, localSpans, liveCache, crdtCache,
                            recordCRDT, srcRegion);
                    } else {
                        oldMarkProcessRef(heap, slot, val, stack, youngStack,
                                          weakStack, localSpans, liveCache,
                                          crdtCache, recordCRDT, srcRegion);
                    }
                }
                if (hit4) {
                    uintptr_t val4 = HelixCompressed_DecodeHeap(enc4);
                    void *slot4 = (void *)&slots[4];
                    if (edgeBuf != NULL) {
                        helixOldMarkEdgeBufPushInHeap(
                            heap, edgeBuf, slot4, val4, stack, youngStack,
                            weakStack, localSpans, liveCache, crdtCache,
                            recordCRDT, srcRegion);
                    } else {
                        oldMarkProcessRef(heap, slot4, val4, stack, youngStack,
                                          weakStack, localSpans, liveCache,
                                          crdtCache, recordCRDT, srcRegion);
                    }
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
            uintptr_t val4 = 0U;
            bool hit4 = false;
            if ((mask & 0x10U) != 0U) {
                assert((size_t)rtti->size >=
                       sizeof(ObjectHeader) + 5U * sizeof(HelixRef_t));
                val4 = atomic_load_explicit(&slots[4], memory_order_relaxed);
                hit4 = HelixHeap_ContainsAddr(heap, val4);
            }
            if ((hit != 0U) || hit4) {
                if (isConcurrent) {
                    atomic_thread_fence(memory_order_acquire);
                }
                while (hit != 0U) {
                    unsigned k = HelixSwar_Ctz32(hit);
                    hit = HelixSwar_ClearLowestBit32(hit);
                    void *slot = (void *)&slots[k];
                    if (edgeBuf != NULL) {
                        helixOldMarkEdgeBufPushInHeap(
                            heap, edgeBuf, slot, vals[k], stack, youngStack,
                            weakStack, localSpans, liveCache, crdtCache,
                            recordCRDT, srcRegion);
                    } else {
                        oldMarkProcessRef(heap, slot, vals[k], stack,
                                          youngStack, weakStack, localSpans,
                                          liveCache, crdtCache, recordCRDT,
                                          srcRegion);
                    }
                }
                if (hit4) {
                    void *slot4 = (void *)&slots[4];
                    if (edgeBuf != NULL) {
                        helixOldMarkEdgeBufPushInHeap(
                            heap, edgeBuf, slot4, val4, stack, youngStack,
                            weakStack, localSpans, liveCache, crdtCache,
                            recordCRDT, srcRegion);
                    } else {
                        oldMarkProcessRef(heap, slot4, val4, stack, youngStack,
                                          weakStack, localSpans, liveCache,
                                          crdtCache, recordCRDT, srcRegion);
                    }
                }
            }
#endif
        } else if (mask != 0U) {
            void *hitSlots[5];
            uintptr_t hitVals[5];
            uint32_t hitCount = 0U;
            while (mask != 0U) {
                unsigned k = HelixSwar_Ctz32(mask);
                mask &= mask - 1U;
                void *slot = (void *)(base + (size_t)k * sizeof(HelixRef_t));
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
                uint32_t enc = atomic_load_explicit(
                    (const _Atomic(uint32_t) *)slot, memory_order_relaxed);
                if (HelixCompressed_IsHeapEnc(enc)) {
                    hitSlots[hitCount] = slot;
                    hitVals[hitCount] = HelixCompressed_DecodeHeap(enc);
                    hitCount++;
                }
#else
                uintptr_t val = atomic_load_explicit(
                    (const _Atomic(uintptr_t) *)slot, memory_order_relaxed);
                if (HelixHeap_ContainsAddr(heap, val)) {
                    hitSlots[hitCount] = slot;
                    hitVals[hitCount] = val;
                    hitCount++;
                }
#endif
            }
            if (hitCount > 0U) {
                if (isConcurrent) {
                    atomic_thread_fence(memory_order_acquire);
                }
                if (edgeBuf != NULL) {
                    for (uint32_t hIdx = 0U; hIdx < hitCount; hIdx++) {
                        helixOldMarkEdgeBufPushInHeap(
                            heap, edgeBuf, hitSlots[hIdx], hitVals[hIdx], stack,
                            youngStack, weakStack, localSpans, liveCache,
                            crdtCache, recordCRDT, srcRegion);
                    }
                } else {
                    for (uint32_t hIdx = 0U; hIdx < hitCount; hIdx++) {
                        oldMarkProcessRef(heap, hitSlots[hIdx], hitVals[hIdx],
                                          stack, youngStack, weakStack,
                                          localSpans, liveCache, crdtCache,
                                          recordCRDT, srcRegion);
                    }
                }
            }
        }
#endif
    } else {
        int32_t *offsets = rtti->refFieldOffsets;
        if (LIKELY(offsets != NULL)) {
            int i = 0;
            for (; offsets[i] != LAST_FIELD_OFFSET; i++) {
                int32_t rawOff = offsets[i];
                bool isWide = (rawOff & HELIX_REF_OFFSET_WIDE_BIT) != 0;
                size_t byteOff = (size_t)(rawOff & ~HELIX_REF_OFFSET_WIDE_BIT);
                void *slot = (void *)((uintptr_t)obj + byteOff);
                uintptr_t val = HelixSlot_Load(slot, isWide, slotOrder);
                if (val != 0) {
                    if (edgeBuf != NULL) {
                        helixOldMarkEdgeBufPush(
                            heap, edgeBuf, slot, val, stack, youngStack,
                            weakStack, localSpans, liveCache, crdtCache,
                            recordCRDT, srcRegion);
                    } else {
                        oldMarkProcessRef(heap, slot, val, stack, youngStack,
                                          weakStack, localSpans, liveCache,
                                          crdtCache, recordCRDT, srcRegion);
                    }
                }
            }
            hasRawPtrSection = UNLIKELY(offsets[i + 1] != LAST_FIELD_OFFSET);
        }
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    if (UNLIKELY(refKind == RTTI_REFERENCE_KIND_SOFT && includeSoftReferent)) {
        void *slot = HelixObject_ReferentSlot(obj);
        uintptr_t val = HelixSlot_Load(slot, false, slotOrder);
        if (val != 0) {
            if (edgeBuf != NULL) {
                helixOldMarkEdgeBufPush(
                    heap, edgeBuf, slot, val, stack, youngStack, weakStack,
                    localSpans, liveCache, crdtCache, recordCRDT, srcRegion);
            } else {
                oldMarkProcessRef(heap, slot, val, stack, youngStack, weakStack,
                                  localSpans, liveCache, crdtCache, recordCRDT,
                                  srcRegion);
            }
        }
    }
    if (edgeBuf != NULL && edgeBuf->count >= HELIX_OLD_MARK_EDGE_BUF_FLUSH) {
        helixOldMarkEdgeBufDrain(heap, edgeBuf, stack, youngStack, weakStack,
                                 localSpans, liveCache, crdtCache, recordCRDT,
                                 srcRegion);
    }
    return hasRawPtrSection;
}

// Marks what the raw memory of `obj` refers to: what Init-Old-Mark noted, and
// what is in it now. The stacks of a suspended continuation are only read when
// `allowObjectTracer` is set.
static NOINLINE void
markSpecialObject(HelixHeap *heap, Object *obj, bool hasConservative,
                  bool pinConservative, bool allowObjectTracer,
                  bool isConcurrent, OldMarkRootCtx *rootCtx) {
    HelixDeferredRoots_Visit(heap, obj, helix_oldMarkRootCallback, rootCtx);
    if (hasConservative || allowObjectTracer) {
        helix_scanObjectConservativeFieldsForOldMark(
            heap, obj, pinConservative, allowObjectTracer, isConcurrent,
            HELIX_ROOT_FILTER_ALL, -1, helix_oldMarkRootCallback, rootCtx);
    }
}

static NOINLINE size_t scanOldMarkObject(
    HelixHeap *heap, uintptr_t objAddr, uint32_t rIdx, HelixLocalStack *stack,
    HelixLocalStack *youngStack, HelixLocalStack *weakStack,
    HelixSpanLocal *localSpans, HelixCrdtCache *crdtCache,
    OldMarkRootCtx *rootCtx, HelixOldMarkEdgeBuf *edgeBuf, bool recordCRDT,
    bool allowObjectTracer, bool pinConservative, bool isConcurrent,
    bool isParallel, bool sliceLargeArrays, size_t *outScannedBytes) {
    Object *obj = (Object *)objAddr;
    // During STW (`!isConcurrent`: Final-Mark STW and Full STW), the safepoint
    // handshake already established global happens-before for all mutator
    // header/field writes and no mutator or forwarding mutates object payloads,
    // eliminating per-object ARM64 `ldar` and `dmb ishld` barrier overhead.
    uintptr_t h = isConcurrent ? HelixObject_LoadHeaderAcquire(obj)
                               : HelixObject_LoadHeaderRelaxed(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h))) {
        if (outScannedBytes != NULL) {
            *outScannedBytes = 0U;
        }
        return 0;
    }
    HelixObject_AssertLockWords(obj, h);
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    size_t sz = HelixObject_SizeFromHeader(obj, h);
    if (HelixObject_IsPointerFree(rtti)) {
        if (outScannedBytes != NULL) {
            *outScannedBytes = sz;
        }
        return sz;
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    bool deferRef = helix_shouldDeferReferenceKind(heap, refKind);
    if (UNLIKELY(deferRef)) {
        HelixLocalStack_Push(weakStack, (void *)obj);
    }

    size_t localArrayEnd = SIZE_MAX;
    bool hasConservative = oldMarkVisitObjectPrecise(
        heap, obj, rtti, !deferRef, stack, youngStack, weakStack, localSpans,
        rootCtx->liveCache, crdtCache, edgeBuf, recordCRDT, rIdx, isConcurrent,
        isParallel, sliceLargeArrays, &localArrayEnd);
    if (UNLIKELY(hasConservative ||
                 Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
        markSpecialObject(heap, obj, hasConservative, pinConservative,
                          allowObjectTracer, isConcurrent, rootCtx);
    }
    if (outScannedBytes != NULL) {
        if (UNLIKELY(localArrayEnd != SIZE_MAX)) {
            size_t localBytes =
                sizeof(ArrayHeader) + localArrayEnd * sizeof(HelixRef_t);
            *outScannedBytes = localBytes < sz ? localBytes : sz;
        } else {
            *outScannedBytes = sz;
        }
    }
    return sz;
}

static void sweepOldSpan(HelixHeap *heap, uint32_t spanId,
                         HelixLocalStack *stack, HelixLocalStack *youngStack,
                         HelixLocalStack *weakStack, HelixSpanLocal *localSpans,
                         HelixCrdtCache *crdtCache,
                         HelixLiveBytesCache *liveCache, bool recordCRDT,
                         bool allowObjectTracer, bool pinConservative,
                         bool isConcurrent, bool isParallel,
                         bool sliceLargeArrays, uint64_t *outObjsScanned,
                         uint64_t *outBytesScanned) {
    size_t firstWord = ((size_t)spanId) * HELIX_SPAN_WORDS;
    const _Atomic(uint64_t) *seenWords = &heap->liveBitmap.words[firstWord];
    uint64_t *scannedWords = (uint64_t *)&heap->scannedBitmap.words[firstWord];
    uintptr_t spanBase = HelixHeap_AddrForSpan(heap, spanId);
    uint32_t rIdx = HelixHeap_RegionIndex(heap, spanBase);
    OldMarkRootCtx rootCtx = {stack, youngStack, localSpans, liveCache};
    // Cross-object two-stage outgoing-edge buffer scoped strictly to this
    // 8 KiB span activation (never survives across worker pause boundaries).
    HelixOldMarkEdgeBuf edgeBuf;
    edgeBuf.count = 0U;

    // Representative-object single-hit fast path:
    // If only one object hit this 8 KiB span (state == SINGLE|rep), scan that
    // single object directly without touching the 128B liveBitmap, 128B
    // scannedBitmap, or 128B Dekker re-check. Drain `edgeBuf` strictly BEFORE
    // CAS(SINGLE -> IDLE) so any same-span sibling edge upgrades state to MULTI
    // first and forces immediate fall-through into the MULTI SIMD diff sweep.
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
            size_t scannedSz = 0U;
            size_t sz = scanOldMarkObject(
                heap, objAddr, rIdx, stack, youngStack, weakStack, localSpans,
                crdtCache, &rootCtx, &edgeBuf, recordCRDT, allowObjectTracer,
                pinConservative, isConcurrent, isParallel, sliceLargeArrays,
                &scannedSz);
            if (sz > 0) {
                HelixLiveBytesCache_Add(heap, liveCache, rIdx, sz);
                *outObjsScanned += 1ULL;
                *outBytesScanned += (uint64_t)scannedSz;
            }
            helixOldMarkEdgeBufDrain(heap, &edgeBuf, stack, youngStack,
                                     weakStack, localSpans, liveCache,
                                     crdtCache, recordCRDT, rIdx);
        }
        uint16_t expected = stWord;
        if (LIKELY(atomic_compare_exchange_strong_explicit(
                &heap->spanQueueState[spanId], &expected, HELIX_SPAN_STATE_IDLE,
                memory_order_seq_cst, memory_order_acquire))) {
            return;
        }
        // A concurrent hit or same-span sibling edge upgraded SINGLE -> MULTI
        // while we scanned `rep`; fall through to the full SIMD diff sweep
        // below (which skips `rep` since its scannedBitmap bit is already set).
    }

    uint64_t diff[HELIX_SPAN_WORDS];
    uint64_t localScanned[HELIX_SPAN_WORDS];

    uint32_t diffBits = HelixSimd_SpanDiffMarkAndCount(seenWords, scannedWords,
                                                       diff, localScanned);
    if (LIKELY(diffBits > 0U)) {
        size_t localLiveBytes = 0;

        // 12.5% page-centric span density gate:
        // - Dense spans (>= 32 marked objects): sequential 512B-word prefetch
        //   + compact `denseAddrs[64]` extraction (avoids redundant per-object
        //   same-cache-line prefetches while hardware prefetcher streams).
        // - Sparse spans (< 32 marked objects): direct `ctzll` jumps with
        //   lookahead prefetch to the next set bit.
        if (diffBits >= HELIX_SPAN_DENSE_THRESHOLD) {
            uintptr_t denseAddrs[64];
            for (size_t w = 0; w < HELIX_SPAN_WORDS; w++) {
                uint64_t word = diff[w];
                if (word == 0ULL) {
                    continue;
                }
                if (w + 1U < HELIX_SPAN_WORDS && diff[w + 1U] != 0ULL) {
                    uintptr_t nextWordBase =
                        spanBase +
                        (((w + 1U) << 6) << HELIX_BITMAP_GRANULARITY_SHIFT);
                    HelixSwar_PrefetchReadL1((const void *)nextWordBase);
                }
                size_t n = 0U;
                size_t wordBaseGranule = w << 6;
                while (word != 0ULL) {
                    unsigned bit = (unsigned)__builtin_ctzll(word);
                    word &= word - 1ULL;
                    denseAddrs[n++] =
                        spanBase + ((wordBaseGranule | (size_t)bit)
                                    << HELIX_BITMAP_GRANULARITY_SHIFT);
                }
                for (size_t k = 0U; k < n; k++) {
                    size_t scannedSz = 0U;
                    size_t objSz = scanOldMarkObject(
                        heap, denseAddrs[k], rIdx, stack, youngStack, weakStack,
                        localSpans, crdtCache, &rootCtx, &edgeBuf, recordCRDT,
                        allowObjectTracer, pinConservative, isConcurrent,
                        isParallel, sliceLargeArrays, &scannedSz);
                    localLiveBytes += objSz;
                    if (objSz > 0U) {
                        *outObjsScanned += 1ULL;
                        *outBytesScanned += (uint64_t)scannedSz;
                    }
                }
            }
        } else {
            uintptr_t sparseAddrs[HELIX_SPAN_DENSE_THRESHOLD];
            size_t n = 0U;
            for (size_t w = 0U; w < HELIX_SPAN_WORDS; w++) {
                uint64_t word = diff[w];
                size_t wordBaseGranule = w << 6;
                while (word != 0ULL) {
                    unsigned bit = (unsigned)__builtin_ctzll(word);
                    word &= word - 1ULL;
                    assert(n < HELIX_SPAN_DENSE_THRESHOLD);
                    sparseAddrs[n++] =
                        spanBase + ((wordBaseGranule | (size_t)bit)
                                    << HELIX_BITMAP_GRANULARITY_SHIFT);
                }
            }
            if (n > 1U) {
                HelixSwar_PrefetchReadL1((const void *)sparseAddrs[1U]);
            }
            for (size_t k = 0U; k < n; k++) {
                if (k + 2U < n) {
                    HelixSwar_PrefetchReadL1((const void *)sparseAddrs[k + 2U]);
                }
                size_t scannedSz = 0U;
                size_t objSz = scanOldMarkObject(
                    heap, sparseAddrs[k], rIdx, stack, youngStack, weakStack,
                    localSpans, crdtCache, &rootCtx, &edgeBuf, recordCRDT,
                    allowObjectTracer, pinConservative, isConcurrent,
                    isParallel, sliceLargeArrays, &scannedSz);
                localLiveBytes += objSz;
                if (objSz > 0U) {
                    *outObjsScanned += 1ULL;
                    *outBytesScanned += (uint64_t)scannedSz;
                }
            }
        }

        if (localLiveBytes > 0) {
            HelixLiveBytesCache_Add(heap, liveCache, rIdx, localLiveBytes);
        }
    }

    // Drain any residual buffered outgoing edges strictly BEFORE releasing
    // span ownership (`IDLE` store) so all same-span marks are visible to the
    // Dekker post-release check and zero Young From-Space refs escape the span.
    helixOldMarkEdgeBufDrain(heap, &edgeBuf, stack, youngStack, weakStack,
                             localSpans, liveCache, crdtCache, recordCRDT,
                             rIdx);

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
                    HelixSpanLocal_Push(localSpans, spanId);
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
    HelixSpanLocal localSpans;
    HelixSpanLocal_Init(&localSpans, heap->oldSpanRing);
    HelixLiveBytesCache liveCache;
    HelixLiveBytesCache_Init(&liveCache);

    uintptr_t lastWord = 0U;
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSpan = heap->heapMaxBytes;
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(&heap->oldMarkRawYoungRoots)) !=
           NULL) {
        const size_t cnt = chunk->count;
        for (size_t i = 0; i < cnt; i++) {
            if (i + 8U < cnt) {
                uintptr_t pfW = (uintptr_t)chunk->items[i + 8U];
                if (pfW - heapBase < heapSpan) {
                    size_t pfG = (size_t)((pfW - heapBase) >>
                                          HELIX_BITMAP_GRANULARITY_SHIFT);
                    HelixSwar_PrefetchReadL1(&heap->liveBitmap.words[pfG >> 6]);
                    HelixSwar_PrefetchReadL1(
                        &heap->allocBitmap.words[pfG >> 6]);
                }
            }
            uintptr_t word = (uintptr_t)chunk->items[i];
            if (word == lastWord) {
                continue;
            }
            lastWord = word;
            // Fast already-marked short-circuit: `liveBitmap` bits are only
            // ever set at exact pre-TAMS object base addresses, so an aligned
            // word already marked live skips FindObjectContaining + header/RTTI
            // verification completely.
            if ((word & ~HELIX_ALLOC_ALIGNMENT_MASK) == 0U &&
                (word - heapBase) < heapSpan &&
                HelixBitmap_TestRelaxed(
                    &heap->liveBitmap,
                    (size_t)((word - heapBase) >>
                             HELIX_BITMAP_GRANULARITY_SHIFT))) {
                continue;
            }
            // The words lie below the TAMS, where no mutator allocates any
            // more, so the object starts found on the way can be recorded.
            // Otherwise each lookup would walk its TLAB slice again.
            Object *obj = HelixHeap_FindObjectContainingEx(
                heap, word, /*allowAnchorBackfill=*/true);
            if (obj != NULL) {
                helix_markObjectLive(heap, obj, &stack, &youngStack, &weakStack,
                                     &localSpans, &liveCache, true);
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->oldMarkRawYoungRoots, chunk);
    }

    HelixLiveBytesCache_Flush(heap, &liveCache);
    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixLocalStack_Flush(&weakStack);
    HelixSpanLocal_Flush(&localSpans);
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
    if (isParallel && heap->oldMarkDeque != NULL) {
        HelixLocalStack_AttachDeque(&stack, heap->oldMarkDeque, workerId);
    }
    HelixLocalStack youngStack;
    HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
    HelixLocalStack weakStack;
    HelixLocalStack_Init(&weakStack, &heap->oldWeakRefQueue);
    HelixSpanLocal localSpans;
    if (isParallel && heap->oldSpanRing != NULL) {
        HelixSpanLocal_InitAttached(&localSpans, heap->oldSpanRing, workerId);
    } else {
        HelixSpanLocal_Init(&localSpans, heap->oldSpanRing);
    }
    HelixCrdtCache crdtCache = {.lastCard = SIZE_MAX,
                                .reg0 = UINT32_MAX,
                                .reg1 = UINT32_MAX,
                                .overflowed = false,
                                .localOverflows = 0ULL};
    HelixLiveBytesCache liveCache;
    HelixLiveBytesCache_Init(&liveCache);
    OldMarkRootCtx rootCtx = {&stack, &youngStack, &localSpans, &liveCache};
    uint64_t localWorkUnits = 0ULL;
    uint64_t localBytesScanned = 0ULL;
    uint64_t localStallSpins = 0ULL;
    uint32_t localSpansSwept = 0U;

    for (;;) {
        if (isConcurrent) {
            HelixSynchronizer_YieldIfStopPending();
        }
        if (isConcurrent &&
            UNLIKELY(atomic_load_explicit(&heap->oldMarkPauseRequested,
                                          memory_order_acquire))) {
            HelixLiveBytesCache_Flush(heap, &liveCache);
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
            HelixLiveBytesCache_Flush(heap, &liveCache);
            helixCrdtCacheFlush(heap, &crdtCache);
            HelixLocalStack_Flush(&stack);
            HelixLocalStack_Flush(&youngStack);
            HelixLocalStack_Flush(&weakStack);
            HelixSpanLocal_Flush(&localSpans);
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
                if (!HelixHeap_ContainsPtr(heap, obj))
                    break;
                uintptr_t hCheck = isConcurrent
                                       ? HelixObject_LoadHeaderAcquire(obj)
                                       : HelixObject_LoadHeaderRelaxed(obj);
                if (UNLIKELY(hCheck == 0))
                    break;
                if (UNLIKELY(HelixObject_IsForwardedWord(hCheck))) {
                    obj = HelixObject_ForwardedAddr(hCheck);
                    continue;
                }
                Rtti *rtti = HelixObject_RttiFromHeader(hCheck);
                size_t objSz = HelixObject_SizeFromHeader(obj, hCheck);
                localWorkUnits++;
                bool includeSoft = !helix_shouldDeferReferenceKind(
                    heap, Rtti_ReferenceKind(rtti));
                uint32_t srcRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                // Phase 3 `helix_workerOldBuildRSet` skips `YOUNG` and
                // `YOUNG_SURVIVOR` regions (Phase 4.3 scans surviving Young
                // regions directly, and in-place Young->OLD tenuring is
                // forbidden while `oldGcActive`). Skip CRDT recording when
                // `obj` resides in a Young/Survivor region so Young cards never
                // dirty CRDT cache lines or falsely inflate
                // `crdtOverflowCards`.
                bool objRecordCRDT = recordCRDT;
                if (objRecordCRDT && heap->youngRegionBitmap != NULL &&
                    LIKELY(srcRIdx < heap->maxRegions) &&
                    ((atomic_load_explicit(
                          &heap->youngRegionBitmap[srcRIdx >> 6],
                          memory_order_acquire) &
                      (1ULL << (srcRIdx & 63U))) != 0ULL)) {
                    objRecordCRDT = false;
                }
                size_t localArrayEnd = SIZE_MAX;
                bool hasConservative = oldMarkVisitObjectPrecise(
                    heap, obj, rtti, includeSoft, &stack, &youngStack,
                    &weakStack, &localSpans, &liveCache, &crdtCache, NULL,
                    objRecordCRDT, srcRIdx, isConcurrent, isParallel,
                    isParallel, &localArrayEnd);
                if (UNLIKELY(localArrayEnd != SIZE_MAX)) {
                    size_t localBytes = sizeof(ArrayHeader) +
                                        localArrayEnd * sizeof(HelixRef_t);
                    localBytesScanned +=
                        (uint64_t)(localBytes < objSz ? localBytes : objSz);
                } else {
                    localBytesScanned += (uint64_t)objSz;
                }
                if (UNLIKELY(hasConservative ||
                             Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER))) {
                    markSpecialObject(heap, obj, hasConservative,
                                      pinConservative, allowObjectTracer,
                                      isConcurrent, &rootCtx);
                }
                if (isConcurrent) {
                    uintptr_t hPost = HelixObject_LoadHeaderAcquire(obj);
                    if (UNLIKELY(HelixObject_IsForwardedWord(hPost))) {
                        // Forwarded mid-scan by co-running Young GC: re-visit
                        // To-Space copy once to guarantee completeness.
                        obj = HelixObject_ForwardedAddr(hPost);
                        continue;
                    }
                }
                break;
            }
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalStack_ShareHalf(&weakStack);
                HelixSpanLocal_ShareIfIdle(&localSpans);
            }
            continue;
        }

        // 1b. Pop huge Old/Humongous Object[] slice and recursively bisect
        // `[mid, end)` back into the shared slice queue aligned to
        // `HELIX_CARD_REF_ELEMS` (512B card boundary -> zero CRDT CAS clash).
        HelixArraySlice aSlice;
        if (HelixArraySliceQueue_Pop(&heap->oldMarkArraySliceQueue, &aSlice)) {
            while (isParallel && (aSlice.endIdx - aSlice.startIdx) >
                                     HELIX_ARRAY_SLICE_THRESHOLD) {
                uint64_t half =
                    (uint64_t)(aSlice.endIdx - aSlice.startIdx) >> 1;
                uint64_t mid64 = ((uint64_t)aSlice.startIdx + half +
                                  (uint64_t)HELIX_CARD_REF_ELEMS - 1ULL) &
                                 ~((uint64_t)HELIX_CARD_REF_ELEMS - 1ULL);
                if (mid64 <= (uint64_t)aSlice.startIdx ||
                    mid64 >= (uint64_t)aSlice.endIdx) {
                    break;
                }
                uint32_t mid = (uint32_t)mid64;
                HelixArraySlice right = aSlice;
                right.startIdx = mid;
                HelixArraySliceQueue_Push(&heap->oldMarkArraySliceQueue, right);
                aSlice.endIdx = mid;
            }
            bool sliceCrdt =
                recordCRDT &&
                ((aSlice.flags & HELIX_ARRAY_SLICE_FLAG_CRDT) != 0U);
            oldMarkVisitArrayRange(
                heap, (ArrayHeader *)aSlice.array, (size_t)aSlice.startIdx,
                (size_t)aSlice.endIdx, &stack, &youngStack, &weakStack,
                &localSpans, &liveCache, &crdtCache, NULL, sliceCrdt,
                aSlice.srcRegion, isConcurrent, isParallel);
            localWorkUnits += 1ULL;
            localBytesScanned += (uint64_t)(aSlice.endIdx - aSlice.startIdx) *
                                 sizeof(HelixRef_t);
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalStack_ShareHalf(&weakStack);
                HelixSpanLocal_ShareIfIdle(&localSpans);
            }
            continue;
        }

        // 2. Pop oldest 8 KiB Old span from lock-free FIFO ring / SPMC steal
        // pool and linearly sweep it with SIMD bitmap diffing.
        uint32_t spanId = 0U;
        if (HelixSpanLocal_Pop(&localSpans, &spanId)) {
            uint32_t nextSpanId = 0U;
            if (HelixSpanLocal_PeekNext(&localSpans, &nextSpanId) &&
                LIKELY((size_t)nextSpanId < heap->spanCount &&
                       heap->liveBitmap.words != NULL &&
                       heap->scannedBitmap.words != NULL)) {
                size_t nextFirstWord = ((size_t)nextSpanId) * HELIX_SPAN_WORDS;
                HelixSwar_PrefetchReadL1(
                    &heap->liveBitmap.words[nextFirstWord]);
                HelixSwar_PrefetchReadL1(
                    &heap->liveBitmap.words[nextFirstWord + 8U]);
                HelixSwar_PrefetchReadL1(
                    &heap->scannedBitmap.words[nextFirstWord]);
                HelixSwar_PrefetchReadL1(
                    &heap->scannedBitmap.words[nextFirstWord + 8U]);
            }
            sweepOldSpan(heap, spanId, &stack, &youngStack, &weakStack,
                         &localSpans, &crdtCache, &liveCache, recordCRDT,
                         allowObjectTracer, pinConservative, isConcurrent,
                         isParallel, isParallel, &localWorkUnits,
                         &localBytesScanned);
            localSpansSwept++;
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalStack_ShareHalf(&weakStack);
                HelixSpanLocal_ShareIfIdle(&localSpans);
            }
            continue;
        }

        // 3. Drain SATB pre-write queue.
        HelixWorkChunk *satb = HelixWorkQueue_PopChunk(&heap->satbQueue);
        if (satb != NULL) {
            for (size_t i = 0; i < satb->count; i++) {
                helix_markObjectLive(heap, (Object *)satb->items[i], &stack,
                                     &youngStack, &weakStack, &localSpans,
                                     &liveCache, false);
            }
            localWorkUnits += (uint64_t)satb->count;
            HelixWorkQueue_RecycleChunk(&heap->satbQueue, satb);
            if (isParallel) {
                HelixLocalStack_ShareHalf(&youngStack);
                HelixLocalStack_ShareHalf(&stack);
                HelixLocalStack_ShareHalf(&weakStack);
                HelixSpanLocal_ShareIfIdle(&localSpans);
            }
            continue;
        }

        // 4. Multi-core active-worker termination rendezvous: flush any
        // remaining local items and stay alive while sibling workers or
        // in-flight mutator assists are still fanning out spans/objects.
        if (!isParallel) {
            break;
        }
        HelixLiveBytesCache_Flush(heap, &liveCache);
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixSpanLocal_Flush(&localSpans);
        if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) > 0U ||
            HelixChunkDequePool_HasWork(heap->oldMarkDeque) ||
            HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) > 0U ||
            HelixSpanRingPool_HasWork(heap->oldSpanRing) ||
            HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue) > 0U ||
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
                HelixLiveBytesCache_Flush(heap, &liveCache);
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
                HelixChunkDequePool_HasWork(heap->oldMarkDeque) ||
                HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) > 0U ||
                HelixSpanRingPool_HasWork(heap->oldSpanRing) ||
                HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue) >
                    0U ||
                HelixWorkQueue_ChunkCount(&heap->satbQueue) > 0U) {
                atomic_fetch_add_explicit(&heap->oldMarkWorkingWorkers, 1,
                                          memory_order_acq_rel);
                resumed = true;
                break;
            }
            if (atomic_load_explicit(&heap->oldMarkWorkingWorkers,
                                     memory_order_acquire) == 0 &&
                (!isConcurrent ||
                 atomic_load_explicit(&heap->oldMarkAssistInFlight,
                                      memory_order_acquire) == 0)) {
                if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) == 0U &&
                    !HelixChunkDequePool_HasWork(heap->oldMarkDeque) &&
                    HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) == 0U &&
                    !HelixSpanRingPool_HasWork(heap->oldSpanRing) &&
                    HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue) ==
                        0U &&
                    HelixWorkQueue_ChunkCount(&heap->satbQueue) == 0U) {
                    if (!isConcurrent ||
                        atomic_load_explicit(&heap->oldMarkAssistInFlight,
                                             memory_order_acquire) == 0) {
                        break;
                    }
                } else {
                    atomic_fetch_add_explicit(&heap->oldMarkWorkingWorkers, 1,
                                              memory_order_acq_rel);
                    resumed = true;
                    break;
                }
            }
            localStallSpins++;
            if (isConcurrent && (localStallSpins & 255U) == 255U) {
                Helix_MicroYield();
            } else {
                Helix_CpuPause();
            }
        }
        if (!resumed) {
            break;
        }
    }

    HelixLiveBytesCache_Flush(heap, &liveCache);
    helixCrdtCacheFlush(heap, &crdtCache);
    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixLocalStack_Flush(&weakStack);
    HelixSpanLocal_Flush(&localSpans);
    HelixHeap_RecordWorkerMetrics(heap, workerId, localWorkUnits,
                                  localBytesScanned, localStallSpins);
    if (isConcurrent) {
        leaveOldMarkWorker(heap);
    }
}

// Bounded single-unit proportional Old Phase 1 mark helper invoked from
// `assistOldMarkSlice` inside the `oldMarkAssistInFlight` Dekker gate when
// `satbQueue` is empty:
//   1. Pops at most ONE 8 KiB span from `oldSpanRing` (never over-stealing a
//      full overflow chunk) and sweeps it with `recordCRDT = true` and
//      `sliceLargeArrays = true` so even a span containing a huge `Object[]`
//      header strips off [2048, len) into `oldMarkArraySliceQueue` (<25us
//      TTSP).
//   2. Otherwise pops ONE strip-mined array slice from
//   `oldMarkArraySliceQueue`,
//      carves a card-aligned prefix <= `HELIX_ARRAY_SLICE_THRESHOLD` elements,
//      re-pushes the remainder, and scans the bounded prefix.
//   3. Flushes all thread-local queues & liveBytes caches strictly BEFORE
//      returning (and before `oldMarkAssistInFlight--`).
bool helix_assistOldMarkOneUnit(HelixHeap *heap) {
    if (heap == NULL) {
        return false;
    }
    uint32_t spanId = 0U;
    if (heap->oldSpanRing != NULL &&
        HelixSpanRingPool_TryPopOne(heap->oldSpanRing, &spanId)) {
        HelixLocalStack stack;
        HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
        HelixLocalStack youngStack;
        HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
        HelixLocalStack weakStack;
        HelixLocalStack_Init(&weakStack, &heap->oldWeakRefQueue);
        HelixSpanLocal spans;
        HelixSpanLocal_Init(&spans, heap->oldSpanRing);
        HelixLiveBytesCache liveCache;
        HelixLiveBytesCache_Init(&liveCache);
        HelixCrdtCache crdtCache = {.lastCard = SIZE_MAX,
                                    .reg0 = UINT32_MAX,
                                    .reg1 = UINT32_MAX,
                                    .overflowed = false,
                                    .localOverflows = 0ULL};
        uint64_t objs = 0ULL;
        uint64_t bytes = 0ULL;
        sweepOldSpan(heap, spanId, &stack, &youngStack, &weakStack, &spans,
                     &crdtCache, &liveCache, /*recordCRDT=*/true,
                     /*allowObjectTracer=*/false, /*pinConservative=*/false,
                     /*isConcurrent=*/true, /*isParallel=*/false,
                     /*sliceLargeArrays=*/true, &objs, &bytes);
        HelixLiveBytesCache_Flush(heap, &liveCache);
        helixCrdtCacheFlush(heap, &crdtCache);
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixLocalStack_Flush(&weakStack);
        HelixSpanLocal_Flush(&spans);
        return true;
    }

    HelixArraySlice aSlice;
    if (HelixArraySliceQueue_Pop(&heap->oldMarkArraySliceQueue, &aSlice)) {
        if ((aSlice.endIdx - aSlice.startIdx) > HELIX_ARRAY_SLICE_THRESHOLD) {
            uint64_t target64 = (uint64_t)aSlice.startIdx +
                                (uint64_t)HELIX_ARRAY_SLICE_THRESHOLD;
            uint64_t aligned64 =
                target64 & ~((uint64_t)HELIX_CARD_REF_ELEMS - 1ULL);
            if (aligned64 <= (uint64_t)aSlice.startIdx) {
                aligned64 = ((uint64_t)aSlice.startIdx +
                             (uint64_t)HELIX_CARD_REF_ELEMS - 1ULL) &
                            ~((uint64_t)HELIX_CARD_REF_ELEMS - 1ULL);
            }
            if (aligned64 > (uint64_t)aSlice.startIdx &&
                aligned64 < (uint64_t)aSlice.endIdx) {
                HelixArraySlice right = aSlice;
                right.startIdx = (uint32_t)aligned64;
                HelixArraySliceQueue_Push(&heap->oldMarkArraySliceQueue, right);
                aSlice.endIdx = (uint32_t)aligned64;
            }
        }
        HelixLocalStack stack;
        HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
        HelixLocalStack youngStack;
        HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
        HelixLocalStack weakStack;
        HelixLocalStack_Init(&weakStack, &heap->oldWeakRefQueue);
        HelixSpanLocal spans;
        HelixSpanLocal_Init(&spans, heap->oldSpanRing);
        HelixLiveBytesCache liveCache;
        HelixLiveBytesCache_Init(&liveCache);
        HelixCrdtCache crdtCache = {.lastCard = SIZE_MAX,
                                    .reg0 = UINT32_MAX,
                                    .reg1 = UINT32_MAX,
                                    .overflowed = false,
                                    .localOverflows = 0ULL};
        bool sliceCrdt = ((aSlice.flags & HELIX_ARRAY_SLICE_FLAG_CRDT) != 0U);
        oldMarkVisitArrayRange(
            heap, (ArrayHeader *)aSlice.array, (size_t)aSlice.startIdx,
            (size_t)aSlice.endIdx, &stack, &youngStack, &weakStack, &spans,
            &liveCache, &crdtCache, NULL, sliceCrdt, aSlice.srcRegion,
            /*isConcurrent=*/true, /*isParallel=*/false);
        HelixLiveBytesCache_Flush(heap, &liveCache);
        helixCrdtCacheFlush(heap, &crdtCache);
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixLocalStack_Flush(&weakStack);
        HelixSpanLocal_Flush(&spans);
        return true;
    }

    return false;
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
    if (st == NULL || st->trace == NULL || st->specialEntries == NULL) {
        return;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    HelixLocalStack stack;
    HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
    HelixLocalStack youngStack;
    HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
    HelixSpanLocal spans;
    HelixSpanLocal_Init(&spans, heap->oldSpanRing);
    HelixLiveBytesCache liveCache;
    HelixLiveBytesCache_Init(&liveCache);
    OldMarkRootCtx rootCtx = {&stack, &youngStack, &spans, &liveCache};

    HelixSpecialEntry *specialEntries = st->specialEntries;
    uint64_t localWorkUnits = 0ULL;
    uint64_t localBytesScanned = 0ULL;
    uint64_t localVtSkipped = 0ULL;
    const size_t batch = 64U;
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
        HelixPrefetchHandlesFn *const slotPrefetch =
            atomic_load_explicit(&heap->slotPrefetcher, memory_order_acquire);
        if (slotPrefetch != NULL) {
            // Two-stage MLP batch prefetch for 20k+ dormant VTs:
            // - Stage 1 issues non-faulting hardware prefetches for owner
            //   headers, alloc/live bitmaps, and `oldMarkScannedHandle`.
            // - Stage 2 validates `obj` liveness and `fields[0] == cached`
            //   BEFORE calling `slotPrefetch` (which dereferences `stacks->top`
            //   and `stacks->slot`).
            // PITFALL: Never dereference `e->oldMarkScannedHandle` blindly!
            // A VT resumed between Init-Old-Mark and Final-Mark clears
            // `obj->fields[0] = NULL` and may unmap its `Coroutine` mapping,
            // leaving `e->oldMarkScannedHandle` dangling until Final-Mark
            // prunes it. Only `curHandle == e->oldMarkScannedHandle` on a live
            // unforwarded owner proves the mapping is still suspended & valid.
            void *slotHandles[64];
            size_t slotHandleCount = 0U;
            for (size_t i = start; i < end; i++) {
                HelixSpecialEntry *e = &specialEntries[i];
                Object *p = e->obj;
                if (p != NULL && HelixHeap_ContainsPtr(heap, p)) {
                    HelixSwar_PrefetchReadL1(p);
                    size_t g = HelixHeap_GranuleIndex(heap, (uintptr_t)p);
                    HelixSwar_PrefetchReadL1(&heap->allocBitmap.words[g >> 6]);
                    HelixSwar_PrefetchReadL1(&heap->liveBitmap.words[g >> 6]);
                }
                if (e->oldMarkScannedHandle != NULL) {
                    HelixSwar_PrefetchReadL1(e->oldMarkScannedHandle);
                }
            }
            for (size_t i = start; i < end && slotHandleCount < 64U; i++) {
                HelixSpecialEntry *e = &specialEntries[i];
                void *cached = e->oldMarkScannedHandle;
                Object *p = e->obj;
                if (cached == NULL || p == NULL ||
                    !HelixHeap_ContainsPtr(heap, p) ||
                    (((uintptr_t)p & ~HELIX_ALLOC_ALIGNMENT_MASK) != 0U)) {
                    continue;
                }
                uint32_t rI = HelixHeap_RegionIndex(heap, (uintptr_t)p);
                if (rI >= committed ||
                    HelixRegion_IsInactiveState(
                        (HelixRegionState)atomic_load_explicit(
                            &heap->regions[rI].state, memory_order_relaxed))) {
                    continue;
                }
                if (!HelixBitmap_Test(
                        &heap->allocBitmap,
                        HelixHeap_GranuleIndex(heap, (uintptr_t)p)) ||
                    !HelixCollector_IsObjectLiveAfterOldMark(heap, p)) {
                    continue;
                }
                uintptr_t ph = HelixObject_LoadHeaderAcquire(p);
                if (UNLIKELY(ph == 0U || HelixObject_IsForwardedWord(ph))) {
                    continue;
                }
                void *curH = (void *)atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&p->fields[0], memory_order_acquire);
                if (LIKELY(curH == cached)) {
                    slotHandles[slotHandleCount++] = curH;
                }
            }
            if (slotHandleCount > 0U) {
                slotPrefetch(slotHandles, slotHandleCount);
            }
        }
        for (size_t i = start; i < end; i++) {
            if (slotPrefetch == NULL) {
                if (i + 12U < end) {
                    Object *p12 = specialEntries[i + 12U].obj;
                    if (p12 != NULL && HelixHeap_ContainsPtr(heap, p12)) {
                        HelixSwar_PrefetchReadL1(p12);
                        size_t g12 =
                            HelixHeap_GranuleIndex(heap, (uintptr_t)p12);
                        HelixSwar_PrefetchReadL1(
                            &heap->allocBitmap.words[g12 >> 6]);
                        HelixSwar_PrefetchReadL1(
                            &heap->liveBitmap.words[g12 >> 6]);
                    }
                }
                if (i + 4U < end) {
                    HelixSpecialEntry *e4 = &specialEntries[i + 4U];
                    if (e4->oldMarkScannedHandle != NULL) {
                        HelixSwar_PrefetchReadL1(e4->oldMarkScannedHandle);
                    }
                }
            }
            HelixSpecialEntry *entry = &specialEntries[i];
            Object *obj = entry->obj;
            if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj) ||
                (((uintptr_t)obj & ~HELIX_ALLOC_ALIGNMENT_MASK) != 0U)) {
                continue;
            }
            uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            if (rIdx >= committed) {
                continue;
            }
            HelixRegionState regSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[rIdx].state, memory_order_relaxed);
            if (HelixRegion_IsInactiveState(regSt)) {
                continue;
            }
            // All registered specialObjects publish their allocBitmap bit on
            // registration/evacuation (matching HelixStwRoots.c), avoiding an
            // out-of-line FindObjectContainingSTW slice walk per VT.
            if (!HelixBitmap_Test(
                    &heap->allocBitmap,
                    HelixHeap_GranuleIndex(heap, (uintptr_t)obj))) {
                continue;
            }
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, obj)) {
                continue;
            }
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
                continue;
            }
            // Zero-RTTI fast path for dormant one-shot virtual threads whose
            // t=0 SATB root snapshot was already captured in Init-Old-Mark STW:
            // `oldMarkScannedHandle` is only populated for verified cacheable
            // ObjectTracer owners and cleared on resume, dedup, or fork.
            void *cachedOldScanned = entry->oldMarkScannedHandle;
            if (cachedOldScanned != NULL) {
                void *curHandle = (void *)atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&obj->fields[0],
                    memory_order_acquire);
                if (LIKELY(curHandle == cachedOldScanned)) {
                    st->trace((void **)obj->fields, helix_noopScanRange, NULL);
                    localVtSkipped++;
                    continue;
                }
                if (curHandle == NULL) {
                    continue;
                }
            }
            Rtti *rtti = HelixObject_RttiFromHeader(h);
            if (Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
                if (helixIsCacheableObjectTracerOwner(rtti)) {
                    void *curHandle = (void *)atomic_load_explicit(
                        (_Atomic(uintptr_t) *)&obj->fields[0],
                        memory_order_acquire);
                    if (curHandle == NULL) {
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
                    if (sctx.scannedAnyRange) {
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
    HelixLiveBytesCache_Flush(heap, &liveCache);
    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixSpanLocal_Flush(&spans);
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
    // once on the coordinator before waking parallel STW VT-tracing helpers,
    // and flush any thread-local mutator special-object staging buffers.
    (void)stackGuardPages();
    HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);

    // Fixpoint loop handles suspended virtual threads referencing other
    // suspended virtual threads.
    bool progress = true;
    bool firstPass = true;
    uint64_t firstPassSkipped = 0ULL;
    while (progress) {
        progress = false;
        HelixHeap_DrainPendingSpecialChunks(heap);
        helix_mutex_lock(&heap->specialObjectsLock);
        HelixSpecialEntry *specialEntries = heap->specialObjects;
        size_t count = heap->specialObjectCount;
        helix_mutex_unlock(&heap->specialObjectsLock);
        if (count > 0U && specialEntries != NULL) {
            HelixStwTraceVtState st;
            st.trace = trace;
            st.specialEntries = specialEntries;
            st.specialCount = count;
            atomic_init(&st.specialCursor, 0U);
            atomic_init(&st.vtSkipped, 0ULL);
            size_t workUnits = (count + 127U) / 128U;
            atomic_store_explicit(&heap->stwRootScanState, (void *)&st,
                                  memory_order_release);
            HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_TRACE_VT_STACKS,
                                         workUnits, count >= 1024U);
            atomic_store_explicit(&heap->stwRootScanState, NULL,
                                  memory_order_release);
            if (firstPass) {
                firstPassSkipped =
                    atomic_load_explicit(&st.vtSkipped, memory_order_relaxed);
            }
        }
        firstPass = false;
        if (!HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) ||
            !HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) ||
            !HelixSpanRingPool_IsEmpty(heap->oldSpanRing) ||
            HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue) > 0U) {
            progress = true;
            size_t qOld = HelixWorkQueue_ChunkCount(&heap->oldMarkQueue);
            size_t qYoung = HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue);
            size_t qChunks = qOld + qYoung;
            size_t qSpans =
                HelixSpanRingPool_EstimateWorkUnits(heap->oldSpanRing);
            size_t qSlices =
                HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue);
            bool qHas32 =
                (qChunks >= 2U) ||
                (qOld == 1U &&
                 HelixWorkQueue_CountAtLeast(&heap->oldMarkQueue, 32U)) ||
                (qYoung == 1U &&
                 HelixWorkQueue_CountAtLeast(&heap->oldMarkYoungQueue, 32U));
            size_t vtMarkUnits = HelixPolicy_ComputeStwMarkWorkUnits(
                qChunks, qHas32, qSpans, qSlices);
            if (vtMarkUnits > 1U &&
                atomic_load_explicit(&heap->totalWorkerCount,
                                     memory_order_acquire) > 0) {
                bool prevAllowTracer = heap->stwFinalMarkAllowTracer;
                bool prevRecordCrdt = heap->stwFinalMarkRecordCrdt;
                heap->stwFinalMarkAllowTracer = true;
                heap->stwFinalMarkRecordCrdt = recordCRDT;
                atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                                      memory_order_release);
                HelixChunkDequePool_ResetMetadata(heap->oldMarkDeque);
                HelixSpanRingPool_ResetDomains(heap->oldSpanRing);
                HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_FINAL_MARK,
                                             vtMarkUnits, vtMarkUnits >= 4U);
                heap->stwFinalMarkAllowTracer = prevAllowTracer;
                heap->stwFinalMarkRecordCrdt = prevRecordCrdt;
            } else {
                helix_workerOldMark(heap, HELIX_WORKER_ID_FALLBACK, recordCRDT,
                                    /*allowObjectTracer=*/true,
                                    /*pinConservative=*/false,
                                    /*isConcurrent=*/false,
                                    /*isParallel=*/false);
            }
        }
    }
    atomic_store_explicit(&heap->lastOldFinalMarkVtSkipped, firstPassSkipped,
                          memory_order_release);
}

// Phase 3: Group-wise Remembered Set Build via CRDT
typedef struct BuildRSetCardCtx {
    size_t cardIdx;
    uint32_t srcRegion;
    uint32_t hitGroupMask;
    uint32_t allGroupsMask;
} BuildRSetCardCtx;

static void buildRSetOverflowSlotVisitor(HelixHeap *heap, void *slot,
                                         bool isWide, Object *owner,
                                         void *rawCtx) {
    (void)owner;
    BuildRSetCardCtx *ctx = (BuildRSetCardCtx *)rawCtx;
    if (UNLIKELY((ctx->hitGroupMask & ctx->allGroupsMask) ==
                 ctx->allGroupsMask)) {
        return;
    }
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    // Phase 3 runs strictly before Phase 4 (`HELIX_CSET_OLD` is empty), and
    // Phase 2 excludes/clears every `groupId >= 0` region from all active
    // copy/promotion pools. Therefore no `groupId >= 0` target can be
    // forwarded here and no co-running Young CSet forwarding can land in a
    // `groupId >= 0` region; indexing `regions[dstRegion].groupId` directly
    // avoids both an unnecessary DRAM header read and racing with concurrent
    // mutator `Object_SetRtti` on freshly allocated Young objects.
    uint32_t dstRegion = HelixHeap_RegionIndex(heap, val);
    if (dstRegion == ctx->srcRegion ||
        dstRegion >= HelixHeap_CommittedRegions(heap))
        return;
#ifdef GC_ASSERTIONS
    assert(atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[dstRegion],
                                memory_order_acquire) != HELIX_CSET_OLD);
#endif
    int8_t dstGroup = atomic_load_explicit(&heap->regions[dstRegion].groupId,
                                           memory_order_acquire);
    if (dstGroup >= 0 && (uint32_t)dstGroup < HELIX_MAX_GROUPS) {
        // Record intra-group cross-region edges too (dstGroup == srcGroup):
        // if srcRegion is skipped at Init-Group-g due to stack/permanent
        // pinning while dstRegion is evacuated, Phase 4.3 must still update
        // references from srcRegion into dstRegion. Evacuated regions in
        // csetTable == HELIX_CSET_OLD are skipped in O(1) by
        // helix_workerOldUpdateRefs.
        ctx->hitGroupMask |= (1U << (uint32_t)dstGroup);
    }
}

// Prune dead pre-TAMS object-start bits from `allocBitmap` on already
// materialized (`HELIX_BM_FULL`) non-Humongous regions once `liveBitmap` is
// authoritative (immediately after Final-Mark STW while `youngGcBlocked` is
// still true, and inside Full STW). Because subsequent Young GCs skip dead
// pre-TAMS Old objects (`liveBitmap == 0`) without updating their outgoing
// Young slots or retaining their dirty cards, clearing their `allocBitmap`
// bits prevents conservative stack / pooled-coroutine / Zone / BlobArray
// scans and co-running Phase 1 Young card scans from ever visiting or
// resurrecting dead corpses with dangling slots.
_Static_assert(
    (((size_t)1U << HELIX_MICRO_REGION_SHIFT) / HELIX_ALLOC_ALIGNMENT) %
            (8U * 64U) ==
        0U,
    "Every region must span an exact multiple of 8x64-bit SIMD bitmap words");

static size_t pruneDeadPreTamsAllocBitmap(HelixHeap *heap, HelixRegion *r,
                                          uint32_t rIdx, bool isStwExclusive) {
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    uintptr_t limit = tams < top ? tams : top;
    if (limit <= base) {
        return 0U;
    }
    size_t scannedBytes = 0U;
    // Materialize any pre-TAMS `ANCHORS_ONLY` Young/Survivor region
    // (`limit > base`, whose TLABs were retired at Init-Old-Mark STW) before
    // pruning so future co-running Phase 1 / PrecClear Young card scans use the
    // pruned `HELIX_BM_FULL` `allocBitmap` instead of linearly walking intact
    // headers of dead pre-TAMS corpses.
    if (UNLIKELY(atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                 HELIX_BM_FULL)) {
        HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
        scannedBytes += (size_t)(limit - base);
    }
    size_t gStart = HelixHeap_GranuleIndex(heap, base);
    size_t gEnd = HelixHeap_GranuleIndex(heap, limit);
    size_t wStart = gStart >> 6;
    size_t wFullEnd = gEnd >> 6;
    size_t w = wStart;
    if (isStwExclusive) {
        for (; w + 8U <= wFullEnd; w += 8U) {
            (void)HelixSimd_IntersectBitmap8STW(&heap->allocBitmap.words[w],
                                                &heap->liveBitmap.words[w]);
        }
    } else {
        for (; w + 8U <= wFullEnd; w += 8U) {
            uint32_t deadMask = HelixSimd_DeadAllocMask8(
                &heap->allocBitmap.words[w], &heap->liveBitmap.words[w]);
            while (deadMask != 0U) {
                unsigned k = HelixSwar_Ctz32(deadMask);
                deadMask = HelixSwar_ClearLowestBit32(deadMask);
                uint64_t l = atomic_load_explicit(
                    &heap->liveBitmap.words[w + k], memory_order_relaxed);
                atomic_fetch_and_explicit(&heap->allocBitmap.words[w + k], l,
                                          memory_order_release);
            }
        }
    }
    for (; w < wFullEnd; w++) {
        uint64_t a = atomic_load_explicit(&heap->allocBitmap.words[w],
                                          memory_order_relaxed);
        if (a == 0ULL) {
            continue;
        }
        uint64_t l = atomic_load_explicit(&heap->liveBitmap.words[w],
                                          memory_order_relaxed);
        if ((a & ~l) != 0ULL) {
            if (isStwExclusive) {
                atomic_store_explicit(&heap->allocBitmap.words[w], a & l,
                                      memory_order_relaxed);
            } else {
                atomic_fetch_and_explicit(&heap->allocBitmap.words[w], l,
                                          memory_order_release);
            }
        }
    }
    size_t wordsTouched = wFullEnd - wStart;
    if ((gEnd & 63U) != 0U) {
        size_t wTail = wFullEnd;
        uint64_t postMask = ~0ULL << (gEnd & 63U);
        uint64_t a = atomic_load_explicit(&heap->allocBitmap.words[wTail],
                                          memory_order_relaxed);
        uint64_t l = atomic_load_explicit(&heap->liveBitmap.words[wTail],
                                          memory_order_relaxed);
        uint64_t keepMask = l | postMask;
        if ((a & ~keepMask) != 0ULL) {
            if (isStwExclusive) {
                atomic_store_explicit(&heap->allocBitmap.words[wTail],
                                      a & keepMask, memory_order_relaxed);
            } else {
                atomic_fetch_and_explicit(&heap->allocBitmap.words[wTail],
                                          keepMask, memory_order_release);
            }
        }
        wordsTouched++;
    }
    return scannedBytes + wordsTouched * 2U * sizeof(uint64_t);
}

// Parallel post-Final-Mark pre-TAMS `allocBitmap` dead-bit pruning + sequential
// liveBytes accounting for pointer-free `LEAF` regions (`OLD_LEAF` in
// concurrent Old GC, plus `YOUNG` / `YOUNG_SURVIVOR` `LEAF` regions in Full
// STW) that received zero-deref marks (`HELIX_REGION_FLAG_LEAF_HIT`).
void helix_workerOldAccountLeafBytes(HelixHeap *heap, int workerId) {
    const uint32_t committed = (uint32_t)heap->taskLimit;
    uint64_t localRegions = 0ULL;
    uint64_t localBytes = 0ULL;

    bool isConcurrentPhase =
        (atomic_load_explicit(&heap->phase, memory_order_relaxed) !=
         HELIX_PHASE_FULL_STW);
    for (;;) {
        if (isConcurrentPhase) {
            HelixSynchronizer_YieldIfStopPending();
        }
        size_t rIdx = atomic_fetch_add_explicit(&heap->taskCursor, 1U,
                                                memory_order_relaxed);
        if (rIdx >= (size_t)committed) {
            break;
        }
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_acquire);
        bool countedRegion = false;
        if (st == HELIX_REGION_OLD || st == HELIX_REGION_YOUNG ||
            st == HELIX_REGION_YOUNG_SURVIVOR) {
            size_t prunedBytes = pruneDeadPreTamsAllocBitmap(
                heap, r, (uint32_t)rIdx, !isConcurrentPhase);
            if (prunedBytes > 0U) {
                localBytes += (uint64_t)prunedBytes;
                localRegions++;
                countedRegion = true;
            }
        }
        bool canHaveLeafHit =
            (st == HELIX_REGION_OLD) ||
            (!isConcurrentPhase &&
             (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR));
        if (!canHaveLeafHit ||
            !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF_HIT)) {
            continue;
        }
        HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_LEAF_HIT);
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, (uint32_t)rIdx);
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
        uintptr_t limit = tams < top ? tams : top;
        if (limit <= base) {
            continue;
        }
        size_t gCur = HelixHeap_GranuleIndex(heap, base);
        size_t gEnd = HelixHeap_GranuleIndex(heap, limit);
        size_t found = 0U;
        size_t sumLive = 0U;
        // 8-slot software prefetch ring hides sequential header-size DRAM
        // reads.
        Object *pfRing[8];
        size_t pfHead = 0U;
        size_t pfCount = 0U;
        while (pfCount < 8U &&
               HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gEnd, &found)) {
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
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (LIKELY(h != 0U && !HelixObject_IsForwardedWord(h))) {
                sumLive += HelixObject_SizeFromHeader(obj, h);
            }
        }
        // Idempotent store of exact liveBytes across `[base, min(tams, top))`:
        // eliminates any risk of double-counting.
        atomic_store_explicit(&r->liveBytes, sumLive, memory_order_release);
        localBytes += (uint64_t)sumLive;
        if (!countedRegion) {
            localRegions++;
        }
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions, localBytes,
                                  0ULL);
}

static inline INLINE void
recordBuildRSetWordBit(uint64_t pendingBits[HELIX_MAX_GROUPS],
                       uint32_t *ioHitGroupsMask, uint32_t groupIdx,
                       uint64_t cardBit) {
    uint32_t gBit = 1U << groupIdx;
    if ((*ioHitGroupsMask & gBit) == 0U) {
        *ioHitGroupsMask |= gBit;
        pendingBits[groupIdx] = cardBit;
    } else {
        pendingBits[groupIdx] |= cardBit;
    }
}

static inline void processBuildRSetCardIntoWord(
    HelixHeap *heap, size_t c, uint32_t srcRegion, uint32_t committed,
    uintptr_t scanLimit, uint32_t entry, uint32_t allGroupsMask,
    uint64_t pendingBits[HELIX_MAX_GROUPS], uint32_t *ioHitGroupsMask,
    uint64_t *ioCrdt12Cards, uint64_t *ioOverflowCards) {
    uint64_t cardBit = 1ULL << (c & 63U);
    if (entry != HELIX_CRDT_OVERFLOW) {
        (*ioCrdt12Cards)++;
        uint16_t lane0 = (uint16_t)(entry & 0xFFFFU);
        uint16_t lane1 = (uint16_t)(entry >> 16);
        if (lane0 != HELIX_CRDT_LANE_EMPTY) {
            uint32_t r0 = (uint32_t)(lane0 - 1U);
            if (r0 < committed && r0 != srcRegion) {
                int8_t g0 = atomic_load_explicit(&heap->regions[r0].groupId,
                                                 memory_order_acquire);
                if (g0 >= 0 && (uint32_t)g0 < HELIX_MAX_GROUPS) {
                    recordBuildRSetWordBit(pendingBits, ioHitGroupsMask,
                                           (uint32_t)g0, cardBit);
                }
            }
        }
        if (lane1 != HELIX_CRDT_LANE_EMPTY) {
            uint32_t r1 = (uint32_t)(lane1 - 1U);
            if (r1 < committed && r1 != srcRegion) {
                int8_t g1 = atomic_load_explicit(&heap->regions[r1].groupId,
                                                 memory_order_acquire);
                if (g1 >= 0 && (uint32_t)g1 < HELIX_MAX_GROUPS) {
                    recordBuildRSetWordBit(pendingBits, ioHitGroupsMask,
                                           (uint32_t)g1, cardBit);
                }
            }
        }
    } else {
        (*ioOverflowCards)++;
        BuildRSetCardCtx ctx = {c, srcRegion, 0U, allGroupsMask};
        scanCardPreciseSlots(heap, c, scanLimit, true,
                             HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                             buildRSetOverflowSlotVisitor, &ctx);
        uint32_t gm = ctx.hitGroupMask;
        while (gm != 0U) {
            unsigned g = HelixSwar_Ctz32(gm);
            gm = HelixSwar_ClearLowestBit32(gm);
            recordBuildRSetWordBit(pendingBits, ioHitGroupsMask, (uint32_t)g,
                                   cardBit);
        }
    }
}

static inline INLINE void
flushBuildRSetWord(HelixHeap *heap, size_t wordIdx,
                   uint64_t pendingBits[HELIX_MAX_GROUPS],
                   uint32_t hitGroupsMask) {
    while (hitGroupsMask != 0U) {
        unsigned g = HelixSwar_Ctz32(hitGroupsMask);
        hitGroupsMask = HelixSwar_ClearLowestBit32(hitGroupsMask);
        uint64_t addMask = pendingBits[g];
        HelixBitmap *bm = &heap->groupRSets[g];
        uint64_t cur =
            atomic_load_explicit(&bm->words[wordIdx], memory_order_relaxed);
        if ((cur & addMask) != addMask) {
            atomic_fetch_or_explicit(&bm->words[wordIdx], addMask,
                                     memory_order_acq_rel);
        }
    }
}

static NOINLINE void processBuildRSetCardRange(
    HelixHeap *heap, size_t cStart, size_t cEnd, uint32_t srcRegion,
    uint32_t committed, uintptr_t scanLimit, uint64_t *outCardsScanned,
    uint64_t *outCrdt12Cards, uint64_t *outOverflowCards) {
    if (cStart >= cEnd) {
        return;
    }
    *outCardsScanned += (uint64_t)(cEnd - cStart);
    uint32_t groupCount = heap->groupPlan.groupCount;
    if (groupCount == 0U) {
        return;
    }
    uint32_t allGroupsMask =
        (groupCount >= 32U) ? ~0U : ((1U << groupCount) - 1U);

    // Phase 3 CRDT is strictly read-only after Final-Mark STW: test 16 cards
    // (full 64B cache line = 8 KiB heap) per iteration in NEON/AVX2/SSE2 SIMD,
    // skipping clean lines in ~5 cycles and aggregating all hits inside each
    // 64-card bitmap word into a single atomic OR per group.
    size_t cur = cStart;
    while (cur < cEnd) {
        size_t wordIdx = cur >> 6;
        size_t wordEnd = (wordIdx + 1U) << 6;
        size_t subEnd = (wordEnd < cEnd) ? wordEnd : cEnd;
        uint64_t pendingBits[HELIX_MAX_GROUPS];
        uint32_t hitGroupsMask = 0U;
        size_t c = cur;
        for (; c + 16U <= subEnd; c += 16U) {
            uint32_t nzMask =
                HelixSimd_CrdtNonZeroMask16(&heap->crdt.entries[c]);
            while (nzMask != 0U) {
                unsigned lane = HelixSwar_Ctz32(nzMask);
                nzMask = HelixSwar_ClearLowestBit32(nzMask);
                uint32_t entry =
                    HelixCRDT_LoadRelaxed(&heap->crdt, c + (size_t)lane);
                processBuildRSetCardIntoWord(
                    heap, c + (size_t)lane, srcRegion, committed, scanLimit,
                    entry, allGroupsMask, pendingBits, &hitGroupsMask,
                    outCrdt12Cards, outOverflowCards);
            }
        }
        for (; c < subEnd; c++) {
            uint32_t entry = HelixCRDT_LoadRelaxed(&heap->crdt, c);
            if (entry != 0U) {
                processBuildRSetCardIntoWord(heap, c, srcRegion, committed,
                                             scanLimit, entry, allGroupsMask,
                                             pendingBits, &hitGroupsMask,
                                             outCrdt12Cards, outOverflowCards);
            }
        }
        if (hitGroupsMask != 0U) {
            flushBuildRSetWord(heap, wordIdx, pendingBits, hitGroupsMask);
        }
        cur = subEnd;
    }
}

static inline void
processBuildRSetQuantum(HelixHeap *heap, uint32_t q,
                        uint32_t cardsPerRegionShift, size_t totalCards,
                        uint32_t committed, uint64_t *outCardsScanned,
                        uint64_t *outCrdt12Cards, uint64_t *outOverflowCards) {
    _Static_assert(
        HELIX_CARD_FINE_BATCH == 64U,
        "ForkJoin BuildRSet quanta assume 64-card Fine Gear batches");
    size_t cStart = ((size_t)q) << 6;
    if (cStart >= totalCards) {
        return;
    }
    uint32_t srcRegion = (uint32_t)(cStart >> cardsPerRegionShift);
    if (UNLIKELY(srcRegion >= committed)) {
        return;
    }
    HelixRegion *sr = &heap->regions[srcRegion];
    HelixRegionState srcSt = (HelixRegionState)atomic_load_explicit(
        &sr->state, memory_order_acquire);
    uintptr_t regionBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, srcRegion);
    uintptr_t scanLimit = atomic_load_explicit(&sr->tams, memory_order_acquire);
    // Guard BEFORE CRDT reads (matching cursor path) so concurrent Young GC
    // reclamation, LEAF regions, or empty-TAMS regions are never read.
    if (HelixRegion_IsInactiveState(srcSt) || srcSt == HELIX_REGION_YOUNG ||
        srcSt == HELIX_REGION_YOUNG_SURVIVOR ||
        HelixRegion_HasFlag(sr, HELIX_REGION_FLAG_LEAF) ||
        scanLimit <= regionBase) {
        return;
    }
    size_t regionBaseCard = (size_t)srcRegion << cardsPerRegionShift;
    size_t regionEndCard = regionBaseCard + ((size_t)1U << cardsPerRegionShift);
    size_t activeEnd = regionEndCard < totalCards ? regionEndCard : totalCards;
    if (srcSt != HELIX_REGION_HUMONGOUS_START &&
        srcSt != HELIX_REGION_HUMONGOUS_CONT) {
        uintptr_t rTop = atomic_load_explicit(&sr->top, memory_order_acquire);
        size_t usedBytes =
            (rTop > regionBase) ? (size_t)(rTop - regionBase) : 0U;
        size_t usedCards =
            (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
        size_t topCard = regionBaseCard + usedCards;
        if (topCard < activeEnd) {
            activeEnd = topCard;
        }
    }
    size_t cEnd = cStart + HELIX_CARD_FINE_BATCH;
    if (cEnd > activeEnd) {
        cEnd = activeEnd;
    }
    processBuildRSetCardRange(heap, cStart, cEnd, srcRegion, committed,
                              scanLimit, outCardsScanned, outCrdt12Cards,
                              outOverflowCards);
}

void helix_workerOldBuildRSet(HelixHeap *heap, int workerId) {
    const size_t totalCards = heap->taskLimit;
    const uint32_t cardsPerRegionShift = heap->regionShift - HELIX_CARD_SHIFT;
    const size_t cardsPerRegion = (size_t)1U << cardsPerRegionShift;
    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    const bool useForkJoin =
        (HelixFj_SlotIndex(workerId) >= 0 &&
         cardsPerRegion >= HELIX_CARD_FINE_BATCH &&
         atomic_load_explicit(&heap->taskHasHelpers, memory_order_acquire));
    const uint8_t fjDomain =
        useForkJoin ? HelixFj_RegisterWorkerDomain(&heap->fjPool, workerId)
                    : 0U;
    const bool hasOverflow = atomic_load_explicit(&heap->crdtOverflowCards,
                                                  memory_order_relaxed) > 0ULL;
    bool firstClaim = true;
    uint64_t localCardsScanned = 0ULL;
    uint64_t localCrdt12Cards = 0ULL;
    uint64_t localOverflowCards = 0ULL;
    uint64_t localCasRetries = 0ULL;

    // Two-Gear + Dynamic Busy-Region ForkJoin (`scannableRegionBitmap &
    // ~youngRegionBitmap` 1-cycle Fast Gear 1 + L1-private 64-card quantum
    // progression + lock-free `HelixFj_TryStealHalf` bisection of dense
    // Old / Humongous regions across idle sibling cores).
    for (;;) {
        HelixSynchronizer_YieldIfStopPending();
        uint32_t qUnit = 0U;
        if (useForkJoin && HelixFj_ClaimOwn(&heap->fjPool, workerId, &qUnit)) {
            processBuildRSetQuantum(heap, qUnit, cardsPerRegionShift,
                                    totalCards, committed, &localCardsScanned,
                                    &localCrdt12Cards, &localOverflowCards);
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

        // Guard BEFORE CRDT reads so concurrent Young GC reclamation never
        // races with CRDT loads; skip Inactive / Young / OLD_LEAF / empty-TAMS
        // runs in 1 cycle using `scannableRegionBitmap & ~youngRegionBitmap`.
        if (HelixRegion_IsInactiveState(srcSt) || srcSt == HELIX_REGION_YOUNG ||
            srcSt == HELIX_REGION_YOUNG_SURVIVOR ||
            HelixRegion_HasFlag(sr, HELIX_REGION_FLAG_LEAF) ||
            scanLimit <= regionBase) {
            uint32_t nextR = helixFindNextScannableRegion(
                heap, srcRegion + 1U, committed, /*excludeYoung=*/true);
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
                    nst != HELIX_REGION_YOUNG_SURVIVOR &&
                    !HelixRegion_HasFlag(nr, HELIX_REGION_FLAG_LEAF) &&
                    nTams > nBase) {
                    break;
                }
                nextR = helixFindNextScannableRegion(heap, nextR + 1U,
                                                     committed, true);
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

        // Adaptive ForkJoin Claim: cap the coordinator's first claim (and any
        // first claim when CRDT overflow cards are present) to 64 cards while
        // helper threads wake from `cond_broadcast`, then scale up to 1/4 of a
        // region (max 256 cards when overflow-heavy, up to 1,024 cards on clean
        // >= 1 MiB regions) to match SIMD throughput while keeping 64-card
        // ForkJoin stealing responsive.
        size_t maxClaim = (size_t)256U;
        if (useForkJoin &&
            !(firstClaim &&
              (workerId == HELIX_WORKER_ID_COORDINATOR || hasOverflow))) {
            if (!hasOverflow && heap->regionSize >= ((size_t)1U << 20)) {
                maxClaim = (size_t)1024U;
            } else if (!hasOverflow &&
                       heap->regionSize >= ((size_t)512U << 10)) {
                maxClaim = (size_t)512U;
            }
            if (cardsPerRegion >= 4U * HELIX_CARD_FINE_BATCH &&
                maxClaim > (cardsPerRegion >> 2)) {
                maxClaim = cardsPerRegion >> 2;
            } else if (cardsPerRegion < 4U * HELIX_CARD_FINE_BATCH) {
                maxClaim = HELIX_CARD_FINE_BATCH;
            }
            if (maxClaim < HELIX_CARD_FINE_BATCH) {
                maxClaim = HELIX_CARD_FINE_BATCH;
            }
        } else {
            maxClaim = HELIX_CARD_FINE_BATCH;
        }
        size_t claimEnd = cur + maxClaim;
        if (claimEnd > activeEnd)
            claimEnd = activeEnd;
        size_t nextCursor = (claimEnd >= activeEnd) ? regionEndCard : claimEnd;
        if (!atomic_compare_exchange_weak_explicit(
                &heap->taskCursor, &cur, nextCursor, memory_order_relaxed,
                memory_order_relaxed)) {
            localCasRetries++;
            continue;
        }
        firstClaim = false;

        if (UNLIKELY(cardsPerRegion < HELIX_CARD_FINE_BATCH)) {
            // `claimEnd` was clamped to `activeEnd <= regionEndCard` above, so
            // `[cur, claimEnd)` lies strictly inside the single verified active
            // non-LEAF region `srcRegion` even on 16 KiB (32-card) regions.
            assert(cur < claimEnd && claimEnd <= activeEnd &&
                   (((claimEnd - 1U) >> cardsPerRegionShift) == srcRegion));
            processBuildRSetCardRange(heap, cur, claimEnd, srcRegion, committed,
                                      scanLimit, &localCardsScanned,
                                      &localCrdt12Cards, &localOverflowCards);
            continue;
        }

        assert((cur & 63U) == 0U);
        uint32_t qStart = (uint32_t)(cur >> 6);
        uint32_t qEnd =
            (uint32_t)((claimEnd + HELIX_CARD_FINE_BATCH - 1U) >> 6);
        if (useForkJoin && qEnd > qStart + 1U) {
            HelixFj_Publish(&heap->fjPool, workerId, qStart + 1U, qEnd);
            processBuildRSetQuantum(heap, qStart, cardsPerRegionShift,
                                    totalCards, committed, &localCardsScanned,
                                    &localCrdt12Cards, &localOverflowCards);
        } else {
            for (uint32_t q = qStart; q < qEnd; q++) {
                processBuildRSetQuantum(
                    heap, q, cardsPerRegionShift, totalCards, committed,
                    &localCardsScanned, &localCrdt12Cards, &localOverflowCards);
            }
        }
    }
    if (useForkJoin) {
        HelixFj_Clear(&heap->fjPool, workerId);
    }
    if (localCardsScanned > 0ULL) {
        atomic_fetch_add_explicit(&heap->lastOldCrdtActiveCards,
                                  localCardsScanned, memory_order_relaxed);
    }
    if (localCrdt12Cards > 0ULL) {
        atomic_fetch_add_explicit(&heap->lastOldCrdt12Cards, localCrdt12Cards,
                                  memory_order_relaxed);
    }
    if (localOverflowCards > 0ULL) {
        atomic_fetch_add_explicit(&heap->lastOldCrdtOverflowCards,
                                  localOverflowCards, memory_order_relaxed);
    }
    // Report overflow-weighted work consistently with `OLD_BUILD_RSET` thread
    // sizing so workers scanning expensive `HELIX_CRDT_OVERFLOW` cards
    // alongside siblings sweeping clean SIMD cards never emit false skew
    // alarms.
    uint64_t weightedWork =
        localCardsScanned +
        localOverflowCards * (uint64_t)(HELIX_CRDT_OVERFLOW_CARD_WEIGHT - 1U);
    HelixHeap_RecordWorkerMetrics(heap, workerId, weightedWork,
                                  weightedWork * (uint64_t)HELIX_CARD_SIZE,
                                  localCasRetries);
}

#endif // defined(SCALANATIVE_GC_HELIX)

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollectorInternal.h"
#include "HelixVerify.h"
#include "HelixStackWatermark.h"

// Per-worker thread-local PLABs for GC worker evacuation (per-age Young
// Survivor PLABs prevent age-0 <-> age-1+ eviction ping-pong).
_Static_assert(HELIX_MAX_PROMOTION_AGE == 8U,
               "Update workerYoungPlabs static initializer if "
               "HELIX_MAX_PROMOTION_AGE changes");
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixYoungPlabSet,
                       workerYoungPlabs,
                       {.byAge = {{0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0},
                                  {0, 0, 0, UINT32_MAX, 0}}});
#define workerYoungPlabs SN_THREAD_LOCAL(workerYoungPlabs)
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixAllocBuffer, workerOldPlab,
                       {0, 0, 0, UINT32_MAX, 0});
#define workerOldPlab SN_THREAD_LOCAL(workerOldPlab)
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixAllocBuffer,
                       workerOldLeafPlab, {0, 0, 0, UINT32_MAX, 0});
#define workerOldLeafPlab SN_THREAD_LOCAL(workerOldLeafPlab)

HELIX_INTERNAL HelixYoungPlabSet *helixWorkerYoungPlabs(void) {
    return &workerYoungPlabs;
}
HELIX_INTERNAL HelixAllocBuffer *helixWorkerOldPlab(void) {
    return &workerOldPlab;
}
HELIX_INTERNAL HelixAllocBuffer *helixWorkerOldLeafPlab(void) {
    return &workerOldLeafPlab;
}

void helix_resetWorkerPlabs(HelixHeap *heap) {
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        HelixHeap_RetirePlab(heap, &workerYoungPlabs.byAge[a]);
    }
    HelixHeap_RetirePlab(heap, &workerOldPlab);
    HelixHeap_RetirePlab(heap, &workerOldLeafPlab);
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

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static inline INLINE atomic_int_fast32_t *
helixCurrentEvacStripe(HelixHeap *heap, uint32_t evacDomain) {
    // Hash stack address onto one of 64 cache-line-isolated stripes per
    // evacuation domain (works identically for mutator threads, GC workers,
    // and STW with zero TLS, vDSO, or rwlock overhead per copied object).
    uintptr_t sp = (uintptr_t)&heap;
    size_t idx = (size_t)HelixHeap_SelectEvacStripe(sp);
    return &heap->evacCopierStripes[evacDomain][idx].count;
}
#endif

// Copying more than this takes so long that an aborting thread should not wait.
#define HELIX_COPY_HELD_STRIPE_MAX_BYTES 4096U

void HelixYoungEdgeQueue_EnterStripe(HelixHeap *heap, HelixYoungEdgeQueue *q) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_int_fast32_t *stripe =
        helixCurrentEvacStripe(heap, HELIX_EVAC_DOMAIN_YOUNG);
    atomic_fetch_add_explicit(stripe, 1, memory_order_seq_cst);
    if (UNLIKELY(
            atomic_load_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                                 memory_order_seq_cst) != HELIX_EVAC_NORMAL)) {
        atomic_fetch_sub_explicit(stripe, 1, memory_order_release);
        return;
    }
    q->heldStripe = stripe;
    q->heldLeft = HELIX_YOUNG_STRIPE_BATCH;
#else
    (void)heap;
    (void)q;
#endif
}

static inline INLINE void helixLeaveHeldStripe(YoungSlotCtx *youngCtx) {
    if (youngCtx != NULL && youngCtx->edges != NULL) {
        HelixYoungEdgeQueue_LeaveStripe(youngCtx->edges);
    }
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
        // TryInstallForwarding critical section: 3 instructions, or for a Young
        // GC worker a short batch of evacuations.
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            uint32_t spins = 0U;
            while (atomic_load_explicit(
                       &heap->evacCopierStripes[evacDomain][i].count,
                       memory_order_seq_cst) != 0) {
                if (++spins < 256U) {
                    Helix_CpuPause();
                } else {
                    Helix_MicroYield();
                }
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
    uint32_t abortSpins = 0U;
    while (atomic_load_explicit(&heap->evacAbortState[evacDomain],
                                memory_order_acquire) == HELIX_EVAC_ABORTING) {
        if (++abortSpins < 256U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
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

static Object *
evacuateObjectCore(HelixHeap *heap, Object *obj, HelixYoungPlabSet *youngPlabs,
                   HelixAllocBuffer *singleYoungPlab, HelixAllocBuffer *oldPlab,
                   HelixAllocBuffer *oldLeafPlab, YoungSlotCtx *youngCtx,
                   bool inOldPhase4EvacWorker, bool verifiedObjectStart,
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
    if (!verifiedObjectStart) {
        if (LIKELY(atomic_load_explicit(&srcRegion->bitmapState,
                                        memory_order_acquire) ==
                   HELIX_BM_FULL)) {
            if (!HelixBitmap_Test(&heap->allocBitmap, srcGranule)) {
                return obj;
            }
        } else if (atomic_load_explicit(&heap->hasRecycledRegions,
                                        memory_order_acquire)) {
            // Verify and cache ONLY the local TLAB slice (+8 KB lookahead) in
            // allocBitmap, keeping evacuation strictly O(live TLAB slices) even
            // on 8-128 MB regions instead of walking gigabytes of dead Young
            // objects.
            if (!HelixBitmap_Test(&heap->allocBitmap, srcGranule) &&
                !HelixHeap_VerifyAndMaterializeObjectStartInSlice(
                    heap, srcRegionId, obj)) {
                return obj;
            }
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
        helixLeaveHeldStripe(youngCtx);
        return handleEvacAbortReturn(heap, evacDomain, srcRegion, obj);
    }
    HelixObject_AssertLockWords(obj, origHeader);
    // Fast-path skip `pinBitmap` when `HELIX_REGION_FLAG_PIN_BITMAP_DIRTY` is
    // clear, avoiding demand-zero RSS faults and L2/L3 misses across unpinned
    // regions. Soundness:
    //   1. To-Space invariant: every Managed mutator reference to a CSet region
    //      either pre-existed Init-STW (so its region was cycle-pinned and
    //      excluded from `csetTable`) or was relocated to To-Space by the load
    //      barrier before any `scalanative_GC_helix_pin` call; newly allocated
    //      regions are never in `csetTable`.
    //   2. Pre-existing permanent pins were stamped with `PIN_BITMAP_DIRTY`
    //      before Init-STW (happens-before evacuation) and the flag is cleared
    //      only in `HelixHeap_ClearRegionMetadata` (`HelixHeap.c:3501`) after
    //      region reclaim.
    //   3. Defense-in-depth for any raw/synthetic concurrent CSet pin: both
    //      `scalanative_GC_helix_pin` and helix_propagateRacingPin below
    //      propagate the pin onto `copy` if forwarding raced with pinning.
    if (UNLIKELY(HelixRegion_HasFlag(srcRegion,
                                     HELIX_REGION_FLAG_PIN_BITMAP_DIRTY) &&
                 HelixBitmap_Test(&heap->pinBitmap, srcGranule))) {
        return obj;
    }

    Rtti *rtti = HelixObject_RttiFromHeader(origHeader);
    if (UNLIKELY(HelixObject_IsIntrinsicPinned(rtti))) {
        return obj;
    }

    size_t size = HelixObject_SizeFromHeader(obj, origHeader);
    const bool pointerFree = HelixObject_IsPointerFree(rtti);

    HelixRegionState targetState;
    uint8_t targetAge = 0;
    HelixAllocBuffer *chosenPlab = NULL;
    bool useLeafTarget = false;

    const bool canRouteLeaf =
        pointerFree && (oldLeafPlab != NULL || oldPlab == NULL) &&
        ((oldLeafPlab != NULL && oldLeafPlab->regionId != UINT32_MAX) ||
         atomic_load_explicit(&heap->activeOldLeafCopyPool.slots[0],
                              memory_order_relaxed) != UINT32_MAX ||
         HelixHeap_CommittedRegions(heap) < heap->maxRegions ||
         atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed) >
             HelixHeap_MinFreeReserveRegions(heap) + 4U);

    if (csetTag == HELIX_CSET_YOUNG) {
        uint8_t promoAge = atomic_load_explicit(&heap->tenuringThreshold,
                                                memory_order_relaxed);
        uint8_t srcAge =
            atomic_load_explicit(&srcRegion->age, memory_order_relaxed);
        uint8_t nextAge =
            UNLIKELY(srcAge > 0U &&
                     HelixRegion_HasFlagRelaxed(
                         srcRegion, HELIX_REGION_FLAG_UNCOMPACTED_SURV))
                ? 1U
                : (uint8_t)(srcAge + 1U);
        if (nextAge >= promoAge || (youngCtx != NULL && youngCtx->promote)) {
            targetState = HELIX_REGION_OLD;
            useLeafTarget = canRouteLeaf;
            chosenPlab = useLeafTarget ? oldLeafPlab : oldPlab;
        } else {
            targetState = HELIX_REGION_YOUNG_SURVIVOR;
            targetAge = nextAge;
            if (youngPlabs != NULL && targetAge < HELIX_MAX_PROMOTION_AGE) {
                chosenPlab = &youngPlabs->byAge[targetAge];
            } else if (youngPlabs != NULL) {
                chosenPlab = &youngPlabs->byAge[0];
            } else {
                chosenPlab = singleYoungPlab;
            }
        }
    } else {
        targetState = HELIX_REGION_OLD;
        useLeafTarget = canRouteLeaf;
        chosenPlab = useLeafTarget ? oldLeafPlab : oldPlab;
    }

    const HelixReserveMode copyReserveMode = (csetTag == HELIX_CSET_YOUNG)
                                                 ? HELIX_RESERVE_GC_YOUNG
                                                 : HELIX_RESERVE_GC_OLD;
    void *copyMem = NULL;
    if (UNLIKELY(size > (heap->regionSize >> 1) &&
                 HelixHeap_IsMediumSuperEligibleSize(heap, size))) {
        // Medium object `(regionSize/2, 2*regionSize]` evacuating out of a
        // 4x Logical Medium Super-Region: copy directly into the target
        // medium super-region pool (NULL `chosenPlab` so UndoCopy zeroes only
        // the unpublished header on CAS loss; never switches mutator state on
        // the Managed LVB path).
        targetState = HELIX_REGION_OLD;
        // Medium 4x Super-Regions are budgeted per-pool (`activeMediumLeafPool`
        // vs `activeMediumPool`) in `HelixOldEvac.c` and `HelixFullGC.c`; route
        // directly by `pointerFree` and fall back to non-leaf medium only if
        // the leaf pool cannot allocate.
        useLeafTarget = pointerFree;
        chosenPlab = NULL;
        copyMem = helix_allocMediumCopyMode(heap, size, useLeafTarget,
                                            copyReserveMode);
        if (UNLIKELY(copyMem == NULL && useLeafTarget)) {
            copyMem =
                helix_allocMediumCopyMode(heap, size, false, copyReserveMode);
        }
    } else {
        copyMem = helix_allocCopyMode(heap, chosenPlab, targetState, targetAge,
                                      size, copyReserveMode, useLeafTarget);
        if (copyMem == NULL && targetState == HELIX_REGION_YOUNG_SURVIVOR) {
            // Fallback: promote directly to Old (or OLD_LEAF) if survivor
            // allocation failed.
            atomic_store_explicit(&heap->youngFallbackPromoted, true,
                                  memory_order_relaxed);
            targetState = HELIX_REGION_OLD;
            useLeafTarget = canRouteLeaf;
            chosenPlab = useLeafTarget ? oldLeafPlab : oldPlab;
            copyMem = helix_allocCopyMode(heap, chosenPlab, targetState, 0,
                                          size, copyReserveMode, useLeafTarget);
        }
    }

    if (UNLIKELY(copyMem == NULL)) {
        // Extreme memory exhaustion during evacuation: quiesce all in-flight
        // forwarders in this domain before returning an un-forwarded pointer
        // so no sibling thread with a non-empty PLAB can later forward `obj`.
        helixLeaveHeldStripe(youngCtx);
        triggerEvacAbortQuiesce(heap, evacDomain);
        return handleEvacAbortReturn(heap, evacDomain, srcRegion, obj);
    }

    // Copies are laid out one after another: fetch the lines of the next ones.
    HelixSwar_PrefetchWriteL1((const uint8_t *)copyMem +
                              HELIX_COPY_PREFETCH_BYTES);
    Object *copy = (Object *)copyMem;
    HelixObject_StoreHeaderRelaxed(copy, origHeader);
    _Static_assert((HELIX_ALLOC_ALIGNMENT & 7U) == 0U,
                   "Helix object sizes must be multiples of 8 bytes");
#ifdef USES_SEPARATE_LOCKWORD
    _Static_assert(sizeof(ObjectHeader) >= sizeof(uintptr_t),
                   "ObjectHeader must be at least one pointer word");
    _Static_assert((sizeof(ObjectHeader) & (sizeof(uintptr_t) - 1U)) == 0U,
                   "ObjectHeader size must be a multiple of pointer word size");
    const size_t bodyOff = sizeof(ObjectHeader);
#else
    const size_t bodyOff = sizeof(uintptr_t);
#endif
    if (size > bodyOff) {
        if (UNLIKELY(size > HELIX_COPY_HELD_STRIPE_MAX_BYTES)) {
            helixLeaveHeldStripe(youngCtx);
        }
        if (LIKELY(size <= 64U && (size & (sizeof(uintptr_t) - 1U)) == 0U)) {
            // Strict-aliasing-safe inline word copy loop for small objects
            // (<= 64B, >90% of Scala objects) avoids memcpy PLT/branch
            // overhead while staying exact across both 32-bit (4B) and 64-bit
            // (8B) word sizes.
            for (size_t off = bodyOff; off < size; off += sizeof(uintptr_t)) {
                uintptr_t w;
                HELIX_SWAR_MEMCPY(&w, (const uint8_t *)obj + off, sizeof(w));
                HELIX_SWAR_MEMCPY((uint8_t *)copy + off, &w, sizeof(w));
            }
        } else {
            memcpy((uint8_t *)copy + bodyOff, (const uint8_t *)obj + bodyOff,
                   size - bodyOff);
        }
    }
#ifdef USES_SEPARATE_LOCKWORD
    // Pre-arm To-Space `copy->header.lockWord` with `HELIX_LOCKWORD_EVAC_SYNC`
    // (`0x7U`, distinct from From-Space seal `0x3U` while still matching
    // `(lw & 0x3U) == 0x3U`) strictly BEFORE `TryInstallForwarding` publishes
    // `copy`, zeroing any alignment padding inside `ObjectHeader`. Any thread
    // resolving `obj -> copy` during the brief post-CAS window spins on `0x7U`
    // until our single-linearization-point `exchange(&obj->header.lockWord,
    // 0x3U, SEQ_CST)` release-publishes the exact final lock state + 29-bit
    // identity hash into `copy->header.lockWord` (eliminating split-brain hash
    // installation and dual monitor acquisition under
    // `USES_SEPARATE_LOCKWORD`).
    memset((uint8_t *)copy + sizeof(uintptr_t), 0,
           sizeof(ObjectHeader) - sizeof(uintptr_t));
    __atomic_store_n(&copy->header.lockWord, HELIX_LOCKWORD_EVAC_SYNC,
                     __ATOMIC_RELAXED);
#endif
    // Note: `HelixObject_TryInstallForwarding` uses `memory_order_acq_rel` CAS
    // (and under MT is preceded by `seq_cst` `evacStripe` RMW), providing full
    // release publication for the copied body without a redundant `dmb ish`.

    // Stamp `HELIX_REGION_FLAG_HAS_FORWARDED` conservatively BEFORE
    // `TryInstallForwarding` so `(obj->header & 0x3) == 0x3 => HAS_FORWARDED`
    // holds at every CPU cycle with zero window (even across async fork()).
    HelixRegion_SetFlag(srcRegion, HELIX_REGION_FLAG_HAS_FORWARDED);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_int_fast32_t *evacStripe = helixCurrentEvacStripe(heap, evacDomain);
    const bool stripeHeld = evacDomain == HELIX_EVAC_DOMAIN_YOUNG &&
                            youngCtx != NULL && youngCtx->edges != NULL &&
                            youngCtx->edges->heldStripe != NULL;
#endif
    bool installed = false;
    bool aborted = false;
    for (;;) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (!stripeHeld) {
            atomic_fetch_add_explicit(evacStripe, 1, memory_order_seq_cst);
            if (UNLIKELY(atomic_load_explicit(&heap->evacAbortState[evacDomain],
                                              memory_order_seq_cst) !=
                         HELIX_EVAC_NORMAL)) {
                atomic_fetch_sub_explicit(evacStripe, 1, memory_order_release);
                aborted = true;
                break;
            }
        }
#endif
        if (HelixObject_TryInstallForwarding(obj, &origHeader, copy)) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
            if (!stripeHeld)
                atomic_fetch_sub_explicit(evacStripe, 1, memory_order_release);
#endif
            installed = true;
            break;
        }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (!stripeHeld)
            atomic_fetch_sub_explicit(evacStripe, 1, memory_order_release);
#endif
        if (HelixObject_IsForwardedWord(origHeader)) {
            break;
        }
        // A mutator concurrently installed an identity hash or updated
        // lockWord in bits 0..31 without forwarding `obj`; mirror the updated
        // header into `copy` and retry forwarding installation (`acq_rel` CAS
        // publishes the mirrored header cleanly).
        HelixObject_StoreHeaderRelaxed(copy, origHeader);
    }

    if (UNLIKELY(aborted)) {
        HelixHeap_UndoCopy(heap, chosenPlab, copyMem, size);
        return handleEvacAbortReturn(heap, evacDomain, srcRegion, obj);
    }

    if (installed) {
#ifdef USES_SEPARATE_LOCKWORD
        // Unique linearization point for separate-lockWord handoff: atomically
        // seal From-Space `obj->header.lockWord` to `HELIX_FORWARDING_TAG`
        // (`0x3U`, `seq_cst`) and release-publish the captured `finalLw` into
        // `copy->header.lockWord` (replacing `HELIX_LOCKWORD_EVAC_SYNC`).
        // Every lockWord CAS requires `(expected & 0x3U) != 0x3U`, so:
        //   - Any CAS ordered before this `exchange` on `obj` is included in
        //     `finalLw` and transferred atomically to `copy`;
        //   - No CAS on `obj` can succeed after this `exchange`;
        //   - No CAS/read on `copy` can observe or mutate `copy->lockWord`
        //     before this `release` store replaces `0x7U` with `finalLw`.
        uint32_t finalLw = __atomic_exchange_n(&obj->header.lockWord,
                                               (uint32_t)HELIX_FORWARDING_TAG,
                                               __ATOMIC_SEQ_CST);
        if (UNLIKELY((finalLw & (uint32_t)HELIX_FORWARDING_TAG) ==
                     (uint32_t)HELIX_FORWARDING_TAG)) {
            finalLw = 0U;
        }
        __atomic_store_n(&copy->header.lockWord, finalLw, __ATOMIC_RELEASE);
#endif
        // Won the evacuation race: publish copy in allocBitmap.
        size_t copyGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)copy);
        HelixBitmap_SetAtomic(&heap->allocBitmap, copyGranule);
        helix_propagateRacingPin(heap, srcRegion, srcGranule, copyGranule);

        if (csetTag == HELIX_CSET_YOUNG) {
            if (UNLIKELY(HelixRegion_HasFlag(srcRegion,
                                             HELIX_REGION_FLAG_RAW_PTR))) {
                // `obj` came from a dedicated `RAW_PTR` Young region where
                // dead `OLD`-target `BoxedPtr`s skipped `specialObjects` while
                // `!oldGcActive`. Now that `copy` survived Young GC, register
                // it if it targets any movable Young/Old region: GC workers
                // batch into `youngCtx->specialBatch` (flushed before any STW
                // yield/exit), while mutator LVB / Young assist paths use
                // lock-free `self->specialBuf` (drained at every STW / exit).
                HelixSpecialBatchBuf *batchBuf =
                    (youngCtx != NULL) ? youngCtx->specialBatch : NULL;
                bool useMutatorBuf =
                    (batchBuf == NULL &&
                     HelixMutatorThread_CanUseThreadLocalGcBuffers(
                         currentMutatorThread));
                HelixHeap_RegisterRawPtrOwnerIfMovableEx(
                    heap, copy, true, useMutatorBuf, true, batchBuf);
            }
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
                    bool oldGcActiveNow = atomic_load_explicit(
                        &heap->oldGcActive, memory_order_acquire);
                    // Step 2 (`markSlotCardDirectly = true` for OLD objects)
                    // unconditionally visits every precise slot of `copy`
                    // (pushed onto `youngWorkQueue` below) before Finish-Young
                    // STW completes and dirties ONLY cards that actually retain
                    // a Young/Survivor/YOUNG_EAGER pointer, avoiding a
                    // multi-million-card post-promotion scan storm on large
                    // heaps. Keep full-range marking strictly for:
                    //  - co-running Old GC (`oldDeltaCards` + Old Group RSet),
                    //  - Weak/Soft/Phantom references (referent skips Step 2),
                    //  - conservative raw-ptr owners (raw fields skip Step 2).
                    if (UNLIKELY(oldGcActiveNow ||
                                 Rtti_ReferenceKind(rtti) != 0 ||
                                 HelixObject_HasConservativeFields(rtti))) {
                        HelixBarrier_MarkCardsRange(heap, (uintptr_t)copy,
                                                    size);
                    }
                    // Co-running: notify concurrent Old marking about promoted
                    // object.
                    if (UNLIKELY(oldGcActiveNow &&
                                 atomic_load_explicit(&heap->oldMarkingActive,
                                                      memory_order_acquire))) {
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
            } else if (!pointerFree &&
                       UNLIKELY(atomic_load_explicit(&heap->oldMarkingActive,
                                                     memory_order_acquire)) &&
                       (uintptr_t)obj < atomic_load_explicit(
                                            &heap->regions[srcRegionId].tams,
                                            memory_order_acquire) &&
                       UNLIKELY(HelixObject_HasConservativeFields(rtti))) {
                // Co-running Old Phase 1 Mark: `obj` was pre-TAMS in Young
                // CSet and moved to post-TAMS Survivor `copy`. Because Young
                // evacuation Step 2 only scans precise slots (not raw Ptr
                // fields in `refFieldOffsets` section 2 or ObjectTracer hooks),
                // enqueue `copy` onto `oldMarkYoungQueue` so OldMark traces
                // its conservative fields even if a parent slot was already
                // self-healed to `copy` before OldMark visited it.
                if (youngCtx != NULL && youngCtx->oldMarkYoungStack != NULL) {
                    HelixLocalStack_Push(youngCtx->oldMarkYoungStack,
                                         (void *)copy);
                } else {
                    void *item = (void *)copy;
                    HelixWorkQueue_PushItems(&heap->oldMarkYoungQueue, &item,
                                             1);
                }
            }
            if (!pointerFree) {
                // Enqueue for single-phase young traversal & child reference
                // update (fast L1 local stack for GC workers, shared queue for
                // LVB). Tag bit 0 when evacuated from a verified-live source
                // (Humongous, mutator LVB, !oldReclaimedEver, or a tagged
                // Step-2 parent) so Step 2 preserves O(1) verified-start
                // evacuation along verified live graphs while keeping objects
                // reached from unverified Old/Pinned cards quarantined.
                void *yItem = verifiedObjectStart
                                  ? (void *)((uintptr_t)copy |
                                             HELIX_YOUNG_ITEM_VERIFIED_TAG)
                                  : (void *)copy;
                if (youngCtx != NULL && youngCtx->youngStack != NULL) {
                    HelixLocalStack_Push(youngCtx->youngStack, yItem);
                } else {
                    MutatorThread *self = currentMutatorThread;
                    // On large or multi-stripe contended heaps, batch small
                    // (<= 64 KiB) Managed mutator Young LVB copies in cold-tail
                    // `self->youngLvbBuf[32]` so full batches publish lock-free
                    // into `youngWorkQueue`'s 4 MPSC stripes with zero global
                    // `pushLock` contention. On small uncontended heaps
                    // (`< 512 MiB` and `< 4` stripes), or whenever `!Managed` /
                    // inside STW / `size > 64 KiB`, push directly onto
                    // `youngWorkQueue` so concurrent workers drain subgraphs
                    // immediately outside Finish-Young STW and non-Managed/STW
                    // paths never touch thread-local buffers.
                    bool useYoungLvbBatch =
                        HelixMutatorThread_CanUseThreadLocalGcBuffers(self) &&
                        size <= (64U * 1024U) &&
                        (heap->heapMaxBytes >= ((size_t)512U << 20) ||
                         atomic_load_explicit(
                             &heap->activeYoungPool.stripeCount,
                             memory_order_relaxed) >= 4U);
                    if (useYoungLvbBatch) {
                        if (UNLIKELY(self->youngLvbBuf.count >=
                                     HELIX_YOUNG_LVB_BUF_CAPACITY)) {
                            HelixBarrier_FlushMutatorYoungLvb(heap, self);
                        }
                        self->youngLvbBuf.items[self->youngLvbBuf.count++] =
                            yItem;
                        self->lvbPendingMask |= HELIX_MUTATOR_PENDING_YOUNG_LVB;
                        if (UNLIKELY(self->youngLvbBuf.count >=
                                     HELIX_YOUNG_LVB_BUF_CAPACITY)) {
                            HelixBarrier_FlushMutatorYoungLvb(heap, self);
                        }
                    } else {
                        HelixWorkQueue_PushItems(&heap->youngWorkQueue, &yItem,
                                                 1);
                    }
                }
                if (UNLIKELY(helix_shouldDeferReferenceKind(
                        heap, Rtti_ReferenceKind(rtti)))) {
                    // Step 2 (`visitObjectPreciseSlotsRangeWithHeader`,
                    // `HELIX_VISIT_YOUNG_CARD`) inspects `copy`'s referent
                    // exactly once and enqueues `copy` onto `youngWeakStack` /
                    // `youngWeakRefQueue` only if its referent actually targets
                    // Young CSet, YoungPinned, YOUNG_EAGER_LEAF, or active Old
                    // Group CSet (avoiding 2x duplicate enqueueing and null/Old
                    // noise that would prematurely abort single-STW
                    // micro-Young). Co-running Young + Old GC: if this
                    // surviving Reference was evacuated out of Young CSet
                    // before helix_workerOldMark visited it, register its
                    // To-Space copy in oldWeakRefQueue so Old WeakProc still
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
                if (UNLIKELY(atomic_load_explicit(&heap->oldGroupPhase43Started,
                                                  memory_order_acquire))) {
                    // Phase 4.3 / 4.3b late copy: outgoing Group-g and
                    // future-group slots are drained directly via `lateCtx`, so
                    // NEVER mutate `oldGroupCardSnapshot` during Phase 4.3
                    // (preserving single-writer pruning ownership). Mark active
                    // `cardTable` via `CAS(0 -> 2)` so copied Old->Young edges
                    // remain visible without poisoning `oldDeltaCards`.
                    markCardsYoungOnlyInByteTable(heap, heap->cardTable,
                                                  (uintptr_t)copy, size);
                } else {
                    // Init-Group-g StableRef or Phase 4.2 worker/assist copy
                    // (strictly before Phase 4.3 starts): mark
                    // `oldGroupCardSnapshot` (`HELIX_CARD_DIRTY`) so Phase 4.3
                    // updates Group-g slots & demotes future-group edges ONCE.
                    // If a preemptive Young GC already consumed
                    // `oldGroupCardSnapshot` during this Group g, ALSO mark
                    // active `cardTable` via `CAS(0 -> 2)` so subsequent
                    // preemptive Young GCs, `workerOldMergeCards`, and
                    // `HelixVerify` see any copied Old->Young edge without
                    // rescanning `oldGroupCardSnapshot`.
                    markCardsInByteTable(heap, heap->oldGroupCardSnapshot,
                                         (uintptr_t)copy, size);
                    if (UNLIKELY(atomic_load_explicit(
                            &heap->oldGroupSnapYoungConsumed,
                            memory_order_acquire))) {
                        markCardsYoungOnlyInByteTable(heap, heap->cardTable,
                                                      (uintptr_t)copy, size);
                    }
                }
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
                //    armed, push `copy` onto youngWorkQueue so Step 2 /
                //    `drainYoungWindowBInStw` drains any Young CSet pointers
                //    (and enqueues any deferred Reference with a CSet/eager
                //    referent onto `youngWeakRefQueue` once) before reclaiming
                //    Young CSet regions.
                MutatorThread *self = currentMutatorThread;
                bool canUseMutatorLvb =
                    HelixMutatorThread_CanUseThreadLocalGcBuffers(self) &&
                    size <= (64U * 1024U);
                // Push large/medium (> 64 KiB) pointer-bearing copies (and any
                // Unmanaged/STW/worker evacuations) directly onto
                // `oldLvbCopyQueue` so Phase 4.3b drains them concurrently
                // outside STW and non-Managed callers never race STW buffer
                // flushes.
                if (canUseMutatorLvb) {
                    if (UNLIKELY(self->oldLvbBuf.count >=
                                 HELIX_OLD_LVB_BUF_CAPACITY)) {
                        HelixBarrier_FlushMutatorOldLvb(heap, self);
                    }
                    self->oldLvbBuf.items[self->oldLvbBuf.count++] =
                        (void *)copy;
                    self->lvbPendingMask |= HELIX_MUTATOR_PENDING_OLD_LVB;
                    if (UNLIKELY(self->oldLvbBuf.count >=
                                 HELIX_OLD_LVB_BUF_CAPACITY)) {
                        HelixBarrier_FlushMutatorOldLvb(heap, self);
                    }
                } else {
                    HelixWorkQueue_PushItem(&heap->oldLvbCopyQueue,
                                            (void *)copy);
                }
                HelixBarrier_MarkCardsRange(heap, (uintptr_t)copy, size);
                if (UNLIKELY((atomic_load_explicit(
                                  (_Atomic(uint8_t)
                                       *)&scalanative_GC_helix_evac_active,
                                  memory_order_acquire) &
                              HELIX_EVAC_ACTIVE_YOUNG) != 0U)) {
                    void *yItem = verifiedObjectStart
                                      ? (void *)((uintptr_t)copy |
                                                 HELIX_YOUNG_ITEM_VERIFIED_TAG)
                                      : (void *)copy;
                    bool useWinBYoungBuf =
                        canUseMutatorLvb &&
                        (heap->heapMaxBytes >= ((size_t)512U << 20) ||
                         atomic_load_explicit(
                             &heap->activeYoungPool.stripeCount,
                             memory_order_relaxed) >= 4U);
                    if (youngCtx != NULL && youngCtx->youngStack != NULL) {
                        HelixLocalStack_Push(youngCtx->youngStack, yItem);
                    } else if (useWinBYoungBuf) {
                        if (UNLIKELY(self->youngLvbBuf.count >=
                                     HELIX_YOUNG_LVB_BUF_CAPACITY)) {
                            HelixBarrier_FlushMutatorYoungLvb(heap, self);
                        }
                        self->youngLvbBuf.items[self->youngLvbBuf.count++] =
                            yItem;
                        self->lvbPendingMask |= HELIX_MUTATOR_PENDING_YOUNG_LVB;
                        if (UNLIKELY(self->youngLvbBuf.count >=
                                     HELIX_YOUNG_LVB_BUF_CAPACITY)) {
                            HelixBarrier_FlushMutatorYoungLvb(heap, self);
                        }
                    } else {
                        HelixWorkQueue_PushItems(&heap->youngWorkQueue, &yItem,
                                                 1);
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

HELIX_INTERNAL Object *helix_evacuateObjectImpl(
    HelixHeap *heap, Object *obj, HelixYoungPlabSet *youngPlabs,
    HelixAllocBuffer *oldPlab, HelixAllocBuffer *oldLeafPlab,
    YoungSlotCtx *youngCtx, bool inOldPhase4EvacWorker,
    bool verifiedObjectStart, bool *outWonCopy) {
    return evacuateObjectCore(heap, obj, youngPlabs, NULL, oldPlab, oldLeafPlab,
                              youngCtx, inOldPhase4EvacWorker,
                              verifiedObjectStart, outWonCopy);
}

Object *HelixCollector_EvacuateObject(HelixHeap *heap, Object *obj,
                                      HelixAllocBuffer *youngPlab,
                                      HelixAllocBuffer *oldPlab) {
    return evacuateObjectCore(heap, obj, NULL, youngPlab, oldPlab, NULL, NULL,
                              false, false, NULL);
}

Object *HelixCollector_EvacuateObjectVerified(HelixHeap *heap, Object *obj,
                                              HelixAllocBuffer *youngPlab,
                                              HelixAllocBuffer *oldPlab) {
    return evacuateObjectCore(heap, obj, NULL, youngPlab, oldPlab, NULL, NULL,
                              false, true, NULL);
}

Object *HelixCollector_EvacuateObjectVerifiedEx(HelixHeap *heap, Object *obj,
                                                HelixYoungPlabSet *youngPlabs,
                                                HelixAllocBuffer *oldPlab,
                                                HelixAllocBuffer *oldLeafPlab) {
    return evacuateObjectCore(heap, obj, youngPlabs, NULL, oldPlab, oldLeafPlab,
                              NULL, false, true, NULL);
}

void helix_stopToScanStacks(HelixHeap *heap, bool callerIsMutator) {
#if defined(HELIX_WM_SUPPORTED)
    if (HelixWm_IsEnabled()) {
        bool switched = helix_enterUnmanagedForGcWork(callerIsMutator);
        HelixWm_SurveyAll(heap, /*again=*/true);
        helix_leaveUnmanagedForGcWork(switched);
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        const uint64_t armingSince = Time_current_nanos();
        const bool pausesAgain = HelixRoots_ArmDeepStacksSTW(heap);
        HelixWm_CountArming(pausesAgain, Time_current_nanos() - armingSince);
        if (!pausesAgain) {
            return;
        }
        // Two short pauses instead of one that reads deep stacks
        HelixSynchronizer_Release(callerIsMutator);
        switched = helix_enterUnmanagedForGcWork(callerIsMutator);
        HelixWm_SurveyAll(heap, /*again=*/false);
        helix_leaveUnmanagedForGcWork(switched);
    }
#else
    (void)heap;
#endif
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
}

void helix_acquireGcCycleLock(HelixHeap *heap, bool callerIsMutator) {
    if (!callerIsMutator) {
        mutex_lock(&heap->gcCycleLock);
        return;
    }
    while (!mutex_tryLock(&heap->gcCycleLock)) {
        HelixMutator_SafeYieldBackoff(true);
    }
}

void helix_waitYoungGcIdle(HelixHeap *heap, bool callerIsMutator)
    HELIX_EXCLUDES(heap->bgLock) {
    while (atomic_load_explicit(&heap->youngGcActive, memory_order_seq_cst)) {
        if (!callerIsMutator && heap->bgThreadStarted) {
            helix_mutex_lock(&heap->bgLock);
            if (atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire)) {
                helix_cond_timedwait_ns(&heap->bgDoneCond, &heap->bgLock,
                                        500000ULL);
            }
            helix_mutex_unlock(&heap->bgLock);
        } else {
            HelixMutator_SafeYieldBackoff(callerIsMutator);
        }
    }
}

bool helix_recomputeRegionPermanentPinsSTWEx(HelixHeap *heap, HelixRegion *r) {
    if (atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) ==
        0U) {
        return false;
    }
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    if (top <= base) {
        return false;
    }

    size_t gStart = HelixHeap_GranuleIndex(heap, base);
    size_t gTams = HelixHeap_GranuleIndex(heap, tams);
    size_t gTop = HelixHeap_GranuleIndex(heap, top);
    if (gTams > gTop)
        gTams = gTop;

    size_t startWord = gStart >> 6;
    size_t endWord = (gTop + 63) >> 6;
    uint32_t totalRemoved = 0U;
    bool hasPostTamsPin = false;

    for (size_t w = startWord; w < endWord; w++) {
        uint64_t pins = atomic_load_explicit(&heap->pinBitmap.words[w],
                                             memory_order_acquire);
        if (pins == 0ULL)
            continue;
        size_t wordBitBase = w << 6;
        uint64_t keepMask;
        uint64_t postTamsMask = 0ULL;
        if (wordBitBase + 64 <= gTams) {
            keepMask = atomic_load_explicit(&heap->liveBitmap.words[w],
                                            memory_order_acquire);
        } else if (wordBitBase >= gTams) {
            keepMask = ~0ULL; // Allocate-black region [tams, top)
            postTamsMask = ~0ULL;
        } else {
            unsigned split = (unsigned)(gTams - wordBitBase);
            uint64_t belowMask = (1ULL << split) - 1ULL;
            uint64_t liveW = atomic_load_explicit(&heap->liveBitmap.words[w],
                                                  memory_order_acquire);
            keepMask = (liveW & belowMask) | ~belowMask;
            postTamsMask = ~belowMask;
        }
        uint64_t survivingPins = pins & keepMask;
        if ((survivingPins & postTamsMask) != 0ULL) {
            hasPostTamsPin = true;
        }
        uint64_t deadPins = pins & ~keepMask;
        if (deadPins != 0ULL) {
            // Never blind-store `pinBitmap` or `permanentPinCount`: during Old
            // Final-Mark STW or Full STW, `csetTable[r->id]` is
            // `HELIX_CSET_NONE` and a concurrent Unmanaged FFI thread calling
            // `scalanative_GC_helix_pin_raw_ptr` / `scalanative_GC_helix_pin`
            // may atomically set a live/post-TAMS bit in the same 64-granule
            // word and increment `permanentPinCount`. Clear strictly the
            // confirmed dead bits via `atomic_fetch_and` and subtract only the
            // bits this thread transitioned 1->0 (matching `HelixYoungGC.c`).
            uint64_t prev = atomic_fetch_and_explicit(
                &heap->pinBitmap.words[w], ~deadPins, memory_order_acq_rel);
            totalRemoved += (uint32_t)__builtin_popcountll(prev & deadPins);
        }
    }

    if (totalRemoved > 0U) {
        uint32_t cur =
            atomic_load_explicit(&r->permanentPinCount, memory_order_acquire);
        for (;;) {
            uint32_t next = (cur > totalRemoved) ? (cur - totalRemoved) : 0U;
            if (atomic_compare_exchange_weak_explicit(
                    &r->permanentPinCount, &cur, next, memory_order_acq_rel,
                    memory_order_acquire)) {
                break;
            }
        }
    }
    return hasPostTamsPin;
}

void helix_recomputeRegionPermanentPinsSTW(HelixHeap *heap, HelixRegion *r) {
    (void)helix_recomputeRegionPermanentPinsSTWEx(heap, r);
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

static void rescuePinnedCSetSlotVisitor(HelixHeap *heap, void *slot,
                                        bool isWide, Object *owner,
                                        void *rawCtx) {
    (void)owner;
    RescuePinnedCSetCtx *ctx = (RescuePinnedCSetCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_relaxed);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    if ((val & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return;
    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
    if (targetR >= HelixHeap_CommittedRegions(heap))
        return;
    if (heap->csetTable[targetR] == ctx->csetTag) {
        // Materialize target Young CSet region bitmap once (O(1) amortized) so
        // `HelixHeap_IsValidObjectStart` becomes a single bit lookup instead of
        // an O(TLAB_SIZE) linear walk across emergency-pinned CSet regions.
        if (UNLIKELY(atomic_load_explicit(&heap->regions[targetR].bitmapState,
                                          memory_order_acquire) !=
                     HELIX_BM_FULL)) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, targetR);
        }
        if (!HelixHeap_IsValidObjectStart(heap, (const Object *)val)) {
            return;
        }
        uintptr_t h = HelixObject_LoadHeaderRelaxed((Object *)val);
        if (HelixObject_IsForwardedWord(h)) {
            Object *fwd = HelixObject_ForwardedAddr(h);
            HelixSlot_Store(slot, isWide, (uintptr_t)fwd, memory_order_relaxed);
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
        HelixHeap_MarkOldDeltaCard(heap, sc);
        HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[targetR].state, memory_order_relaxed);
        if (resSt == HELIX_REGION_YOUNG ||
            resSt == HELIX_REGION_YOUNG_SURVIVOR ||
            UNLIKELY(HelixRegion_HasFlagRelaxed(
                &heap->regions[targetR], HELIX_REGION_FLAG_YOUNG_EAGER))) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[sc],
                                  HELIX_CARD_DIRTY, memory_order_relaxed);
        }
    } else if (ctx->csetTag == HELIX_CSET_YOUNG) {
        if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(heap->csetTable[targetR]))) {
            Object *tObj = (Object *)val;
            if (!HelixHeap_IsValidRetiredObjectStart(heap, targetR, tObj)) {
                tObj = HelixHeap_FindObjectContaining(heap, val);
            }
            if (tObj != NULL) {
#ifdef GC_ASSERTIONS
                {
                    assert(targetR ==
                           HelixHeap_RegionIndex(heap, (uintptr_t)tObj));
                    HelixRegion *trChk = &heap->regions[targetR];
                    uintptr_t trBase = HelixRegion_Base(
                        heap->heapBase, heap->regionShift, targetR);
                    uintptr_t trTop =
                        atomic_load_explicit(&trChk->top, memory_order_acquire);
                    assert((uintptr_t)tObj >= trBase &&
                           (uintptr_t)tObj < trTop);
                    assert(HelixRegion_HasFlag(
                        trChk, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY));
                }
#endif
                HelixBitmap_SetAtomic(
                    &heap->youngPinLiveBitmap,
                    HelixHeap_GranuleIndex(heap, (uintptr_t)tObj));
                HelixRegion *tr = &heap->regions[targetR];
                if (!HelixRegion_HasFlagRelaxed(tr, HELIX_REGION_FLAG_LEAF) &&
                    !HelixRegion_IsPinnedForDomain(tr, HELIX_CYCLE_PIN_YOUNG)) {
                    HelixRegion_SetCyclePinMask(tr, HELIX_CYCLE_PIN_YOUNG);
                    ctx->pinnedNewRegion = true;
                }
            }
        } else if (UNLIKELY(heap->csetTable[targetR] ==
                            HELIX_CSET_YOUNG_EAGER_LEAF)) {
            uint32_t headId = HelixHeap_SpanHeadId(heap, targetR);
            HelixRegion_SetFlag(&heap->regions[headId],
                                HELIX_REGION_FLAG_LEAF_HIT);
        }
        HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[targetR].state, memory_order_relaxed);
        if (resSt == HELIX_REGION_YOUNG ||
            resSt == HELIX_REGION_YOUNG_SURVIVOR ||
            UNLIKELY(HelixRegion_HasFlagRelaxed(
                &heap->regions[targetR], HELIX_REGION_FLAG_YOUNG_EAGER))) {
            size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[sc],
                                  HELIX_CARD_DIRTY, memory_order_relaxed);
        }
    }
}

// Deferred weak/soft/phantom referent handler for STW pinned-CSet rescue:
// NEVER stamps `HELIX_CYCLE_PIN_YOUNG`, `youngPinLiveBitmap`, or `LEAF_HIT`
// on a dying target (preventing weak-referent resurrection and false retention
// of dead `YOUNG_EAGER_LEAF` spans). Instead, updates already-forwarded
// referents or defers to `youngWeakRefQueue` until the strong rescue fixpoint
// closes, and clears dead `HELIX_CSET_OLD` referents directly.
static void rescuePinnedCSetWeakReferentSTW(HelixHeap *heap, Object *obj,
                                            void *refSlot,
                                            RescuePinnedCSetCtx *ctx) {
    uintptr_t val = HelixSlot_Load(refSlot, false, memory_order_acquire);
    if (val == 0U || !HelixHeap_ContainsAddr(heap, val) ||
        (val & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
    if (targetR >= committed) {
        return;
    }
    uint8_t targetCSet = heap->csetTable[targetR];
    if (ctx->csetTag == HELIX_CSET_YOUNG) {
        if (targetCSet == HELIX_CSET_YOUNG) {
            if (UNLIKELY(atomic_load_explicit(
                             &heap->regions[targetR].bitmapState,
                             memory_order_acquire) != HELIX_BM_FULL)) {
                HelixHeap_EnsureRegionBitmapMaterialized(heap, targetR);
            }
            if (!HelixHeap_IsValidObjectStart(heap, (const Object *)val)) {
                return;
            }
            uintptr_t th = HelixObject_LoadHeaderRelaxed((Object *)val);
            if (HelixObject_IsForwardedWord(th)) {
                Object *fwd = HelixObject_ForwardedAddr(th);
                HelixSlot_Store(refSlot, false, (uintptr_t)fwd,
                                memory_order_release);
                val = (uintptr_t)fwd;
                if (!HelixHeap_ContainsAddr(heap, val)) {
                    return;
                }
                targetR = HelixHeap_RegionIndex(heap, val);
                if (targetR >= committed) {
                    return;
                }
                HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[targetR].state, memory_order_relaxed);
                if (resSt == HELIX_REGION_YOUNG ||
                    resSt == HELIX_REGION_YOUNG_SURVIVOR ||
                    UNLIKELY(HelixRegion_HasFlagRelaxed(
                        &heap->regions[targetR],
                        HELIX_REGION_FLAG_YOUNG_EAGER))) {
                    size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)refSlot);
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->cardTable[sc],
                        HELIX_CARD_DIRTY, memory_order_relaxed);
                }
            } else {
                void *item = (void *)obj;
                HelixWorkQueue_PushItems(&heap->youngWeakRefQueue, &item, 1);
            }
        } else if (HelixHeap_IsYoungPinnedCSet(targetCSet) ||
                   targetCSet == HELIX_CSET_YOUNG_EAGER_LEAF) {
            void *item = (void *)obj;
            HelixWorkQueue_PushItems(&heap->youngWeakRefQueue, &item, 1);
        } else {
            HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[targetR].state, memory_order_relaxed);
            if (resSt == HELIX_REGION_YOUNG ||
                resSt == HELIX_REGION_YOUNG_SURVIVOR ||
                UNLIKELY(HelixRegion_HasFlagRelaxed(
                    &heap->regions[targetR], HELIX_REGION_FLAG_YOUNG_EAGER))) {
                size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)refSlot);
                atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[sc],
                                      HELIX_CARD_DIRTY, memory_order_relaxed);
            }
            if (UNLIKELY(targetCSet == HELIX_CSET_OLD &&
                         atomic_load_explicit(&heap->oldGroupEvacActive,
                                              memory_order_relaxed))) {
                void *item = (void *)obj;
                HelixWorkQueue_PushItems(&heap->youngWeakRefQueue, &item, 1);
            }
        }
    } else if (ctx->csetTag == HELIX_CSET_OLD) {
        if (targetCSet == HELIX_CSET_OLD &&
            !HelixCollector_IsObjectLiveAfterOldMark(heap, (Object *)val)) {
            HelixSlot_Store(refSlot, false, 0U, memory_order_release);
            atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                  memory_order_release);
        } else {
            rescuePinnedCSetSlotVisitor(heap, refSlot, false, obj, ctx);
        }
    }
}

static bool rescueScanGranuleRange(HelixHeap *heap, const HelixBitmap *bm,
                                   size_t gStart, size_t gEnd,
                                   uint8_t csetTag) {
    if (gStart >= gEnd) {
        return false;
    }
    RescuePinnedCSetCtx ctx = {csetTag, false, false};
    size_t wStart = gStart >> 6;
    size_t wLast = (gEnd - 1U) >> 6;
    unsigned startBit = (unsigned)(gStart & 63U);
    unsigned endBit = (unsigned)(gEnd & 63U);
    for (size_t w = wStart; w <= wLast; w++) {
        uint64_t word =
            atomic_load_explicit(&bm->words[w], memory_order_relaxed);
        if (w == wStart && startBit != 0U) {
            word &= (~0ULL << startBit);
        }
        if (w == wLast && endBit != 0U) {
            word &= ((1ULL << endBit) - 1ULL);
        }
        while (word != 0ULL) {
            unsigned bit = (unsigned)__builtin_ctzll(word);
            word &= word - 1ULL;
            size_t g = (w << 6) + (size_t)bit;
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, g);
            // Strictly inside STW: no concurrent forwarders or mutators exist,
            // so skip dead/zero headers, forwarded shells, and pointer-free
            // objects inline before entering slot traversal.
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            if (UNLIKELY(h == 0U) || HelixObject_IsForwardedWord(h)) {
                continue;
            }
            Rtti *rtti = HelixObject_RttiFromHeader(h);
            if (HelixObject_IsPointerFree(rtti)) {
                continue;
            }
            int32_t refKind = Rtti_ReferenceKind(rtti);
            bool deferRef = helix_shouldDeferReferenceKind(heap, refKind);
            visitObjectPreciseSlotsRangeWithHeader(
                heap, obj, h, 0, UINTPTR_MAX, !deferRef, HELIX_VISIT_STRONG,
                rescuePinnedCSetSlotVisitor, &ctx);
            if (UNLIKELY(deferRef)) {
                rescuePinnedCSetWeakReferentSTW(
                    heap, obj, HelixObject_ReferentSlot(obj), &ctx);
            }
        }
    }
    return ctx.pinnedNewRegion;
}

static void rescueSinglePinnedRegionSTW(HelixHeap *heap, uint32_t rIdx,
                                        uint8_t csetTag, bool *outPinnedNew) {
    HelixRegion *r = &heap->regions[rIdx];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    size_t gBase = HelixHeap_GranuleIndex(heap, base);
    size_t gTop = HelixHeap_GranuleIndex(heap, top);
    if (csetTag == HELIX_CSET_OLD) {
        // Only visit marked live objects in [base, tams) and allocate-black
        // objects in [tams, top) — never dead objects whose stale fields may
        // reference previously freed regions.
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        if (tams < base)
            tams = base;
        if (tams > top)
            tams = top;
        size_t gTams = HelixHeap_GranuleIndex(heap, tams);
        if (rescueScanGranuleRange(heap, &heap->liveBitmap, gBase, gTams,
                                   csetTag)) {
            *outPinnedNew = true;
        }
        if (rescueScanGranuleRange(heap, &heap->allocBitmap, gTams, gTop,
                                   csetTag)) {
            *outPinnedNew = true;
        }
    } else {
        HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
        if (rescueScanGranuleRange(heap, &heap->allocBitmap, gBase, gTop,
                                   csetTag)) {
            *outPinnedNew = true;
        }
    }
}

void helix_workerStwRescuePinned(HelixHeap *heap, int workerId) {
    HelixStwRescueState *st = (HelixStwRescueState *)atomic_load_explicit(
        &heap->stwRescueState, memory_order_acquire);
    if (st == NULL) {
        return;
    }
    uint64_t localRegions = 0ULL;
    bool localPinnedNew = false;
    for (;;) {
        size_t idx =
            atomic_fetch_add_explicit(&st->cursor, 1U, memory_order_relaxed);
        if (idx >= (size_t)st->regionCount) {
            break;
        }
        rescueSinglePinnedRegionSTW(heap, st->regionIds[idx], st->csetTag,
                                    &localPinnedNew);
        localRegions++;
    }
    if (localPinnedNew) {
        atomic_store_explicit(&st->pinnedNewRegion, true, memory_order_release);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions,
                                  localRegions * (uint64_t)heap->regionSize,
                                  0ULL);
}

// 100% allocation-free, parallel STW fixpoint for armed CSet regions that
// became emergency-pinned (OOM) or permanently pinned during concurrent
// evacuation. Uses stack-backed 64-region waves plus the ephemeral STW-only
// `HELIX_REGION_FLAG_RESCUE_SCANNED` bit (zero heap malloc/calloc inside STW,
// immune to native OOM) to update forwarded peer pointers in place and
// transitively cycle-pin un-forwarded peer CSet regions across all warm GC
// workers so no surviving object ever points to a freed region.
void helix_rescuePinnedCSetRegionsSTW(HelixHeap *heap, uint8_t csetTag,
                                      const uint32_t *regionIds,
                                      uint32_t regionCount) {
    uint8_t pinMask = (csetTag == HELIX_CSET_YOUNG) ? HELIX_CYCLE_PIN_YOUNG
                                                    : HELIX_CYCLE_PIN_OLD_GROUP;
    const bool useYoungBitmap =
        (csetTag == HELIX_CSET_YOUNG && regionIds == NULL &&
         heap->youngRegionBitmap != NULL);
    const uint32_t wordLimit = (regionCount + 63U) >> 6;

    uint32_t pinnedCount = 0U;
    if (useYoungBitmap) {
        for (uint32_t w = 0U; w < wordLimit; w++) {
            uint64_t bits = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                 memory_order_relaxed);
            while (bits != 0ULL) {
                uint32_t rIdx = (w << 6) + (uint32_t)__builtin_ctzll(bits);
                bits &= bits - 1ULL;
                if (rIdx >= regionCount)
                    break;
                uint8_t rCSet = heap->csetTable[rIdx];
                bool isRescuableCSet =
                    (rCSet == HELIX_CSET_YOUNG) ||
                    (HelixHeap_IsYoungPinnedCSet(rCSet) &&
                     !HelixRegion_HasFlagRelaxed(&heap->regions[rIdx],
                                                 HELIX_REGION_FLAG_LEAF));
                if (isRescuableCSet && HelixRegion_IsPinnedForDomain(
                                           &heap->regions[rIdx], pinMask)) {
                    pinnedCount++;
                }
            }
        }
    } else {
        for (uint32_t k = 0U; k < regionCount; k++) {
            uint32_t rIdx = regionIds != NULL ? regionIds[k] : k;
            uint8_t rCSet = heap->csetTable[rIdx];
            bool isRescuableCSet =
                (rCSet == csetTag) ||
                (csetTag == HELIX_CSET_YOUNG &&
                 HelixHeap_IsYoungPinnedCSet(rCSet) &&
                 !HelixRegion_HasFlagRelaxed(&heap->regions[rIdx],
                                             HELIX_REGION_FLAG_LEAF));
            if (!isRescuableCSet)
                continue;
            if (HelixRegion_IsPinnedForDomain(&heap->regions[rIdx], pinMask)) {
                pinnedCount++;
            }
        }
    }
    if (pinnedCount == 0U) {
        return;
    }

    enum { HELIX_RESCUE_WAVE_CAP = 64U };
    uint32_t waveIds[HELIX_RESCUE_WAVE_CAP];
    bool scannedAny = false;
    bool progress = true;
    while (progress) {
        progress = false;
        uint32_t waveCount = 0U;
        bool morePending = false;
        if (useYoungBitmap) {
            for (uint32_t w = 0U; w < wordLimit && !morePending; w++) {
                uint64_t bits = atomic_load_explicit(
                    &heap->youngRegionBitmap[w], memory_order_relaxed);
                while (bits != 0ULL) {
                    uint32_t rIdx = (w << 6) + (uint32_t)__builtin_ctzll(bits);
                    bits &= bits - 1ULL;
                    if (rIdx >= regionCount)
                        break;
                    HelixRegion *r = &heap->regions[rIdx];
                    uint8_t rCSet = heap->csetTable[rIdx];
                    bool isRescuableCSet =
                        (rCSet == HELIX_CSET_YOUNG) ||
                        (HelixHeap_IsYoungPinnedCSet(rCSet) &&
                         !HelixRegion_HasFlagRelaxed(r,
                                                     HELIX_REGION_FLAG_LEAF));
                    if (!isRescuableCSet ||
                        HelixRegion_HasFlagRelaxed(
                            r, HELIX_REGION_FLAG_RESCUE_SCANNED) ||
                        !HelixRegion_IsPinnedForDomain(r, pinMask)) {
                        continue;
                    }
                    if (waveCount == HELIX_RESCUE_WAVE_CAP) {
                        morePending = true;
                        break;
                    }
                    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_RESCUE_SCANNED);
                    waveIds[waveCount++] = rIdx;
                }
            }
        } else {
            for (uint32_t k = 0U; k < regionCount; k++) {
                uint32_t rIdx = regionIds != NULL ? regionIds[k] : k;
                HelixRegion *r = &heap->regions[rIdx];
                uint8_t rCSet = heap->csetTable[rIdx];
                bool isRescuableCSet =
                    (rCSet == csetTag) ||
                    (csetTag == HELIX_CSET_YOUNG &&
                     HelixHeap_IsYoungPinnedCSet(rCSet) &&
                     !HelixRegion_HasFlagRelaxed(r, HELIX_REGION_FLAG_LEAF));
                if (!isRescuableCSet ||
                    HelixRegion_HasFlagRelaxed(
                        r, HELIX_REGION_FLAG_RESCUE_SCANNED) ||
                    !HelixRegion_IsPinnedForDomain(r, pinMask)) {
                    continue;
                }
                if (waveCount == HELIX_RESCUE_WAVE_CAP) {
                    morePending = true;
                    break;
                }
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_RESCUE_SCANNED);
                waveIds[waveCount++] = rIdx;
            }
        }
        if (waveCount == 0U) {
            break;
        }
        scannedAny = true;
        if (morePending) {
            progress = true;
        }
        if (waveCount >= 2U && atomic_load_explicit(&heap->totalWorkerCount,
                                                    memory_order_acquire) > 0) {
            HelixStwRescueState st;
            st.csetTag = csetTag;
            st.regionIds = waveIds;
            st.regionCount = waveCount;
            atomic_init(&st.cursor, 0U);
            atomic_init(&st.pinnedNewRegion, false);
            atomic_store_explicit(&heap->stwRescueState, (void *)&st,
                                  memory_order_release);
            HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_RESCUE_PINNED,
                                         waveCount, true);
            atomic_store_explicit(&heap->stwRescueState, NULL,
                                  memory_order_release);
            if (atomic_load_explicit(&st.pinnedNewRegion,
                                     memory_order_acquire)) {
                progress = true;
            }
        } else {
            for (uint32_t i = 0U; i < waveCount; i++) {
                rescueSinglePinnedRegionSTW(heap, waveIds[i], csetTag,
                                            &progress);
            }
        }
    }

    if (scannedAny) {
        if (useYoungBitmap) {
            for (uint32_t w = 0U; w < wordLimit; w++) {
                uint64_t bits = atomic_load_explicit(
                    &heap->youngRegionBitmap[w], memory_order_relaxed);
                while (bits != 0ULL) {
                    uint32_t rIdx = (w << 6) + (uint32_t)__builtin_ctzll(bits);
                    bits &= bits - 1ULL;
                    if (rIdx >= regionCount)
                        break;
                    HelixRegion_ClearFlag(&heap->regions[rIdx],
                                          HELIX_REGION_FLAG_RESCUE_SCANNED);
                }
            }
        } else {
            for (uint32_t k = 0U; k < regionCount; k++) {
                uint32_t rIdx = regionIds != NULL ? regionIds[k] : k;
                HelixRegion_ClearFlag(&heap->regions[rIdx],
                                      HELIX_REGION_FLAG_RESCUE_SCANNED);
            }
        }
    }
}

void helix_rescueExplicitYoungRegionsAndFixpointSTW(HelixHeap *heap,
                                                    const uint32_t *regionIds,
                                                    uint32_t regionCount,
                                                    uint32_t committedEnd) {
    if (regionCount == 0U || regionIds == NULL) {
        return;
    }
    bool pinnedNew = false;
    for (uint32_t k = 0U; k < regionCount; k++) {
        uint32_t entry = regionIds[k];
        if ((entry & 0x80000000U) == 0U) {
            continue;
        }
        rescueSinglePinnedRegionSTW(heap, entry & 0x3FFFFFFFU, HELIX_CSET_YOUNG,
                                    &pinnedNew);
    }
    if (pinnedNew) {
        helix_rescuePinnedCSetRegionsSTW(heap, HELIX_CSET_YOUNG, NULL,
                                         committedEnd);
    }
}

static void forkChildHealSlotVisitor(HelixHeap *heap, void *slot, bool isWide,
                                     Object *owner, void *ctx) {
    (void)owner;
    (void)ctx;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_relaxed);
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
        HelixSlot_Store(slot, isWide, (uintptr_t)resolved,
                        memory_order_relaxed);
    }
}

void HelixCollector_RecoverAfterForkChild(HelixHeap *heap, bool hadActiveGc,
                                          bool hadAnyCSet) {
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_RecoverAfterForkChild(heap);
#endif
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
                    visitObjectPreciseSlotsRangeWithHeader(
                        heap, obj, h, 0, UINTPTR_MAX, true,
                        HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                        forkChildHealSlotVisitor, NULL);
                }
                gCur = found + 1;
            }
        }
        // Heal remaining root tables and buffered mutator specialBufs (both
        // surviving and vanished post-fork siblings) IN PLACE with zero malloc
        // BEFORE scrubbing 0b11 shells in former CSet regions.
        for (size_t i = 0; i < heap->specialObjectCount; i++) {
            forkChildHealSlotVisitor(heap, (void *)&heap->specialObjects[i].obj,
                                     true, NULL, NULL);
            HelixSpecialEntry_ClearAllCaches(&heap->specialObjects[i]);
        }
        atomic_store_explicit(&heap->lastStwSpecialYoungSkipped, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->lastStwSpecialOldGroupSkipped, 0ULL,
                              memory_order_relaxed);
        heap->specialOldPrefix = 0U;
        heap->specialObjectHashSynced = SIZE_MAX;
        atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, true,
                              memory_order_release);
        HelixMutatorThreads_ForEach(t) {
            uint32_t cnt = t->specialBufCount;
            if (cnt > HELIX_MUTATOR_SPECIAL_BUF_CAP) {
                cnt = HELIX_MUTATOR_SPECIAL_BUF_CAP;
            }
            for (uint32_t i = 0U; i < cnt; i++) {
                forkChildHealSlotVisitor(heap, (void *)&t->specialBuf[i], true,
                                         NULL, NULL);
            }
        }
        for (MutatorThread *t = heap->forkPendingSpecialThreads; t != NULL;
             t = t->next) {
            uint32_t cnt = t->specialBufCount;
            if (cnt > HELIX_MUTATOR_SPECIAL_BUF_CAP) {
                cnt = HELIX_MUTATOR_SPECIAL_BUF_CAP;
            }
            for (uint32_t i = 0U; i < cnt; i++) {
                forkChildHealSlotVisitor(heap, (void *)&t->specialBuf[i], true,
                                         NULL, NULL);
            }
        }
        for (HelixSpecialChunk *c = atomic_load_explicit(
                 &heap->specialPendingHead, memory_order_relaxed);
             c != NULL; c = c->next) {
            uint32_t cnt = c->count;
            if (cnt > HELIX_SPECIAL_CHUNK_CAP) {
                cnt = HELIX_SPECIAL_CHUNK_CAP;
            }
            for (uint32_t i = 0U; i < cnt; i++) {
                forkChildHealSlotVisitor(heap, (void *)&c->items[i], true, NULL,
                                         NULL);
            }
        }
        for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
            void **slots = heap->weakSlotRegions[r].slots;
            size_t count = heap->weakSlotRegions[r].count;
            for (size_t i = 0; i < count; i++) {
                forkChildHealSlotVisitor(heap, (void *)&slots[i], true, NULL,
                                         NULL);
            }
        }
        HelixMutatorThreads_ForEach(t) {
            for (int i = 0; i < 3; i++) {
                if (t->tlsSlots[i] != NULL) {
                    forkChildHealSlotVisitor(heap, (void *)t->tlsSlots[i], true,
                                             NULL, NULL);
                }
            }
        }
        // Scrub forwarded 0b11 shells in every former CSet region before
        // clearing csetTable entries (force full scan in post-fork recovery).
        for (uint32_t rIdx = 0; rIdx < committed; rIdx++) {
            if (heap->csetTable != NULL &&
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_relaxed) != HELIX_CSET_NONE) {
                HelixRegion_SetFlag(&heap->regions[rIdx],
                                    HELIX_REGION_FLAG_HAS_FORWARDED);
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
    // O(1) fast skip when zero objects in this pinned region were ever
    // forwarded before evacAbort/pinning (avoids materializing & walking
    // allocBitmap inside STW).
    if (!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_HAS_FORWARDED)) {
        return;
    }
    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
        HELIX_BM_FULL) {
        HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
    }
    // Clear allocBitmap bits and zero headers of dead forwarded shells so
    // future cycles never dereference stale forwarding pointers after To-Space
    // regions are reclaimed. Strictly inside STW each worker owns disjoint
    // regions, and every region aligns to complete 64-bit bitmap words, so
    // batching bit clears per 64-bit word eliminates per-object locked RMWs and
    // avoids dirtying clean `liveBitmap` pages on Young regions.
    _Static_assert(
        (((size_t)1U << HELIX_MICRO_REGION_SHIFT) / HELIX_ALLOC_ALIGNMENT) %
                64U ==
            0U,
        "Every Helix region must span complete 64-bit bitmap words");
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (top > base) {
        size_t gStart = HelixHeap_GranuleIndex(heap, base);
        size_t gEnd = HelixHeap_GranuleIndex(heap, top);
        if (gStart < gEnd) {
            bool hasLiveBitmap = HelixHeap_HasOldMetadata(heap) &&
                                 (heap->liveBitmap.words != NULL);
            size_t wStart = gStart >> 6;
            size_t wLast = (gEnd - 1U) >> 6;
            unsigned endBit = (unsigned)(gEnd & 63U);
            for (size_t w = wStart; w <= wLast; w++) {
                uint64_t origWord = atomic_load_explicit(
                    &heap->allocBitmap.words[w], memory_order_relaxed);
                if (origWord == 0ULL) {
                    continue;
                }
                uint64_t scan = origWord;
                if (w == wLast && endBit != 0U) {
                    scan &= ((1ULL << endBit) - 1ULL);
                }
                uint64_t clearMask = 0ULL;
                while (scan != 0ULL) {
                    unsigned bit = (unsigned)__builtin_ctzll(scan);
                    scan &= scan - 1ULL;
                    size_t g = (w << 6) + (size_t)bit;
                    Object *obj = (Object *)HelixHeap_AddrForGranule(heap, g);
                    uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
                    if (HelixObject_IsForwardedWord(h)) {
                        clearMask |= (1ULL << bit);
                        atomic_store_explicit(
                            (_Atomic(uintptr_t) *)&obj->header, 0,
                            memory_order_relaxed);
                    }
                }
                if (clearMask != 0ULL) {
                    atomic_store_explicit(&heap->allocBitmap.words[w],
                                          origWord & ~clearMask,
                                          memory_order_relaxed);
                    if (hasLiveBitmap) {
                        uint64_t liveWord = atomic_load_explicit(
                            &heap->liveBitmap.words[w], memory_order_relaxed);
                        if ((liveWord & clearMask) != 0ULL) {
                            atomic_fetch_and_explicit(
                                &heap->liveBitmap.words[w], ~clearMask,
                                memory_order_release);
                        }
                    }
                }
            }
        }
    }
    HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_HAS_FORWARDED);
}

void helix_workerStwScrubPinned(HelixHeap *heap, int workerId) {
    HelixStwScrubState *st = (HelixStwScrubState *)atomic_load_explicit(
        &heap->stwRescueState, memory_order_acquire);
    if (st == NULL) {
        return;
    }
    uint64_t localRegions = 0ULL;
    for (;;) {
        size_t idx =
            atomic_fetch_add_explicit(&st->cursor, 1U, memory_order_relaxed);
        if (idx >= (size_t)st->regionCount) {
            break;
        }
        helix_scrubForwardedShellsInPinnedRegionSTW(heap, st->regionIds[idx]);
        localRegions++;
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions,
                                  localRegions * (uint64_t)heap->regionSize,
                                  0ULL);
}

void helix_scrubPinnedCSetRegionsSTW(HelixHeap *heap, const uint32_t *regionIds,
                                     uint32_t regionCount) {
    if (regionIds == NULL || regionCount == 0U) {
        return;
    }
    if (regionCount >= 2U && atomic_load_explicit(&heap->totalWorkerCount,
                                                  memory_order_acquire) > 0) {
        HelixStwScrubState st;
        st.regionIds = regionIds;
        st.regionCount = regionCount;
        atomic_init(&st.cursor, 0U);
        atomic_store_explicit(&heap->stwRescueState, (void *)&st,
                              memory_order_release);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_SCRUB_PINNED,
                                     regionCount, true);
        atomic_store_explicit(&heap->stwRescueState, NULL,
                              memory_order_release);
        return;
    }
    for (uint32_t i = 0U; i < regionCount; i++) {
        helix_scrubForwardedShellsInPinnedRegionSTW(heap, regionIds[i]);
    }
}

// Level 2 of the mutator-GC stack boundary: stays live on the stack for the
// entire GC invocation so `frameTop` (`HELIX_CURRENT_FRAME_ADDRESS()`) lies
// strictly below Level 1's prologue-spilled callee-saved registers and strictly
// above all collector, synchronizer, TLAB-retire, and root-scanner frames.
static NOINLINE NO_SANITIZE_ADDRESS bool
helixEnterMutatorGcBody(MutatorThread *self, HelixHeap *heap,
                        HelixMutatorGcOp op, bool argBool, uint64_t argU64,
                        uint32_t argU32) {
    intptr_t frameTop = HELIX_CURRENT_FRAME_ADDRESS();
    HelixMutatorThread_CaptureAsanFakeStack(self);
    atomic_store_explicit(&self->gcEntryStackTop, frameTop,
                          memory_order_release);
    bool res = false;
    switch (op) {
    case HELIX_GC_OP_YOUNG:
        res = helix_collectYoungImpl(heap, true, argU64, argBool);
        break;
    case HELIX_GC_OP_OLD:
        res = helix_collectOldImpl(heap, true, argU64, argBool);
        break;
    case HELIX_GC_OP_FULL:
        res = helix_collectFullSTWImpl(heap, true, argBool);
        break;
    case HELIX_GC_OP_FULL_OOM:
        res = helix_collectFullSTWOnOOMImpl(heap, argU64, argU32);
        break;
    }
    atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_release);
    return res;
}

// Level 1 of the mutator-GC stack boundary: captures all hardware callee-saved
// registers not spilled by this frame into `self->gcEntryRegisters` while any
// registers spilled by this frame's prologue live strictly above Level 2's
// `frameTop`. Clearing `gcEntryRegisters` after Level 2 returns both prevents
// sibling/tail-call optimization and scrubs stale register words.
static NOINLINE bool helixRunAsMutatorGc(HelixHeap *heap, HelixMutatorGcOp op,
                                         bool argBool, uint64_t argU64,
                                         uint32_t argU32) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || atomic_load_explicit(&self->gcEntryStackTop,
                                             memory_order_relaxed) != 0) {
        bool nestedRes = false;
        switch (op) {
        case HELIX_GC_OP_YOUNG:
            nestedRes =
                helix_collectYoungImpl(heap, self != NULL, argU64, argBool);
            break;
        case HELIX_GC_OP_OLD:
            nestedRes =
                helix_collectOldImpl(heap, self != NULL, argU64, argBool);
            break;
        case HELIX_GC_OP_FULL:
            nestedRes = helix_collectFullSTWImpl(heap, self != NULL, argBool);
            break;
        case HELIX_GC_OP_FULL_OOM:
            nestedRes = helix_collectFullSTWOnOOMImpl(heap, argU64, argU32);
            break;
        }
        // An outer `gcEntryStackTop` boundary is still active (e.g. Old GC
        // preempting for Young GC under `gcCycleLock`, or LIVE_ONLY pre-dump
        // Full STW inside `hprofEnterMutatorDumpBody`). Signal C waiters now
        // without running managed Scala code while `gcEntryStackTop != 0`; the
        // outer boundary delivers the pending callback once `gcEntryStackTop`
        // returns to 0.
        if (self != NULL &&
            atomic_load_explicit(&heap->weakRefsCollectedPending,
                                 memory_order_acquire)) {
            HelixCollector_SignalWeakRefsCollected(heap);
        }
        return nestedRes;
    }
    SpillCalleeSavedRegisters();
    RegistersCapture(self->gcEntryRegisters);
    bool res = helixEnterMutatorGcBody(self, heap, op, argBool, argU64, argU32);
    memset(&self->gcEntryRegisters, 0, sizeof(self->gcEntryRegisters));
    // Invoke pending managed `weakRefCallback` strictly AFTER `gcEntryStackTop`
    // is cleared to 0 and `gcEntryRegisters` is scrubbed so any concurrent GC
    // safepoint inside `cb()` scans `self`'s live callback frames & registers.
    HelixCollector_InvokePendingWeakRefCallback(heap, true);
    return res;
}

bool HelixCollector_CollectYoungIfNoFull(HelixHeap *heap, bool callerIsMutator,
                                         uint64_t expectedFullGcCount) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_YOUNG, true,
                                   expectedFullGcCount, 0U);
    }
    return helix_collectYoungImpl(heap, false, expectedFullGcCount, false);
}

bool HelixCollector_CollectYoung(HelixHeap *heap, bool callerIsMutator) {
    uint64_t seenFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_YOUNG, false, seenFull,
                                   0U);
    }
    return helix_collectYoungImpl(heap, false, seenFull, false);
}

bool HelixCollector_CollectOldIfNoFull(HelixHeap *heap, bool callerIsMutator,
                                       uint64_t expectedFullGcCount) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_OLD, true,
                                   expectedFullGcCount, 0U);
    }
    return helix_collectOldImpl(heap, false, expectedFullGcCount, false);
}

bool HelixCollector_CollectOld(HelixHeap *heap, bool callerIsMutator) {
    uint64_t seenFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_OLD, false, seenFull, 0U);
    }
    return helix_collectOldImpl(heap, false, seenFull, false);
}

bool HelixCollector_CollectFullSTW(HelixHeap *heap, bool callerIsMutator,
                                   bool clearSoftRefs) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_FULL, clearSoftRefs, 0ULL,
                                   0U);
    }
    return helix_collectFullSTWImpl(heap, false, clearSoftRefs);
}

bool HelixCollector_CollectFullSTWOnOOMForSpan(HelixHeap *heap,
                                               uint64_t expectedFullGcCount,
                                               uint32_t minRegionsNeeded) {
    return helixRunAsMutatorGc(heap, HELIX_GC_OP_FULL_OOM, true,
                               expectedFullGcCount, minRegionsNeeded);
}

bool HelixCollector_CollectFullSTWOnOOM(HelixHeap *heap,
                                        uint64_t expectedFullGcCount) {
    return HelixCollector_CollectFullSTWOnOOMForSpan(heap, expectedFullGcCount,
                                                     1U);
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
        helix_workerOldDrainLvbCopies(heap, workerId, true);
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
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES:
        helix_workerOldAccountLeafBytes(heap, workerId);
        break;
    case HELIX_TASK_STW_FINAL_MARK:
        helix_workerOldMark(heap, workerId, heap->stwFinalMarkRecordCrdt,
                            /*allowObjectTracer=*/heap->stwFinalMarkAllowTracer,
                            /*pinConservative=*/false, /*isConcurrent=*/false,
                            /*isParallel=*/true);
        break;
    case HELIX_TASK_STW_RESCUE_PINNED:
        helix_workerStwRescuePinned(heap, workerId);
        break;
    case HELIX_TASK_STW_SCRUB_PINNED:
        helix_workerStwScrubPinned(heap, workerId);
        break;
    case HELIX_TASK_OLD_PRECLEAR_METADATA:
        helix_workerOldPreclearMetadata(heap, workerId);
        break;
    case HELIX_TASK_STW_PRUNE_SPECIALS:
        helix_workerStwPruneSpecials(heap, workerId);
        break;
    case HELIX_TASK_STW_FINAL_MARK_REGIONS:
        helix_workerStwFinalMarkRegions(heap, workerId);
        break;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    case HELIX_TASK_STW_RELOCATE_ROOTS:
        helix_workerStwRelocateRoots(heap);
        break;
#endif
    case HELIX_TASK_STW_YOUNG_DRAIN:
        helix_workerStwYoungDrain(heap, workerId);
        break;
    case HELIX_TASK_STW_OLD_DRAIN_LVB:
        helix_workerOldDrainLvbCopies(heap, workerId, false);
        break;
    case HELIX_TASK_STW_PRUNE_PINNED_F2A:
        helix_workerStwPrunePinnedF2a(heap, workerId);
        break;
    default:
        break;
    }
}

void HelixCollector_CheckTriggers(HelixHeap *heap) {
    if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
        return;
    }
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
    uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
    uint32_t rawOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    uint32_t effYoungR = youngR + eagerLeafR;
    uint32_t oldR = rawOldR > eagerLeafR ? (rawOldR - eagerLeafR) : 0U;

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Early async pre-warm: once allocations cross ~12.5% of initial committed
    // heap (clamped to [2, 8] regions — well ahead of youngTriggerRatio while
    // keeping tiny short-lived zero-GC CLIs completely single-threaded with
    // zero pthread_create/mmap startup tax), start the background coordinator
    // so cardSnapshot and normal GC workers are already warm before GC #1.
    uint32_t preWarmThreshold = committed >> 3;
    if (preWarmThreshold < 2U)
        preWarmThreshold = 2U;
    if (preWarmThreshold > 8U)
        preWarmThreshold = 8U;
    if (UNLIKELY((effYoungR + oldR >= preWarmThreshold ||
                  atomic_load_explicit(&heap->periodicGcIntervalNs,
                                       memory_order_relaxed) > 0ULL) &&
                 atomic_load_explicit(&heap->bgInitState,
                                      memory_order_relaxed) == 0U)) {
        HelixHeap_EnsureBgCoordinator(heap);
    }
#endif

    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    bool needYoung =
        helix_shouldTriggerYoungGC(heap, committed, effYoungR, freeR);
    uint32_t baseDyn =
        HelixCollector_ComputeBaseOldTriggerRegions(heap, committed);
    uint32_t oldMinR =
        atomic_load_explicit(&heap->oldTriggerMinRegions, memory_order_acquire);
    uint32_t effectiveOldTrigger = oldMinR > baseDyn ? oldMinR : baseDyn;
    if (effectiveOldTrigger > committed)
        effectiveOldTrigger = committed;
    bool needOld = oldR >= effectiveOldTrigger;
    if (!needOld &&
        UNLIKELY(atomic_load_explicit(&heap->permPinOldNewSinceMajorGc,
                                      memory_order_relaxed) > 0U) &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        // Acquire-load `oldGcActive` BEFORE acquire-loading
        // `permPinOldNewSinceMajorGc`, `oldTriggerMinRegions`, and
        // `consecutiveZeroReclaimOldGcs` so release-acquire chaining from Old
        // GC completion never pairs `oldGcActive == false` with a stale
        // pre-Final-Mark `permPinOldNewSinceMajorGc`.
        uint32_t curPermPinNew = atomic_load_explicit(
            &heap->permPinOldNewSinceMajorGc, memory_order_acquire);
        uint32_t curOldMin = atomic_load_explicit(&heap->oldTriggerMinRegions,
                                                  memory_order_acquire);
        uint32_t curZeroReclaim = atomic_load_explicit(
            &heap->consecutiveZeroReclaimOldGcs, memory_order_acquire);
        if (HelixPolicy_ShouldTriggerPermPinOldGC(
                committed, heap->maxRegions, oldR, curPermPinNew, baseDyn,
                curOldMin, curZeroReclaim, false)) {
            needOld = true;
        }
    }
    if (!needOld &&
        UNLIKELY(atomic_load_explicit(&heap->externalMemoryBytes,
                                      memory_order_relaxed) >
                 atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                      memory_order_relaxed)) &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        uint64_t curExt = atomic_load_explicit(&heap->externalMemoryBytes,
                                               memory_order_acquire);
        uint64_t curExtBase = atomic_load_explicit(
            &heap->externalMemoryBaselineBytes, memory_order_acquire);
        uint32_t curOldMin = atomic_load_explicit(&heap->oldTriggerMinRegions,
                                                  memory_order_acquire);
        uint32_t curZeroExt = atomic_load_explicit(
            &heap->consecutiveZeroExtOldGcs, memory_order_acquire);
        uint64_t committedBytes =
            (uint64_t)committed * (uint64_t)heap->regionSize;
        if (HelixPolicy_ShouldTriggerExternalMemoryOldGC(
                curExt, curExtBase, committedBytes, (uint64_t)heap->maxHeapSize,
                committed, heap->maxRegions, curOldMin, curZeroExt, false)) {
            needOld = true;
        }
    }
    if (!needOld && HelixMemoryControl_IsSoftMaxExplicit(&heap->memCtrl) &&
        committed > HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl) &&
        oldR > 0U &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        // Acquire-load oldGcActive and oldGcCount BEFORE loading
        // softMaxOldRetryMinRegions / oldTriggerMinRegions so release-acquire
        // chaining from Old GC completion never pairs oldGcActive==false with
        // a stale pre-completion watermark.
        uint64_t curOldCnt =
            atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
        uint32_t curOldMin = atomic_load_explicit(&heap->oldTriggerMinRegions,
                                                  memory_order_acquire);
        uint32_t softRetryMin = atomic_load_explicit(
            &heap->memCtrl.softMaxOldRetryMinRegions, memory_order_acquire);
        if (oldR >= curOldMin && oldR >= softRetryMin) {
            uint64_t prevSoftOld = atomic_load_explicit(
                &heap->memCtrl.lastSoftMaxOldGcCount, memory_order_relaxed);
            if (prevSoftOld != curOldCnt &&
                atomic_compare_exchange_strong_explicit(
                    &heap->memCtrl.lastSoftMaxOldGcCount, &prevSoftOld,
                    curOldCnt, memory_order_acq_rel, memory_order_relaxed)) {
                needOld = true;
            }
        }
    }
    if (UNLIKELY(
            !needOld &&
            atomic_load_explicit(&heap->stressEvacEnabled,
                                 memory_order_relaxed) &&
            oldR >= (atomic_load_explicit(&heap->stressMode,
                                          memory_order_relaxed) ==
                             (uint8_t)HELIX_STRESS_AGGRESSIVE
                         ? 1U
                         : 4U) &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire))) {
        needOld = true;
    }
    // If all Young regions are pinned (zero evacuable Young) and free space is
    // exhausted near max heap (`consecutiveYoungSkips > 0`), escalate to Old GC
    // at most once per completed Old cycle so promoted Old garbage is reclaimed
    // without spinning Young STWs or thrashing Old GC on all-live pinned heaps.
    if (!needOld && !needYoung &&
        freeR <= HelixHeap_MinFreeReserveForCommitted(heap, committed) + 2U &&
        committed >= ((heap->maxRegions * 3U) / 4U) &&
        atomic_load_explicit(&heap->consecutiveYoungSkips,
                             memory_order_relaxed) > 0U &&
        oldR > 0U &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        uint64_t curOldCnt =
            atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
        uint64_t prevEscalated = atomic_load_explicit(
            &heap->lastOldGcCountOnYoungSkip, memory_order_relaxed);
        if (prevEscalated != curOldCnt &&
            atomic_compare_exchange_strong_explicit(
                &heap->lastOldGcCountOnYoungSkip, &prevEscalated, curOldCnt,
                memory_order_acq_rel, memory_order_relaxed)) {
            needOld = true;
        }
    }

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

static inline bool helix_explicitGcCycleCompleted(HelixHeap *heap,
                                                  uint_fast64_t startMarkCycle,
                                                  uint64_t startOldGcCount,
                                                  uint64_t startFullGcCount) {
    if (atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) >
        startFullGcCount) {
        return true;
    }
    return atomic_load_explicit(&heap->oldGcCount, memory_order_acquire) >
               startOldGcCount &&
           scalanative_GC_completed_mark_cycle() > startMarkCycle &&
           !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
}

static void helix_waitExplicitGcProgress(HelixHeap *heap,
                                         uint_fast64_t startMarkCycle,
                                         uint64_t startOldGcCount,
                                         uint64_t startFullGcCount,
                                         bool isMutator) {
    bool sw = helix_enterUnmanagedForGcWork(isMutator);
    helix_mutex_lock(&heap->bgLock);
    if (!helix_explicitGcCycleCompleted(heap, startMarkCycle, startOldGcCount,
                                        startFullGcCount) &&
        (atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
         atomic_load_explicit(&heap->explicitGcActive, memory_order_acquire))) {
        helix_cond_timedwait_ns(&heap->bgDoneCond, &heap->bgLock, 2000000ULL);
    }
    helix_mutex_unlock(&heap->bgLock);
    helix_leaveUnmanagedForGcWork(sw);
}

void HelixCollector_CollectExplicit(HelixHeap *heap) {
    if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
        return;
    }
    bool isMutator = (currentMutatorThread != NULL);
    // Opt-in blocking Full-STW compaction (`GC_HELIX_EXPLICIT_GC_STW=1`) or
    // emergency OOM/zero-headroom recovery (ensuring emergency reserve refill).
    if (heap->explicitGcStw || !heap->initialized ||
        atomic_load_explicit(&heap->emergencyClaimed, memory_order_acquire) ||
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire) <=
            1U) {
        HelixCollector_CollectFullSTW(heap, isMutator, false);
        return;
    }

    // Concurrent coalesced explicit GC:
    // Waits for a full Old GC cycle (including Final-Mark, WeakRef clearing,
    // empty/Humongous reclamation, and Phase 4 group evacuation) or Full STW
    // to complete, coalescing racing callers (e.g. `delimcc_oneshot.c`) onto a
    // single concurrent cycle instead of queuing serial Full-STW pauses.
    // A cycle that already runs may have begun to mark, and keeps what became
    // garbage since: it does not count. Asked before the count is read, so
    // that a cycle ending in between leads to one more and never to none.
    const uint64_t running =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ? 1ULL
                                                                       : 0ULL;
    uint_fast64_t startMarkCycle = scalanative_GC_completed_mark_cycle();
    uint64_t startOldGcCount =
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire) + running;
    uint64_t startFullGcCount =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    uint32_t runAttempts = 0U;

    while (!helix_explicitGcCycleCompleted(heap, startMarkCycle,
                                           startOldGcCount, startFullGcCount) &&
           !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
        if (atomic_load_explicit(&heap->emergencyClaimed,
                                 memory_order_acquire) ||
            atomic_load_explicit(&heap->freeRegionCount,
                                 memory_order_acquire) <= 1U) {
            HelixCollector_CollectFullSTW(heap, isMutator, false);
            return;
        }
        if (atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
            helix_waitExplicitGcProgress(heap, startMarkCycle, startOldGcCount,
                                         startFullGcCount, isMutator);
            continue;
        }
        bool expected = false;
        if (atomic_compare_exchange_strong_explicit(
                &heap->explicitGcActive, &expected, true, memory_order_acq_rel,
                memory_order_acquire)) {
            bool needWaitForBgOld = false;
            if (!helix_explicitGcCycleCompleted(
                    heap, startMarkCycle, startOldGcCount, startFullGcCount)) {
                if (atomic_load_explicit(&heap->oldGcActive,
                                         memory_order_acquire)) {
                    needWaitForBgOld = true;
                } else {
                    if ((atomic_load_explicit(&heap->youngRegionCount,
                                              memory_order_acquire) +
                         HelixHeap_YoungEagerLeafRegions(heap)) > 0U &&
                        !atomic_load_explicit(&heap->youngGcBlocked,
                                              memory_order_acquire)) {
                        (void)HelixCollector_CollectYoung(heap, isMutator);
                    }
                    bool ok = HelixCollector_CollectOld(heap, isMutator);
                    runAttempts++;
                    if (!helix_explicitGcCycleCompleted(heap, startMarkCycle,
                                                        startOldGcCount,
                                                        startFullGcCount) &&
                        !atomic_load_explicit(&heap->bgShutdown,
                                              memory_order_acquire)) {
                        if (atomic_load_explicit(&heap->oldGcActive,
                                                 memory_order_acquire)) {
                            needWaitForBgOld = true;
                        } else if (!ok || runAttempts >= 2U) {
                            HelixCollector_CollectFullSTW(heap, isMutator,
                                                          false);
                        }
                    }
                }
            }
            atomic_store_explicit(&heap->explicitGcActive, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
            if (needWaitForBgOld) {
                helix_waitExplicitGcProgress(heap, startMarkCycle,
                                             startOldGcCount, startFullGcCount,
                                             isMutator);
            }
        } else {
            helix_waitExplicitGcProgress(heap, startMarkCycle, startOldGcCount,
                                         startFullGcCount, isMutator);
        }
    }
    HelixCollector_InvokePendingWeakRefCallback(heap, isMutator);
}

SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, bool, helixInWeakRefCallback,
                       false);
#define helixInWeakRefCallback SN_THREAD_LOCAL(helixInWeakRefCallback)

bool HelixCollector_IsInWeakRefCallback(void) { return helixInWeakRefCallback; }

static inline uint64_t helixBumpWeakRefWakeEpoch(HelixHeap *heap) {
    uint64_t cur =
        atomic_load_explicit(&heap->weakRefWakeEpoch, memory_order_relaxed);
    for (;;) {
        uint64_t next = (cur == UINT64_MAX) ? 1ULL : (cur + 1ULL);
        if (atomic_compare_exchange_weak_explicit(&heap->weakRefWakeEpoch, &cur,
                                                  next, memory_order_seq_cst,
                                                  memory_order_relaxed)) {
            return next;
        }
    }
}

NOINLINE void HelixCollector_SignalWeakRefsCollected(HelixHeap *heap) {
    if (heap == NULL || !HelixHeap_AcquireWeakWakeUser(heap))
        return;
    (void)helixBumpWeakRefWakeEpoch(heap);
    if (atomic_load_explicit(&heap->weakRefWaiters, memory_order_seq_cst) >
        0U) {
        helix_mutex_lock(&heap->weakRefWakeLock);
        helix_cond_broadcast(&heap->weakRefWakeCond);
        helix_mutex_unlock(&heap->weakRefWakeLock);
    }
    HelixHeap_ReleaseWeakWakeUser(heap);
}

NOINLINE void
HelixCollector_InvokePendingWeakRefCallback(HelixHeap *heap,
                                            bool callerIsMutator) {
    if (!atomic_load_explicit(&heap->weakRefsCollectedPending,
                              memory_order_acquire))
        return;
    if (!callerIsMutator) {
        // Non-mutator GC threads cannot execute managed Scala callbacks inline;
        // wake any parked `@blocking` ReferenceRegistry handler directly in C
        // while keeping `weakRefsCollectedPending` armed for single-threaded or
        // pre-handler mutator slow-path delivery.
        HelixCollector_SignalWeakRefsCollected(heap);
        return;
    }
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || !currentThreadInfo.isInitialized ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed ||
        atomic_load_explicit(&self->gcEntryStackTop, memory_order_relaxed) !=
            0 ||
        helixInWeakRefCallback) {
        HelixCollector_SignalWeakRefsCollected(heap);
        return;
    }
    if (!atomic_exchange_explicit(&heap->weakRefsCollectedPending, false,
                                  memory_order_acq_rel))
        return;
    WeakReferencesCollectedCallback cb =
        atomic_load_explicit(&heap->weakRefCallback, memory_order_acquire);
    if (cb != NULL) {
        HelixLockdep_AssertNoLocksHeld("weakRefCallback");
        helixInWeakRefCallback = true;
        HelixManagedEntry_KeepFrames(self);
        cb();
        helixInWeakRefCallback = false;
    } else {
        HelixCollector_SignalWeakRefsCollected(heap);
    }
}

NOINLINE void helix_visitCardObjectInOldCSetForYoung(
    HelixHeap *heap, Object *srcObj, uintptr_t cardStart, uintptr_t cardEnd,
    bool checkOverlap, bool includeSoftReferent, HelixSlotVisitor visitor,
    YoungSlotCtx *yctx) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(srcObj);
    if (UNLIKELY(h == 0))
        return;
    if (HelixObject_IsForwardedWord(h)) {
        Object *first = HelixObject_ForwardedAddr(h);
        if (UNLIKELY(!HelixHeap_ContainsPtr(heap, first)))
            return;
        Object *copy = HelixObject_ResolveForwarded(first);
        if (UNLIKELY(!HelixHeap_ContainsPtr(heap, copy)))
            return;
        uintptr_t ch = HelixObject_LoadHeaderAcquire(copy);
        if (UNLIKELY(ch == 0 || HelixObject_IsForwardedWord(ch)))
            return;
        size_t sz = HelixObject_SizeFromHeader(copy, ch);
        uintptr_t srcAddr = (uintptr_t)srcObj;
        if (checkOverlap && srcAddr + sz <= cardStart)
            return;
        size_t loOff =
            (cardStart > srcAddr) ? (size_t)(cardStart - srcAddr) : 0U;
        size_t hiOff = (cardEnd > srcAddr) ? (size_t)(cardEnd - srcAddr) : 0U;
        if (hiOff > sz)
            hiOff = sz;
        if (loOff >= hiOff)
            return;
        bool savedDirect = false;
        size_t savedLastCard = SIZE_MAX;
        if (yctx != NULL) {
            savedDirect = yctx->markSlotCardDirectly;
            savedLastCard = yctx->lastDirtyCard;
            yctx->markSlotCardDirectly = true;
            yctx->lastDirtyCard = SIZE_MAX;
        }
        uintptr_t copyAddr = (uintptr_t)copy;
        visitObjectPreciseSlotsRangeWithHeader(
            heap, copy, ch, copyAddr + loOff, copyAddr + hiOff,
            includeSoftReferent, HELIX_VISIT_YOUNG_CARD, visitor, (void *)yctx);
        if (yctx != NULL) {
            yctx->markSlotCardDirectly = savedDirect;
            yctx->lastDirtyCard = savedLastCard;
        }
        return;
    }
    if (checkOverlap) {
        size_t sz = HelixObject_SizeFromHeader(srcObj, h);
        if ((uintptr_t)srcObj + sz <= cardStart)
            return;
    }
    visitObjectPreciseSlotsRangeWithHeader(
        heap, srcObj, h, cardStart, cardEnd, includeSoftReferent,
        HELIX_VISIT_YOUNG_CARD, visitor, (void *)yctx);
}

void helix_scanYoungRangePreciseSlotsEx(
    HelixHeap *heap, uint32_t rIdx, uintptr_t rangeStart, uintptr_t rangeEnd,
    uintptr_t scanLimit, bool includeSoftReferent, HelixSlotVisitMode mode,
    bool oldLiveValid, HelixSlotVisitor visitor, void *ctx) {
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

    // When `oldLiveValid` is true and this pinned ANCHORS_ONLY Young region
    // predates the last Mark-Start (`r->tams > regionBase`), skip dead pre-TAMS
    // corpses (`liveBitmap == 0`) while still advancing `p` across their intact
    // object headers.
    bool filterLivePreTams = (mode == HELIX_VISIT_YOUNG_CARD ||
                              mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE) &&
                             oldLiveValid && HelixHeap_HasOldMetadata(heap) &&
                             heap->liveBitmap.words != NULL;
    uintptr_t preTams =
        filterLivePreTams ? atomic_load_explicit(&r->tams, memory_order_acquire)
                          : 0U;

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
            bool isFwd = HelixObject_IsForwardedWord(h);
            Rtti *rtti = NULL;
            size_t sz;
            if (UNLIKELY(isFwd)) {
                Object *first = HelixObject_ForwardedAddr(h);
                if (UNLIKELY(!HelixHeap_ContainsPtr(heap, first))) {
                    break;
                }
                Object *fwd = HelixObject_ResolveForwarded(first);
                if (UNLIKELY(!HelixHeap_ContainsPtr(heap, fwd))) {
                    break;
                }
                uintptr_t fh = HelixObject_LoadHeaderAcquire(fwd);
                if (UNLIKELY(fh == 0U || HelixObject_IsForwardedWord(fh))) {
                    break;
                }
                sz = HelixObject_SizeFromHeader(fwd, fh);
            } else {
                rtti = HelixObject_RttiFromHeader(h);
                size_t rawSize;
                if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
                    const ArrayHeader *ah = (const ArrayHeader *)obj;
                    rawSize = sizeof(ArrayHeader) +
                              (size_t)ah->length * Array_Stride(ah);
                } else {
                    rawSize = (size_t)rtti->size;
                }
                if (rawSize < sizeof(ObjectHeader)) {
                    rawSize = sizeof(ObjectHeader);
                }
                sz = Helix_AlignUp(rawSize, HELIX_ALLOC_ALIGNMENT);
            }
            if (sz < sizeof(ObjectHeader))
                break;
            size_t alignedSz = Helix_AlignUp(sz, HELIX_ALLOC_ALIGNMENT);
            if (!isFwd && p + alignedSz > rangeStart) {
                // Fast-skip pointer-free objects in-register using the
                // already-loaded `rtti->rt.flags` before touching `liveBitmap`
                // or entering `visitObjectPreciseSlotsRangeWithHeader`.
                // PITFALL: Inline-ref-map classes with `slotMask == 0` can
                // still be Weak/Soft/Phantom Reference subclasses whose
                // `referent` is visited via `RTTI_REFERENCE_KIND_MASK`; only
                // skip when `(flags & RTTI_REFERENCE_KIND_MASK) == 0`.
                int32_t flags = rtti->rt.flags;
                bool pointerFree;
                if (flags & RTTI_FLAG_IS_ARRAY) {
                    pointerFree = (flags & RTTI_ARRAY_SCAN_MASK) !=
                                  RTTI_ARRAY_SCAN_REFERENCES;
                } else {
                    pointerFree = HelixRtti_HasInlineRefMap(flags) &&
                                  HelixRtti_InlineRefSlotMask(flags) == 0U &&
                                  (flags & RTTI_REFERENCE_KIND_MASK) == 0;
                }
                if (!pointerFree &&
                    (!filterLivePreTams || p >= preTams ||
                     HelixBitmap_Test(&heap->liveBitmap,
                                      HelixHeap_GranuleIndex(heap, p)))) {
                    visitObjectPreciseSlotsRangeWithHeader(
                        heap, obj, h, rangeStart, rangeEnd, includeSoftReferent,
                        mode, visitor, ctx);
                }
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

void helix_scanYoungRangePreciseSlots(HelixHeap *heap, uint32_t rIdx,
                                      uintptr_t rangeStart, uintptr_t rangeEnd,
                                      uintptr_t scanLimit,
                                      bool includeSoftReferent,
                                      HelixSlotVisitMode mode,
                                      HelixSlotVisitor visitor, void *ctx) {
    bool oldLiveValid =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire) &&
        HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL;
    helix_scanYoungRangePreciseSlotsEx(heap, rIdx, rangeStart, rangeEnd,
                                       scanLimit, includeSoftReferent, mode,
                                       oldLiveValid, visitor, ctx);
}

#endif // defined(SCALANATIVE_GC_HELIX)

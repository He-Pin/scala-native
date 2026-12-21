#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollector.h"
#include "HelixBarrier.h"
#include "HelixObject.h"
#include "HelixRoots.h"
#include "HelixSimd.h"
#include "HelixSynchronizer.h"
#include "shared/GCHooks.h"
#include "shared/Log.h"
#include "shared/MemoryPools.h"
#include "shared/Time.h"
#include "shared/jmx.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

// Per-worker thread-local PLABs for GC worker evacuation.
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixAllocBuffer,
                       workerYoungPlab, {0, 0, 0, UINT32_MAX, 0});
#define workerYoungPlab SN_THREAD_LOCAL(workerYoungPlab)
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixAllocBuffer, workerOldPlab,
                       {0, 0, 0, UINT32_MAX, 0});
#define workerOldPlab SN_THREAD_LOCAL(workerOldPlab)

static void resetWorkerPlabs(HelixHeap *heap) {
    HelixHeap_RetirePlab(heap, &workerYoungPlab);
    HelixHeap_RetirePlab(heap, &workerOldPlab);
}

static bool shouldDeferReferenceKind(HelixHeap *heap, int32_t refKind) {
    if (refKind == 0)
        return false;
    if (refKind == RTTI_REFERENCE_KIND_SOFT) {
        return atomic_load_explicit(&heap->clearSoftReferences,
                                    memory_order_acquire);
    }
    return true; // Weak or Phantom
}

static void markObjectLive(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                           HelixLocalStack *youngStack,
                           HelixLocalStack *oldWeakStack,
                           HelixLocalSpanQueue *localSpans,
                           bool verifiedObjectStart);

static inline void helixCollectorCpuPause(void) {
#if defined(__aarch64__)
    __asm__ volatile("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ volatile("pause" ::: "memory");
#else
    thread_yield();
#endif
}

// =============================================================================
// Core Concurrent Object Evacuation (used by LVB slow path & GC workers)
// =============================================================================
typedef struct HelixYoungWorkerStats {
    uint64_t copiedBytes;
    uint64_t promotedBytes;
} HelixYoungWorkerStats;

typedef struct YoungSlotCtx {
    bool keepCardDirty;
    bool markSlotCardDirectly;
    size_t lastDirtyCard;
    bool oldMarkingActive;
    HelixLocalStack *youngStack;
    HelixLocalStack *youngWeakStack;
    HelixYoungWorkerStats *stats;
    HelixLocalStack *oldMarkStack;
    HelixLocalStack *oldWeakStack;
    HelixLocalSpanQueue *oldSpanQueue;
    HelixAllocBuffer *youngPlab;
    HelixAllocBuffer *oldPlab;
    bool sawYoungRef;
} YoungSlotCtx;

// O(1) Double Card Table swap strictly inside STW (inspired by JEP 522):
// exchanges the active mutator `cardTable` with the idle, zero-invariant
// `cardSnapshot` and refreshes the shared barrier state cache line in O(1)
// instead of performing an O(committedCards) copy+zero inside STW.
static inline void helixSwapCardTablesSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    heap->cardTable = heap->cardSnapshot;
    heap->cardSnapshot = prevActive;
    scalanative_GC_helix_card_table = heap->cardTable;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
}

// O(1) swap of the active mutator `cardTable` with the independent
// zero-invariant `oldGroupCardSnapshot` buffer strictly inside Init-Group-g
// STW. Young GC continues to use its own `cardSnapshot` swap.
static inline void helixSwapCardTableWithOldGroupSnapshotSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    heap->cardTable = heap->oldGroupCardSnapshot;
    heap->oldGroupCardSnapshot = prevActive;
    scalanative_GC_helix_card_table = heap->cardTable;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
}

// O(1) swap of the active mutator `cardTable` with the zero-invariant
// `oldGroupDrainCards` buffer strictly inside STW so Phase 4.3->4.4 concurrent
// pre-drain workers can scan and merge mutator-dirtied cards outside STW.
static inline void helixSwapCardTableWithDrainSTW(HelixHeap *heap) {
    uint8_t *prevActive = heap->cardTable;
    heap->cardTable = heap->oldGroupDrainCards;
    heap->oldGroupDrainCards = prevActive;
    scalanative_GC_helix_card_table = heap->cardTable;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
}

static inline void markCardsInByteTable(HelixHeap *heap, uint8_t *table,
                                        uintptr_t startAddr, size_t sizeBytes) {
    if (sizeBytes == 0 || !HelixHeap_ContainsAddr(heap, startAddr))
        return;
    uintptr_t endAddr = startAddr + sizeBytes - 1U;
    if (endAddr >= heap->heapBase + heap->heapMaxBytes) {
        endAddr = heap->heapBase + heap->heapMaxBytes - 1U;
    }
    size_t firstCard = HelixHeap_CardIndex(heap, startAddr);
    size_t lastCard = HelixHeap_CardIndex(heap, endAddr);
    for (size_t c = firstCard; c <= lastCard; c++) {
        atomic_store_explicit((_Atomic(uint8_t) *)&table[c], 1,
                              memory_order_release);
    }
}

static INLINE atomic_int_fast32_t *helixCurrentEvacStripe(HelixHeap *heap,
                                                          uint32_t domain) {
    // Hash stack address onto one of 64 cache-line-isolated stripes (works
    // identically for mutator threads, GC workers, and STW with zero TLS or
    // rwlock dependency).
    uintptr_t sp = (uintptr_t)&heap;
    size_t idx = ((sp >> 12) ^ (sp >> 18)) & (HELIX_EVAC_COPIER_STRIPES - 1U);
    return &heap->evacCopierStripes[domain][idx].count;
}

static NOINLINE void triggerEvacAbortQuiesce(HelixHeap *heap, uint32_t domain) {
    mutex_lock(&heap->evacAbortLock[domain]);
    if (atomic_load_explicit(&heap->evacAbortState[domain],
                             memory_order_relaxed) == HELIX_EVAC_NORMAL) {
        // Phase 1: announce abort with seq_cst so every future copier entering
        // its TryInstallForwarding critical section sees ABORTING and skips
        // forwarding.
        atomic_store_explicit(&heap->evacAbortState[domain],
                              HELIX_EVAC_ABORTING, memory_order_seq_cst);
        // Phase 2: wait for every thread already inside the 3-instruction
        // TryInstallForwarding critical section (no locks/allocs/safepoints) to
        // finish (~10ns). Once all 64 stripes reach 0, zero new forwarding
        // words can ever be installed for this domain's cycle.
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            while (
                atomic_load_explicit(&heap->evacCopierStripes[domain][i].count,
                                     memory_order_seq_cst) != 0) {
                thread_yield();
            }
        }
        atomic_store_explicit(&heap->evacAbortState[domain],
                              HELIX_EVAC_QUIESCED, memory_order_seq_cst);
    }
    mutex_unlock(&heap->evacAbortLock[domain]);
}

static NOINLINE Object *handleEvacAbortReturn(HelixHeap *heap,
                                              HelixRegion *srcRegion,
                                              Object *obj, uint32_t domain) {
    // Wait until all in-flight TryInstallForwarding CASes have quiesced so if
    // any sibling thread forwarded `obj` just before abort, we observe and
    // return `fwd` instead of exposing a forwarded shell whose header
    // scrubForwardedShellsInPinnedRegionSTW will zero at STW.
    while (atomic_load_explicit(&heap->evacAbortState[domain],
                                memory_order_acquire) == HELIX_EVAC_ABORTING) {
        thread_yield();
    }
    uintptr_t finalH = HelixObject_LoadHeaderAcquire(obj);
    if (HelixObject_IsForwardedWord(finalH)) {
        return HelixObject_ForwardedAddr(finalH);
    }
    HelixRegion_SetCyclePinBits(srcRegion,
                                domain == HELIX_EVAC_DOMAIN_YOUNG
                                    ? HELIX_CYCLE_PIN_YOUNG
                                    : HELIX_CYCLE_PIN_OLD_GROUP,
                                true);
    return obj;
}

static Object *
evacuateObjectImpl(HelixHeap *heap, Object *obj, HelixAllocBuffer *youngPlab,
                   HelixAllocBuffer *oldPlab, YoungSlotCtx *youngCtx,
                   bool inOldPhase4EvacWorker, bool *outWonCopy) {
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

    const uint32_t evacDomain = (csetTag == HELIX_CSET_OLD)
                                    ? HELIX_EVAC_DOMAIN_OLD
                                    : HELIX_EVAC_DOMAIN_YOUNG;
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
        return handleEvacAbortReturn(heap, srcRegion, obj, evacDomain);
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
        // forwarders before returning an un-forwarded object pointer so no
        // sibling thread with a non-empty PLAB can later forward `obj` and turn
        // our returned pointer into a scrubbed zero-header shell.
        triggerEvacAbortQuiesce(heap, evacDomain);
        return handleEvacAbortReturn(heap, srcRegion, obj, evacDomain);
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
        return handleEvacAbortReturn(heap, srcRegion, obj, evacDomain);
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
                // Old object may still reference Young objects: dirty its
                // cards.
                HelixBarrier_MarkCardsRange(heap, (uintptr_t)copy, size);
                // Co-running: notify concurrent Old marking about promoted
                // object.
                if (atomic_load_explicit(&heap->oldMarkingActive,
                                         memory_order_acquire)) {
                    if (youngCtx != NULL && youngCtx->oldMarkStack != NULL) {
                        HelixLocalStack_Push(youngCtx->oldMarkStack,
                                             (void *)copy);
                    } else {
                        void *item = (void *)copy;
                        HelixWorkQueue_PushItems(&heap->oldMarkQueue, &item, 1);
                    }
                }
            }
            // Enqueue for single-phase young traversal & child reference
            // update (fast L1 local stack for GC workers, shared queue for
            // LVB).
            if (youngCtx != NULL && youngCtx->youngStack != NULL) {
                HelixLocalStack_Push(youngCtx->youngStack, (void *)copy);
            } else {
                void *item = (void *)copy;
                HelixWorkQueue_PushItems(&heap->youngWorkQueue, &item, 1);
            }
            if (UNLIKELY(
                    shouldDeferReferenceKind(heap, Rtti_ReferenceKind(rtti)))) {
                if (youngCtx != NULL && youngCtx->youngWeakStack != NULL) {
                    HelixLocalStack_Push(youngCtx->youngWeakStack,
                                         (void *)copy);
                } else {
                    void *item = (void *)copy;
                    HelixWorkQueue_PushItems(&heap->youngWeakRefQueue, &item,
                                             1);
                }
                // Co-running (Paper Section 5.6): if this surviving Reference
                // was evacuated out of Young CSet before workerOldMark visited
                // it, register its To-Space copy in oldWeakRefQueue so Old
                // WeakProc still clears/updates any Old referent.
                if (atomic_load_explicit(&heap->oldMarkingActive,
                                         memory_order_acquire)) {
                    if (youngCtx != NULL && youngCtx->oldWeakStack != NULL) {
                        HelixLocalStack_Push(youngCtx->oldWeakStack,
                                             (void *)copy);
                    } else {
                        void *item = (void *)copy;
                        HelixWorkQueue_PushItems(&heap->oldWeakRefQueue, &item,
                                                 1);
                    }
                }
            }
        } else {
            if (inOldPhase4EvacWorker) {
                // Phase 4.2 worker copy: mark oldDeltaCards for parallel
                // Phase 4.3 reference updating and the independent
                // oldGroupCardSnapshot for post-Group Old-to-Young restoration.
                markCardsInByteTable(heap, heap->oldDeltaCards, (uintptr_t)copy,
                                     size);
                markCardsInByteTable(heap, heap->oldGroupCardSnapshot,
                                     (uintptr_t)copy, size);
            } else if (atomic_load_explicit(&heap->phase,
                                            memory_order_relaxed) ==
                       HELIX_PHASE_OLD_EVAC_GROUP) {
                // Late mutator LVB / youngVisitSlot copy of an Old Group-g
                // object: enqueue for Phase 4.3b/Finish-Group outgoing Group-g
                // slot updating and synchronously dirty the copy's card range
                // in the active cardTable (Window A: covers an Init-Young
                // cardSnapshot swap that happens before oldLvbCopyQueue is
                // drained).
                markCardsInByteTable(heap, heap->cardTable, (uintptr_t)copy,
                                     size);
                void *item = (void *)copy;
                HelixWorkQueue_PushItems(&heap->oldLvbCopyQueue, &item, 1);
            }
            // Window B: any Old To-Space copy published while the YOUNG
            // evacActive bit is armed must be traversed by the current Young
            // cycle (plus weak fixed point registration if it is a Reference).
            if (UNLIKELY(
                    (atomic_load_explicit(
                         (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                         memory_order_acquire) &
                     HELIX_EVAC_ACTIVE_YOUNG) != 0)) {
                if (youngCtx != NULL && youngCtx->youngStack != NULL) {
                    HelixLocalStack_Push(youngCtx->youngStack, (void *)copy);
                } else {
                    void *item = (void *)copy;
                    HelixWorkQueue_PushItems(&heap->youngWorkQueue, &item, 1);
                }
                if (UNLIKELY(shouldDeferReferenceKind(
                        heap, Rtti_ReferenceKind(rtti)))) {
                    if (youngCtx != NULL && youngCtx->youngWeakStack != NULL) {
                        HelixLocalStack_Push(youngCtx->youngWeakStack,
                                             (void *)copy);
                    } else {
                        void *item = (void *)copy;
                        HelixWorkQueue_PushItems(&heap->youngWeakRefQueue,
                                                 &item, 1);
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
    return evacuateObjectImpl(heap, obj, youngPlab, oldPlab, NULL, false, NULL);
}

// =============================================================================
// Precise Field Iteration Helpers (for whole object or 512B card slice)
// =============================================================================
typedef void (*HelixSlotVisitor)(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                 Object *owner, void *ctx);

typedef enum HelixSlotVisitMode {
    HELIX_VISIT_STRONG = 0,
    HELIX_VISIT_YOUNG_CARD = 1,
    HELIX_VISIT_ALL_REFS_FOR_UPDATE = 2
} HelixSlotVisitMode;

static INLINE void
visitObjectPreciseSlotsRange(HelixHeap *heap, Object *obj, uintptr_t rangeStart,
                             uintptr_t rangeEnd, bool includeSoftReferent,
                             HelixSlotVisitMode mode, HelixSlotVisitor visitor,
                             void *ctx) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0))
        return;
    const bool youngCardScan = (mode == HELIX_VISIT_YOUNG_CARD);
    Object *srcObj = obj;
    Object *canonical = obj;
    bool redirected = false;
    if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
        if (!youngCardScan || !HelixHeap_ContainsPtr(heap, obj))
            return;
        uint32_t srcR = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        if (srcR >= HelixHeap_CommittedRegions(heap))
            return;
        uint8_t srcCset = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[srcR], memory_order_acquire);
        if (srcCset != HELIX_CSET_OLD ||
            !atomic_load_explicit(&heap->oldGroupEvacActive,
                                  memory_order_acquire))
            return;
        // Forwarded Old Group shell: redirect the card-slice scan onto the
        // canonical Old To-Space copy with [loOff, hiOff) offset mapping so
        // cross-card objects/arrays keep their outgoing Young references
        // closed.
        Object *fwd =
            HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(h));
        if (!HelixHeap_ContainsPtr(heap, fwd))
            return;
        canonical = fwd;
        redirected = true;
    } else if (youngCardScan && HelixHeap_ContainsPtr(heap, obj)) {
        uint32_t srcR = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        if (srcR < HelixHeap_CommittedRegions(heap)) {
            uint8_t srcCset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[srcR],
                                     memory_order_acquire);
            if (srcCset == HELIX_CSET_OLD &&
                atomic_load_explicit(&heap->oldGroupEvacActive,
                                     memory_order_acquire)) {
                if (!HelixCollector_IsObjectLiveAfterOldMark(heap, obj))
                    return;
                YoungSlotCtx *yctx = (YoungSlotCtx *)ctx;
                bool won = false;
                Object *res = evacuateObjectImpl(
                    heap, obj, yctx != NULL ? yctx->youngPlab : NULL,
                    yctx != NULL ? yctx->oldPlab : NULL, yctx, false, &won);
                if (res != obj && HelixHeap_ContainsPtr(heap, res)) {
                    canonical = res;
                    redirected = true;
                }
            }
        }
    }
    if (redirected) {
        uintptr_t srcBase = (uintptr_t)srcObj;
        uintptr_t dstBase = (uintptr_t)canonical;
        uintptr_t newStart = (rangeStart <= srcBase)
                                 ? dstBase
                                 : dstBase + (rangeStart - srcBase);
        uintptr_t newEnd =
            (rangeEnd == UINTPTR_MAX)
                ? UINTPTR_MAX
                : (rangeEnd > srcBase ? dstBase + (rangeEnd - srcBase)
                                      : dstBase);
        if (youngCardScan && ctx != NULL) {
            YoungSlotCtx *orig = (YoungSlotCtx *)ctx;
            YoungSlotCtx local = *orig;
            local.keepCardDirty = false;
            local.sawYoungRef = false;
            visitObjectPreciseSlotsRange(heap, canonical, newStart, newEnd,
                                         includeSoftReferent, mode, visitor,
                                         &local);
            if (local.sawYoungRef) {
                uintptr_t ch = HelixObject_LoadHeaderAcquire(canonical);
                if (ch != 0 && !HelixObject_IsForwardedWord(ch)) {
                    size_t csize = HelixObject_SizeFromHeader(canonical, ch);
                    if (csize >= sizeof(ObjectHeader)) {
                        uintptr_t cEnd = dstBase + csize;
                        uintptr_t clampLo =
                            newStart > dstBase ? newStart : dstBase;
                        uintptr_t clampHi = newEnd < cEnd ? newEnd : cEnd;
                        if (clampLo < clampHi) {
                            markCardsInByteTable(heap, heap->cardTable,
                                                 clampLo, clampHi - clampLo);
                            markCardsInByteTable(heap, heap->oldDeltaCards,
                                                 clampLo, clampHi - clampLo);
                        }
                    }
                }
            }
            orig->sawYoungRef = orig->sawYoungRef || local.sawYoungRef;
            if (local.keepCardDirty)
                orig->keepCardDirty = true;
        } else {
            visitObjectPreciseSlotsRange(heap, canonical, newStart, newEnd,
                                         includeSoftReferent, mode, visitor,
                                         ctx);
        }
        return;
    }
    h = HelixObject_LoadHeaderAcquire(srcObj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return;
    Rtti *rtti = HelixObject_RttiFromHeader(h);

    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            uintptr_t elemsStart = (uintptr_t)(ah + 1);
            uintptr_t elemsEnd =
                elemsStart + (size_t)ah->length * sizeof(uintptr_t);
            uintptr_t lo = elemsStart > rangeStart ? elemsStart : rangeStart;
            uintptr_t hi = elemsEnd < rangeEnd ? elemsEnd : rangeEnd;
            if (lo < hi) {
                size_t firstIdx = (lo - elemsStart) / sizeof(uintptr_t);
                size_t lastIdx = (hi - elemsStart + sizeof(uintptr_t) - 1) /
                                 sizeof(uintptr_t);
                if (lastIdx > (size_t)ah->length)
                    lastIdx = (size_t)ah->length;
                _Atomic(uintptr_t) *elems = (_Atomic(uintptr_t) *)elemsStart;
                for (size_t i = firstIdx; i < lastIdx; i++) {
                    visitor(heap, &elems[i], obj, ctx);
                }
            }
        }
        return;
    }

    int32_t *offsets = rtti->refFieldOffsets;
    for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
        uintptr_t slotAddr = (uintptr_t)obj + (size_t)offsets[i];
        if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
            visitor(heap, (_Atomic(uintptr_t) *)slotAddr, obj, ctx);
        }
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    if (refKind != 0) {
        uintptr_t slotAddr = (uintptr_t)HelixObject_ReferentSlot(obj);
        if (slotAddr >= rangeStart && slotAddr < rangeEnd) {
            if (mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE ||
                (refKind == RTTI_REFERENCE_KIND_SOFT && includeSoftReferent)) {
                visitor(heap, (_Atomic(uintptr_t) *)slotAddr, obj, ctx);
            } else if (mode == HELIX_VISIT_YOUNG_CARD) {
                // Old/pinned Reference pointing into Young CSet must be
                // updated (if referent survives) or cleared (if dead) at STW.
                uintptr_t val = atomic_load_explicit(
                    (_Atomic(uintptr_t) *)slotAddr, memory_order_acquire);
                if (val != 0 && HelixHeap_ContainsAddr(heap, val)) {
                    uint32_t targetR = HelixHeap_RegionIndex(heap, val);
                    uint8_t targetCset = atomic_load_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[targetR],
                        memory_order_acquire);
                    if (targetCset == HELIX_CSET_YOUNG ||
                        (targetCset == HELIX_CSET_OLD &&
                         atomic_load_explicit(&heap->oldGroupEvacActive,
                                              memory_order_acquire))) {
                        YoungSlotCtx *yctx = (YoungSlotCtx *)ctx;
                        if (yctx != NULL && yctx->youngWeakStack != NULL) {
                            HelixLocalStack_Push(yctx->youngWeakStack,
                                                 (void *)obj);
                        } else {
                            void *item = (void *)obj;
                            HelixWorkQueue_PushItems(&heap->youngWeakRefQueue,
                                                     &item, 1);
                        }
                    }
                }
            }
        }
    }
}

static INLINE void visitObjectPreciseSlots(HelixHeap *heap, Object *obj,
                                           bool includeSoftReferent,
                                           HelixSlotVisitor visitor,
                                           void *ctx) {
    visitObjectPreciseSlotsRange(heap, obj, 0, UINTPTR_MAX, includeSoftReferent,
                                 HELIX_VISIT_STRONG, visitor, ctx);
}

// Linear O(N) scan of Young TLAB-slice objects overlapping [rangeStart,
// rangeEnd) inside a HELIX_REGION_YOUNG region (whose allocBitmap stores
// 512B-aligned TLAB-slice anchor bits rather than per-object bits).
static void scanYoungRangePreciseSlots(HelixHeap *heap, uint32_t rIdx,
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

// Iterate every valid published object overlapping 512B card `cardIdx`,
// invoking `visitor` on all precise reference slots falling inside that card.
// When `scanLimit != 0`, stop scanning at `scanLimit` (e.g. snapshotted `tams`
// for concurrent Phase 3/4b scanning so active mutator TLABs are never read).
static INLINE void scanCardPreciseSlots(HelixHeap *heap, size_t cardIdx,
                                        uintptr_t scanLimit,
                                        bool includeSoftReferent,
                                        HelixSlotVisitMode mode,
                                        HelixSlotVisitor visitor, void *ctx) {
    uintptr_t cardStart = HelixHeap_AddrForCard(heap, cardIdx);
    uintptr_t cardEnd = cardStart + HELIX_CARD_SIZE;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, cardStart);
    if (rIdx >= HelixHeap_CommittedRegions(heap))
        return;

    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (HelixRegion_IsInactiveState(st))
        return;

    if (st == HELIX_REGION_HUMONGOUS_START ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        Object *hum = HelixHeap_FindObjectContaining(heap, cardStart);
        if (hum != NULL) {
            visitObjectPreciseSlotsRange(heap, hum, cardStart, cardEnd,
                                         includeSoftReferent, mode, visitor,
                                         ctx);
        }
        return;
    }

    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
        HELIX_BM_FULL) {
        scanYoungRangePreciseSlots(heap, rIdx, cardStart, cardEnd, scanLimit,
                                   includeSoftReferent, mode, visitor, ctx);
        return;
    }

    uintptr_t regionBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t regionTop =
        scanLimit != 0 ? scanLimit
                       : atomic_load_explicit(&r->top, memory_order_acquire);
    if (cardStart >= regionTop)
        return;
    if (cardEnd > regionTop)
        cardEnd = regionTop;

    bool filterLiveOld =
        (mode == HELIX_VISIT_ALL_REFS_FOR_UPDATE && st == HELIX_REGION_OLD);
    uintptr_t oldTams =
        filterLiveOld ? atomic_load_explicit(&r->tams, memory_order_acquire)
                      : 0;

    // 1. Check if an object starting before cardStart spans into this card.
    size_t minGranule = HelixHeap_GranuleIndex(heap, regionBase);
    size_t cardStartGranule = HelixHeap_GranuleIndex(heap, cardStart);
    if (cardStartGranule > minGranule) {
        size_t prevGranule = 0;
        if (HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule,
                                    cardStartGranule - 1, &prevGranule)) {
            Object *prevObj =
                (Object *)HelixHeap_AddrForGranule(heap, prevGranule);
            if (!filterLiveOld || (uintptr_t)prevObj >= oldTams ||
                HelixBitmap_Test(&heap->liveBitmap, prevGranule)) {
                uintptr_t h = HelixObject_LoadHeaderAcquire(prevObj);
                if (LIKELY(h != 0)) {
                    bool forwarded = HelixObject_IsForwardedWord(h);
                    size_t sz = 0;
                    if (!forwarded) {
                        sz = HelixObject_SizeFromHeader(prevObj, h);
                    } else if (mode == HELIX_VISIT_YOUNG_CARD) {
                        Object *canon = HelixObject_ResolveForwarded(
                            HelixObject_ForwardedAddr(h));
                        if (HelixHeap_ContainsPtr(heap, canon)) {
                            uintptr_t ch = HelixObject_LoadHeaderAcquire(canon);
                            if (ch != 0 && !HelixObject_IsForwardedWord(ch)) {
                                sz = HelixObject_SizeFromHeader(canon, ch);
                            }
                        }
                    }
                    if (sz > 0 && (uintptr_t)prevObj + sz > cardStart) {
                        visitObjectPreciseSlotsRange(
                            heap, prevObj, cardStart, cardEnd,
                            includeSoftReferent, mode, visitor, ctx);
                    }
                }
            }
        }
    }

    // 2. Visit all objects starting inside [cardStart, cardEnd).
    // During Old Phase 3/4, skip dead pre-TAMS Old objects directly via
    // liveBitmap so dead Old slots never scan or resurrect dead Group-g graphs.
    size_t curGranule = cardStartGranule;
    size_t endGranule = HelixHeap_GranuleIndex(heap, cardEnd);
    size_t found = 0;
    if (filterLiveOld && cardStart < oldTams) {
        uintptr_t splitAddr = cardEnd < oldTams ? cardEnd : oldTams;
        size_t splitGranule = HelixHeap_GranuleIndex(heap, splitAddr);
        while (HelixBitmap_FindNextSet(&heap->liveBitmap, curGranule,
                                       splitGranule, &found)) {
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
            visitObjectPreciseSlotsRange(heap, obj, cardStart, cardEnd,
                                         includeSoftReferent, mode, visitor,
                                         ctx);
            curGranule = found + 1;
        }
        curGranule = splitGranule;
    }
    while (HelixBitmap_FindNextSet(&heap->allocBitmap, curGranule, endGranule,
                                   &found)) {
        Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
        visitObjectPreciseSlotsRange(heap, obj, cardStart, cardEnd,
                                     includeSoftReferent, mode, visitor, ctx);
        curGranule = found + 1;
    }
}

// =============================================================================
// Special Objects (BlobArrays & ObjectTracer owners) Conservative Scanning
// =============================================================================
typedef struct SpecialScanCtx {
    HelixHeap *heap;
    bool pinRegions;
    bool skipAboveTams;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onObj;
    void *userCtx;
} SpecialScanCtx;

static inline uint8_t helixCyclePinBitsForFilter(HelixRootFilter filter) {
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY)
        return HELIX_CYCLE_PIN_YOUNG;
    if (filter == HELIX_ROOT_FILTER_OLD_GROUP)
        return HELIX_CYCLE_PIN_OLD_GROUP;
    return HELIX_CYCLE_PIN_ALL;
}

static inline bool helixRootFilterSkipRegion(HelixRegion *r,
                                             HelixRootFilter filter,
                                             int32_t filterGroupId,
                                             bool pinRegions, bool hasOnObj) {
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        return (st != HELIX_REGION_YOUNG &&
                st != HELIX_REGION_YOUNG_SURVIVOR) ||
               HelixRegion_IsPinned(r);
    }
    if (filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        return st != HELIX_REGION_OLD ||
               atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                   filterGroupId ||
               HelixRegion_IsPinned(r);
    }
    return pinRegions && !hasOnObj && HelixRegion_IsPinned(r);
}

static void scanSpecialConservativeRange(void *rawCtx, void *low, void *high) {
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
                    HelixRegion_SetCyclePinBits(
                        &heap->regions[objRIdx],
                        helixCyclePinBitsForFilter(ctx->filter), true);
                }
                if (ctx->onObj != NULL) {
                    ctx->onObj(heap, obj, ctx->userCtx);
                }
            }
        }
    }
}

static void acquireGcCycleLock(HelixHeap *heap, bool callerIsMutator) {
    if (!callerIsMutator) {
        mutex_lock(&heap->gcCycleLock);
        return;
    }
    while (!mutex_tryLock(&heap->gcCycleLock)) {
        scalanative_GC_yield();
        thread_yield();
    }
}

static void waitYoungGcIdle(HelixHeap *heap, bool callerIsMutator) {
    while (atomic_load_explicit(&heap->youngGcActive, memory_order_seq_cst)) {
        if (callerIsMutator) {
            scalanative_GC_yield();
        }
        thread_yield();
    }
}

static void
scanObjectConservativeFields(HelixHeap *heap, Object *obj, bool pinRegions,
                             bool allowObjectTracer, bool skipAboveTams,
                             HelixRootFilter filter, int32_t filterGroupId,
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
            scanSpecialConservativeRange(&sctx, start, start + limit);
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
                    HelixRegion_SetCyclePinBits(
                        &heap->regions[rIdx],
                        helixCyclePinBitsForFilter(filter), true);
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
            trace((void **)obj->fields, scanSpecialConservativeRange, &sctx);
        }
    }
}

static void scanAllSpecialObjects(HelixHeap *heap, bool pinRegions,
                                  HelixRootFilter filter, int32_t filterGroupId,
                                  HelixRootObjectCallback onObj,
                                  void *userCtx) {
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
        scanObjectConservativeFields(heap, obj, pinRegions, true, false, filter,
                                     filterGroupId, onObj, userCtx);
    }
    mutex_unlock(&heap->specialObjectsLock);
}

// Update moved specialObjects (e.g. virtual-thread SuspendedStacks evacuated
// out of CSet) and prune dead unforwarded Young CSet entries BEFORE freeing
// CSet regions at STW.
static void updateAndPruneSpecialObjectsSTW(HelixHeap *heap, uint8_t csetTag,
                                            bool pruneUnforwarded) {
    mutex_lock(&heap->specialObjectsLock);
    size_t writeIdx = 0;
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        Object *obj = heap->specialObjects[i];
        if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
            continue;
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        if (heap->csetTable[rIdx] == csetTag) {
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (HelixObject_IsForwardedWord(h)) {
                heap->specialObjects[writeIdx++] = HelixObject_ForwardedAddr(h);
            } else if (!pruneUnforwarded ||
                       HelixRegion_IsPinned(&heap->regions[rIdx])) {
                heap->specialObjects[writeIdx++] = obj;
            }
            // Else: unforwarded in unpinned CSet region being freed -> dead!
        } else {
            heap->specialObjects[writeIdx++] = obj;
        }
    }
    heap->specialObjectCount = writeIdx;
    mutex_unlock(&heap->specialObjectsLock);
}

// =============================================================================
// WeakReferences & WeakSlots Updating / Nullification (Paper Section 4.4)
// =============================================================================
static void workerYoungWeakProc(HelixHeap *heap) {
    HelixAllocBuffer weakOldPlab = {0, 0, 0, UINT32_MAX, 0};
    bool oldGroupActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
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
            _Atomic(uintptr_t) *refSlot = HelixObject_ReferentSlot(refObj);
            uintptr_t val = atomic_load_explicit(refSlot, memory_order_acquire);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            uint8_t targetCset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire);

            if (targetCset == HELIX_CSET_YOUNG) {
                uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                if (HelixObject_IsForwardedWord(h)) {
                    // Referent survived and moved: CAS-update weak referent
                    // slot so a concurrent mutator clear() is never
                    // overwritten.
                    Object *newRef = HelixObject_ForwardedAddr(h);
                    uintptr_t expected = val;
                    if (atomic_compare_exchange_strong_explicit(
                            refSlot, &expected, (uintptr_t)newRef,
                            memory_order_release, memory_order_relaxed)) {
                        HelixBarrier_MarkCardsRange(heap, (uintptr_t)refSlot,
                                                    sizeof(uintptr_t));
                    }
                } else if (!HelixRegion_IsPinned(&heap->regions[rIdx])) {
                    // Referent not reached strongly and not in a rescued pinned
                    // region -> clear weak reference atomically.
                    uintptr_t expected = val;
                    if (atomic_compare_exchange_strong_explicit(
                            refSlot, &expected, 0, memory_order_release,
                            memory_order_relaxed)) {
                        atomic_store_explicit(&heap->weakRefsCollectedPending,
                                              true, memory_order_release);
                    }
                } else {
                    // Emergency-pinned Young region stays in place; keep card
                    // dirty in case refObj resides in Old.
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)refSlot,
                                                sizeof(uintptr_t));
                }
            } else if (targetCset == HELIX_CSET_OLD && oldGroupActive) {
                Object *target = (Object *)val;
                if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                    // Dead after Old Mark: nullify referent, never resurrect
                    // dead Old Group graph.
                    uintptr_t expected = val;
                    if (atomic_compare_exchange_strong_explicit(
                            refSlot, &expected, 0, memory_order_release,
                            memory_order_relaxed)) {
                        atomic_store_explicit(&heap->weakRefsCollectedPending,
                                              true, memory_order_release);
                    }
                } else {
                    bool won = false;
                    Object *resolved = evacuateObjectImpl(
                        heap, target, NULL, &weakOldPlab, NULL, false, &won);
                    if (resolved != target &&
                        HelixHeap_ContainsPtr(heap, resolved)) {
                        uintptr_t expected = val;
                        if (atomic_compare_exchange_strong_explicit(
                                refSlot, &expected, (uintptr_t)resolved,
                                memory_order_release, memory_order_relaxed)) {
                            HelixBarrier_MarkCardsRange(
                                heap, (uintptr_t)refSlot, sizeof(uintptr_t));
                        }
                    } else if (resolved == target &&
                               !HelixRegion_IsPinned(&heap->regions[rIdx])) {
                        // Abort-quiesced evacuation pins the source region in
                        // handleEvacAbortReturn; if still unpinned, retry
                        // later.
                    }
                }
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->youngWeakRefQueue, chunk);
    }
    HelixHeap_RetirePlab(heap, &weakOldPlab);
}

static void processYoungWeakSlotsSTW(HelixHeap *heap) {
    // Update or clear unbarriered external WeakSlots pointing into Young CSet
    // (and live Old Group CSet referents while oldGroupEvacActive) strictly
    // inside STW so mutators cannot observe dying WeakSlot entries.
    HelixAllocBuffer weakOldPlab = {0, 0, 0, UINT32_MAX, 0};
    bool oldGroupActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
        void **slots = heap->weakSlotRegions[r].slots;
        size_t count = heap->weakSlotRegions[r].count;
        for (size_t i = 0; i < count; i++) {
            uintptr_t val = (uintptr_t)slots[i];
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            uint8_t cset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire);
            if (cset == HELIX_CSET_YOUNG) {
                uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
                if (HelixObject_IsForwardedWord(h)) {
                    slots[i] = (void *)HelixObject_ForwardedAddr(h);
                } else if (!HelixRegion_IsPinned(&heap->regions[rIdx])) {
                    slots[i] = NULL;
                }
            } else if (cset == HELIX_CSET_OLD && oldGroupActive) {
                Object *target = (Object *)val;
                if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                    slots[i] = NULL;
                } else {
                    bool won = false;
                    Object *resolved = evacuateObjectImpl(
                        heap, target, NULL, &weakOldPlab, NULL, false, &won);
                    if (resolved != target &&
                        HelixHeap_ContainsPtr(heap, resolved)) {
                        slots[i] = (void *)resolved;
                    }
                }
            }
        }
    }
    HelixHeap_RetirePlab(heap, &weakOldPlab);
}

static void updateWeakRefsAfterGroupEvacSTW(HelixHeap *heap) {
    // Update WeakSlots pointing to objects evacuated in the finished Old group.
    for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
        void **slots = heap->weakSlotRegions[r].slots;
        size_t count = heap->weakSlotRegions[r].count;
        for (size_t i = 0; i < count; i++) {
            uintptr_t val = (uintptr_t)slots[i];
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            if (heap->csetTable[rIdx] != HELIX_CSET_OLD)
                continue;
            uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
            if (HelixObject_IsForwardedWord(h)) {
                slots[i] = (void *)HelixObject_ForwardedAddr(h);
            }
        }
    }
}

// Recompute a region's permanentPinCount from live objects after full marking:
// pinned objects that died release their pin immediately so long-running online
// services never leak regions due to dead hashCode()/synchronized/Buffer
// objects.
static void recomputeRegionPermanentPinsSTW(HelixHeap *heap, HelixRegion *r) {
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

static void workerOldWeakProc(HelixHeap *heap) {
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(&heap->oldWeakRefQueue)) != NULL) {
        for (size_t i = 0; i < chunk->count; i++) {
            Object *refObj = (Object *)chunk->items[i];
            if (refObj == NULL)
                continue;
            refObj = HelixObject_ResolveForwarded(refObj);
            if (!HelixHeap_ContainsPtr(heap, refObj))
                continue;
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, refObj))
                continue;
            _Atomic(uintptr_t) *refSlot = HelixObject_ReferentSlot(refObj);
            uintptr_t val = atomic_load_explicit(refSlot, memory_order_acquire);
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            Object *target = HelixObject_ResolveForwarded((Object *)val);
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                uintptr_t expected = val;
                if (atomic_compare_exchange_strong_explicit(
                        refSlot, &expected, 0, memory_order_release,
                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                }
            } else {
                if (target != (Object *)val) {
                    uintptr_t expected = val;
                    atomic_compare_exchange_strong_explicit(
                        refSlot, &expected, (uintptr_t)target,
                        memory_order_release, memory_order_relaxed);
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
                    if (srcRegion != dstRegion) {
                        HelixCRDT_Record(
                            &heap->crdt,
                            HelixHeap_CardIndex(heap, (uintptr_t)refSlot),
                            dstRegion);
                    }
                }
            }
        }
        HelixWorkQueue_RecycleChunk(&heap->oldWeakRefQueue, chunk);
    }
}

static void processOldWeakSlotsAndSpecialsSTW(HelixHeap *heap) {
    // Update or clear unbarriered external WeakSlots strictly inside STW.
    for (size_t r = 0; r < heap->weakSlotRegionCount; r++) {
        void **slots = heap->weakSlotRegions[r].slots;
        size_t count = heap->weakSlotRegions[r].count;
        for (size_t i = 0; i < count; i++) {
            uintptr_t val = (uintptr_t)slots[i];
            if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
                continue;
            Object *target = HelixObject_ResolveForwarded((Object *)val);
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
                slots[i] = NULL;
            } else if (target != (Object *)val) {
                slots[i] = (void *)target;
            }
        }
    }

    // Prune dead specialObjects (BlobArrays / ObjectTracer owners).
    mutex_lock(&heap->specialObjectsLock);
    size_t writeIdx = 0;
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        Object *obj = heap->specialObjects[i];
        if (obj != NULL && HelixHeap_ContainsPtr(heap, obj) &&
            HelixCollector_IsObjectLiveAfterOldMark(heap, obj)) {
            heap->specialObjects[writeIdx++] = obj;
        }
    }
    heap->specialObjectCount = writeIdx;
    mutex_unlock(&heap->specialObjectsLock);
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
            if (!HelixRegion_IsPinned(&heap->regions[targetR])) {
                HelixRegion_SetCyclePinBits(&heap->regions[targetR],
                                            ctx->csetTag == HELIX_CSET_OLD
                                                ? HELIX_CYCLE_PIN_OLD_GROUP
                                                : HELIX_CYCLE_PIN_YOUNG,
                                            true);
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
static void rescuePinnedCSetRegionsSTW(HelixHeap *heap, uint8_t csetTag,
                                       const uint32_t *regionIds,
                                       uint32_t regionCount) {
    uint32_t pinnedCount = 0;
    for (uint32_t k = 0; k < regionCount; k++) {
        uint32_t rIdx = regionIds != NULL ? regionIds[k] : k;
        if (heap->csetTable[rIdx] != csetTag)
            continue;
        if (HelixRegion_IsPinned(&heap->regions[rIdx])) {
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
                !HelixRegion_IsPinned(&heap->regions[rIdx])) {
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

static void scrubForwardedShellsInPinnedRegionSTW(HelixHeap *heap,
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

// =============================================================================
// Phase Implementation: Single-Phase Concurrent Young GC (Paper Section 4.1)
// =============================================================================
static void youngRootCallback(HelixHeap *heap, Object *obj, void *ctx) {
    (void)heap;
    HelixLocalStack *stack = (HelixLocalStack *)ctx;
    HelixLocalStack_Push(stack, (void *)obj);
}

static INLINE void youngVisitSlot(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                  Object *owner, void *rawCtx) {
    (void)owner;
    YoungSlotCtx *ctx = (YoungSlotCtx *)rawCtx;
    uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;

    uint32_t targetRegionId = HelixHeap_RegionIndex(heap, val);
    // csetTable is immutable outside STW, so relaxed loads avoid ARM64 ldaprb.
    uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[targetRegionId],
        memory_order_relaxed);

    Object *resolved = (Object *)val;
    if (cset == HELIX_CSET_YOUNG) {
        resolved = evacuateObjectImpl(heap, (Object *)val, ctx->youngPlab,
                                      ctx->oldPlab, ctx, false, NULL);
        if (resolved != (Object *)val) {
            uintptr_t expected = val;
            atomic_compare_exchange_strong_explicit(
                slot, &expected, (uintptr_t)resolved, memory_order_release,
                memory_order_relaxed);
        }
    } else if (cset == HELIX_CSET_OLD &&
               UNLIKELY(atomic_load_explicit(&heap->oldGroupEvacActive,
                                             memory_order_acquire))) {
        // Bidirectional cross-generation closure: Young-scanned slots (e.g.
        // promoted/evacuated Young objects moving to regions
        // workerOldUpdateRefs may skip) resolve live HELIX_CSET_OLD targets to
        // canonical Old To-Space copies and CAS self-heal; dead Old targets are
        // never resurrected.
        Object *target = (Object *)val;
        if (HelixCollector_IsObjectLiveAfterOldMark(heap, target)) {
            bool won = false;
            resolved = evacuateObjectImpl(heap, target, ctx->youngPlab,
                                          ctx->oldPlab, ctx, false, &won);
            if (resolved != target && HelixHeap_ContainsPtr(heap, resolved)) {
                uintptr_t expected = val;
                atomic_compare_exchange_strong_explicit(
                    slot, &expected, (uintptr_t)resolved, memory_order_release,
                    memory_order_relaxed);
            }
        }
    } else {
        // Co-running (Paper Section 5.6): if an Old concurrent mark is active
        // and we traverse a young-to-old reference, mark the Old/Humongous
        // target live (setting liveBitmap, liveBytes, and pushing onto
        // oldMarkQueue) so it cannot be missed after Young CSet reclamation.
        if (UNLIKELY(ctx->oldMarkingActive)) {
            HelixRegion *targetR = &heap->regions[targetRegionId];
            HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
                &targetR->state, memory_order_relaxed);
            if (targetSt == HELIX_REGION_OLD ||
                targetSt == HELIX_REGION_HUMONGOUS_START) {
                if (ctx->oldMarkStack != NULL) {
                    markObjectLive(heap, resolved, ctx->oldMarkStack, NULL,
                                   ctx->oldWeakStack, ctx->oldSpanQueue, false);
                } else {
                    HelixLocalStack tmpStack;
                    HelixLocalStack_Init(&tmpStack, &heap->oldMarkQueue);
                    markObjectLive(heap, resolved, &tmpStack, NULL,
                                   ctx->oldWeakStack, ctx->oldSpanQueue, false);
                    HelixLocalStack_Flush(&tmpStack);
                }
            }
        }
    }

    // If the resolved target still resides in Young/Survivor, keep the Old/
    // Pinned-Young card dirty in the newly active cardTable.
    if (HelixHeap_ContainsPtr(heap, resolved)) {
        uint32_t resRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)resolved);
        HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[resRIdx].state, memory_order_relaxed);
        if (resSt == HELIX_REGION_YOUNG ||
            resSt == HELIX_REGION_YOUNG_SURVIVOR) {
            ctx->sawYoungRef = true;
            if (ctx->markSlotCardDirectly) {
                size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
                if (sc != ctx->lastDirtyCard) {
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->cardTable[sc], 1,
                        memory_order_release);
                    ctx->lastDirtyCard = sc;
                }
            } else {
                ctx->keepCardDirty = true;
            }
        }
    }
}

typedef struct HelixDeferredCardRange {
    size_t start;
    size_t end;
} HelixDeferredCardRange;

static void workerYoungEvac(HelixHeap *heap) {
    resetWorkerPlabs(heap);
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    bool oldGroupActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    bool oldMarking =
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_acquire);
    uint64_t completedYoungGcs =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    // Low-survival workloads (<10% EWMA, or Young GC #1 before history) almost
    // never promote pinned Young regions or hit >=8 evacuations when recycled
    // next cycle, so scanning their dense dirty runs in a single linear
    // zero-atomic-write pass aligned to 64KB TLAB slices avoids materializing
    // tens of thousands of dead objects. High-survival workloads
    // pre-materialize non-blockingly (with local deferral) so Cycle N+1 CSet
    // evacuations get O(1) allocBitmap lookups without contention inside
    // evacuateObjectImpl.
    bool lowSurvival = (completedYoungGcs == 0ULL) ||
                       (atomic_load_explicit(&heap->youngSurvivalPermille,
                                             memory_order_relaxed) < 100ULL);

    HelixLocalStack local;
    HelixLocalStack_Init(&local, &heap->youngWorkQueue);
    HelixLocalStack youngWeakStack;
    HelixLocalStack_Init(&youngWeakStack, &heap->youngWeakRefQueue);
    HelixLocalStack coOldStack;
    HelixLocalStack_Init(&coOldStack, &heap->oldMarkQueue);
    HelixLocalStack coOldWeakStack;
    HelixLocalStack_Init(&coOldWeakStack, &heap->oldWeakRefQueue);
    HelixLocalSpanQueue coOldSpans;
    HelixLocalSpanQueue_Init(&coOldSpans, &heap->oldSpanQueue);
    HelixYoungWorkerStats stats = {0, 0};
    HelixAllocBuffer *youngPlab = &workerYoungPlab;
    HelixAllocBuffer *oldPlab = &workerOldPlab;

    HelixDeferredCardRange deferredStack[64];
    HelixDeferredCardRange *deferred = deferredStack;
    size_t deferredCount = 0;
    size_t deferredCap = 64;

    // Step 1: Parallel scan of Old-to-Young & pinned-Young dirty cards from
    // the swapped `cardSnapshot` using dedicated `youngCardCursor` and 64-bit
    // word-wide clean-card skipping. Every non-zero byte of `cardSnapshot` is
    // cleared to 0 here (and merged into `oldDeltaCards` when an Old GC is
    // co-running) so `cardSnapshot` returns to an all-zero table before
    // Finish-Young STW, ready for the next O(1) double card table swap.
    const size_t cardBatch =
        lowSurvival ? (HELIX_TLAB_MAX_REFILL >> HELIX_CARD_SHIFT) : 64U;
    const size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
    size_t totalCards = heap->youngCardLimit;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    bool includeSoftCards =
        !atomic_load_explicit(&heap->clearSoftReferences, memory_order_acquire);
    for (;;) {
        size_t start = atomic_fetch_add_explicit(
            &heap->youngCardCursor, cardBatch, memory_order_relaxed);
        if (start >= totalCards)
            break;
        size_t end = start + cardBatch;
        if (end > totalCards)
            end = totalCards;
        for (size_t c = start; c < end;) {
            if ((c & 7U) == 0U && c + 8U <= end) {
                uint64_t w;
                memcpy(&w, &heap->cardSnapshot[c], sizeof(uint64_t));
                if (w == 0ULL) {
                    if (!oldGroupActive) {
                        c += 8U;
                        continue;
                    }
                    uint8_t anyOld = 0;
                    for (uint32_t k = 0; k < 8U; k++) {
                        anyOld |= atomic_load_explicit(
                            (_Atomic(uint8_t) *)&heap
                                ->oldGroupCardSnapshot[c + k],
                            memory_order_relaxed);
                    }
                    if (anyOld == 0) {
                        c += 8U;
                        continue;
                    }
                }
            }
            uint8_t ownDirty = heap->cardSnapshot[c];
            uint8_t oldGroupDirty =
                oldGroupActive
                    ? atomic_load_explicit(
                          (_Atomic(uint8_t) *)&heap->oldGroupCardSnapshot[c],
                          memory_order_acquire)
                    : 0;
            if (ownDirty == 0 && oldGroupDirty == 0) {
                c++;
                continue;
            }

            uintptr_t cardStart = HelixHeap_AddrForCard(heap, c);
            uint32_t rIdx = HelixHeap_RegionIndex(heap, cardStart);
            if (rIdx >= committed) {
                heap->cardSnapshot[c] = 0;
                c++;
                continue;
            }
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[rIdx].state, memory_order_acquire);
            if (HelixRegion_IsInactiveState(st) ||
                heap->csetTable[rIdx] == HELIX_CSET_YOUNG) {
                size_t regionEndCard = ((size_t)rIdx + 1U) * cardsPerRegion;
                size_t skipEnd = regionEndCard < end ? regionEndCard : end;
                if (UNLIKELY(oldActive &&
                             heap->csetTable[rIdx] == HELIX_CSET_YOUNG)) {
                    for (size_t k = c; k < skipEnd; k++) {
                        if (heap->cardSnapshot[k] != 0) {
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&heap->oldDeltaCards[k], 1,
                                memory_order_release);
                        }
                    }
                }
                memset(&heap->cardSnapshot[c], 0, skipEnd - c);
                c = skipEnd;
                continue;
            }
            if (UNLIKELY(atomic_load_explicit(&heap->regions[rIdx].bitmapState,
                                              memory_order_acquire) !=
                         HELIX_BM_FULL)) {
                if (lowSurvival && st != HELIX_REGION_OLD) {
                    size_t regionEndCard = ((size_t)rIdx + 1U) * cardsPerRegion;
                    size_t limitEnd = regionEndCard < end ? regionEndCard : end;
                    size_t runEnd = c;
                    while (runEnd < limitEnd) {
                        bool dirty = heap->cardSnapshot[runEnd] != 0;
                        if (!dirty && oldGroupActive) {
                            dirty = atomic_load_explicit(
                                        (_Atomic(uint8_t) *)&heap
                                            ->oldGroupCardSnapshot[runEnd],
                                        memory_order_relaxed) != 0;
                        }
                        if (!dirty)
                            break;
                        runEnd++;
                    }
                    size_t runLen = runEnd - c;
                    if (runLen >= 16U) {
                        if (UNLIKELY(oldActive)) {
                            for (size_t k = c; k < runEnd; k++) {
                                atomic_store_explicit(
                                    (_Atomic(uint8_t) *)&heap->oldDeltaCards[k],
                                    1, memory_order_release);
                            }
                        }
                        memset(&heap->cardSnapshot[c], 0, runLen);
                        uintptr_t rangeEnd =
                            HelixHeap_AddrForCard(heap, runEnd);
                        YoungSlotCtx sctx = {false,
                                             true,
                                             SIZE_MAX,
                                             oldMarking,
                                             &local,
                                             &youngWeakStack,
                                             &stats,
                                             oldMarking ? &coOldStack : NULL,
                                             oldMarking ? &coOldWeakStack
                                                        : NULL,
                                             oldMarking ? &coOldSpans : NULL,
                                             youngPlab,
                                             oldPlab,
                                             false};
                        scanYoungRangePreciseSlots(
                            heap, rIdx, cardStart, rangeEnd, 0,
                            includeSoftCards, HELIX_VISIT_YOUNG_CARD,
                            youngVisitSlot, &sctx);
                        c = runEnd;
                        continue;
                    }
                }
                if (!HelixHeap_TryEnsureRegionBitmapMaterialized(heap, rIdx)) {
                    size_t regionEndCard = ((size_t)rIdx + 1U) * cardsPerRegion;
                    size_t skipEnd = regionEndCard < end ? regionEndCard : end;
                    if (deferredCount > 0 &&
                        deferred[deferredCount - 1].end == c) {
                        deferred[deferredCount - 1].end = skipEnd;
                    } else {
                        if (deferredCount == deferredCap) {
                            size_t newCap = deferredCap * 2;
                            HelixDeferredCardRange *grown =
                                (HelixDeferredCardRange *)malloc(
                                    newCap * sizeof(HelixDeferredCardRange));
                            if (grown != NULL) {
                                memcpy(grown, deferred,
                                       deferredCount *
                                           sizeof(HelixDeferredCardRange));
                                if (deferred != deferredStack) {
                                    free(deferred);
                                }
                                deferred = grown;
                                deferredCap = newCap;
                            } else {
                                HelixHeap_EnsureRegionBitmapMaterialized(heap,
                                                                         rIdx);
                                goto scan_card_now;
                            }
                        }
                        deferred[deferredCount].start = c;
                        deferred[deferredCount].end = skipEnd;
                        deferredCount++;
                    }
                    c = skipEnd;
                    continue;
                }
            }

        scan_card_now:
            heap->cardSnapshot[c] = 0;
            if (UNLIKELY(oldActive)) {
                atomic_store_explicit(
                    (_Atomic(uint8_t) *)&heap->oldDeltaCards[c], 1,
                    memory_order_release);
            }
            YoungSlotCtx sctx = {false,
                                 false,
                                 SIZE_MAX,
                                 oldMarking,
                                 &local,
                                 &youngWeakStack,
                                 &stats,
                                 oldMarking ? &coOldStack : NULL,
                                 oldMarking ? &coOldWeakStack : NULL,
                                 oldMarking ? &coOldSpans : NULL,
                                 youngPlab,
                                 oldPlab,
                                 false};
            scanCardPreciseSlots(heap, c, 0, includeSoftCards,
                                 HELIX_VISIT_YOUNG_CARD, youngVisitSlot, &sctx);
            if (sctx.keepCardDirty) {
                atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[c],
                                      1, memory_order_release);
            }
            c++;
        }
    }

    // Step 2: Parallel drain of single-phase mark-and-copy work queue.
    // Running before deferred card ranges overlaps root evacuation with any
    // in-flight region bitmap materialization on another worker.
    Object *obj;
    while ((obj = (Object *)HelixLocalStack_Pop(&local)) != NULL) {
        obj = HelixObject_ResolveForwarded(obj);
        if (!HelixHeap_ContainsPtr(heap, obj))
            continue;
        uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        HelixRegionState objSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[objRIdx].state, memory_order_relaxed);
        bool objNeedsCard = (objSt == HELIX_REGION_OLD ||
                             objSt == HELIX_REGION_HUMONGOUS_START);
        YoungSlotCtx sctx = {false,
                             objNeedsCard,
                             SIZE_MAX,
                             oldMarking,
                             &local,
                             &youngWeakStack,
                             &stats,
                             oldMarking ? &coOldStack : NULL,
                             oldMarking ? &coOldWeakStack : NULL,
                             oldMarking ? &coOldSpans : NULL,
                             youngPlab,
                             oldPlab,
                             false};
        bool includeSoft =
            !shouldDeferReferenceKind(heap, HelixObject_SafeReferenceKind(obj));
        visitObjectPreciseSlotsRange(heap, obj, 0, UINTPTR_MAX, includeSoft,
                                     HELIX_VISIT_YOUNG_CARD, youngVisitSlot,
                                     &sctx);
    }

    // Step 2b: Process any locally deferred card ranges (regions should now
    // be materialized) and drain newly discovered evacuees.
    if (UNLIKELY(deferredCount > 0)) {
        for (size_t di = 0; di < deferredCount; di++) {
            size_t dStart = deferred[di].start;
            size_t dEnd = deferred[di].end;
            for (size_t c = dStart; c < dEnd; c++) {
                uint8_t oldGroupDirty =
                    oldGroupActive
                        ? atomic_load_explicit((_Atomic(uint8_t) *)&heap
                                                   ->oldGroupCardSnapshot[c],
                                               memory_order_acquire)
                        : 0;
                if (heap->cardSnapshot[c] == 0 && oldGroupDirty == 0)
                    continue;
                heap->cardSnapshot[c] = 0;
                if (UNLIKELY(oldActive)) {
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->oldDeltaCards[c], 1,
                        memory_order_release);
                }
                uintptr_t cardStart = HelixHeap_AddrForCard(heap, c);
                uint32_t rIdx = HelixHeap_RegionIndex(heap, cardStart);
                if (rIdx >= committed)
                    continue;
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[rIdx].state, memory_order_acquire);
                if (HelixRegion_IsInactiveState(st) ||
                    heap->csetTable[rIdx] == HELIX_CSET_YOUNG) {
                    continue;
                }
                if (UNLIKELY(atomic_load_explicit(
                                 &heap->regions[rIdx].bitmapState,
                                 memory_order_acquire) != HELIX_BM_FULL)) {
                    HelixHeap_EnsureRegionBitmapMaterialized(heap, rIdx);
                }
                YoungSlotCtx sctx = {false,
                                     false,
                                     SIZE_MAX,
                                     oldMarking,
                                     &local,
                                     &youngWeakStack,
                                     &stats,
                                     oldMarking ? &coOldStack : NULL,
                                     oldMarking ? &coOldWeakStack : NULL,
                                     oldMarking ? &coOldSpans : NULL,
                                     youngPlab,
                                     oldPlab,
                                     false};
                scanCardPreciseSlots(heap, c, 0, includeSoftCards,
                                     HELIX_VISIT_YOUNG_CARD, youngVisitSlot,
                                     &sctx);
                if (sctx.keepCardDirty) {
                    atomic_store_explicit(
                        (_Atomic(uint8_t) *)&heap->cardTable[c], 1,
                        memory_order_release);
                }
            }
        }
        while ((obj = (Object *)HelixLocalStack_Pop(&local)) != NULL) {
            obj = HelixObject_ResolveForwarded(obj);
            if (!HelixHeap_ContainsPtr(heap, obj))
                continue;
            uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            HelixRegionState objSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[objRIdx].state, memory_order_relaxed);
            bool objNeedsCard = (objSt == HELIX_REGION_OLD ||
                                 objSt == HELIX_REGION_HUMONGOUS_START);
            YoungSlotCtx sctx = {false,
                                 objNeedsCard,
                                 SIZE_MAX,
                                 oldMarking,
                                 &local,
                                 &youngWeakStack,
                                 &stats,
                                 oldMarking ? &coOldStack : NULL,
                                 oldMarking ? &coOldWeakStack : NULL,
                                 oldMarking ? &coOldSpans : NULL,
                                 youngPlab,
                                 oldPlab,
                                 false};
            bool includeSoft = !shouldDeferReferenceKind(
                heap, HelixObject_SafeReferenceKind(obj));
            visitObjectPreciseSlotsRange(heap, obj, 0, UINTPTR_MAX, includeSoft,
                                         HELIX_VISIT_YOUNG_CARD, youngVisitSlot,
                                         &sctx);
        }
        if (deferred != deferredStack) {
            free(deferred);
        }
    }

    HelixLocalStack_Flush(&local);
    HelixLocalStack_Flush(&youngWeakStack);
    HelixLocalStack_Flush(&coOldStack);
    HelixLocalStack_Flush(&coOldWeakStack);
    HelixLocalSpanQueue_Flush(&coOldSpans);
    if (stats.copiedBytes > 0) {
        atomic_fetch_add_explicit(&heap->youngEvacCopiedBytes,
                                  stats.copiedBytes, memory_order_relaxed);
    }
    if (stats.promotedBytes > 0) {
        atomic_fetch_add_explicit(&heap->youngPromotedBytes,
                                  stats.promotedBytes, memory_order_relaxed);
    }
    resetWorkerPlabs(heap);
}

// Cooperative pause/resume handshake for concurrent Old Phase 1 marking
// workers so a co-running Young GC can rewrite/prune oldMarkQueue, satbQueue,
// and oldWeakRefQueue at Finish-Young STW before freeing Young CSet regions.
static void enterOldMarkWorker(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldMarkPauseLock);
    while (atomic_load_explicit(&heap->oldMarkPauseRequested,
                                memory_order_acquire)) {
        pthread_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    heap->oldMarkActiveWorkers++;
    pthread_mutex_unlock(&heap->oldMarkPauseLock);
}

static void leaveOldMarkWorker(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldMarkPauseLock);
    heap->oldMarkActiveWorkers--;
    pthread_cond_broadcast(&heap->oldMarkPauseCond);
    pthread_mutex_unlock(&heap->oldMarkPauseLock);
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
    pthread_mutex_lock(&heap->oldMarkPauseLock);
    heap->oldMarkPausedWorkers++;
    pthread_cond_broadcast(&heap->oldMarkPauseCond);
    while (atomic_load_explicit(&heap->oldMarkPauseRequested,
                                memory_order_acquire)) {
        pthread_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    heap->oldMarkPausedWorkers--;
    pthread_mutex_unlock(&heap->oldMarkPauseLock);
}

static void pauseOldMarkWorkers(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldMarkPauseLock);
    atomic_store_explicit(&heap->oldMarkPauseRequested, true,
                          memory_order_release);
    while (heap->oldMarkPausedWorkers < heap->oldMarkActiveWorkers) {
        pthread_cond_wait(&heap->oldMarkPauseCond, &heap->oldMarkPauseLock);
    }
    pthread_mutex_unlock(&heap->oldMarkPauseLock);
}

static void resumeOldMarkWorkers(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldMarkPauseLock);
    atomic_store_explicit(&heap->oldMarkPauseRequested, false,
                          memory_order_release);
    pthread_cond_broadcast(&heap->oldMarkPauseCond);
    pthread_mutex_unlock(&heap->oldMarkPauseLock);
}

// Finish-Young STW strong-ref fixed point: Old Phase 4 workers are paused
// and all mutators stopped, so drain ONLY youngWorkQueue (including Window B
// late Old copies and weak-proc-published copies) until empty.
// youngWeakRefQueue is intentionally left untouched here so pinned Young CSet
// regions are rescued by rescuePinnedCSetRegionsSTW before weak processing
// clears referents, and so concurrent weak-proc volume evaluation sees the full
// discovered Reference batch (workerYoungEvac may still enqueue newly
// discovered active References into youngWeakRefQueue).
static void drainYoungQueueFixedPointSTW(HelixHeap *heap) {
    while (!HelixWorkQueue_IsEmpty(&heap->youngWorkQueue)) {
        workerYoungEvac(heap);
    }
}

// =============================================================================
// Old Phase 4 Worker Cooperative Pause (Rendezvous) Protocol
// =============================================================================
// Independent from the Old Mark pause state machine. Old workers only park at
// safe boundaries (after a published copy or completed card/batch scan) with
// no unresolved Young From-Space pointer or partial scan state, and after
// draining their worker-private OldGroupLateCopyCtx.
static bool helixSuspendManagedForBlockingWait(void) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL)
        return false;
    if (atomic_load_explicit(&self->state, memory_order_relaxed) ==
        GC_MutatorThreadState_Managed) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
        return true;
    }
    return false;
}

static void enterOldGroupWorker(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldGroupPauseLock);
    while (atomic_load_explicit(&heap->oldGroupPauseRequested,
                                memory_order_acquire)) {
        pthread_cond_wait(&heap->oldGroupPauseCond, &heap->oldGroupPauseLock);
    }
    heap->oldGroupActiveWorkers++;
    pthread_mutex_unlock(&heap->oldGroupPauseLock);
}

static void leaveOldGroupWorker(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldGroupPauseLock);
    heap->oldGroupActiveWorkers--;
    pthread_cond_broadcast(&heap->oldGroupPauseCond);
    pthread_mutex_unlock(&heap->oldGroupPauseLock);
}

static void parkOldGroupWorker(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldGroupPauseLock);
    heap->oldGroupPausedWorkers++;
    pthread_cond_broadcast(&heap->oldGroupPauseCond);
    while (atomic_load_explicit(&heap->oldGroupPauseRequested,
                                memory_order_acquire)) {
        pthread_cond_wait(&heap->oldGroupPauseCond, &heap->oldGroupPauseLock);
    }
    heap->oldGroupPausedWorkers--;
    pthread_mutex_unlock(&heap->oldGroupPauseLock);
}

// Called by Young GC strictly outside STW and without holding
// taskDispatchLock / synchronizerLock. When callerIsMutator blocks on
// oldGroupPauseCond, it is temporarily switched to Unmanaged so a co-running
// safepoint request can never deadlock against this wait.
static void pauseOldGroupWorkers(HelixHeap *heap, bool callerIsMutator) {
    pthread_mutex_lock(&heap->oldGroupPauseLock);
    atomic_store_explicit(&heap->oldGroupPauseRequested, true,
                          memory_order_release);
    bool suspended = false;
    if (callerIsMutator &&
        heap->oldGroupPausedWorkers < heap->oldGroupActiveWorkers) {
        suspended = helixSuspendManagedForBlockingWait();
    }
    while (heap->oldGroupPausedWorkers < heap->oldGroupActiveWorkers) {
        pthread_cond_wait(&heap->oldGroupPauseCond, &heap->oldGroupPauseLock);
    }
    pthread_mutex_unlock(&heap->oldGroupPauseLock);
    if (suspended) {
        HelixMutatorThread_Admit(currentMutatorThread);
    }
}

static void resumeOldGroupWorkers(HelixHeap *heap) {
    pthread_mutex_lock(&heap->oldGroupPauseLock);
    atomic_store_explicit(&heap->oldGroupPauseRequested, false,
                          memory_order_release);
    pthread_cond_broadcast(&heap->oldGroupPauseCond);
    pthread_mutex_unlock(&heap->oldGroupPauseLock);
}

static INLINE bool isYoungRegionState(HelixRegionState st) {
    return st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR;
}

static void rewriteOldQueueForYoungCSetSTW(HelixHeap *heap,
                                           HelixWorkQueue *srcQueue,
                                           HelixWorkQueue *forwardedOldDest,
                                           HelixWorkQueue *forwardedYoungDest,
                                           bool promoteNonCSetOld) {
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
                uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                if (HelixObject_IsForwardedWord(h)) {
                    Object *fwd = HelixObject_ForwardedAddr(h);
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
                }
                // Else: unforwarded in unpinned Young CSet being freed -> dead.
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

    HelixLocalStack_Flush(&keepStack);
    if (separateOld) {
        HelixLocalStack_Flush(&fwdOldStack);
    }
    if (separateYoung) {
        HelixLocalStack_Flush(&fwdYoungStack);
    }
}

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

// Concurrent pre-pass outside Finish-Young STW (after workerYoungEvac finished
// and workerOldMark threads are paused): partitions `oldMarkYoungQueue`,
// `satbQueue`, and `oldWeakRefQueue` so all non-CSet items (e.g. Old SATB
// writes) and already-forwarded Young CSet items are moved into clean lists
// (restored right after Finish-Young STW releases) or `oldMarkQueue`, leaving
// Finish-Young STW only the tiny residual of unforwarded CSet items and
// last-millisecond mutator SATB buffers.
static void preRewriteOldQueueOutsideSTW(HelixHeap *heap,
                                         HelixWorkQueue *srcQueue,
                                         HelixWorkQueue *forwardedOldDest,
                                         HelixWorkChunk **cleanSrcList,
                                         HelixWorkChunk **cleanYoungList,
                                         bool promoteNonCSetOld) {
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
                uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                if (HelixObject_IsForwardedWord(h)) {
                    Object *fwd = HelixObject_ForwardedAddr(h);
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
                } else {
                    // Not yet forwarded: keep in srcQueue for Finish-Young STW
                    // (either a mutator LVB will still forward it or it is dead
                    // and will be pruned at STW).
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
                                   &heap->oldMarkYoungQueue, true);
    // Forwarded SATB objects now live in To-Space (>= TAMS), so route them
    // directly into oldMarkQueue (Old) or oldMarkYoungQueue (Survivor).
    rewriteOldQueueForYoungCSetSTW(heap, &heap->satbQueue, &heap->oldMarkQueue,
                                   &heap->oldMarkYoungQueue, false);
    rewriteOldQueueForYoungCSetSTW(heap, &heap->oldWeakRefQueue,
                                   &heap->oldWeakRefQueue,
                                   &heap->oldWeakRefQueue, false);
}

typedef enum HelixMutatorGcOp {
    HELIX_GC_OP_YOUNG = 0,
    HELIX_GC_OP_OLD = 1,
    HELIX_GC_OP_FULL = 2,
    HELIX_GC_OP_FULL_OOM = 3
} HelixMutatorGcOp;

static NOINLINE bool collectYoungImpl(HelixHeap *heap, bool callerIsMutator);
static NOINLINE bool collectOldImpl(HelixHeap *heap, bool callerIsMutator);
static NOINLINE bool collectFullSTWImpl(HelixHeap *heap, bool callerIsMutator,
                                        bool clearSoftRefs);
static NOINLINE bool collectFullSTWOnOOMImpl(HelixHeap *heap,
                                             uint64_t expectedFullGcCount);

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
        res = collectYoungImpl(heap, true);
        break;
    case HELIX_GC_OP_OLD:
        res = collectOldImpl(heap, true);
        break;
    case HELIX_GC_OP_FULL:
        res = collectFullSTWImpl(heap, true, argBool);
        break;
    case HELIX_GC_OP_FULL_OOM:
        res = collectFullSTWOnOOMImpl(heap, argU64);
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
            return collectYoungImpl(heap, self != NULL);
        case HELIX_GC_OP_OLD:
            return collectOldImpl(heap, self != NULL);
        case HELIX_GC_OP_FULL:
            return collectFullSTWImpl(heap, self != NULL, argBool);
        case HELIX_GC_OP_FULL_OOM:
            return collectFullSTWOnOOMImpl(heap, argU64);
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
    return collectYoungImpl(heap, false);
}

static NOINLINE bool collectYoungImpl(HelixHeap *heap, bool callerIsMutator) {
    // Only one Young GC runs at a time; can co-run with Old GC Phase 1
    // (Concurrent Mark, Paper Section 4.1 & 5.6), Phase 2 (Grouping), Phase 3
    // (RSet build), between Phase 4 groups, and concurrently with active Old
    // Group Phase 4.2/4.3/4.3b evacuation/update/drain. Admission waits while
    // youngGcBlocked marks Old Init/Final-Mark and Init/Finish-Group STW or
    // merge/reclaim windows.
    for (;;) {
        if (atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
            if (!callerIsMutator)
                return false;
            scalanative_GC_yield();
            thread_yield();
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
                if (!callerIsMutator)
                    return false;
                scalanative_GC_yield();
                thread_yield();
                continue;
            }
            break;
        }
        if (!callerIsMutator) {
            return false;
        }
        // Safepoint-friendly wait so an in-flight background Young GC can
        // finish.
        scalanative_GC_yield();
        thread_yield();
    }

    // Invariant: oldMarkingActive only transitions inside Init-Mark /
    // Final-Mark STW while youngGcBlocked==true && youngGcActive==false,
    // so coRunningOldMark stays constant for this entire Young GC cycle.
    const bool coRunningOldMark =
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_acquire);

    uint64_t cycleStartNs = Time_current_nanos();
    atomic_store_explicit(&heap->youngPromotedBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->youngEvacCopiedBytes, 0, memory_order_relaxed);

    // Ensure cardSnapshot is mapped before entering STW.
    HelixHeap_EnsureYoungMetadata(heap);

    const bool oldGroupActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    bool pausedOldGroup = false;
    if (oldGroupActive) {
        // Rendezvous before Init-Young STW: pause all Old Phase 4 workers at
        // safe boundaries outside STW (no taskDispatch/synchronizer locks
        // held).
        pauseOldGroupWorkers(heap, callerIsMutator);
        pausedOldGroup = true;
    }

    // -------------------------------------------------------------------------
    // Short STW Init-Young
    // -------------------------------------------------------------------------
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    bool dbgTiming = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG);
    uint64_t iyT0 = dbgTiming ? Time_current_nanos() : 0ULL;
    MemoryPools_beforeCollection();

    // Retire mutator TLABs so new allocations go to fresh non-CSet Young
    // regions, and clear stale shared Survivor To-Space region before CSet
    // selection.
    HelixMutatorThreads_ForEach(t) { HelixMutatorThread_RetireBuffers(t); }
    atomic_store_explicit(&heap->activeYoungRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activeSurvivorCopyRegionId, UINT32_MAX,
                          memory_order_release);

    // Clear cycle pins on Young regions.
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &heap->regions[i].state, memory_order_relaxed);
        if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) {
            HelixRegion_SetCyclePinBits(&heap->regions[i],
                                        HELIX_CYCLE_PIN_YOUNG, false);
        }
    }
    uint64_t iyT1 = dbgTiming ? Time_current_nanos() : 0ULL;

    HelixLocalStack initYoungStack;
    HelixLocalStack_Init(&initYoungStack, &heap->youngWorkQueue);

    // Conservative root scan: pin any Young/Survivor region directly referenced
    // by stack/regs/roots (Old/Humongous -> Young refs are covered by cards).
    // Pass onRoot=NULL so YOUNG_ONLY short-circuits on `word < r->top` instead
    // of walking allocBitmap per conservative slot; Init-Young below dirties
    // all populated cards of pinned Young/Survivor regions for workerYoungEvac
    // precise scanning (including Reference discovery).
    HelixRoots_ScanAll(heap, /*pinRegions=*/true, HELIX_ROOT_FILTER_YOUNG_ONLY,
                       -1, NULL, NULL);
    uint64_t iyT2 = dbgTiming ? Time_current_nanos() : 0ULL;
    // Conservative scan of BlobArrays and ObjectTracer owners (cannot rewrite
    // raw bytes).
    scanAllSpecialObjects(heap, /*pinRegions=*/true,
                          HELIX_ROOT_FILTER_YOUNG_ONLY, -1, youngRootCallback,
                          &initYoungStack);
    uint64_t iyT3 = dbgTiming ? Time_current_nanos() : 0ULL;

    // Populate Young CSet (all non-empty, unpinned Young/Survivor regions).
    // Pinned Young regions stay in place: mark their populated cards dirty for
    // parallel card scanning outside STW, age them, and tenure permanently or
    // repeatedly pinned Young regions in-place to HELIX_REGION_OLD so they do
    // not re-trigger useless csetCount=0 Young cycles.
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    uint32_t freeNow =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    // Bound Young CSet size against total remaining To-Space headroom
    // (currently free regions + remaining growable regions up to maxRegions)
    // so every armed CSet region evacuates cleanly instead of hitting
    // copyMem==NULL and emergency-pinning candidate regions.
    uint32_t maxYoungCSet = UINT32_MAX;
    uint32_t growableR =
        heap->maxRegions > committed ? (heap->maxRegions - committed) : 0U;
    uint32_t totalFreeHeadroom = freeNow + growableR;
    if (totalFreeHeadroom < committed) {
        double ewmaSurv =
            (double)atomic_load_explicit(&heap->youngSurvivalPermille,
                                         memory_order_relaxed) /
            1000.0;
        double peakSurv =
            (double)atomic_load_explicit(&heap->youngSurvivalPeakPermille,
                                         memory_order_relaxed) /
            1000.0;
        double estSurv = ewmaSurv * 1.5;
        if (peakSurv > estSurv)
            estSurv = peakSurv;
        // Before GC #1 (no survival history yet), stay conservative at 0.40;
        // once measured, allow the floor to drop to 0.15 so low-survival
        // multi-GB online services evacuate 100% of Young without artificially
        // capping CSet and triggering O(YoungSize) dirty-card rescans.
        double floorSurv = atomic_load_explicit(&heap->youngGcCount,
                                                memory_order_relaxed) == 0ULL
                               ? 0.40
                               : 0.15;
        if (estSurv < floorSurv)
            estSurv = floorSurv;
        if (estSurv > 1.0)
            estSurv = 1.0;
        uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
        // Reserve regions are exclusively available to GC AllocCopy
        // (allowReserve=true) while mutators share only headroom above
        // reserveR; budget To-Space from exclusive reserve plus 1/2 of shared
        // headroom so concurrent mutator bursts never cause evacuation failure.
        uint32_t guaranteedToSpace =
            totalFreeHeadroom < reserveR ? totalFreeHeadroom : reserveR;
        uint32_t sharedHeadroom =
            totalFreeHeadroom > reserveR ? (totalFreeHeadroom - reserveR) : 0U;
        uint32_t toSpaceBudget = guaranteedToSpace + (sharedHeadroom >> 1);
        maxYoungCSet = (uint32_t)((double)toSpaceBudget / estSurv);
        if (maxYoungCSet < 4U)
            maxYoungCSet = 4U;
    }
    uint32_t csetCount = 0;
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR)
            continue;
        size_t usedBytes =
            HelixRegion_UsedBytes(r, heap->heapBase, heap->regionShift);
        if (usedBytes == 0)
            continue;
        if (HelixRegion_IsPinned(r) || csetCount >= maxYoungCSet) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            size_t startCard = HelixHeap_CardIndex(heap, base);
            size_t usedCards =
                (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
            if (usedCards > 0) {
                memset(&heap->cardTable[startCard], 1, usedCards);
            }
            if (HelixRegion_IsPinned(r)) {
                uint8_t curAge =
                    atomic_load_explicit(&r->age, memory_order_relaxed);
                uint8_t nextAge = curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
                atomic_store_explicit(&r->age, nextAge, memory_order_relaxed);
                if (!oldActive &&
                    (nextAge >= HELIX_PROMOTION_AGE ||
                     atomic_load_explicit(&r->permanentPinCount,
                                          memory_order_relaxed) > 0U)) {
                    atomic_store_explicit(&r->state, HELIX_REGION_OLD,
                                          memory_order_release);
                    HelixHeap_AccountRegionStateChange(heap, st,
                                                       HELIX_REGION_OLD);
                } else if (st == HELIX_REGION_YOUNG) {
                    atomic_store_explicit(&r->state,
                                          HELIX_REGION_YOUNG_SURVIVOR,
                                          memory_order_release);
                }
            }
            continue;
        }
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                              HELIX_CSET_YOUNG, memory_order_release);
        csetCount++;
    }
    HelixLocalStack_Flush(&initYoungStack);

    if (csetCount == 0) {
        GC_LOG_DEBUG("Helix Young GC skipped: csetCount=0 (youngRegions=%u)",
                     atomic_load_explicit(&heap->youngRegionCount,
                                          memory_order_relaxed));
        // Nothing eligible to evacuate in Young.
        HelixWorkQueue_Clear(&heap->youngWorkQueue);
        HelixWorkQueue_Clear(&heap->youngWeakRefQueue);
        for (uint32_t i = 0; i < committed; i++) {
            HelixRegion_SetCyclePinBits(&heap->regions[i],
                                        HELIX_CYCLE_PIN_YOUNG, false);
        }
        HelixSynchronizer_Release(callerIsMutator);
        if (pausedOldGroup) {
            resumeOldGroupWorkers(heap);
            pausedOldGroup = false;
        }
        atomic_store_explicit(&heap->youngGcActive, false,
                              memory_order_release);
        HelixHeap_NotifyGcProgress(heap);
        return false;
    }

    if (coRunningOldMark) {
        atomic_fetch_add_explicit(&heap->coRunYoungDuringOldMarkCount, 1,
                                  memory_order_relaxed);
    }
    if (atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire) &&
        atomic_load_explicit(&heap->phase, memory_order_acquire) ==
            HELIX_PHASE_OLD_EVAC_GROUP) {
        // Young GC admitted during the Phase 4.2/4.3/4.3b open window of an
        // active Old Group evacuation cycle.
        atomic_fetch_add_explicit(&heap->coRunYoungDuringOldGroupCount, 1,
                                  memory_order_relaxed);
    }

    // O(1) Double Card Table swap inside Init-Young STW: mutators resume onto
    // the clean zeroed card table while parallel workers scan, merge into
    // oldDeltaCards (when co-running with Old GC), and re-zero `cardSnapshot`
    // concurrently outside STW.
    size_t snapshotCards = HelixHeap_CommittedCards(heap);
    helixSwapCardTablesSTW(heap);

    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    uint64_t iyT4 = dbgTiming ? Time_current_nanos() : 0ULL;
    HelixSynchronizer_Release(callerIsMutator);
    if (pausedOldGroup) {
        // Pair Init-Young rendezvous: resume Old Phase 4 workers to co-run
        // during the concurrent Young phase (Finish-Young pauses again).
        resumeOldGroupWorkers(heap);
        pausedOldGroup = false;
    }
    if (UNLIKELY(dbgTiming && (iyT4 - iyT0) >= 500000ULL)) {
        GC_LOG_DEBUG("Helix Init-Young STW slow (%.3fms): prep=%.3fms "
                     "roots=%.3fms spec=%.3fms cset=%.3fms csetCount=%u "
                     "free=%u maxCSet=%u specCount=%zu",
                     (double)(iyT4 - iyT0) / 1e6, (double)(iyT1 - iyT0) / 1e6,
                     (double)(iyT2 - iyT1) / 1e6, (double)(iyT3 - iyT2) / 1e6,
                     (double)(iyT4 - iyT3) / 1e6, csetCount, freeNow,
                     maxYoungCSet, heap->specialObjectCount);
    }

    // -------------------------------------------------------------------------
    // Concurrent Single-Phase Mark-and-Copy & Reference Updating
    // -------------------------------------------------------------------------
    HelixHeap_RunYoungEvacTask(heap, snapshotCards);

    // If co-running with Old Phase 1 Concurrent Mark, pause workerOldMark
    // threads OUTSIDE STW before Finish-Young and pre-rewrite non-CSet /
    // already-forwarded entries out of oldMarkYoungQueue, satbQueue, and
    // oldWeakRefQueue so Finish-Young STW stays strictly <1ms even on 12 GB
    // heaps under heavy SATB traffic.
    bool pausedOldMark = false;
    HelixWorkChunk *cleanOldYoungHead = NULL;
    HelixWorkChunk *cleanSatbHead = NULL;
    HelixWorkChunk *cleanOldWeakHead = NULL;
    if (coRunningOldMark) {
        pauseOldMarkWorkers(heap);
        pausedOldMark = true;
        preRewriteOldQueueOutsideSTW(heap, &heap->oldMarkYoungQueue,
                                     &heap->oldMarkQueue, &cleanOldYoungHead,
                                     &cleanOldYoungHead, true);
        preRewriteOldQueueOutsideSTW(heap, &heap->satbQueue,
                                     &heap->oldMarkQueue, &cleanSatbHead,
                                     &cleanOldYoungHead, false);
        preRewriteOldQueueOutsideSTW(heap, &heap->oldWeakRefQueue,
                                     &heap->oldWeakRefQueue, &cleanOldWeakHead,
                                     NULL, false);
    }

    bool heldOldGroupPause = false;
    if (oldGroupActive) {
        // Second rendezvous side: pause Old Phase 4 workers before final
        // Finish-Young STW; keep them paused through csetTable clearing and
        // deferred metadata cleanup (HelixHeap_FinishDeferredReclaim).
        pauseOldGroupWorkers(heap, callerIsMutator);
        heldOldGroupPause = true;
    }

    // -------------------------------------------------------------------------
    // Short STW Finish-Young
    // -------------------------------------------------------------------------
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    uint64_t fyT0 = dbgTiming ? Time_current_nanos() : 0ULL;

    // Drain any final objects enqueued by mutator LVB right before STW.
    workerYoungEvac(heap);
    drainYoungQueueFixedPointSTW(heap);
    uint64_t fyT1 = dbgTiming ? Time_current_nanos() : 0ULL;

    // If any armed Young CSet region became emergency-pinned (OOM) or
    // permanently pinned during concurrent evacuation, run the allocation-free
    // fixpoint to update forwarded peer refs / pin un-forwarded peers before
    // freeing the remaining CSet regions.
    uint32_t committedEnd = HelixHeap_CommittedRegions(heap);
    rescuePinnedCSetRegionsSTW(heap, HELIX_CSET_YOUNG, NULL, committedEnd);
    uint64_t fyT2 = dbgTiming ? Time_current_nanos() : 0ULL;

    processYoungWeakSlotsSTW(heap);
    drainYoungQueueFixedPointSTW(heap);
    updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_YOUNG, true);
    uint64_t fyT3 = dbgTiming ? Time_current_nanos() : 0ULL;

    if (coRunningOldMark) {
        // Flush mutator SATB buffers and rewrite/prune Young-only Old Mark
        // queues while both mutators and workerOldMark threads are paused so
        // zero freed Young CSet pointers remain in any queue.
        HelixBarrier_FlushAllMutatorSatb(heap);
        updateAndPruneOldMarkQueuesForYoungCSetSTW(heap);
    }
    uint64_t fyT4 = dbgTiming ? Time_current_nanos() : 0ULL;

    bool concurrentYoungWeak =
        (HelixWorkQueue_ChunkCount(&heap->youngWeakRefQueue) > 1U) ||
        HelixWorkQueue_CountAtLeast(&heap->youngWeakRefQueue, 64U);
    if (!concurrentYoungWeak) {
        // Fast path (< 64 WeakRefs and <= 1 chunk): drain inline in
        // Finish-Young STW with zero extra safepoint overhead.
        workerYoungWeakProc(heap);
        drainYoungQueueFixedPointSTW(heap);
    } else {
        // Concurrent WeakReference processing (Paper Section 4.4): arm
        // HELIX_WEAK_PROC_YOUNG inside Finish-Young STW before resuming
        // mutators so weak_ref_get/refers_to cannot resurrect dying referents
        // while parallel workers drain youngWeakRefQueue outside STW.
        atomic_fetch_add_explicit(&heap->youngConcurrentWeakProcCount, 1ULL,
                                  memory_order_relaxed);
        atomic_fetch_or_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            HELIX_WEAK_PROC_YOUNG, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        HelixSynchronizer_Release(callerIsMutator);

        HelixHeap_RunYoungWeakProcTask(heap);

        // Tiny Reclaim-Young STW: disarm HELIX_WEAK_PROC_YOUNG and free
        // unpinned Young CSet regions.
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        atomic_fetch_and_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            (uint8_t)~HELIX_WEAK_PROC_YOUNG, memory_order_release);
        if (coRunningOldMark) {
            HelixBarrier_FlushAllMutatorSatb(heap);
            updateAndPruneOldMarkQueuesForYoungCSetSTW(heap);
        }
        // Concurrent WeakProc workers may have published Window B Old copies
        // into youngWorkQueue; drain to strict fixed point before reclaim.
        drainYoungQueueFixedPointSTW(heap);
    }

    // Reclaim every Young CSet region that was not pinned in place.
    // Defer bitmap/card metadata zeroing outside STW (in parallel across GC
    // workers) so Finish-Young STW stays O(1) sub-millisecond even on 4-12 GB
    // heaps where Young CSet spans thousands of regions. Keep inline frees for
    // the rare Phase 2/3 non-Mark Old overlap (protects CRDT reads in Phase 3)
    // and for the first 8 regions when free headroom is tight.
    bool oldActiveNow =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    int curPhaseNow = atomic_load_explicit(&heap->phase, memory_order_acquire);
    bool canDeferReclaim = (!oldActiveNow) || coRunningOldMark ||
                           (curPhaseNow == HELIX_PHASE_OLD_EVAC_GROUP);
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t freeBeforeReclaim =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t inlineTarget =
        (canDeferReclaim && freeBeforeReclaim > reserveR + 8U) ? 0U : 8U;
    uint32_t reclaimed = 0;
    uint32_t deferredYoungReclaim = 0;
    committedEnd = HelixHeap_CommittedRegions(heap);
    for (uint32_t i = 0; i < committedEnd; i++) {
        if (heap->csetTable[i] == HELIX_CSET_YOUNG) {
            heap->csetTable[i] = HELIX_CSET_NONE;
            if (!HelixRegion_IsPinned(&heap->regions[i])) {
                if (!canDeferReclaim || reclaimed < inlineTarget) {
                    HelixHeap_FreeRegion(heap, i);
                } else {
                    HelixHeap_DeferFreeRegionSTW(heap, i);
                    heap->youngReclaimIds[deferredYoungReclaim++] = i;
                }
                reclaimed++;
            } else {
                scrubForwardedShellsInPinnedRegionSTW(heap, i);
                HelixRegion_SetCyclePinBits(&heap->regions[i],
                                            HELIX_CYCLE_PIN_YOUNG, false);
            }
        } else {
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[i].state, memory_order_relaxed);
            if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) {
                HelixRegion_SetCyclePinBits(&heap->regions[i],
                                            HELIX_CYCLE_PIN_YOUNG, false);
            }
        }
    }
    atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

    // Update historical promotion rate (Algorithm 2) and adaptive Young GC
    // pacing metrics (survival ratio, allocation velocity, cycle duration).
    uint64_t nowNs = Time_current_nanos();
    double elapsedSec = (double)(nowNs - heap->lastYoungGcTimeNs) / 1e9;
    heap->lastYoungGcTimeNs = nowNs;
    uint64_t prevYoungCount =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    uint64_t copiedBytes =
        atomic_load_explicit(&heap->youngEvacCopiedBytes, memory_order_relaxed);
    uint64_t promotedBytes =
        atomic_load_explicit(&heap->youngPromotedBytes, memory_order_relaxed);
    if (elapsedSec > 1e-6) {
        double instPromo = (double)promotedBytes / elapsedSec;
        double prevRate = (double)atomic_load_explicit(&heap->promotionRateBps,
                                                       memory_order_relaxed);
        double blended = prevYoungCount == 0
                             ? instPromo
                             : (prevRate * 0.7 + instPromo * 0.3);
        atomic_store_explicit(&heap->promotionRateBps,
                              blended > 0.0 ? (uint64_t)blended : 0ULL,
                              memory_order_relaxed);

        uint64_t curAllocR = atomic_load_explicit(&heap->youngAllocatedRegions,
                                                  memory_order_relaxed);
        uint64_t deltaR = curAllocR >= heap->lastYoungAllocatedRegions
                              ? (curAllocR - heap->lastYoungAllocatedRegions)
                              : 0ULL;
        heap->lastYoungAllocatedRegions = curAllocR;
        if (deltaR > 0ULL) {
            double instAllocBps =
                (double)deltaR * (double)heap->regionSize / elapsedSec;
            double prevAllocBps = (double)atomic_load_explicit(
                &heap->youngAllocRateBps, memory_order_relaxed);
            double blendedAlloc =
                prevYoungCount == 0 ? instAllocBps
                                    : (prevAllocBps * 0.6 + instAllocBps * 0.4);
            atomic_store_explicit(&heap->youngAllocRateBps,
                                  blendedAlloc > 0.0 ? (uint64_t)blendedAlloc
                                                     : 0ULL,
                                  memory_order_relaxed);
        }
    }
    if (csetCount > 0U) {
        double csetBytes = (double)csetCount * (double)heap->regionSize;
        double instSurv = (double)copiedBytes / csetBytes;
        if (instSurv > 1.0)
            instSurv = 1.0;
        uint64_t instPermille = (uint64_t)(instSurv * 1000.0 + 0.5);
        if (instPermille > 1000ULL)
            instPermille = 1000ULL;
        uint64_t prevEwma = atomic_load_explicit(&heap->youngSurvivalPermille,
                                                 memory_order_relaxed);
        uint64_t prevPeak = atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed);
        uint64_t nextEwma = prevYoungCount == 0
                                ? instPermille
                                : ((prevEwma + instPermille) / 2ULL);
        uint64_t decayedPeak = (prevPeak * 85ULL) / 100ULL;
        uint64_t nextPeak =
            prevYoungCount == 0
                ? instPermille
                : (instPermille > decayedPeak ? instPermille : decayedPeak);
        atomic_store_explicit(&heap->youngSurvivalPermille, nextEwma,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->youngSurvivalPeakPermille, nextPeak,
                              memory_order_relaxed);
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

    atomic_fetch_add_explicit(&heap->youngGcCount, 1, memory_order_relaxed);
    uint64_t fyT5 = dbgTiming ? Time_current_nanos() : 0ULL;
    HelixSynchronizer_Release(callerIsMutator);
    if (UNLIKELY(dbgTiming && !concurrentYoungWeak &&
                 (fyT5 - fyT0) >= 500000ULL)) {
        GC_LOG_DEBUG("Helix Finish-Young STW slow (%.3fms): evac=%.3fms "
                     "rescue=%.3fms weak=%.3fms coOld=%.3fms reclaim=%.3fms "
                     "coRun=%d",
                     (double)(fyT5 - fyT0) / 1e6, (double)(fyT1 - fyT0) / 1e6,
                     (double)(fyT2 - fyT1) / 1e6, (double)(fyT3 - fyT2) / 1e6,
                     (double)(fyT4 - fyT3) / 1e6, (double)(fyT5 - fyT4) / 1e6,
                     (int)coRunningOldMark);
    }

    if (deferredYoungReclaim > 0U) {
        HelixHeap_FinishDeferredReclaim(heap, heap->youngReclaimIds,
                                        deferredYoungReclaim, oldActiveNow);
    }
    if (heldOldGroupPause) {
        // csetTable clearing and deferred metadata cleanup are complete; only
        // now resume Old Phase 4 workers.
        resumeOldGroupWorkers(heap);
        heldOldGroupPause = false;
    }
    HelixHeap_RefillEmergencyReserve(heap);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(cycleStartNs, nowNs);

    if (pausedOldMark) {
        // Restore pre-rewritten non-CSet & To-Space items before waking
        // workerOldMark threads (strictly outside STW).
        spliceChunkList(&heap->oldMarkYoungQueue, cleanOldYoungHead);
        spliceChunkList(&heap->satbQueue, cleanSatbHead);
        spliceChunkList(&heap->oldWeakRefQueue, cleanOldWeakHead);
        resumeOldMarkWorkers(heap);
    }
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_release);
    atomic_store_explicit(&heap->youngGcActive, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);

    HelixCollector_InvokePendingWeakRefCallback(heap, callerIsMutator);

    GC_LOG_DEBUG("Helix Young GC #%llu: reclaimed %u/%u regions, copied %lluB, "
                 "promoted %lluB in %.2fms",
                 (unsigned long long)atomic_load(&heap->youngGcCount),
                 reclaimed, csetCount,
                 (unsigned long long)atomic_load(&heap->youngEvacCopiedBytes),
                 (unsigned long long)atomic_load(&heap->youngPromotedBytes),
                 (double)(nowNs - cycleStartNs) / 1e6);
    return true;
}

// =============================================================================
// Phase Implementation: Group-wise Concurrent Old GC (Paper Section 3 & 4.2)
// with Green Tea 8 KiB Page-Centric + SIMD Marking
// =============================================================================
typedef struct OldMarkRootCtx {
    HelixLocalStack *stack;
    HelixLocalStack *youngStack;
    HelixLocalSpanQueue *spans;
} OldMarkRootCtx;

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
                    memory_order_acq_rel, memory_order_seq_cst)) {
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
                    memory_order_acq_rel, memory_order_seq_cst)) {
                return;
            }
        }
    }
}

static void markObjectLive(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                           HelixLocalStack *youngStack,
                           HelixLocalStack *oldWeakStack,
                           HelixLocalSpanQueue *localSpans,
                           bool verifiedObjectStart) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return;
    uintptr_t rawAddr = (uintptr_t)obj;
    if ((rawAddr & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return;
    uint32_t rawRIdx = HelixHeap_RegionIndex(heap, rawAddr);
    // SATB Allocate-Black: objects at or above TAMS are implicitly live and
    // may belong to active mutator TLABs; return before reading header or
    // allocBitmap.
    if (rawRIdx >= HelixHeap_CommittedRegions(heap) ||
        rawAddr >= atomic_load_explicit(&heap->regions[rawRIdx].tams,
                                        memory_order_acquire))
        return;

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
        if (!verifiedObjectStart &&
            !HelixBitmap_TestRelaxed(&heap->allocBitmap, granule))
            return;
        if (HelixBitmap_SetAtomicSeqCst(&heap->liveBitmap, granule)) {
            uint32_t spanId = HelixHeap_SpanIndex(heap, rawAddr);
            helixEnqueueOldSpan(heap, spanId, granule, localSpans);
        }
        return;
    }

    obj = HelixObject_ResolveForwarded(obj);
    if (!HelixHeap_ContainsPtr(heap, obj))
        return;

    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1)) != 0)
        return;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= HelixHeap_CommittedRegions(heap) ||
        addr >= atomic_load_explicit(&heap->regions[rIdx].tams,
                                     memory_order_acquire))
        return;
    size_t granule = HelixHeap_GranuleIndex(heap, addr);
    if (!verifiedObjectStart && !HelixHeap_IsValidObjectStart(heap, obj))
        return;

    if (HelixBitmap_SetAtomic(&heap->liveBitmap, granule)) {
        uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
        if (h == 0 || HelixObject_IsForwardedWord(h))
            return;
        HelixObject_AssertLockWords(obj, h);
        size_t size = HelixObject_SizeFromHeader(obj, h);
        atomic_fetch_add_explicit(&heap->regions[rIdx].liveBytes, size,
                                  memory_order_relaxed);
        HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[rIdx].state, memory_order_relaxed);
        HelixLocalStack *dstStack =
            (youngStack != NULL && isYoungRegionState(dstSt)) ? youngStack
                                                              : stack;
        HelixLocalStack_Push(dstStack, (void *)obj);

        Rtti *rtti = HelixObject_RttiFromHeader(h);
        if (UNLIKELY(
                shouldDeferReferenceKind(heap, Rtti_ReferenceKind(rtti)))) {
            if (oldWeakStack != NULL) {
                HelixLocalStack_Push(oldWeakStack, (void *)obj);
            } else {
                void *item = (void *)obj;
                HelixWorkQueue_PushItems(&heap->oldWeakRefQueue, &item, 1);
            }
        }
    }
}

static void oldMarkRootCallback(HelixHeap *heap, Object *obj, void *ctx) {
    OldMarkRootCtx *rctx = (OldMarkRootCtx *)ctx;
    // obj was already verified as an exact object start by
    // HelixHeap_FindObjectContaining; avoid materializing whole Young regions
    // inside Init-Mark STW.
    markObjectLive(heap, obj, rctx->stack, rctx->youngStack, NULL, rctx->spans,
                   true);
}

static INLINE void oldMarkProcessRef(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                     uintptr_t val, HelixLocalStack *stack,
                                     HelixLocalStack *youngStack,
                                     HelixLocalStack *weakStack,
                                     HelixLocalSpanQueue *localSpans,
                                     bool recordCRDT, uint32_t srcRegion) {
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    if (UNLIKELY((val & (HELIX_ALLOC_ALIGNMENT - 1)) != 0))
        return;

    uint32_t targetRIdx = HelixHeap_RegionIndex(heap, val);
    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[targetRIdx].state, memory_order_relaxed);

    if (LIKELY(targetSt == HELIX_REGION_OLD)) {
        // Fast Old-to-Old/Young-to-Old path: Old objects never move during
        // Phase 1 Mark, so zero ResolveForwarded / header dereference is needed
        // for either marking or CRDT piggybacking.
        if (targetRIdx < HelixHeap_CommittedRegions(heap) &&
            val < atomic_load_explicit(&heap->regions[targetRIdx].tams,
                                       memory_order_relaxed)) {
            if (UNLIKELY(atomic_load_explicit(
                             &heap->regions[targetRIdx].bitmapState,
                             memory_order_acquire) != HELIX_BM_FULL)) {
                HelixHeap_EnsureRegionBitmapMaterialized(heap, targetRIdx);
            }
            size_t granule = HelixHeap_GranuleIndex(heap, val);
            if (LIKELY(HelixBitmap_TestRelaxed(&heap->allocBitmap, granule)) &&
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

    Object *target = HelixObject_ResolveForwarded((Object *)val);
    if (!HelixHeap_ContainsPtr(heap, target))
        return;

    markObjectLive(heap, target, stack, youngStack, weakStack, localSpans,
                   false);

    // CRDT Piggyback (Paper Section 3.3): record outgoing cross-region
    // reference at 512B card granularity while marking.
    if (recordCRDT && srcRegion != UINT32_MAX) {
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
    bool recordCRDT, uint32_t srcRegion) {
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            size_t len = (size_t)ah->length;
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
                    oldMarkProcessRef(heap, &elems[i + k], vals[k], stack,
                                      youngStack, weakStack, localSpans,
                                      recordCRDT, srcRegion);
                }
            }
            for (; i < len; i++) {
                uintptr_t val =
                    atomic_load_explicit(&elems[i], memory_order_acquire);
                if (val != 0) {
                    oldMarkProcessRef(heap, &elems[i], val, stack, youngStack,
                                      weakStack, localSpans, recordCRDT,
                                      srcRegion);
                }
            }
        }
        return;
    }

    int32_t *offsets = rtti->refFieldOffsets;
    for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
        _Atomic(uintptr_t) *slot =
            (_Atomic(uintptr_t) *)((uintptr_t)obj + (size_t)offsets[i]);
        uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
        if (val != 0) {
            oldMarkProcessRef(heap, slot, val, stack, youngStack, weakStack,
                              localSpans, recordCRDT, srcRegion);
        }
    }

    int32_t refKind = Rtti_ReferenceKind(rtti);
    if (UNLIKELY(refKind == RTTI_REFERENCE_KIND_SOFT && includeSoftReferent)) {
        _Atomic(uintptr_t) *slot = HelixObject_ReferentSlot(obj);
        uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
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
    bool allowObjectTracer, bool pinConservative, bool isConcurrent) {
    Object *obj = (Object *)objAddr;
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return 0;
    HelixObject_AssertLockWords(obj, h);
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    size_t sz = HelixObject_SizeFromHeader(obj, h);

    int32_t refKind = Rtti_ReferenceKind(rtti);
    bool deferRef = shouldDeferReferenceKind(heap, refKind);
    if (UNLIKELY(deferRef)) {
        HelixLocalStack_Push(weakStack, (void *)obj);
    }

    oldMarkVisitObjectPrecise(heap, obj, rtti, !deferRef, stack, youngStack,
                              weakStack, localSpans, recordCRDT, rIdx);
    scanObjectConservativeFields(heap, obj, pinConservative, allowObjectTracer,
                                 isConcurrent, HELIX_ROOT_FILTER_ALL, -1,
                                 oldMarkRootCallback, rootCtx);
    return sz;
}

static void sweepOldSpan(HelixHeap *heap, uint32_t spanId,
                         HelixLocalStack *stack, HelixLocalStack *youngStack,
                         HelixLocalStack *weakStack,
                         HelixLocalSpanQueue *localSpans, bool recordCRDT,
                         bool allowObjectTracer, bool pinConservative,
                         bool isConcurrent) {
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
                isConcurrent);
            if (sz > 0) {
                atomic_fetch_add_explicit(&heap->regions[rIdx].liveBytes, sz,
                                          memory_order_relaxed);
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
                localLiveBytes += scanOldMarkObject(
                    heap, objAddr, rIdx, stack, youngStack, weakStack,
                    localSpans, &rootCtx, recordCRDT, allowObjectTracer,
                    pinConservative, isConcurrent);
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
// outside STW while `oldGroupEvacActive == true` keeps Young regions fixed and
// pre-TAMS headers immutable.
static void workerOldResolveYoungRoots(HelixHeap *heap) {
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
                markObjectLive(heap, obj, &stack, &youngStack, &weakStack,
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

static void workerOldMark(HelixHeap *heap, bool recordCRDT,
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

    for (;;) {
        if (isConcurrent &&
            UNLIKELY(atomic_load_explicit(&heap->oldMarkPauseRequested,
                                          memory_order_acquire))) {
            parkOldMarkWorker(heap, &stack, &youngStack, &weakStack,
                              &localSpans);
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
                bool includeSoft =
                    !shouldDeferReferenceKind(heap, Rtti_ReferenceKind(rtti));
                uint32_t srcRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
                oldMarkVisitObjectPrecise(heap, obj, rtti, includeSoft, &stack,
                                          &youngStack, &weakStack, &localSpans,
                                          recordCRDT, srcRIdx);
                scanObjectConservativeFields(
                    heap, obj, pinConservative, allowObjectTracer, isConcurrent,
                    HELIX_ROOT_FILTER_ALL, -1, oldMarkRootCallback, &rootCtx);
                if (UNLIKELY(HelixObject_IsForwardedWord(
                        HelixObject_LoadHeaderAcquire(obj)))) {
                    // Forwarded mid-scan by co-running Young GC: re-visit
                    // To-Space copy once to guarantee completeness.
                    continue;
                }
                break;
            }
            if (isParallel &&
                HelixSpanQueue_ChunkCount(&heap->oldSpanQueue) == 0U &&
                localSpans.pushChunk != NULL &&
                localSpans.pushChunk->count >= 4U) {
                HelixLocalSpanQueue_Publish(&localSpans);
            }
            continue;
        }

        // 2. Pop oldest 8 KiB Old span from FIFO queue and linearly sweep it
        // with SIMD bitmap diffing.
        uint32_t spanId = 0U;
        if (HelixLocalSpanQueue_Pop(&localSpans, &spanId)) {
            sweepOldSpan(heap, spanId, &stack, &youngStack, &weakStack,
                         &localSpans, recordCRDT, allowObjectTracer,
                         pinConservative, isConcurrent);
            if (isParallel &&
                HelixSpanQueue_ChunkCount(&heap->oldSpanQueue) == 0U &&
                localSpans.pushChunk != NULL &&
                localSpans.pushChunk->count >= 8U) {
                HelixLocalSpanQueue_Publish(&localSpans);
            }
            continue;
        }

        // 3. Drain SATB pre-write queue.
        HelixWorkChunk *satb = HelixWorkQueue_PopChunk(&heap->satbQueue);
        if (satb != NULL) {
            for (size_t i = 0; i < satb->count; i++) {
                markObjectLive(heap, (Object *)satb->items[i], &stack,
                               &youngStack, &weakStack, &localSpans, false);
            }
            HelixWorkQueue_RecycleChunk(&heap->satbQueue, satb);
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
            helixCollectorCpuPause();
        }
        if (!resumed) {
            break;
        }
    }

    HelixLocalStack_Flush(&stack);
    HelixLocalStack_Flush(&youngStack);
    HelixLocalStack_Flush(&weakStack);
    HelixLocalSpanQueue_Flush(&localSpans);
    if (isConcurrent) {
        leaveOldMarkWorker(heap);
    }
}

// Run ObjectTracer callbacks (e.g. virtual-thread SuspendedStacks) strictly
// during STW so delimcc_oneshot.c never races with concurrent markCycle
// updates.
static void traceLiveVirtualThreadStacksSTW(HelixHeap *heap, bool recordCRDT) {
    GC_ObjectTracerFn *trace =
        atomic_load_explicit(&heap->objectTracer, memory_order_acquire);
    if (trace == NULL)
        return;

    // Fixpoint loop handles suspended virtual threads referencing other
    // suspended virtual threads.
    bool progress = true;
    while (progress) {
        progress = false;
        HelixLocalStack stack;
        HelixLocalStack_Init(&stack, &heap->oldMarkQueue);
        HelixLocalStack youngStack;
        HelixLocalStack_Init(&youngStack, &heap->oldMarkYoungQueue);
        HelixLocalSpanQueue spans;
        HelixLocalSpanQueue_Init(&spans, &heap->oldSpanQueue);
        OldMarkRootCtx rootCtx = {&stack, &youngStack, &spans};
        mutex_lock(&heap->specialObjectsLock);
        for (size_t i = 0; i < heap->specialObjectCount; i++) {
            Object *obj = heap->specialObjects[i];
            if (obj == NULL ||
                HelixHeap_FindObjectContaining(heap, (uintptr_t)obj) != obj)
                continue;
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap, obj))
                continue;
            uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
            if (HelixObject_IsForwardedWord(h))
                continue;
            Rtti *rtti = HelixObject_RttiFromHeader(h);
            if (Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
                // Ensure newly allocated (allocate-black) owner is also live.
                SpecialScanCtx sctx = {heap,    false,
                                       false,   HELIX_ROOT_FILTER_ALL,
                                       -1,      oldMarkRootCallback,
                                       &rootCtx};
                trace((void **)obj->fields, scanSpecialConservativeRange,
                      &sctx);
            }
        }
        mutex_unlock(&heap->specialObjectsLock);
        bool hadNewWork =
            (stack.cur != NULL && stack.cur->count > 0) ||
            (youngStack.cur != NULL && youngStack.cur->count > 0) ||
            (spans.pushChunk != NULL && spans.pushChunk->count > 0);
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixLocalSpanQueue_Flush(&spans);
        if (hadNewWork || !HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) ||
            !HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) ||
            !HelixSpanQueue_IsEmpty(&heap->oldSpanQueue)) {
            progress = true;
            workerOldMark(heap, recordCRDT, /*allowObjectTracer=*/true,
                          /*pinConservative=*/false, /*isConcurrent=*/false,
                          /*isParallel=*/false);
        }
    }
}

// Phase 3: Group-wise Remembered Set Build via CRDT (Paper Section 3.3)
typedef struct BuildRSetCardCtx {
    size_t cardIdx;
    uint32_t srcRegion;
} BuildRSetCardCtx;

static void buildRSetOverflowSlotVisitor(HelixHeap *heap,
                                         _Atomic(uintptr_t) *slot,
                                         Object *owner, void *rawCtx) {
    (void)owner;
    BuildRSetCardCtx *ctx = (BuildRSetCardCtx *)rawCtx;
    uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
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
        // workerOldUpdateRefs.
        HelixBitmap_SetAtomic(&heap->groupRSets[dstGroup], ctx->cardIdx);
    }
}

static void workerOldBuildRSet(HelixHeap *heap) {
    size_t totalCards = heap->taskLimit;
    const size_t batch = totalCards >= 65536U ? 2048U : 128U;
    uint32_t committed = HelixHeap_CommittedRegions(heap);

    for (;;) {
        size_t start = atomic_fetch_add_explicit(&heap->taskCursor, batch,
                                                 memory_order_relaxed);
        if (start >= totalCards)
            break;
        size_t end = start + batch;
        if (end > totalCards)
            end = totalCards;

        const size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
        for (size_t c = start; c < end; c++) {
            uintptr_t cardAddr = HelixHeap_AddrForCard(heap, c);
            uint32_t srcRegion = HelixHeap_RegionIndex(heap, cardAddr);
            if (srcRegion >= committed)
                break;
            HelixRegionState srcRegionSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[srcRegion].state, memory_order_acquire);
            if (srcRegionSt != HELIX_REGION_OLD &&
                srcRegionSt != HELIX_REGION_HUMONGOUS_START &&
                srcRegionSt != HELIX_REGION_HUMONGOUS_CONT) {
                // Skip non-Old (Free / Reclaiming / Young / Survivor) regions
                // in O(1) so concurrent Young reclaim never races Phase 3.
                size_t regionEndCard = (size_t)(srcRegion + 1U) * cardsPerRegion;
                if (regionEndCard > c + 1U) {
                    c = regionEndCard - 1U;
                }
                continue;
            }

            uint32_t entry = HelixCRDT_Load(&heap->crdt, c);
            if (entry == 0) {
                // No outgoing cross-region refs in this card: skip scanning!
                continue;
            }
            if (entry != HELIX_CRDT_OVERFLOW) {
                // Fast path: translate up to 2 recorded region IDs directly to
                // group-wise remembered sets WITHOUT scanning the card!
                // Include intra-group cross-region targets (g == srcGroup,
                // r != srcRegion) so regions pinned out of Group g at
                // Init-Group-g still have their references into evacuated
                // peers updated in Phase 4.3.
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
                // Slow path (-1 overflow): thoroughly scan this card only.
                // Skip Young/Survivor regions (Phase 4b scans them directly)
                // and clamp Old regions to their Phase 1 TAMS so concurrent
                // Phase 3 never reads active mutator TLABs.
                HelixRegionState srcSt = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[srcRegion].state, memory_order_acquire);
                if (HelixRegion_IsInactiveState(srcSt) ||
                    srcSt == HELIX_REGION_YOUNG ||
                    srcSt == HELIX_REGION_YOUNG_SURVIVOR) {
                    continue;
                }
                uintptr_t scanLimit = atomic_load_explicit(
                    &heap->regions[srcRegion].tams, memory_order_acquire);
                BuildRSetCardCtx ctx = {c, srcRegion};
                scanCardPreciseSlots(heap, c, scanLimit, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     buildRSetOverflowSlotVisitor, &ctx);
            }
        }
    }
}

// Phase 4a: Evacuate live objects in the current Old Group `g`.
static void workerOldEvacGroup(HelixHeap *heap) {
    resetWorkerPlabs(heap);
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx < 0 || (uint32_t)gIdx >= heap->groupPlan.groupCount)
        return;
    HelixGroup *group = &heap->groupPlan.groups[gIdx];
    enterOldGroupWorker(heap);

    for (;;) {
        if (UNLIKELY(atomic_load_explicit(&heap->oldGroupPauseRequested,
                                          memory_order_acquire))) {
            parkOldGroupWorker(heap);
        }
        size_t idx = atomic_fetch_add_explicit(&heap->taskCursor, 1,
                                               memory_order_relaxed);
        if (idx >= group->count)
            break;
        uint32_t rIdx = group->regionIds[idx];
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) != HELIX_CSET_OLD) {
            continue;
        }
        HelixRegion *r = &heap->regions[rIdx];
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_acquire);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);

        // 1. Evacuate marked live objects in [base, tams).
        size_t gCur = HelixHeap_GranuleIndex(heap, base);
        size_t gTams = HelixHeap_GranuleIndex(heap, tams);
        size_t found = 0;
        while (
            HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gTams, &found)) {
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
            evacuateObjectImpl(heap, obj, NULL, &workerOldPlab, NULL, true,
                               NULL);
            if (UNLIKELY(atomic_load_explicit(&heap->oldGroupPauseRequested,
                                              memory_order_acquire))) {
                parkOldGroupWorker(heap);
            }
            gCur = found + 1;
        }

        // 2. Evacuate allocate-black objects in [tams, top).
        size_t gTop = HelixHeap_GranuleIndex(heap, top);
        gCur = gTams;
        while (
            HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gTop, &found)) {
            Object *obj = (Object *)HelixHeap_AddrForGranule(heap, found);
            evacuateObjectImpl(heap, obj, NULL, &workerOldPlab, NULL, true,
                               NULL);
            if (UNLIKELY(atomic_load_explicit(&heap->oldGroupPauseRequested,
                                              memory_order_acquire))) {
                parkOldGroupWorker(heap);
            }
            gCur = found + 1;
        }
    }
    leaveOldGroupWorker(heap);
    resetWorkerPlabs(heap);
}

// Phase 4b / 4.3b / 4.4: Update references pointing into current Old Group `g`.
// Any late evacuation of an unforwarded Group-g object marks its To-Space copy
// in `oldDeltaCards` & `cardSnapshot` (NEVER `cardTable`) and pushes `copy`
// onto the worker-local `OldGroupLateCopyCtx` stack so outgoing Group-g slots
// inside `copy` are transitively updated in-place in O(late copies) instead of
// forcing full-heap single-threaded cardTable rescans inside Finish-Group STW.
typedef struct OldGroupLateCopyCtx {
    Object *inlineBuf[256];
    Object **items;
    size_t count;
    size_t cap;
} OldGroupLateCopyCtx;

static inline void oldGroupLateCtxInit(OldGroupLateCopyCtx *ctx) {
    ctx->items = ctx->inlineBuf;
    ctx->count = 0;
    ctx->cap = 256;
}

static inline void oldGroupLateCtxPush(OldGroupLateCopyCtx *ctx, Object *obj) {
    if (UNLIKELY(ctx->count == ctx->cap)) {
        size_t newCap = ctx->cap * 2U;
        Object **grown = (Object **)malloc(newCap * sizeof(Object *));
        if (grown == NULL)
            abort();
        memcpy(grown, ctx->items, ctx->count * sizeof(Object *));
        if (ctx->items != ctx->inlineBuf)
            free(ctx->items);
        ctx->items = grown;
        ctx->cap = newCap;
    }
    ctx->items[ctx->count++] = obj;
}

static inline void oldGroupLateCtxDestroy(OldGroupLateCopyCtx *ctx) {
    if (ctx->items != ctx->inlineBuf) {
        free(ctx->items);
        ctx->items = ctx->inlineBuf;
    }
    ctx->count = 0;
    ctx->cap = 256;
}

static void updateOldGroupSlotVisitor(HelixHeap *heap, _Atomic(uintptr_t) *slot,
                                      Object *owner, void *rawCtx) {
    (void)owner;
    uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val))
        return;
    uint32_t dstRegion = HelixHeap_RegionIndex(heap, val);
    if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[dstRegion],
                             memory_order_acquire) != HELIX_CSET_OLD) {
        return;
    }
    // Never evacuate/resurrect dead pre-TAMS Group-g objects reachable only
    // from stale slots of dead Old/Young objects in dirty cards.
    if (!HelixCollector_IsObjectLiveAfterOldMark(heap, (Object *)val)) {
        return;
    }
    bool wonCopy = false;
    Object *resolved = evacuateObjectImpl(heap, (Object *)val, NULL,
                                          &workerOldPlab, NULL, true, &wonCopy);
    if (wonCopy && rawCtx != NULL) {
        oldGroupLateCtxPush((OldGroupLateCopyCtx *)rawCtx, resolved);
    }
    if (resolved != (Object *)val) {
        uintptr_t expected = val;
        atomic_compare_exchange_strong_explicit(
            slot, &expected, (uintptr_t)resolved, memory_order_release,
            memory_order_relaxed);
    }
}

static inline void drainOldGroupLateCopies(HelixHeap *heap,
                                           OldGroupLateCopyCtx *ctx) {
    while (ctx->count > 0) {
        Object *copy = ctx->items[--ctx->count];
        visitObjectPreciseSlotsRange(heap, copy, 0, UINTPTR_MAX, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     updateOldGroupSlotVisitor, ctx);
    }
}

// Safe rendezvous pause point for Old Phase 4 workers: only called at a
// published-copy / completed-card boundary. Drains the worker-private lateCtx
// stack first so no copied-but-unscanned Old To-Space object remains hidden in
// the paused C stack.
static inline void oldGroupWorkerParkPoint(HelixHeap *heap,
                                           OldGroupLateCopyCtx *lateCtx) {
    if (UNLIKELY(atomic_load_explicit(&heap->oldGroupPauseRequested,
                                      memory_order_acquire))) {
        if (lateCtx != NULL) {
            drainOldGroupLateCopies(heap, lateCtx);
        }
        parkOldGroupWorker(heap);
    }
}

static void workerOldUpdateRefs(HelixHeap *heap) {
    resetWorkerPlabs(heap);
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx < 0 || (uint32_t)gIdx >= heap->groupPlan.groupCount)
        return;
    enterOldGroupWorker(heap);
    OldGroupLateCopyCtx lateCtx;
    oldGroupLateCtxInit(&lateCtx);
    HelixBitmap *rset = &heap->groupRSets[gIdx];
    size_t totalCards = heap->taskLimit;
    const size_t batch = totalCards >= 65536U
                             ? 2048U
                             : (HELIX_TLAB_MAX_REFILL >> HELIX_CARD_SHIFT);
    uint32_t committed = HelixHeap_CommittedRegions(heap);

    for (;;) {
        size_t start = atomic_fetch_add_explicit(&heap->taskCursor, batch,
                                                 memory_order_relaxed);
        if (start >= totalCards)
            break;
        size_t end = start + batch;
        if (end > totalCards)
            end = totalCards;

        for (size_t c = start; c < end;) {
            uintptr_t cardAddr = HelixHeap_AddrForCard(heap, c);
            uint32_t rIdx = HelixHeap_RegionIndex(heap, cardAddr);
            if (rIdx >= committed) {
                c++;
                continue;
            }
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[rIdx].state, memory_order_acquire);
            uint8_t cset =
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire);
            if (HelixRegion_IsInactiveState(st) || cset == HELIX_CSET_OLD ||
                cset == HELIX_CSET_YOUNG) {
                // Skip remaining cards of this batch lying inside rIdx.
                // Rendezvous guarantees Young CSet/RECLAIMING regions are
                // never read while their metadata is being cleared.
                size_t nextRegionCard =
                    ((size_t)(rIdx + 1U))
                    << (heap->regionShift - HELIX_CARD_SHIFT);
                c = nextRegionCard < end ? nextRegionCard : end;
                oldGroupWorkerParkPoint(heap, &lateCtx);
                continue;
            }

            if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) {
                // Init-Group-g STW aligned all mutator TLABs and snapshotted
                // Young/Survivor `tams = top`. Post-Init-Group-g allocations
                // landed while `evac_active == 1` (To-Space invariant) and
                // have `cardAddr >= tams`, so skip them without reading active
                // mutator TLAB bitmaps.
                uintptr_t scanLimit = atomic_load_explicit(
                    &heap->regions[rIdx].tams, memory_order_acquire);
                size_t nextRegionCard =
                    ((size_t)(rIdx + 1U))
                    << (heap->regionShift - HELIX_CARD_SHIFT);
                size_t batchEnd = nextRegionCard < end ? nextRegionCard : end;
                if (cardAddr >= scanLimit) {
                    c = batchEnd;
                    continue;
                }
                if (atomic_load_explicit(&heap->regions[rIdx].bitmapState,
                                         memory_order_acquire) !=
                    HELIX_BM_FULL) {
                    uintptr_t batchEndAddr =
                        HelixHeap_AddrForCard(heap, batchEnd);
                    scanYoungRangePreciseSlots(
                        heap, rIdx, cardAddr, batchEndAddr, scanLimit, true,
                        HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                        updateOldGroupSlotVisitor, &lateCtx);
                    c = batchEnd;
                    oldGroupWorkerParkPoint(heap, &lateCtx);
                } else {
                    scanCardPreciseSlots(heap, c, scanLimit, true,
                                         HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                         updateOldGroupSlotVisitor, &lateCtx);
                    c++;
                    if ((c & 15U) == 0U) {
                        oldGroupWorkerParkPoint(heap, &lateCtx);
                    }
                }
                continue;
            }

            if ((c & 63U) == 0U && c + 64U <= end) {
                uint64_t rsetWord = atomic_load_explicit(&rset->words[c >> 6],
                                                         memory_order_relaxed);
                if (rsetWord == 0ULL) {
                    // Concurrent Young GC and mutator barriers write 1-byte
                    // atomics into oldDeltaCards / oldGroupCardSnapshot; use
                    // matching 1-byte atomic loads (no mixed-width 8-byte UB).
                    uint8_t snapBytes[64];
                    uint8_t deltaBytes[64];
                    bool anyDirty = false;
                    for (uint32_t k = 0; k < 64U; k++) {
                        uint8_t sv = atomic_load_explicit(
                            (_Atomic(uint8_t) *)&heap
                                ->oldGroupCardSnapshot[c + k],
                            memory_order_acquire);
                        uint8_t dv = atomic_load_explicit(
                            (_Atomic(uint8_t) *)&heap->oldDeltaCards[c + k],
                            memory_order_acquire);
                        snapBytes[k] = sv;
                        deltaBytes[k] = dv;
                        if (sv != 0 || dv != 0)
                            anyDirty = true;
                    }
                    if (!anyDirty) {
                        c += 64U;
                        continue;
                    }
                    for (uint32_t k = 0; k < 64U; k++) {
                        if (snapBytes[k] != 0 && deltaBytes[k] == 0) {
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&heap->oldDeltaCards[c + k],
                                1, memory_order_release);
                        }
                        if (snapBytes[k] != 0 || deltaBytes[k] != 0) {
                            scanCardPreciseSlots(
                                heap, c + k, 0, true,
                                HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                updateOldGroupSlotVisitor, &lateCtx);
                        }
                        if ((k & 15U) == 15U && lateCtx.count > 0) {
                            drainOldGroupLateCopies(heap, &lateCtx);
                        }
                        if ((k & 15U) == 15U) {
                            oldGroupWorkerParkPoint(heap, &lateCtx);
                        }
                    }
                    c += 64U;
                    continue;
                }
            }

            uint8_t snapDirty = atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->oldGroupCardSnapshot[c],
                memory_order_acquire);
            if (snapDirty != 0 &&
                atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                    memory_order_relaxed) == 0) {
                atomic_store_explicit(
                    (_Atomic(uint8_t) *)&heap->oldDeltaCards[c], 1,
                    memory_order_release);
            }
            bool needScan = HelixBitmap_TestRelaxed(rset, c) ||
                            snapDirty != 0 ||
                            (atomic_load_explicit(
                                 (_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                 memory_order_acquire) != 0);
            if (needScan) {
                scanCardPreciseSlots(heap, c, 0, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     updateOldGroupSlotVisitor, &lateCtx);
            }
            c++;
            if ((c & 15U) == 0U) {
                oldGroupWorkerParkPoint(heap, &lateCtx);
            }
        }
        if (UNLIKELY(lateCtx.count > 0)) {
            drainOldGroupLateCopies(heap, &lateCtx);
        }
        oldGroupWorkerParkPoint(heap, &lateCtx);
    }
    drainOldGroupLateCopies(heap, &lateCtx);
    oldGroupLateCtxDestroy(&lateCtx);
    leaveOldGroupWorker(heap);
    resetWorkerPlabs(heap);
}

// Snapshot Young/Survivor `tams = top` strictly inside STW so concurrent
// Phase 4.3 and pre-drain workers never scan active post-STW mutator TLABs.
// Preserves the unique topmost TLAB slice in each region via card-aligned
// snapshot anchors (zero wasted regions on tight heaps) while retiring any
// lower shared-region TLAB so no thread can ever allocate below `r->tams`.
static void snapshotYoungTamsAndAlignTlabsSTW(HelixHeap *heap) {
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) {
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
            atomic_store_explicit(&r->tams, top, memory_order_release);
        }
    }
    HelixMutatorThreads_ForEach(t) {
        t->oldCopyPlab.cursor = 0;
        t->oldCopyPlab.limit = 0;
        t->oldCopyPlab.spanStart = 0;
        t->oldCopyPlab.regionId = UINT32_MAX;
        t->oldCopyPlab.nextPlabSize = 0;
        if (t->tlab.regionId != UINT32_MAX && t->tlab.regionId < committed) {
            HelixRegion *r = &heap->regions[t->tlab.regionId];
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (t->tlab.limit == rTop) {
                uintptr_t aligned =
                    HelixMutatorThread_AlignTlabForSnapshot(t, HELIX_CARD_SIZE);
                if (aligned != 0) {
                    atomic_store_explicit(&r->tams, aligned,
                                          memory_order_release);
                }
            } else {
                // Another mutator claimed a higher slice in the same Young
                // region: retire this lower TLAB so no thread can allocate
                // below `r->tams`.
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
static void workerOldDrainLvbCopies(HelixHeap *heap) {
    resetWorkerPlabs(heap);
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx < 0 || (uint32_t)gIdx >= heap->groupPlan.groupCount)
        return;

    enterOldGroupWorker(heap);
    OldGroupLateCopyCtx lateCtx;
    oldGroupLateCtxInit(&lateCtx);
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(&heap->oldLvbCopyQueue)) != NULL) {
        for (size_t i = 0; i < chunk->count; i++) {
            Object *copy = (Object *)chunk->items[i];
            if (copy == NULL || !HelixHeap_ContainsPtr(heap, copy))
                continue;
            uintptr_t h = HelixObject_LoadHeaderAcquire(copy);
            if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
                continue;
            size_t sz = HelixObject_SizeFromHeader(copy, h);
            markCardsInByteTable(heap, heap->oldDeltaCards, (uintptr_t)copy,
                                 sz);
            markCardsInByteTable(heap, heap->oldGroupCardSnapshot,
                                 (uintptr_t)copy, sz);
            visitObjectPreciseSlotsRange(heap, copy, 0, UINTPTR_MAX, true,
                                         HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                         updateOldGroupSlotVisitor, &lateCtx);
            if (UNLIKELY(lateCtx.count > 0)) {
                drainOldGroupLateCopies(heap, &lateCtx);
            }
            oldGroupWorkerParkPoint(heap, &lateCtx);
        }
        HelixWorkQueue_RecycleChunk(&heap->oldLvbCopyQueue, chunk);
    }
    drainOldGroupLateCopies(heap, &lateCtx);
    oldGroupLateCtxDestroy(&lateCtx);
    leaveOldGroupWorker(heap);
    resetWorkerPlabs(heap);
}

static void workerOldMergeCards(HelixHeap *heap) {
    size_t totalCards = heap->taskLimit;
    const size_t batch = totalCards >= 65536U ? 8192U : 1024U;
    uint8_t *drainCards = heap->oldGroupDrainCards;
    uint8_t *snapCards = heap->oldGroupCardSnapshot;
    uint8_t *deltaCards = heap->oldDeltaCards;
    uint8_t *activeCards = heap->cardTable;

    for (;;) {
        size_t start = atomic_fetch_add_explicit(&heap->taskCursor, batch,
                                                 memory_order_relaxed);
        if (start >= totalCards)
            break;
        size_t end = start + batch;
        if (end > totalCards)
            end = totalCards;

        size_t c = start;
        while (c < end) {
            if ((c & 15U) == 0U && c + 16U <= end) {
                bool anyDrain = HelixSimd_AnyNonZero16(&drainCards[c]);
                bool anySnap = HelixSimd_AnyNonZero16(&snapCards[c]);
                if (!anyDrain && !anySnap) {
                    c += 16U;
                    continue;
                }
                if (anyDrain) {
                    for (size_t k = 0; k < 16U; k++) {
                        if (drainCards[c + k] != 0) {
                            drainCards[c + k] = 0;
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&deltaCards[c + k], 1,
                                memory_order_release);
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&activeCards[c + k], 1,
                                memory_order_relaxed);
                        }
                    }
                }
                if (anySnap) {
                    for (size_t k = 0; k < 16U; k++) {
                        if (snapCards[c + k] != 0) {
                            snapCards[c + k] = 0;
                            atomic_store_explicit(
                                (_Atomic(uint8_t) *)&activeCards[c + k], 1,
                                memory_order_relaxed);
                        }
                    }
                }
                c += 16U;
                continue;
            }
            if (drainCards[c] != 0) {
                drainCards[c] = 0;
                atomic_store_explicit((_Atomic(uint8_t) *)&deltaCards[c], 1,
                                      memory_order_release);
                atomic_store_explicit((_Atomic(uint8_t) *)&activeCards[c], 1,
                                      memory_order_relaxed);
            }
            if (snapCards[c] != 0) {
                snapCards[c] = 0;
                atomic_store_explicit((_Atomic(uint8_t) *)&activeCards[c], 1,
                                      memory_order_relaxed);
            }
            c++;
        }
    }
}

uint32_t HelixCollector_ComputeBaseOldTriggerRegions(const HelixHeap *heap,
                                                     uint32_t committed) {
    uint32_t baseTrigger =
        (uint32_t)((double)committed * heap->oldTriggerRatio);
    if (baseTrigger < 1U)
        baseTrigger = 1U;
    uint64_t completedOld =
        atomic_load_explicit(&heap->oldGcCount, memory_order_relaxed);
    // Before the first Old GC has measured real cycle latency, do not slash the
    // trigger by an unmeasured 50ms lead time while the heap still has growth
    // headroom (which otherwise fires premature Old GCs at ~43% of 32-64MB
    // ramp-up heaps). On fixed-cap / near-cap heaps, scale the initial estimate
    // proportionally to committed heap size (~4 GB/s) instead of assuming 50ms.
    if (completedOld == 0ULL && committed < ((heap->maxRegions * 3U) / 4U)) {
        return baseTrigger;
    }
    double promoBps = (double)atomic_load_explicit(&heap->promotionRateBps,
                                                   memory_order_relaxed);
    double estSec;
    if (completedOld == 0ULL) {
        double committedBytes = (double)committed * (double)heap->regionSize;
        estSec = committedBytes / (4.0 * 1024.0 * 1024.0 * 1024.0);
        if (estSec < 0.002)
            estSec = 0.002;
        if (estSec > 0.050)
            estSec = 0.050;
    } else {
        estSec = (double)atomic_load_explicit(&heap->estimatedOldGcNs,
                                              memory_order_relaxed) /
                 1e9;
    }
    double leadBytes = promoBps * estSec * 1.5;
    uint32_t leadRegions = (uint32_t)(leadBytes / (double)heap->regionSize);
    if (leadRegions > baseTrigger / 3U)
        leadRegions = baseTrigger / 3U;
    return baseTrigger > leadRegions ? (baseTrigger - leadRegions)
                                     : baseTrigger;
}

static void updateOldTriggerAfterMajorGC(HelixHeap *heap) {
    uint32_t postCommitted = HelixHeap_CommittedRegions(heap);
    uint32_t survivingOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    if (postCommitted < heap->maxRegions &&
        (double)survivingOldR >=
            (double)postCommitted * (heap->oldTriggerRatio * 0.75)) {
        double targetDenom = heap->oldTriggerRatio * 0.60;
        if (targetDenom < 0.25)
            targetDenom = 0.25;
        uint32_t desiredCommitted =
            (uint32_t)((double)survivingOldR / targetDenom) + 4U;
        if (desiredCommitted > postCommitted) {
            HelixHeap_TryGrow(heap, desiredCommitted - postCommitted);
            postCommitted = HelixHeap_CommittedRegions(heap);
        }
    }
    uint32_t baseDyn =
        HelixCollector_ComputeBaseOldTriggerRegions(heap, postCommitted);
    uint32_t hysteresisFloor = 0U;
    if (survivingOldR >= baseDyn) {
        uint32_t headroom = postCommitted > survivingOldR
                                ? (postCommitted - survivingOldR)
                                : 0U;
        uint32_t step = headroom / 4U;
        if (step < 2U)
            step = 2U;
        hysteresisFloor = survivingOldR + step;
        uint32_t maxCap =
            postCommitted > (HELIX_MIN_FREE_RESERVE_REGIONS + 2U)
                ? (postCommitted - HELIX_MIN_FREE_RESERVE_REGIONS - 2U)
                : postCommitted;
        if (hysteresisFloor > maxCap)
            hysteresisFloor = maxCap;
    }
    atomic_store_explicit(&heap->oldTriggerMinRegions, hysteresisFloor,
                          memory_order_release);
}

static bool shouldTriggerYoungGC(const HelixHeap *heap, uint32_t committed,
                                 uint32_t youngR, uint32_t freeR) {
    if (committed == 0U || youngR == 0U)
        return false;
    if (heap->youngTriggerExplicit) {
        return ((double)youngR / (double)committed) >= heap->youngTriggerRatio;
    }
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    if (freeR <= reserveR + 2U)
        return true;

    // Before GC #1 (no survival history yet): when the heap still has growth
    // headroom below maxRegions, let the initial nursery reach 50% of the
    // committed heap so short-lived and high-survival ramp-up bursts avoid
    // premature 25% collections; on tight fixed-cap heaps (committed ==
    // maxRegions), measure survival early at the baseline 25% ratio.
    uint64_t yCount =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    bool hasGrowthHeadroom = committed < ((heap->maxRegions * 3U) / 4U);
    if (yCount == 0ULL) {
        double initRatio = hasGrowthHeadroom ? 0.50 : heap->youngTriggerRatio;
        return ((double)youngR / (double)committed) >= initRatio;
    }
    if (youngR < 4U)
        return false;

    // While committed heap is well below maxRegions (growth headroom available,
    // so mutators will not stall on To-Space exhaustion), pace Young GC cleanly
    // at 50% of committed regions (minimum 8 regions) so high-survival object
    // graphs do not pay repeated small-nursery evacuation cycles.
    if (hasGrowthHeadroom) {
        uint32_t targetYoungR = committed / 2U;
        if (targetYoungR < 8U)
            targetYoungR = 8U;
        return youngR >= targetYoungR;
    }

    uint32_t availR = youngR + freeR;
    uint32_t minYoungR = availR / 4U;
    if (minYoungR < 4U)
        minYoungR = 4U;
    if (youngR < minYoungR)
        return false;
    // Cap Young generation at 50% of non-Old space so large 4-12 GB+ heaps
    // keep generous free To-Space headroom for concurrent Old Group evacuation
    // and avoid multi-GB Young working-set RSS bloat.
    uint32_t maxYoungR = availR / 2U;
    if (maxYoungR >= 8U && youngR >= maxYoungR)
        return true;

    double ewmaSurv = (double)atomic_load_explicit(&heap->youngSurvivalPermille,
                                                   memory_order_relaxed) /
                      1000.0;
    double peakSurv =
        (double)atomic_load_explicit(&heap->youngSurvivalPeakPermille,
                                     memory_order_relaxed) /
        1000.0;
    double rawSurv = ewmaSurv > peakSurv ? ewmaSurv : peakSurv;

    // Unified adaptive headroom formula across both ephemeral (<35%) and
    // high-survival (>=35%) workloads: size To-Space reserve proportional to
    // measured survival (with tighter spike factor when survival is already
    // high so live-graph ramp-up uses ~48-55% of available space instead of
    // thrashing at 25%).
    double spikeFactor = rawSurv >= 0.35 ? 1.25 : 2.0;
    double estSurv = rawSurv * spikeFactor;
    if (estSurv < 0.05)
        estSurv = 0.05;
    if (estSurv > 1.0)
        estSurv = 1.0;

    double regSize = (double)heap->regionSize;
    double youngBytes = (double)youngR * regSize;
    double availBytes = (double)availR * regSize;
    double usableFreeBytes =
        freeR > reserveR ? (double)(freeR - reserveR) * regSize : 0.0;

    double estToSpace = youngBytes * estSurv;
    if (estToSpace < regSize)
        estToSpace = regSize;

    uint64_t estGcNs =
        atomic_load_explicit(&heap->estimatedYoungGcNs, memory_order_relaxed);
    uint64_t maxGcNs =
        atomic_load_explicit(&heap->maxRecentYoungGcNs, memory_order_relaxed);
    if (maxGcNs > estGcNs)
        estGcNs = maxGcNs;
    double allocBps = (double)atomic_load_explicit(&heap->youngAllocRateBps,
                                                   memory_order_relaxed);
    double estMutatorAlloc = allocBps * ((double)estGcNs / 1e9) * 1.5;
    if (estMutatorAlloc > availBytes * 0.40)
        estMutatorAlloc = availBytes * 0.40;

    double minHeadroom = availBytes * 0.12;
    if (minHeadroom < 2.0 * regSize)
        minHeadroom = 2.0 * regSize;
    double neededHeadroom =
        estMutatorAlloc > minHeadroom ? estMutatorAlloc : minHeadroom;

    return (estToSpace + neededHeadroom) >= usableFreeBytes;
}

static void servicePendingYoungDuringOld(HelixHeap *heap,
                                         bool callerIsMutator) {
    bool requested = atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                              memory_order_acq_rel);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t youngR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    if (requested || shouldTriggerYoungGC(heap, committed, youngR, freeR)) {
        HelixCollector_CollectYoung(heap, callerIsMutator);
    }
}

bool HelixCollector_CollectOld(HelixHeap *heap, bool callerIsMutator) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_OLD, false, 0ULL);
    }
    return collectOldImpl(heap, false);
}

static NOINLINE bool collectOldImpl(HelixHeap *heap, bool callerIsMutator) {
    if (!callerIsMutator) {
        if (!mutex_tryLock(&heap->gcCycleLock)) {
            return false;
        }
    } else {
        acquireGcCycleLock(heap, true);
    }

    // Ensure cardSnapshot, liveBitmap, oldDeltaCards, and CRDT are mapped
    // before entering STW or publishing oldGcActive = true.
    HelixHeap_EnsureYoungMetadata(heap);
    HelixHeap_EnsureOldMetadata(heap);

    // Ensure no Young GC worker holds a pre-TAMS PLAB before snapshotting TAMS.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    waitYoungGcIdle(heap, callerIsMutator);

    uint64_t cycleStartNs = Time_current_nanos();

    // Pre-STW metadata clear: while oldGcActive == false and Young GCs are
    // blocked by youngGcBlocked == true, no thread touches liveBitmap,
    // scannedBitmap, spanQueueState, crdt, or oldDeltaCards. Also materialize
    // any in-place tenured Old region (pinned Young -> Old with ANCHORS_ONLY)
    // outside STW so Green Tea Old Mark and Phase 4 always see HELIX_BM_FULL.
    uint32_t preCommitted = HelixHeap_CommittedRegions(heap);
    for (uint32_t i = 0; i < preCommitted; i++) {
        HelixRegion *r = &heap->regions[i];
        if (atomic_load_explicit(&r->state, memory_order_acquire) ==
                HELIX_REGION_OLD &&
            atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                HELIX_BM_FULL) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, i);
        }
    }
    size_t preGranules =
        ((size_t)preCommitted)
        << (heap->regionShift - HELIX_BITMAP_GRANULARITY_SHIFT);
    size_t preCards = ((size_t)preCommitted)
                      << (heap->regionShift - HELIX_CARD_SHIFT);
    size_t preSpans = ((size_t)preCommitted)
                      << (heap->regionShift - HELIX_SPAN_SHIFT);
    HelixBitmap_ClearAlignedRange(&heap->liveBitmap, 0, preGranules);
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0, preGranules);
    memset((void *)heap->spanQueueState, 0,
           preSpans * sizeof(*heap->spanQueueState));
    HelixCRDT_ClearCardRange(&heap->crdt, 0, preCards);
    memset(heap->oldDeltaCards, 0, preCards);
    memset(heap->oldGroupDrainCards, 0, preCards);
    memset(heap->oldGroupCardSnapshot, 0, preCards);
    HelixWorkQueue_Clear(&heap->oldMarkQueue);
    HelixWorkQueue_Clear(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Clear(&heap->oldMarkRawYoungRoots);
    HelixSpanQueue_Clear(&heap->oldSpanQueue);
    HelixWorkQueue_Clear(&heap->satbQueue);
    HelixWorkQueue_Clear(&heap->oldWeakRefQueue);
    HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);

    // =========================================================================
    // Phase 1: Concurrent SATB Marking + CRDT Piggyback
    // =========================================================================
    bool dbgOld = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG);
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    uint64_t imT0 = dbgOld ? Time_current_nanos() : 0ULL;
    MemoryPools_beforeCollection();

    // Retire mutator TLABs before snapshotting TAMS so every post-Init-Mark
    // allocation lands at addr >= TAMS (allocate-black invariant), and clear
    // shared Old To-Space so post-TAMS promotions do not dirty pre-TAMS sparse
    // Old candidates.
    HelixMutatorThreads_ForEach(t) { HelixMutatorThread_RetireBuffers(t); }
    atomic_store_explicit(&heap->activeYoungRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activeOldCopyRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activePinnedRegionId, UINT32_MAX,
                          memory_order_release);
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
        memset((void *)(heap->spanQueueState + preSpans), 0,
               (committedSpans - preSpans) * sizeof(*heap->spanQueueState));
    }
    if (UNLIKELY(committedCards > preCards)) {
        HelixCRDT_ClearCardRange(&heap->crdt, preCards, committedCards);
        memset(heap->oldDeltaCards + preCards, 0, committedCards - preCards);
        memset(heap->oldGroupDrainCards + preCards, 0,
               committedCards - preCards);
        memset(heap->oldGroupCardSnapshot + preCards, 0,
               committedCards - preCards);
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
    }
    uint64_t imT2 = dbgOld ? Time_current_nanos() : 0ULL;

    HelixLocalStack initStack;
    HelixLocalStack_Init(&initStack, &heap->oldMarkQueue);
    HelixLocalStack initYoungStack;
    HelixLocalStack_Init(&initYoungStack, &heap->oldMarkYoungQueue);
    HelixLocalSpanQueue initSpans;
    HelixLocalSpanQueue_Init(&initSpans, &heap->oldSpanQueue);
    OldMarkRootCtx initRootCtx = {&initStack, &initYoungStack, &initSpans};
    HelixRoots_ScanAll(heap, /*pinRegions=*/false,
                       HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG, -1,
                       oldMarkRootCallback, &initRootCtx);
    HelixLocalStack_Flush(&initStack);
    HelixLocalStack_Flush(&initYoungStack);
    HelixLocalSpanQueue_Flush(&initSpans);

    atomic_store_explicit(&heap->oldGcActive, true, memory_order_release);
    atomic_store_explicit(&heap->oldMarkingActive, true, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
        memory_order_release);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_OLD_MARK,
                          memory_order_release);
    uint64_t imT3 = dbgOld ? Time_current_nanos() : 0ULL;
    HelixSynchronizer_Release(callerIsMutator);
    if (UNLIKELY(dbgOld && (imT3 - imT0) >= 500000ULL)) {
        GC_LOG_DEBUG("Helix Init-Old-Mark STW slow (%.3fms): retire=%.3fms "
                     "regions=%.3fms roots=%.3fms committed=%u",
                     (double)(imT3 - imT0) / 1e6, (double)(imT1 - imT0) / 1e6,
                     (double)(imT2 - imT1) / 1e6, (double)(imT3 - imT2) / 1e6,
                     committed);
    }

    // Resolve deferred unmaterialized Young root words in parallel outside STW
    // while `youngGcBlocked == true` keeps pre-TAMS Young regions fixed.
    if (!HelixWorkQueue_IsEmpty(&heap->oldMarkRawYoungRoots)) {
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS, 1,
                                  false);
    }

    // Concurrent multi-threaded marking with CRDT piggyback. Allow Young GC to
    // co-run throughout Phase 1 (Paper Section 4.1 & 5.6); if this thread is a
    // mutator driving Old GC, temporarily transition to Unmanaged so co-running
    // Young GC STW safepoints never deadlock on oldMarkPauseCond / workerDone.
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);
    if (callerIsMutator) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
    }
    HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
    if (callerIsMutator) {
        HelixMutatorThread_Admit(currentMutatorThread);
    }

    // Block new Young GCs and wait for any co-running Young GC to finish
    // before Final-Mark STW; drain any promoted / Young->Old references
    // discovered during the co-running Young GC concurrently before STW.
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    waitYoungGcIdle(heap, callerIsMutator);
    if (!HelixWorkQueue_IsEmpty(&heap->oldMarkQueue) ||
        !HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue) ||
        !HelixSpanQueue_IsEmpty(&heap->oldSpanQueue) ||
        !HelixWorkQueue_IsEmpty(&heap->satbQueue)) {
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MARK, 1, false);
    }

    // Short STW Final-Mark: flush SATB buffers, drain tail, trace virtual
    // thread suspended stacks atomically with GCHooks markCycle, process
    // WeakRefs, and immediately reclaim dead humongous & empty old regions.
    HelixSynchronizer_AcquireBlocking(callerIsMutator);
    HelixBarrier_FlushAllMutatorSatb(heap);
    workerOldMark(heap, true, /*allowObjectTracer=*/false,
                  /*pinConservative=*/false, /*isConcurrent=*/false,
                  /*isParallel=*/false);

    GCHooks_markStarted();
    traceLiveVirtualThreadStacksSTW(heap, true);
    GCHooks_markCompleted();

    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_release);
    atomic_store_explicit(&heap->oldMarkingActive, false, memory_order_release);

    processOldWeakSlotsAndSpecialsSTW(heap);

    bool concurrentOldWeak =
        (HelixWorkQueue_ChunkCount(&heap->oldWeakRefQueue) > 1U);
    if (!concurrentOldWeak) {
        // Fast path (<= 1 chunk / <= 256 WeakRefs): drain inline in Final-Mark
        // STW with zero extra safepoint overhead.
        workerOldWeakProc(heap);
    } else {
        // Concurrent Old WeakReference processing (Paper Section 4.4): arm
        // HELIX_WEAK_PROC_OLD BEFORE releasing Final-Mark STW and hold
        // youngGcBlocked=true + defer empty region reclamation so no region
        // holding dying referents is recycled before parallel weak-proc ends.
        atomic_fetch_or_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            HELIX_WEAK_PROC_OLD, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        HelixSynchronizer_Release(callerIsMutator);

        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_WEAK_PROC, 1, false);

        // Tiny Post-Old-Weak STW: disarm HELIX_WEAK_PROC_OLD before reclaiming
        // dead Humongous and empty Old regions.
        HelixSynchronizer_AcquireBlocking(callerIsMutator);
        atomic_fetch_and_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            (uint8_t)~HELIX_WEAK_PROC_OLD, memory_order_release);
    }

    uint32_t emptyReclaimed = 0;
    uint32_t deferredFinalReclaim = 0;
    committed = HelixHeap_CommittedRegions(heap);
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) ||
            st == HELIX_REGION_HUMONGOUS_CONT)
            continue;
        recomputeRegionPermanentPinsSTW(heap, r);
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            if (!HelixCollector_IsObjectLiveAfterOldMark(heap,
                                                         (Object *)base)) {
                uint32_t span = r->humongousSpan ? r->humongousSpan : 1U;
                for (uint32_t k = 0; k < span; k++) {
                    HelixHeap_DeferFreeRegionSTW(heap, i + k);
                    heap->oldReclaimIds[deferredFinalReclaim++] = i + k;
                }
                emptyReclaimed++;
            }
        } else if (st == HELIX_REGION_OLD && !HelixRegion_IsPinned(r)) {
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
            size_t live =
                atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
            if (live == 0 && top == tams) {
                HelixHeap_DeferFreeRegionSTW(heap, i);
                heap->oldReclaimIds[deferredFinalReclaim++] = i;
                emptyReclaimed++;
            }
        }
    }
    HelixSynchronizer_Release(callerIsMutator);
    if (deferredFinalReclaim > 0U) {
        HelixHeap_FinishDeferredReclaim(heap, heap->oldReclaimIds,
                                        deferredFinalReclaim, true);
        HelixHeap_RefillEmergencyReserve(heap);
    }
    // Allow Young GC to co-run during Phase 2, Phase 3, and between Phase 4
    // Group evacuations.
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);
    servicePendingYoungDuringOld(heap, callerIsMutator);

    // =========================================================================
    // Phase 2: Simulation-based Hand-over-Hand Grouping (Algorithm 1 & 2)
    // =========================================================================
    // Clear shared Old copy region before assigning groupIds so co-running
    // Young promotions never reuse a region entering a collection group.
    atomic_store_explicit(&heap->activeOldCopyRegionId, UINT32_MAX,
                          memory_order_release);
    atomic_store_explicit(&heap->activePinnedRegionId, UINT32_MAX,
                          memory_order_release);
    committed = HelixHeap_CommittedRegions(heap);
    double curPromoBps = (double)atomic_load_explicit(&heap->promotionRateBps,
                                                      memory_order_relaxed);
    double curEstSec = (double)atomic_load_explicit(&heap->estimatedOldGcNs,
                                                    memory_order_relaxed) /
                       1e9;
    HelixGroupingInput gInput = {
        .regions = heap->regions,
        .regionCount = committed,
        .regionSize = heap->regionSize,
        .freeRegionCount =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire),
        .promotionRateBytesPerSec = curPromoBps,
        .estimatedGcTimeSec = curEstSec,
        .liveThreshold = heap->liveThreshold,
        .youngRatio = heap->youngRatio,
        .maxGroups = heap->maxGroups};
    HelixGrouping_ConstructGroups(&gInput, &heap->groupPlan);

    // =========================================================================
    // Phase 3: Group-wise Remembered Sets Build (using CRDT)
    // =========================================================================
    uint32_t groupReclaimedTotal = 0;
    if (heap->groupPlan.groupCount > 0) {
        atomic_store_explicit(&heap->phase, HELIX_PHASE_OLD_BUILD_RSET,
                              memory_order_release);
        size_t rsetCards = HelixHeap_CommittedCards(heap);
        for (uint32_t g = 0; g < heap->groupPlan.groupCount; g++) {
            if (!HelixHeap_EnsureGroupRSet(heap, g)) {
                HelixBitmap_ClearAlignedRange(&heap->groupRSets[g], 0,
                                              rsetCards);
            }
        }
        HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_BUILD_RSET, rsetCards,
                                  false);
        servicePendingYoungDuringOld(heap, callerIsMutator);

        // =====================================================================
        // Phase 4: Multi-Round Per-Group Concurrent Evacuation & Reclamation
        // =====================================================================
        atomic_store_explicit(&heap->phase, HELIX_PHASE_OLD_EVAC_GROUP,
                              memory_order_release);

        for (uint32_t g = 0; g < heap->groupPlan.groupCount; g++) {
            HelixGroup *group = &heap->groupPlan.groups[g];
            if (group->count == 0)
                continue;

            // Pre-Group Young GC headroom guard: reclaim accumulated Young
            // regions BEFORE `youngGcBlocked = true` blocks Young GC during
            // Group g Init/Finish so high-throughput mutators on 8-12 GB heaps
            // never exhaust free regions and fall back to Full STW GC.
            uint32_t preYoungR = atomic_load_explicit(&heap->youngRegionCount,
                                                      memory_order_relaxed);
            uint32_t preFreeR = atomic_load_explicit(&heap->freeRegionCount,
                                                     memory_order_relaxed);
            if (preYoungR >= 8U && preYoungR * 2U >= preFreeR) {
                HelixCollector_CollectYoung(heap, callerIsMutator);
            }

            // Block new Young GCs and wait for any co-running Young GC to
            // finish before arming Old CSet for Group g (Phase 4.1 window).
            atomic_store_explicit(&heap->youngGcBlocked, true,
                                  memory_order_seq_cst);
            waitYoungGcIdle(heap, callerIsMutator);
            atomic_store_explicit(&heap->oldGroupEvacActive, true,
                                  memory_order_seq_cst);
            HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);

            // 4.1 Short STW Init-Group-g
            HelixSynchronizer_AcquireBlocking(callerIsMutator);
            snapshotYoungTamsAndAlignTlabsSTW(heap);
            for (uint32_t i = 0; i < group->count; i++) {
                HelixRegion_SetCyclePinBits(&heap->regions[group->regionIds[i]],
                                            HELIX_CYCLE_PIN_OLD_GROUP, false);
            }

            // Conservative roots & special objects: pin hit regions out of
            // Group g.
            HelixRoots_ScanAll(heap, /*pinRegions=*/true,
                               HELIX_ROOT_FILTER_OLD_GROUP, (int32_t)g, NULL,
                               NULL);
            scanAllSpecialObjects(heap, /*pinRegions=*/true,
                                  HELIX_ROOT_FILTER_OLD_GROUP, (int32_t)g, NULL,
                                  NULL);

            uint32_t armedInGroup = 0;
            for (uint32_t i = 0; i < group->count; i++) {
                uint32_t rIdx = group->regionIds[i];
                HelixRegion *r = &heap->regions[rIdx];
                if (atomic_load_explicit(&r->state, memory_order_relaxed) !=
                        HELIX_REGION_OLD ||
                    HelixRegion_IsPinned(r)) {
                    continue;
                }
                atomic_store_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[rIdx], HELIX_CSET_OLD,
                    memory_order_release);
                armedInGroup++;
            }

            if (armedInGroup == 0) {
                // No evacuable regions in this group: skip card table swap and
                // release STW directly with zero extra safepoint round-trip.
                HelixSynchronizer_Release(callerIsMutator);
                atomic_store_explicit(&heap->oldGroupEvacActive, false,
                                      memory_order_release);
                atomic_store_explicit(&heap->youngGcBlocked, false,
                                      memory_order_release);
                HelixHeap_NotifyGcProgress(heap);
                continue;
            }

            // O(1) Double Card Table swap inside Init-Group-g STW: mutators
            // resume onto the clean zeroed card table so Finish-Group-g only
            // scans cards mutated during Group g's Phase 4.2/4.3 window, while
            // the independent `oldGroupCardSnapshot` preserves pre-Group-g
            // Old-to-Young dirty cards and is merged into `oldDeltaCards`/
            // `cardTable` concurrently after Finish-Group-g STW.
            helixSwapCardTableWithOldGroupSnapshotSTW(heap);

            atomic_store_explicit(&heap->evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                                  HELIX_EVAC_NORMAL, memory_order_release);
            atomic_store_explicit(&heap->currentOldGroup, (int)g,
                                  memory_order_release);
            atomic_fetch_or_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                HELIX_EVAC_ACTIVE_OLD, memory_order_release);
            atomic_thread_fence(memory_order_seq_cst);
            HelixSynchronizer_Release(callerIsMutator);

            // Phase 4.2 / 4.3 / 4.3b open window: switch mutator driver to
            // Unmanaged BEFORE releasing youngGcBlocked so concurrent Young GC
            // STW safepoints never deadlock against the Old coordinator/worker.
            if (callerIsMutator) {
                HelixMutatorThread_SwitchState(currentMutatorThread,
                                               GC_MutatorThreadState_Unmanaged);
            }
            atomic_store_explicit(&heap->youngGcBlocked, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);

            // 4.2 Concurrent Evacuation of Group g
            HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_EVAC_GROUP,
                                      group->count, false);

            // 4.3 Concurrent Reference Updating for Group g
            size_t updateCards = HelixHeap_CommittedCards(heap);
            HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_UPDATE_REFS,
                                      updateCards, false);

            // 4.3b Concurrent O(LVB copies) Drain of mutator-evacuated To-Space
            // objects from Group g before Finish-Group-g STW.
            if (!HelixWorkQueue_IsEmpty(&heap->oldLvbCopyQueue)) {
                HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_DRAIN_LVB_COPIES,
                                          1, false);
            }

            // Return mutator driver to Managed BEFORE reasserting
            // youngGcBlocked=true, then block admission and drain any active
            // co-running Young GC before Finish-Group-g STW.
            if (callerIsMutator) {
                HelixMutatorThread_Admit(currentMutatorThread);
            }
            atomic_store_explicit(&heap->youngGcBlocked, true,
                                  memory_order_seq_cst);
            waitYoungGcIdle(heap, callerIsMutator);

            // 4.4 Short STW Finish-Group-g & Immediate Per-Group Reclamation
            HelixSynchronizer_AcquireBlocking(callerIsMutator);
            bool dbgFg = (GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG);
            uint64_t fgT0 = dbgFg ? Time_current_nanos() : 0ULL;
            // Drain any residual mutator LVB copies created right before STW
            // (typically 0-5 objects -> <0.02ms), then swap active `cardTable`
            // onto the all-zero `oldGroupDrainCards` in O(1) so mutators
            // resume immediately while `workerOldMergeCards` merges cards
            // concurrently outside STW.
            if (!HelixWorkQueue_IsEmpty(&heap->oldLvbCopyQueue)) {
                workerOldDrainLvbCopies(heap);
            }
            helixSwapCardTableWithDrainSTW(heap);
            size_t mergeCards = HelixHeap_CommittedCards(heap);
            uint64_t fgT1 = dbgFg ? Time_current_nanos() : 0ULL;
            updateWeakRefsAfterGroupEvacSTW(heap);
            updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_OLD, false);

            // If any armed region in Group g became emergency-pinned (OOM) or
            // permanently pinned during Phase 4.2/4.3, run the allocation-free
            // fixpoint to update forwarded peer refs / pin un-forwarded peers
            // BEFORE freeing remaining Group g regions.
            rescuePinnedCSetRegionsSTW(heap, HELIX_CSET_OLD, group->regionIds,
                                       group->count);
            uint64_t fgT2 = dbgFg ? Time_current_nanos() : 0ULL;

            uint32_t deferredGroupReclaim = 0;
            uint32_t pinnedInGroup = 0;
            for (uint32_t i = 0; i < group->count; i++) {
                uint32_t rIdx = group->regionIds[i];
                if (heap->csetTable[rIdx] == HELIX_CSET_OLD) {
                    heap->csetTable[rIdx] = HELIX_CSET_NONE;
                    if (!HelixRegion_IsPinned(&heap->regions[rIdx])) {
                        HelixHeap_DeferFreeRegionSTW(heap, rIdx);
                        heap->oldReclaimIds[deferredGroupReclaim++] = rIdx;
                        groupReclaimedTotal++;
                    } else {
                        pinnedInGroup++;
                        scrubForwardedShellsInPinnedRegionSTW(heap, rIdx);
                        HelixRegion_SetCyclePinBits(&heap->regions[rIdx],
                                                    HELIX_CYCLE_PIN_OLD_GROUP,
                                                    false);
                    }
                }
            }
            uint32_t committedFinish = HelixHeap_CommittedRegions(heap);
            for (uint32_t i = 0; i < committedFinish; i++) {
                HelixRegion_SetCyclePinBits(&heap->regions[i],
                                            HELIX_CYCLE_PIN_OLD_GROUP, false);
            }
            atomic_fetch_and_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                (uint8_t)~HELIX_EVAC_ACTIVE_OLD, memory_order_release);
            atomic_store_explicit(&heap->currentOldGroup, -1,
                                  memory_order_release);
            uint64_t fgT3 = dbgFg ? Time_current_nanos() : 0ULL;
            HelixSynchronizer_Release(callerIsMutator);
            if (UNLIKELY(dbgFg && (fgT3 - fgT0) >= 500000ULL)) {
                GC_LOG_DEBUG(
                    "Helix Finish-Group-%u STW slow (%.3fms): "
                    "lvb=%.3fms rescue=%.3fms scrub/reclaim=%.3fms "
                    "grp=%u pinned=%u",
                    g, (double)(fgT3 - fgT0) / 1e6, (double)(fgT1 - fgT0) / 1e6,
                    (double)(fgT2 - fgT1) / 1e6, (double)(fgT3 - fgT2) / 1e6,
                    group->count, pinnedInGroup);
            }
            // Merge Phase 4.2/4.3 dirty cards (`oldGroupDrainCards` ->
            // `oldDeltaCards` & `cardTable`) and pre-Group-g Old-to-Young cards
            // (`oldGroupCardSnapshot` -> `cardTable`) in parallel outside STW
            // while both oldGroupEvacActive and youngGcBlocked remain held.
            HelixHeap_RunParallelTask(heap, HELIX_TASK_OLD_MERGE_CARDS,
                                      mergeCards, false);
            if (deferredGroupReclaim > 0U) {
                HelixHeap_FinishDeferredReclaim(heap, heap->oldReclaimIds,
                                                deferredGroupReclaim, true);
            }
            HelixHeap_RefillEmergencyReserve(heap);
            atomic_store_explicit(&heap->oldGroupEvacActive, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->youngGcBlocked, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
            servicePendingYoungDuringOld(heap, callerIsMutator);
        }
    }

    uint64_t endNs = Time_current_nanos();
    uint64_t cycleNs = endNs - cycleStartNs;
    double elapsedSec = (double)cycleNs / 1e9;
    uint64_t prevEstNs =
        atomic_load_explicit(&heap->estimatedOldGcNs, memory_order_relaxed);
    uint64_t nextEstNs =
        (uint64_t)((double)prevEstNs * 0.7 + (double)cycleNs * 0.3);
    if (nextEstNs < 100000ULL)
        nextEstNs = 100000ULL;
    atomic_store_explicit(&heap->estimatedOldGcNs, nextEstNs,
                          memory_order_relaxed);

    updateOldTriggerAfterMajorGC(heap);

    atomic_fetch_add_explicit(&heap->oldGcCount, 1, memory_order_relaxed);
    atomic_store_explicit(&heap->phase, HELIX_PHASE_IDLE, memory_order_release);
    // Clear any stale async Old GC request set during pre-STW startup before
    // `oldGcActive` became true so Old GC never fires back-to-back right after
    // reclaiming Old regions.
    atomic_store_explicit(&heap->bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&heap->oldGcActive, false, memory_order_release);
    HelixHeap_NotifyGcProgress(heap);

    MemoryPools_afterCollection();
    jmx_stats_record_collection(cycleStartNs, endNs);

    mutex_unlock(&heap->gcCycleLock);

    HelixCollector_InvokePendingWeakRefCallback(heap, callerIsMutator);

    GC_LOG_DEBUG("Helix Old GC #%llu: groups=%u, emptyReclaimed=%u, "
                 "groupReclaimed=%u in %.2fms",
                 (unsigned long long)atomic_load(&heap->oldGcCount),
                 heap->groupPlan.groupCount, emptyReclaimed,
                 groupReclaimedTotal, elapsedSec * 1000.0);
    return true;
}

// =============================================================================
// Fallback Stop-The-World Full GC (Paper Section 4.3, uses all CPU cores)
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
    HelixHeap_EnsureYoungMetadata(heap);
    HelixHeap_EnsureOldMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, /*useChasingThreads=*/true);

    // Block new Young GCs and wait for any in-flight concurrent Young GC to
    // complete (Full STW is exclusive under gcCycleLock).
    atomic_store_explicit(&heap->youngGcBlocked, true, memory_order_seq_cst);
    waitYoungGcIdle(heap, callerIsMutator);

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
    memset(heap->cardSnapshot, 0, committedCards);

    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
            HELIX_BM_FULL) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, i);
        }
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        atomic_store_explicit(&r->tams, top, memory_order_relaxed);
        atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
        HelixRegion_ClearAllCyclePins(r);
        heap->csetTable[i] = HELIX_CSET_NONE;
    }
    for (uint32_t d = 0; d < HELIX_EVAC_DOMAIN_COUNT; d++) {
        atomic_store_explicit(&heap->evacAbortState[d], HELIX_EVAC_NORMAL,
                              memory_order_release);
        for (uint32_t s = 0; s < HELIX_EVAC_COPIER_STRIPES; s++) {
            atomic_store_explicit(&heap->evacCopierStripes[d][s].count, 0,
                                  memory_order_relaxed);
        }
    }
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          0, memory_order_release);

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
                       oldMarkRootCallback, &initRootCtx);
    HelixLocalStack_Flush(&initStack);
    HelixLocalStack_Flush(&initYoungStack);
    HelixLocalSpanQueue_Flush(&initSpans);

    HelixHeap_RunParallelTask(heap, HELIX_TASK_FULL_MARK, 1,
                              /*useChasingThreads=*/true);

    workerOldWeakProc(heap);
    processOldWeakSlotsAndSpecialsSTW(heap);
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
        recomputeRegionPermanentPinsSTW(heap, r);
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
    updateWeakRefsAfterGroupEvacSTW(heap);
    updateAndPruneSpecialObjectsSTW(heap, HELIX_CSET_OLD, false);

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
                scrubForwardedShellsInPinnedRegionSTW(heap, i);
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
        HelixRegion_ClearAllCyclePins(&heap->regions[i]);
    }

    // Dirty cards for any surviving pinned Young regions remain safe because
    // full GC cleared cardTable; re-dirty Old regions conservatively only if
    // any Young region survived in place.
    if (atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) >
        0) {
        for (uint32_t i = 0; i < committedPostCompact; i++) {
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[i].state, memory_order_relaxed);
            if (st == HELIX_REGION_OLD || st == HELIX_REGION_HUMONGOUS_START) {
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
    updateOldTriggerAfterMajorGC(heap);

    uint64_t endNs = Time_current_nanos();
    HelixHeap_RefillEmergencyReserve(heap);
    MemoryPools_afterCollection();
    jmx_stats_record_collection(startNs, endNs);

    HelixSynchronizer_Release(callerIsMutator);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_release);
    mutex_unlock(&heap->gcCycleLock);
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

static NOINLINE bool collectFullSTWImpl(HelixHeap *heap, bool callerIsMutator,
                                        bool clearSoftRefs) {
    acquireGcCycleLock(heap, callerIsMutator);
    return collectFullSTWLocked(heap, callerIsMutator, clearSoftRefs);
}

bool HelixCollector_CollectFullSTW(HelixHeap *heap, bool callerIsMutator,
                                   bool clearSoftRefs) {
    if (callerIsMutator) {
        return helixRunAsMutatorGc(heap, HELIX_GC_OP_FULL, clearSoftRefs, 0ULL);
    }
    return collectFullSTWImpl(heap, false, clearSoftRefs);
}

static NOINLINE bool collectFullSTWOnOOMImpl(HelixHeap *heap,
                                             uint64_t expectedFullGcCount) {
    acquireGcCycleLock(heap, true);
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
    (void)workerId;
    switch (task) {
    case HELIX_TASK_YOUNG_EVAC:
        workerYoungEvac(heap);
        break;
    case HELIX_TASK_OLD_MARK:
        workerOldMark(heap, true, /*allowObjectTracer=*/false,
                      /*pinConservative=*/false, /*isConcurrent=*/true,
                      /*isParallel=*/true);
        break;
    case HELIX_TASK_OLD_BUILD_RSET:
        workerOldBuildRSet(heap);
        break;
    case HELIX_TASK_OLD_EVAC_GROUP:
        workerOldEvacGroup(heap);
        break;
    case HELIX_TASK_OLD_UPDATE_REFS:
        workerOldUpdateRefs(heap);
        break;
    case HELIX_TASK_OLD_DRAIN_LVB_COPIES:
        workerOldDrainLvbCopies(heap);
        break;
    case HELIX_TASK_OLD_MERGE_CARDS:
        workerOldMergeCards(heap);
        break;
    case HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS:
        workerOldResolveYoungRoots(heap);
        break;
    case HELIX_TASK_RECLAIM_REGIONS:
        HelixHeap_WorkerReclaimRegions(heap);
        break;
    case HELIX_TASK_FULL_MARK:
        workerOldMark(heap, false, /*allowObjectTracer=*/true,
                      /*pinConservative=*/true, /*isConcurrent=*/false,
                      /*isParallel=*/true);
        break;
    case HELIX_TASK_YOUNG_WEAK_PROC:
        workerYoungWeakProc(heap);
        break;
    case HELIX_TASK_OLD_WEAK_PROC:
        workerOldWeakProc(heap);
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
    bool needYoung = shouldTriggerYoungGC(heap, committed, youngR, freeR);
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

#endif // SCALANATIVE_GC_HELIX

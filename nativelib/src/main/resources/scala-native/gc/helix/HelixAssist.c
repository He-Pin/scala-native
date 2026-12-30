#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixAssist.h"
#include "HelixCollectorInternal.h"
#include "HelixTrace.h"

// =============================================================================
// Sliding-Window CPU Leaky Bucket (Go BSD-3-Clause mgclimit.go Inspired)
// =============================================================================
// Bounds cumulative mutator assist CPU time to <= 50% of a 10 ms sliding window
// per logical thread so mutators accelerate in-flight Young/Old GC smoothly
// without entering a 100%-GC assist death spiral.
// Packed into one 64-bit atomic word `(winEpoch:32 | usedTicks100ns:32)` so
// window rollover and delta accumulation are single-CAS atomic with zero
// cross-window clobber races.
#define HELIX_ASSIST_WINDOW_NS 10000000ULL          // 10 ms
#define HELIX_ASSIST_TICK_NS 100ULL                 // 100 ns tick granularity
#define HELIX_ASSIST_BUDGET_TICKS_PER_CORE 50000ULL // 5 ms = 50,000 x 100 ns
#define HELIX_ASSIST_MIN_WINDOW_TICKS 2500ULL       // 0.25 ms liveness floor

static inline uint32_t assistWindowEpoch(uint64_t nowNs) {
    uint32_t ep = (uint32_t)(nowNs / HELIX_ASSIST_WINDOW_NS);
    return ep == 0U ? 1U : ep;
}

static inline uint64_t assistWindowBudgetTicks(const HelixHeap *heap) {
    // Law 4: Scale the 10ms assist CPU leaky bucket linearly by continuous
    // `effectiveCpuMilli / 1000` so fractional containers (e.g. 0.25 vCPU ->
    // 1.25ms/10ms) and oversubscribed hosts never over-issue assist CPU past
    // 50% of real container quota.
    if (heap == NULL || !atomic_load_explicit(&heap->threadCountsResolved,
                                              memory_order_acquire)) {
        return HELIX_ASSIST_BUDGET_TICKS_PER_CORE;
    }
    return HelixPolicy_ComputeAssistWindowBudgetTicks(
        HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl),
        HELIX_ASSIST_BUDGET_TICKS_PER_CORE, HELIX_ASSIST_MIN_WINDOW_TICKS);
}

static inline uint32_t assistNormalWorkers(const HelixHeap *heap) {
    if (!atomic_load_explicit(&heap->threadCountsResolved,
                              memory_order_acquire)) {
        return 1U;
    }
    return heap->normalGcThreads > 0 ? (uint32_t)heap->normalGcThreads : 1U;
}

static bool assistCpuAllowed(HelixHeap *heap, uint64_t nowNs) {
    uint32_t curEp = assistWindowEpoch(nowNs);
    uint64_t budgetTicks = assistWindowBudgetTicks(heap);
    uint64_t state =
        atomic_load_explicit(&heap->assistWindowState, memory_order_acquire);
    for (;;) {
        uint32_t stEp = (uint32_t)(state >> 32);
        uint32_t usedTicks = (uint32_t)(state & 0xFFFFFFFFULL);
        if (stEp != curEp) {
            uint64_t nextState = ((uint64_t)curEp << 32);
            if (atomic_compare_exchange_weak_explicit(
                    &heap->assistWindowState, &state, nextState,
                    memory_order_acq_rel, memory_order_acquire)) {
                return true;
            }
            continue;
        }
        return (uint64_t)usedTicks < budgetTicks;
    }
}

static void assistRecordCpu(HelixHeap *heap, uint64_t startNs) {
    uint64_t endNs = Time_current_nanos();
    uint64_t deltaNs =
        endNs > startNs ? (endNs - startNs) : HELIX_ASSIST_TICK_NS;
    uint64_t deltaTicks =
        (deltaNs + HELIX_ASSIST_TICK_NS - 1ULL) / HELIX_ASSIST_TICK_NS;
    if (deltaTicks == 0ULL) {
        deltaTicks = 1ULL;
    }
    if (deltaTicks > (uint64_t)UINT32_MAX) {
        deltaTicks = (uint64_t)UINT32_MAX;
    }
    uint32_t curEp = assistWindowEpoch(endNs);
    uint64_t state =
        atomic_load_explicit(&heap->assistWindowState, memory_order_relaxed);
    for (;;) {
        uint32_t stEp = (uint32_t)(state >> 32);
        uint64_t nextState;
        if (stEp != curEp) {
            nextState = ((uint64_t)curEp << 32) | deltaTicks;
        } else {
            uint64_t used = (state & 0xFFFFFFFFULL) + deltaTicks;
            if (used > (uint64_t)UINT32_MAX) {
                used = (uint64_t)UINT32_MAX;
            }
            nextState = ((uint64_t)curEp << 32) | used;
        }
        if (atomic_compare_exchange_weak_explicit(
                &heap->assistWindowState, &state, nextState,
                memory_order_acq_rel, memory_order_relaxed)) {
            break;
        }
    }
    atomic_fetch_add_explicit(&heap->assistSliceCount, 1ULL,
                              memory_order_relaxed);
}

// =============================================================================
// Phase-Transition-Safe Young CSet Sizing & To-Space Reserve
// =============================================================================
void HelixAssist_ComputeYoungWeightedBudget(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t *outMaxYoungCSet,
    double *outEstSurv, uint32_t *outToSpaceBudgetCap,
    HelixYoungWeightedBudget *outWeighted) {
    HelixYoungBudgetInput in = {
        .committed = committed,
        .freeNow = freeNow,
        .growableR = growableR,
        .reserveR = reserveR,
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .youngSurvivalPeakPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed),
        .youngGcCount =
            atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed),
        .normalWorkers = assistNormalWorkers(heap),
        .maxPromotionAge = heap->maxPromotionAge,
    };
    HelixYoungBudgetOutput out = {0};
    HelixPolicy_ComputeYoungCSetBudget(&in, &out);
    if (outMaxYoungCSet != NULL) {
        *outMaxYoungCSet = out.maxYoungCSet;
    }
    if (outEstSurv != NULL) {
        *outEstSurv = out.estSurv;
    }
    if (outToSpaceBudgetCap != NULL) {
        *outToSpaceBudgetCap = out.toSpaceBudgetCap;
    }
    if (outWeighted != NULL) {
        uint32_t survRetEwma = (uint32_t)atomic_load_explicit(
            &heap->youngSurvRetentionPermille, memory_order_relaxed);
        uint32_t survRetPeak = (uint32_t)atomic_load_explicit(
            &heap->youngSurvRetentionPeakPermille, memory_order_relaxed);
        HelixPolicy_ComputeYoungWeightedBudget(&in, &out, survRetEwma,
                                               survRetPeak, outWeighted);
    }
}

void HelixAssist_ComputeYoungCSetBudget(const HelixHeap *heap,
                                        uint32_t committed, uint32_t freeNow,
                                        uint32_t growableR, uint32_t reserveR,
                                        uint32_t *outMaxYoungCSet,
                                        double *outEstSurv,
                                        uint32_t *outToSpaceBudgetCap) {
    HelixAssist_ComputeYoungWeightedBudget(
        heap, committed, freeNow, growableR, reserveR, outMaxYoungCSet,
        outEstSurv, outToSpaceBudgetCap, NULL);
}

uint32_t HelixAssist_ComputeYoungToSpaceReserve(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t csetCount, double estSurv,
    uint32_t toSpaceBudgetCap) {
    HelixYoungToSpaceReserveInput in = {
        .committed = committed,
        .freeNow = freeNow,
        .growableR = growableR,
        .reserveR = reserveR,
        .csetCount = csetCount,
        .estSurv = estSurv,
        .toSpaceBudgetCap = toSpaceBudgetCap,
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .youngSurvivalPeakPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed),
        .youngGcCount =
            atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed),
        .normalWorkers = assistNormalWorkers(heap),
        .maxPromotionAge = heap->maxPromotionAge,
    };
    return HelixPolicy_ComputeYoungToSpaceReserve(&in);
}

uint32_t HelixAssist_ComputeYoungToSpaceReserveWeighted(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t csetCount, double estSurv,
    uint32_t toSpaceBudgetCap, uint64_t csetResWeightedMilliR) {
    HelixYoungToSpaceReserveInput in = {
        .committed = committed,
        .freeNow = freeNow,
        .growableR = growableR,
        .reserveR = reserveR,
        .csetCount = csetCount,
        .estSurv = estSurv,
        .toSpaceBudgetCap = toSpaceBudgetCap,
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .youngSurvivalPeakPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPeakPermille, memory_order_relaxed),
        .youngGcCount =
            atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed),
        .normalWorkers = assistNormalWorkers(heap),
        .maxPromotionAge = heap->maxPromotionAge,
    };
    return HelixPolicy_ComputeYoungToSpaceReserveWeighted(
        &in, csetResWeightedMilliR);
}

// =============================================================================
// Predictive Allocation-Rate Old GC Trigger
// =============================================================================
uint32_t HelixAssist_ComputeOldTriggerRegions(const HelixHeap *heap,
                                              uint32_t committed,
                                              uint64_t completedOld) {
    HelixOldTriggerInput in = {
        .committed = committed,
        .maxRegions = heap->maxRegions,
        .regionSize = heap->regionSize,
        .completedOld = completedOld,
        .oldTriggerRatio = heap->oldTriggerRatio,
        .promotionRateBps =
            atomic_load_explicit(&heap->promotionRateBps, memory_order_relaxed),
        .youngAllocRateBps = atomic_load_explicit(&heap->youngAllocRateBps,
                                                  memory_order_relaxed),
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .estimatedOldGcNs =
            atomic_load_explicit(&heap->estimatedOldGcNs, memory_order_relaxed),
        .softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl),
    };
    return HelixPolicy_ComputeOldTriggerRegions(&in);
}

// =============================================================================
// Lock-Free Assist Gate Open/Close (Dekker Quiescent Drain)
// =============================================================================
static inline void closeAssistGate(atomic_bool *gate, atomic_int *inFlight) {
    atomic_store_explicit(gate, false, memory_order_seq_cst);
    uint32_t spins = 0U;
    while (atomic_load_explicit(inFlight, memory_order_seq_cst) > 0) {
        if (spins < 256U) {
            spins++;
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

void HelixAssist_OpenYoung(HelixHeap *heap) {
    atomic_store_explicit(&heap->youngAssistOpen, true, memory_order_release);
}

void HelixAssist_CloseYoung(HelixHeap *heap) {
    closeAssistGate(&heap->youngAssistOpen, &heap->youngAssistInFlight);
}

void HelixAssist_OpenOldMark(HelixHeap *heap) {
    atomic_store_explicit(&heap->oldMarkAssistOpen, true, memory_order_release);
}

void HelixAssist_CloseOldMark(HelixHeap *heap) {
    closeAssistGate(&heap->oldMarkAssistOpen, &heap->oldMarkAssistInFlight);
}

void HelixAssist_OpenOldEvac(HelixHeap *heap) {
    atomic_store_explicit(&heap->oldEvacAssistOpen, true, memory_order_release);
}

void HelixAssist_CloseOldEvac(HelixHeap *heap) {
    closeAssistGate(&heap->oldEvacAssistOpen, &heap->oldEvacAssistInFlight);
}

static inline uint32_t assistMaxCopyMutators(const HelixHeap *heap) {
    if (heap == NULL || !atomic_load_explicit(&heap->threadCountsResolved,
                                              memory_order_acquire)) {
        return 1U;
    }
    bool chasing =
        atomic_load_explicit(&heap->chasingMode, memory_order_acquire);
    int totalW =
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire);
    uint32_t activeGcThreads = (totalW > 0) ? (uint32_t)totalW : 0U;
    if (atomic_load_explicit(&heap->bgInitState, memory_order_acquire) ==
        HELIX_BG_RUNNING) {
        // Coordinator participates alongside helper workers (`totalWorkerCount`
        // counts helpers only: `chasingGcThreads - 1`).
        activeGcThreads += 1U;
    }
    // Law 5 (Core-Headroom-Conserving Copy-Assist Cap):
    // Pass continuous `effectiveCpuMilli` so <= 1.0 vCPU (0.25c..1.0c) and
    // oversubscribed containers never add competing copy-assist threads once
    // the background coordinator already saturates available CPU/quota.
    uint32_t effCpuMilli = HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
    return HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
        effCpuMilli, activeGcThreads, chasing);
}

// =============================================================================
// Bounded Microsecond Proportional Mutator Assist
// =============================================================================
static bool assistOldMarkSlice(HelixHeap *heap) {
    if (!atomic_load_explicit(&heap->oldMarkAssistOpen, memory_order_acquire) ||
        assistMaxCopyMutators(heap) == 0U) {
        return false;
    }
    atomic_fetch_add_explicit(&heap->oldMarkAssistInFlight, 1,
                              memory_order_seq_cst);
    if (!atomic_load_explicit(&heap->oldMarkAssistOpen, memory_order_seq_cst) ||
        atomic_load_explicit(&heap->oldMarkPauseRequested,
                             memory_order_seq_cst) ||
        atomic_load_explicit(&heap->oldMarkPreemptRequested,
                             memory_order_seq_cst) ||
        atomic_load_explicit(&HelixSynchronizer_stopThreads,
                             memory_order_seq_cst)) {
        atomic_fetch_sub_explicit(&heap->oldMarkAssistInFlight, 1,
                                  memory_order_release);
        return false;
    }

    bool didWork = false;
    HelixWorkChunk *chunk = HelixWorkQueue_PopChunk(&heap->satbQueue);
    if (chunk != NULL) {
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
        bool requeuedTail = false;
        for (size_t i = 0; i < chunk->count; i++) {
            if ((i & 15U) == 15U &&
                UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_acquire))) {
                // Compact unprocessed tail into `chunk` and push it straight
                // back to `satbQueue` with zero allocations so TTSP stays
                // <25us.
                size_t rem = chunk->count - i;
                memmove(chunk->items, &chunk->items[i], rem * sizeof(void *));
                chunk->count = rem;
                HelixWorkQueue_PushChunk(&heap->satbQueue, chunk);
                requeuedTail = true;
                break;
            }
            helix_markObjectLive(heap, (Object *)chunk->items[i], &stack,
                                 &youngStack, &weakStack, &spans, &liveCache,
                                 false);
        }
        if (!requeuedTail) {
            HelixWorkQueue_RecycleChunk(&heap->satbQueue, chunk);
        }
        HelixLiveBytesCache_Flush(heap, &liveCache);
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixLocalStack_Flush(&weakStack);
        HelixSpanLocal_Flush(&spans);
        didWork = true;
    } else if (!UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_acquire))) {
        didWork = helix_assistOldMarkOneUnit(heap);
    }

    atomic_fetch_sub_explicit(&heap->oldMarkAssistInFlight, 1,
                              memory_order_release);
    return didWork;
}

static bool tryEnterCopyAssistSlot(const HelixHeap *heap,
                                   atomic_int *inFlight) {
    int maxSlots = (int)assistMaxCopyMutators(heap);
    if (maxSlots <= 0) {
        return false;
    }
    int cur = atomic_load_explicit(inFlight, memory_order_relaxed);
    while (cur < maxSlots) {
        if (atomic_compare_exchange_weak_explicit(inFlight, &cur, cur + 1,
                                                  memory_order_seq_cst,
                                                  memory_order_relaxed)) {
            return true;
        }
    }
    return false;
}

static bool assistOldEvacSlice(HelixHeap *heap) {
    if (!atomic_load_explicit(&heap->oldEvacAssistOpen, memory_order_acquire)) {
        return false;
    }
    if (!tryEnterCopyAssistSlot(heap, &heap->oldEvacAssistInFlight)) {
        return false;
    }
    if (!atomic_load_explicit(&heap->oldEvacAssistOpen, memory_order_seq_cst) ||
        atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                             memory_order_seq_cst) ||
        atomic_load_explicit(&HelixSynchronizer_stopThreads,
                             memory_order_seq_cst) ||
        (atomic_load_explicit(
             (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
             memory_order_acquire) &
         HELIX_EVAC_ACTIVE_OLD) == 0U) {
        atomic_fetch_sub_explicit(&heap->oldEvacAssistInFlight, 1,
                                  memory_order_release);
        return false;
    }

    bool didWork = false;
    int gIdx =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
    if (gIdx >= 0 && (uint32_t)gIdx < heap->groupPlan.groupCount) {
        HelixGroup *group = &heap->groupPlan.groups[gIdx];
        uint32_t chunkShift = HelixHeap_OldEvacChunkShift(heap);
        size_t chunkSize = (size_t)1U << chunkShift;
        size_t chunksPerRegion = heap->regionSize >> chunkShift;
        size_t totalChunks = (size_t)group->count * chunksPerRegion;
        // Never stall a Managed mutator's TTSP on a multi-MB medium-object
        // `memcpy` inside a 4x Medium Super-Region (`regionSize >= 1 MiB`):
        // claim only verified non-super chunks via a single CAS (eliminating
        // peek-vs-fetch_add TOCTOU) and leave Super-Regions to background GC
        // workers.
        size_t unit = totalChunks;
        size_t cur =
            atomic_load_explicit(&heap->oldPhase4Cursor, memory_order_relaxed);
        for (int tries = 0; tries < 4 && cur < totalChunks; tries++) {
            uint32_t peekR = group->regionIds[cur / chunksPerRegion];
            if (peekR < HelixHeap_CommittedRegions(heap)) {
                HelixRegion *pr = &heap->regions[peekR];
                if (HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_SUPER_HEAD) ||
                    HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_SUPER_CONT)) {
                    break;
                }
            }
            if (atomic_compare_exchange_weak_explicit(
                    &heap->oldPhase4Cursor, &cur, cur + 1U,
                    memory_order_relaxed, memory_order_relaxed)) {
                unit = cur;
                break;
            }
        }
        if (unit < totalChunks) {
            size_t regOrder = unit / chunksPerRegion;
            size_t chunkInReg = unit % chunksPerRegion;
            uint32_t rIdx = group->regionIds[regOrder];
            if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire) == HELIX_CSET_OLD) {
                HelixRegion *r = &heap->regions[rIdx];
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_acquire);
                uintptr_t chunkStart = base + (chunkInReg << chunkShift);
                if (chunkStart < top) {
                    uintptr_t chunkEnd = chunkStart + chunkSize;
                    if (chunkEnd > top)
                        chunkEnd = top;
                    uintptr_t tams =
                        atomic_load_explicit(&r->tams, memory_order_acquire);
                    if (tams < base)
                        tams = base;
                    if (tams > top)
                        tams = top;
                    HelixAllocBuffer localOldPlab = {
                        .regionId = UINT32_MAX,
                        .nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES};
                    HelixAllocBuffer localLeafPlab = {
                        .regionId = UINT32_MAX,
                        .nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES};
                    size_t found = 0U;
                    size_t evacuatedObjs = 0U;
                    // Once `unit` has been claimed from `oldPhase4Cursor`,
                    // evacuate EVERY live / post-TAMS object in this single
                    // 64 KiB chunk completely before returning so no live
                    // object in Group `g` can ever be orphaned before
                    // Finish-Group STW reclaims the region.
                    if (chunkStart < tams) {
                        uintptr_t liveEnd = chunkEnd < tams ? chunkEnd : tams;
                        size_t gCur = HelixHeap_GranuleIndex(heap, chunkStart);
                        size_t gEnd = HelixHeap_GranuleIndex(heap, liveEnd);
                        while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur,
                                                       gEnd, &found)) {
                            Object *obj =
                                (Object *)HelixHeap_AddrForGranule(heap, found);
                            (void)helix_evacuateObjectImpl(
                                heap, obj, NULL, &localOldPlab, &localLeafPlab,
                                NULL, true, true, NULL);
                            evacuatedObjs++;
                            gCur = found + 1U;
                        }
                    }
                    if (chunkEnd > tams) {
                        uintptr_t blackStart =
                            chunkStart > tams ? chunkStart : tams;
                        blackStart = (blackStart + HELIX_ALLOC_ALIGNMENT - 1U) &
                                     ~(uintptr_t)(HELIX_ALLOC_ALIGNMENT - 1U);
                        if (blackStart < chunkEnd) {
                            size_t gCur =
                                HelixHeap_GranuleIndex(heap, blackStart);
                            size_t gEnd =
                                HelixHeap_GranuleIndex(heap, chunkEnd);
                            while (HelixBitmap_FindNextSet(
                                &heap->allocBitmap, gCur, gEnd, &found)) {
                                Object *obj =
                                    (Object *)HelixHeap_AddrForGranule(heap,
                                                                       found);
                                (void)helix_evacuateObjectImpl(
                                    heap, obj, NULL, &localOldPlab,
                                    &localLeafPlab, NULL, true, true, NULL);
                                evacuatedObjs++;
                                gCur = found + 1U;
                            }
                        }
                    }
                    HelixHeap_RetirePlab(heap, &localOldPlab);
                    HelixHeap_RetirePlab(heap, &localLeafPlab);
                    didWork = (evacuatedObjs > 0U);
                }
            }
        }
    }

    atomic_fetch_sub_explicit(&heap->oldEvacAssistInFlight, 1,
                              memory_order_release);
    return didWork;
}

static bool assistYoungSlice(HelixHeap *heap) {
    if (!atomic_load_explicit(&heap->youngAssistOpen, memory_order_acquire)) {
        return false;
    }
    if (!tryEnterCopyAssistSlot(heap, &heap->youngAssistInFlight)) {
        return false;
    }
    if (!atomic_load_explicit(&heap->youngAssistOpen, memory_order_seq_cst) ||
        (atomic_load_explicit(
             (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
             memory_order_acquire) &
         HELIX_EVAC_ACTIVE_YOUNG) == 0U) {
        atomic_fetch_sub_explicit(&heap->youngAssistInFlight, 1,
                                  memory_order_release);
        return false;
    }
    bool didWork = helix_assistYoungWorkChunk(heap);
    atomic_fetch_sub_explicit(&heap->youngAssistInFlight, 1,
                              memory_order_release);
    return didWork;
}

static bool canAcceptMutatorAssistImpl(const HelixHeap *heap,
                                       bool ignoreLeakyBucket) {
    if (heap == NULL) {
        return false;
    }
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire) ||
                 atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_acquire))) {
        return false;
    }
    uint32_t maxSlots = assistMaxCopyMutators(heap);
    if (maxSlots == 0U) {
        return false;
    }
    bool canY =
        atomic_load_explicit(&heap->youngAssistOpen, memory_order_acquire) &&
        atomic_load_explicit(&heap->youngAssistInFlight, memory_order_relaxed) <
            (int)maxSlots;
    bool canE =
        atomic_load_explicit(&heap->oldEvacAssistOpen, memory_order_acquire) &&
        !atomic_load_explicit(&heap->oldPhase4PreemptRequested,
                              memory_order_relaxed) &&
        atomic_load_explicit(&heap->oldEvacAssistInFlight,
                             memory_order_relaxed) < (int)maxSlots;
    bool canM =
        atomic_load_explicit(&heap->oldMarkAssistOpen, memory_order_acquire) &&
        !atomic_load_explicit(&heap->oldMarkPauseRequested,
                              memory_order_relaxed) &&
        !atomic_load_explicit(&heap->oldMarkPreemptRequested,
                              memory_order_relaxed);
    if (!canY && !canE && !canM) {
        return false;
    }
    if (ignoreLeakyBucket) {
        return true;
    }
    uint64_t nowNs = Time_current_nanos();
    uint32_t curEp = assistWindowEpoch(nowNs);
    uint64_t state =
        atomic_load_explicit(&heap->assistWindowState, memory_order_acquire);
    if ((uint32_t)(state >> 32) == curEp) {
        uint64_t budgetTicks = assistWindowBudgetTicks(heap);
        if ((state & 0xFFFFFFFFULL) >= budgetTicks) {
            return false;
        }
    }
    return true;
}

bool HelixAssist_CanAcceptMutatorAssist(const HelixHeap *heap) {
    return canAcceptMutatorAssistImpl(heap, false);
}

bool HelixAssist_CanAcceptStalledMutatorAssist(const HelixHeap *heap) {
    // PITFALL: A mutator already inside `handleAllocationStallEx` cannot run
    // application code until free regions are reclaimed. Throttling it with
    // the 50% sliding-window leaky bucket forces a 50/50 sleep-vs-assist split
    // (10ms windows spent half idle on `bgDoneCond`), doubling stall latency
    // under 2-core load. Bypass ONLY the leaky bucket here while keeping
    // `stopThreads` / `ttspActive` yield and Law 5 `assistMaxCopyMutators`.
    return canAcceptMutatorAssistImpl(heap, true);
}

static bool tryHelpActiveGCImpl(HelixHeap *heap, bool ignoreLeakyBucket) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL) {
        return false;
    }
    if (atomic_load_explicit(&self->state, memory_order_relaxed) !=
        GC_MutatorThreadState_Managed) {
        return false;
    }
    // Never inflate TTSP: yield immediately if an STW pause is pending.
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire))) {
        HelixMutator_PollWithoutRefs();
        return false;
    }
    if (ignoreLeakyBucket &&
        UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_acquire))) {
        return false;
    }
    // Fast-reject before touching clock or leaky-bucket CAS if all 3 assist
    // phase gates are closed (also avoids racing `resolveThreadCountsLocked`
    // before the first GC has spawned workers).
    bool yOpen =
        atomic_load_explicit(&heap->youngAssistOpen, memory_order_acquire);
    bool eOpen =
        atomic_load_explicit(&heap->oldEvacAssistOpen, memory_order_acquire);
    bool mOpen =
        atomic_load_explicit(&heap->oldMarkAssistOpen, memory_order_acquire);
    if (!yOpen && !eOpen && !mOpen) {
        return false;
    }

    uint64_t startNs = Time_current_nanos();
    if (!ignoreLeakyBucket && !assistCpuAllowed(heap, startNs)) {
        return false;
    }

    uint64_t traceSid =
        UNLIKELY(HelixTrace_IsRecording()) ? HelixTrace_NextId() : 0ULL;
    if (UNLIKELY(traceSid != 0ULL)) {
        HelixTrace_ConcBegin(HELIX_TRACE_CONC_ASSIST, traceSid);
    }

    bool didWork = false;
    if (yOpen) {
        didWork = assistYoungSlice(heap);
    }
    if (!didWork && eOpen &&
        !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                       memory_order_acquire))) {
        didWork = assistOldEvacSlice(heap);
    }
    if (!didWork && mOpen &&
        !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                       memory_order_acquire))) {
        didWork = assistOldMarkSlice(heap);
    }

    if (UNLIKELY(traceSid != 0ULL)) {
        HelixTrace_ConcEnd(HELIX_TRACE_CONC_ASSIST, traceSid);
    }

    if (didWork) {
        assistRecordCpu(heap, startNs);
    }
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire))) {
        HelixMutator_PollWithoutRefs();
    }
    return didWork;
}

bool HelixAssist_TryHelpActiveGC(HelixHeap *heap) {
    return tryHelpActiveGCImpl(heap, false);
}

bool HelixAssist_TryHelpStalledGC(HelixHeap *heap) {
    return tryHelpActiveGCImpl(heap, true);
}

uint32_t HelixAssist_HelpWithinBudget(HelixHeap *heap, uint64_t budgetUs) {
    if (heap == NULL || budgetUs == 0ULL) {
        return 0U;
    }
    MutatorThread *self = currentMutatorThread;
    if (self == NULL ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed) {
        return 0U;
    }
    uint64_t cappedUs = budgetUs > HELIX_FRAME_HINT_MAX_ASSIST_US
                            ? HELIX_FRAME_HINT_MAX_ASSIST_US
                            : budgetUs;
    uint64_t budgetNs = cappedUs * 1000ULL;
    uint64_t startNs = Time_current_nanos();
    uint32_t slices = 0U;
    const uint32_t maxSlices = 32U;

    while (slices < maxSlices) {
        if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                          memory_order_acquire))) {
            scalanative_GC_yield();
            break;
        }
        bool yOpen =
            atomic_load_explicit(&heap->youngAssistOpen, memory_order_acquire);
        bool eOpen = atomic_load_explicit(&heap->oldEvacAssistOpen,
                                          memory_order_acquire);
        bool mOpen = atomic_load_explicit(&heap->oldMarkAssistOpen,
                                          memory_order_acquire);
        if (!yOpen && !eOpen && !mOpen) {
            break;
        }
        uint64_t nowNs = Time_current_nanos();
        if (nowNs >= startNs && (nowNs - startNs) >= budgetNs) {
            break;
        }
        if (!assistCpuAllowed(heap, nowNs)) {
            break;
        }
        bool didWork = false;
        if (yOpen) {
            didWork = assistYoungSlice(heap);
        }
        if (!didWork && eOpen &&
            !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                           memory_order_acquire))) {
            didWork = assistOldEvacSlice(heap);
        }
        if (!didWork && mOpen &&
            !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                           memory_order_acquire))) {
            didWork = assistOldMarkSlice(heap);
        }
        if (!didWork) {
            break;
        }
        assistRecordCpu(heap, nowNs);
        slices++;
    }
    if (slices > 0U) {
        atomic_fetch_add_explicit(&heap->frameHintAssistSlices,
                                  (uint64_t)slices, memory_order_relaxed);
    }
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire))) {
        scalanative_GC_yield();
    }
    return slices;
}

uint32_t HelixAssist_PaceRedlineSlowPath(HelixHeap *heap, uint32_t maxSlices) {
    if (heap == NULL || maxSlices == 0U) {
        return 0U;
    }
    MutatorThread *self = currentMutatorThread;
    if (self == NULL ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed) {
        return 0U;
    }
    if (maxSlices > 32U) {
        maxSlices = 32U;
    }
    const uint64_t paceStartNs = Time_current_nanos();
    const uint64_t paceTimeBudgetNs = 200000ULL; // 200 us hard TTSP-safe cap
    uint32_t done = 0U;
    while (done < maxSlices) {
        if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                          memory_order_acquire))) {
            HelixMutator_PollWithoutRefs();
            break;
        }
        if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                          memory_order_acquire))) {
            break;
        }
        uint64_t sliceStartNs = Time_current_nanos();
        if (done > 0U && sliceStartNs >= paceStartNs &&
            (sliceStartNs - paceStartNs) >= paceTimeBudgetNs) {
            break;
        }
        bool yOpen =
            atomic_load_explicit(&heap->youngAssistOpen, memory_order_acquire);
        bool eOpen = atomic_load_explicit(&heap->oldEvacAssistOpen,
                                          memory_order_acquire);
        bool mOpen = atomic_load_explicit(&heap->oldMarkAssistOpen,
                                          memory_order_acquire);
        if (!yOpen && !eOpen && !mOpen) {
            break;
        }
        bool didWork = false;
        if (yOpen) {
            didWork = assistYoungSlice(heap);
        }
        if (!didWork && eOpen &&
            !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                           memory_order_acquire) ||
                      atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                           memory_order_acquire))) {
            didWork = assistOldEvacSlice(heap);
        }
        if (!didWork && mOpen &&
            !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                           memory_order_acquire) ||
                      atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                           memory_order_acquire))) {
            didWork = assistOldMarkSlice(heap);
        }
        if (!didWork) {
            break;
        }
        assistRecordCpu(heap, sliceStartNs);
        done++;
    }
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire))) {
        HelixMutator_PollWithoutRefs();
    }
    return done;
}

#endif // defined(SCALANATIVE_GC_HELIX)

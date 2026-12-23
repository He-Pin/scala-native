#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixAssist.h"
#include "HelixCollectorInternal.h"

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

static inline uint32_t assistWindowEpoch(uint64_t nowNs) {
    uint32_t ep = (uint32_t)(nowNs / HELIX_ASSIST_WINDOW_NS);
    return ep == 0U ? 1U : ep;
}

static inline uint32_t assistEffectiveCores(const HelixHeap *heap) {
    if (!atomic_load_explicit(&heap->threadCountsResolved,
                              memory_order_acquire)) {
        return 1U;
    }
    int c = heap->chasingGcThreads;
    if (c <= 1 && heap->normalGcThreads > 1) {
        c = heap->normalGcThreads;
    }
    return c > 1 ? (uint32_t)c : 1U;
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
    uint64_t budgetTicks = HELIX_ASSIST_BUDGET_TICKS_PER_CORE *
                           (uint64_t)assistEffectiveCores(heap);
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
void HelixAssist_ComputeYoungCSetBudget(const HelixHeap *heap,
                                        uint32_t committed, uint32_t freeNow,
                                        uint32_t growableR, uint32_t reserveR,
                                        uint32_t *outMaxYoungCSet,
                                        double *outEstSurv,
                                        uint32_t *outToSpaceBudgetCap) {
    uint64_t totalFreeHeadroom64 = (uint64_t)freeNow + (uint64_t)growableR;
    uint32_t totalFreeHeadroom = totalFreeHeadroom64 > (uint64_t)UINT32_MAX
                                     ? UINT32_MAX
                                     : (uint32_t)totalFreeHeadroom64;
    if (totalFreeHeadroom == 0U) {
        *outMaxYoungCSet = 0U;
        *outEstSurv = 1.0;
        *outToSpaceBudgetCap = 0U;
        return;
    }
    if (totalFreeHeadroom >= committed) {
        uint64_t yDoneFast =
            atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
        double estFast =
            (double)atomic_load_explicit(&heap->youngSurvivalPermille,
                                         memory_order_relaxed) /
            1000.0;
        double minFastFloor = (yDoneFast == 0ULL) ? 0.55 : 0.15;
        if (estFast < minFastFloor)
            estFast = minFastFloor;
        if (estFast > 1.0)
            estFast = 1.0;
        *outMaxYoungCSet = UINT32_MAX;
        *outEstSurv = estFast;
        *outToSpaceBudgetCap = totalFreeHeadroom;
        return;
    }

    double ewmaSurv = (double)atomic_load_explicit(&heap->youngSurvivalPermille,
                                                   memory_order_relaxed) /
                      1000.0;
    double peakSurv =
        (double)atomic_load_explicit(&heap->youngSurvivalPeakPermille,
                                     memory_order_relaxed) /
        1000.0;
    double estSurv = ewmaSurv * 1.5;
    if (peakSurv > estSurv)
        estSurv = peakSurv;

    uint64_t yDone =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    double floorSurv;
    if (yDone == 0ULL) {
        // Cold start before any survival sample: protect against 55% live
        // startup bursts (AST parsing, JSON materialization, cache warmup).
        floorSurv = 0.55;
    } else if (growableR == 0U && committed <= 512U &&
               heap->maxPromotionAge <= 2U && yDone >= 4ULL &&
               peakSurv < 0.25 && ewmaSurv < 0.15) {
        // Steady-state compact <= 32 MiB low-survival server heaps (single-age
        // Survivor PLAB, < 15% EWMA / < 25% peak): keep ~2.5x headroom over
        // actual survival without halving Young CSet or throttling throughput.
        floorSurv = 0.20;
    } else if (growableR == 0U && committed <= 512U &&
               heap->maxPromotionAge <= 2U && yDone >= 4ULL &&
               peakSurv < 0.35) {
        floorSurv = 0.35;
    } else if (growableR == 0U && committed <= 2048U) {
        // Fixed-cap compact/medium heaps (16M..512M): guard against sudden
        // survival phase jumps (15% -> 50% in sjsonnet/scalafmt/http4s/gRPC)
        // so Young evacuation never runs out of To-Space and triggers multi-ms
        // evacAbort emergency-pin rescues.
        floorSurv = 0.50;
    } else if (growableR == 0U) {
        // Fixed-cap multi-GB heaps: protect against sharp spikes while letting
        // low-survival server workloads evacuate 100% of Young in one pass.
        floorSurv = 0.30;
    } else {
        // Growable heaps can expand on survival spikes without evacAbort.
        floorSurv = 0.15;
    }
    if (estSurv < floorSurv)
        estSurv = floorSurv;
    if (estSurv > 1.0)
        estSurv = 1.0;

    uint32_t guaranteedToSpace =
        totalFreeHeadroom < reserveR ? totalFreeHeadroom : reserveR;
    uint32_t sharedHeadroom =
        totalFreeHeadroom > reserveR ? (totalFreeHeadroom - reserveR) : 0U;
    // On fixed-cap heaps (`growableR == 0`), `activeYoungToSpaceReserve`
    // actively protects GC's To-Space slice from mutators, allowing GC to
    // budget `reserveR + 2/3 * sharedHeadroom` while mutators retain `1/3 *
    // sharedHeadroom` for concurrent allocation.
    uint32_t gcShare = (growableR == 0U) ? ((sharedHeadroom * 2U) / 3U)
                                         : (sharedHeadroom >> 1);
    uint32_t toSpaceBudget = guaranteedToSpace + gcShare;

    // Reserve slack for concurrent worker PLABs and multi-age Survivor target
    // regions BEFORE sizing `maxCSet`, guaranteeing `ceil(csetCount * estSurv)
    // + plabSlack <= toSpaceBudget <= freeNow` without silent clamp underflow.
    uint32_t plabSlack = 0U;
    if (growableR == 0U && toSpaceBudget >= 8U) {
        uint32_t workers = assistNormalWorkers(heap);
        uint64_t slack64 = (uint64_t)workers + 2ULL;
        uint32_t maxSlack = toSpaceBudget >> 2;
        plabSlack = slack64 > (uint64_t)maxSlack ? maxSlack : (uint32_t)slack64;
    }
    uint32_t usableToSpace =
        toSpaceBudget > plabSlack ? (toSpaceBudget - plabSlack) : 0U;

    double rawMaxCSet = (double)usableToSpace / estSurv;
    uint32_t maxCSet =
        rawMaxCSet >= (double)UINT32_MAX ? UINT32_MAX : (uint32_t)rawMaxCSet;
    uint32_t minCSet = totalFreeHeadroom >= 4U ? 4U : totalFreeHeadroom;
    if (maxCSet < minCSet)
        maxCSet = minCSet;

    *outMaxYoungCSet = maxCSet;
    *outEstSurv = estSurv;
    *outToSpaceBudgetCap = toSpaceBudget;
}

uint32_t HelixAssist_ComputeYoungToSpaceReserve(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t csetCount, double estSurv,
    uint32_t toSpaceBudgetCap) {
    if (growableR != 0U || toSpaceBudgetCap <= reserveR || csetCount == 0U) {
        return 0U;
    }
    // Protect committed To-Space against survival phase transitions (40% on
    // steady low-survival <= 32 MiB single-age heaps, 55% on compact/medium
    // fixed-cap heaps <= 2048 regions, 35% on multi-GB heaps) plus
    // active-worker PLAB slack, aligned with `toSpaceBudgetCap` so mutators
    // always retain concurrent allocation headroom above the reserve.
    uint64_t yDoneRes =
        atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
    double ewmaSurvRes =
        (double)atomic_load_explicit(&heap->youngSurvivalPermille,
                                     memory_order_relaxed) /
        1000.0;
    double peakSurvRes =
        (double)atomic_load_explicit(&heap->youngSurvivalPeakPermille,
                                     memory_order_relaxed) /
        1000.0;
    double spikeFloor;
    if (committed <= 512U && heap->maxPromotionAge <= 2U && yDoneRes >= 4ULL &&
        peakSurvRes < 0.25 && ewmaSurvRes < 0.15) {
        spikeFloor = 0.24;
    } else if (committed <= 512U && heap->maxPromotionAge <= 2U &&
               yDoneRes >= 4ULL && peakSurvRes < 0.35) {
        spikeFloor = 0.40;
    } else if (committed <= 2048U) {
        spikeFloor = 0.55;
    } else {
        spikeFloor = 0.35;
    }
    double resSurv = estSurv > spikeFloor ? estSurv : spikeFloor;
    if (resSurv > 1.0)
        resSurv = 1.0;
    double exactNeed = (double)csetCount * resSurv;
    uint64_t ceilNeed = exactNeed >= (double)UINT32_MAX ? (uint64_t)UINT32_MAX
                                                        : (uint64_t)exactNeed;
    if ((double)ceilNeed < exactNeed && ceilNeed < (uint64_t)UINT32_MAX)
        ceilNeed++;
    uint32_t workers = assistNormalWorkers(heap);
    uint64_t neededReserve64 = ceilNeed + (uint64_t)workers + 2ULL;
    if (neededReserve64 > (uint64_t)toSpaceBudgetCap)
        neededReserve64 = (uint64_t)toSpaceBudgetCap;
    if (neededReserve64 > (uint64_t)freeNow)
        neededReserve64 = (uint64_t)freeNow;
    uint32_t neededReserve = (uint32_t)neededReserve64;
    return neededReserve > reserveR ? neededReserve : 0U;
}

// =============================================================================
// Predictive Allocation-Rate Old GC Trigger
// =============================================================================
uint32_t HelixAssist_ComputeOldTriggerRegions(const HelixHeap *heap,
                                              uint32_t committed,
                                              uint64_t completedOld) {
    uint32_t baseTrigger =
        (uint32_t)((double)committed * heap->oldTriggerRatio);
    if (baseTrigger < 1U)
        baseTrigger = 1U;
    // Before the first Old GC has measured real cycle latency, do not slash the
    // trigger by an unmeasured 50ms lead time while the heap still has growth
    // headroom (prevents premature Old GCs on 32-64MB ramp-up heaps).
    if (completedOld == 0ULL && committed < ((heap->maxRegions * 3U) / 4U)) {
        return baseTrigger;
    }
    double promoBps = (double)atomic_load_explicit(&heap->promotionRateBps,
                                                   memory_order_relaxed);
    // Factor instantaneous allocation velocity x survival as a predictive
    // lower bound on upcoming promotion pressure ONLY during genuine
    // elevated-survival bursts (`ewmaSurv >= 0.20`, e.g. gRPC / scalafmt
    // phase shifts) so low-survival steady servers (16M/32M http4s with
    // ~5-10% Young survival) never trigger premature back-to-back Old GCs.
    double allocBps = (double)atomic_load_explicit(&heap->youngAllocRateBps,
                                                   memory_order_relaxed);
    double ewmaSurv = (double)atomic_load_explicit(&heap->youngSurvivalPermille,
                                                   memory_order_relaxed) /
                      1000.0;
    double predPromoBps =
        (ewmaSurv >= 0.20) ? (allocBps * ewmaSurv * 0.35) : 0.0;
    double effPromoBps = promoBps > predPromoBps ? promoBps : predPromoBps;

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
    double leadBytes = effPromoBps * estSec * 1.5;
    uint32_t leadRegions = (uint32_t)(leadBytes / (double)heap->regionSize);
    if (leadRegions > baseTrigger / 3U)
        leadRegions = baseTrigger / 3U;
    return baseTrigger > leadRegions ? (baseTrigger - leadRegions) : 1U;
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

// =============================================================================
// Bounded Microsecond Proportional Mutator Assist
// =============================================================================
static bool assistOldMarkSlice(HelixHeap *heap) {
    if (!atomic_load_explicit(&heap->oldMarkAssistOpen, memory_order_acquire)) {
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
        HelixLocalSpanQueue spans;
        HelixLocalSpanQueue_Init(&spans, &heap->oldSpanQueue);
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
                                 &youngStack, &weakStack, &spans, false);
        }
        if (!requeuedTail) {
            HelixWorkQueue_RecycleChunk(&heap->satbQueue, chunk);
        }
        HelixLocalStack_Flush(&stack);
        HelixLocalStack_Flush(&youngStack);
        HelixLocalStack_Flush(&weakStack);
        HelixLocalSpanQueue_Flush(&spans);
        didWork = true;
    }

    atomic_fetch_sub_explicit(&heap->oldMarkAssistInFlight, 1,
                              memory_order_release);
    return didWork;
}

#define HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS 2

static bool tryEnterCopyAssistSlot(atomic_int *inFlight) {
    int cur = atomic_load_explicit(inFlight, memory_order_relaxed);
    while (cur < HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS) {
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
    if (!tryEnterCopyAssistSlot(&heap->oldEvacAssistInFlight)) {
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
        size_t chunksPerRegion = heap->regionSize >> HELIX_OLD_EVAC_CHUNK_SHIFT;
        size_t totalChunks = (size_t)group->count * chunksPerRegion;
        size_t unit = atomic_fetch_add_explicit(&heap->oldPhase4Cursor, 1U,
                                                memory_order_relaxed);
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
                uintptr_t chunkStart =
                    base + (chunkInReg << HELIX_OLD_EVAC_CHUNK_SHIFT);
                if (chunkStart < top) {
                    uintptr_t chunkEnd = chunkStart + HELIX_OLD_EVAC_CHUNK_SIZE;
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
    if (!tryEnterCopyAssistSlot(&heap->youngAssistInFlight)) {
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

bool HelixAssist_TryHelpActiveGC(HelixHeap *heap) {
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
        scalanative_GC_yield();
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
    if (!assistCpuAllowed(heap, startNs)) {
        return false;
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

    if (didWork) {
        assistRecordCpu(heap, startNs);
    }
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire))) {
        scalanative_GC_yield();
    }
    return didWork;
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

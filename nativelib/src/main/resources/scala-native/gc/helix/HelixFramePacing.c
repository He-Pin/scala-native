#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixFramePacing.h"

#ifndef HELIX_FRAME_PACING_PURE_ONLY
#include "HelixAssist.h"
#include "HelixCollector.h"
#include "HelixHeap.h"
#include "HelixMemoryControl.h"
#include "HelixMutator.h"
#include "shared/Time.h"
#endif

uint32_t HelixFramePacing_ComputeMaxYoungRegions(size_t heapMaxBytes,
                                                 uint32_t committed,
                                                 size_t regionSize,
                                                 uint32_t regionShift) {
    if (committed == 0U || regionSize == 0U || regionShift >= 63U) {
        return 8U;
    }
    uint32_t capR;
    if (heapMaxBytes <= ((size_t)32U << 20)) {
        capR = committed >> 2; // <= 25% of committed on 16-32 MiB heaps
    } else if (heapMaxBytes <= ((size_t)128U << 20)) {
        size_t targetR = ((size_t)24U << 20) >> regionShift;
        capR = targetR > (size_t)UINT32_MAX ? UINT32_MAX : (uint32_t)targetR;
        uint32_t third = committed / 3U;
        if (third >= 8U && capR > third) {
            capR = third;
        }
    } else {
        size_t targetR = ((size_t)48U << 20) >> regionShift;
        capR = targetR > (size_t)UINT32_MAX ? UINT32_MAX : (uint32_t)targetR;
        uint32_t third = committed / 3U;
        if (third >= 16U && capR > third) {
            capR = third;
        }
    }
    if (capR < 8U) {
        capR = 8U;
    }
    // Preserve >= 50% evacuation/reserve headroom even on ultra-tiny heaps
    // (`committed < 16` regions) so the nursery cap never consumes 100% of
    // committed regions.
    uint32_t halfCommitted = committed >> 1;
    if (halfCommitted >= 1U && capR > halfCommitted) {
        capR = halfCommitted;
    }
    if (capR > committed) {
        capR = committed;
    }
    return capR;
}

uint8_t HelixFramePacing_CapPromotionAge(uint8_t baseMaxAge,
                                         bool frameLoopActive) {
    if (frameLoopActive && baseMaxAge > 2U) {
        return 2U;
    }
    return baseMaxAge;
}

int HelixFramePacing_ApplyRenderCoreReservation(
    int desiredThreads, int perfCoreCount, bool frameLoopActive, bool isChasing,
    bool hasExplicitThreadOverride) {
    if (desiredThreads < 1) {
        return 1;
    }
    // On hybrid CPUs, normal/Eco-interactive workers are sized `<=
    // perfCoreCount` to avoid Efficiency-core straggler skew; reserving 1
    // P-core caps active non-chasing workers at `perfCoreCount - 1` so the main
    // render/audio thread always retains an uncontended Performance core.
    if (frameLoopActive && !isChasing && !hasExplicitThreadOverride &&
        perfCoreCount >= 2 && desiredThreads >= perfCoreCount) {
        return perfCoreCount - 1;
    }
    return desiredThreads;
}

HelixFrameHintPlan
HelixFramePacing_PlanHintAction(const HelixFrameHintInput *in) {
    HelixFrameHintPlan plan = {0};
    if (in == NULL || in->rawBudgetUs == 0ULL ||
        in->rawBudgetUs > (uint64_t)INT64_MAX) {
        return plan;
    }
    uint64_t effBudgetUs = in->rawBudgetUs > HELIX_FRAME_HINT_MAX_BUDGET_US
                               ? HELIX_FRAME_HINT_MAX_BUDGET_US
                               : in->rawBudgetUs;
    plan.effBudgetUs = effBudgetUs;

    // 1. If a concurrent GC is already in-flight, spend up to half the VSync
    //    slack (capped at 2.5 ms) draining active assist slices so the next
    //    frame wakes up with `evac_active == 0` (zero LVB inline copy tax).
    if (in->youngActive || in->oldActive) {
        if (effBudgetUs >= 400ULL) {
            uint64_t sliceUs = effBudgetUs >> 1;
            if (sliceUs > HELIX_FRAME_HINT_MAX_ASSIST_US) {
                sliceUs = HELIX_FRAME_HINT_MAX_ASSIST_US;
            }
            plan.shouldAssist = true;
            plan.assistBudgetUs = sliceUs;
        }
        return plan;
    }

    // 2. When idle and VSync slack >= 1 ms, proactively start Young/Old GC at
    //    the beginning of VSync sleep rather than mid-`update()` next frame.
    if (effBudgetUs < 1000ULL || in->hasUsableRecycledGaps ||
        in->committed == 0U) {
        return plan;
    }

    uint32_t evacYoungR =
        in->youngR > in->pinnedYoungR ? (in->youngR - in->pinnedYoungR) : 0U;
    uint32_t effMaxYoungR = in->frameMaxYoungR;
    if (in->explicitMaxYoungR > 0U &&
        (effMaxYoungR == 0U || in->explicitMaxYoungR < effMaxYoungR)) {
        effMaxYoungR = in->explicitMaxYoungR;
    }
    uint32_t proactiveYoungR =
        (uint32_t)(((uint64_t)effMaxYoungR * 45ULL) / 100ULL);
    if (proactiveYoungR < 6U) {
        proactiveYoungR = 6U;
    }
    uint32_t lowFreeYoungThresh =
        (in->reserveR <= UINT32_MAX - 6U) ? (in->reserveR + 6U) : UINT32_MAX;
    bool needYoung =
        !in->youngBlocked && evacYoungR >= 4U &&
        (in->youngR >= proactiveYoungR || in->freeR <= lowFreeYoungThresh);

    uint32_t effOldTrig = in->effectiveOldTriggerR;
    if (effOldTrig > in->committed) {
        effOldTrig = in->committed;
    }
    uint32_t proactiveOldR =
        (uint32_t)(((uint64_t)effOldTrig * 85ULL) / 100ULL);
    bool needOld = in->oldAndHumongousR >= 4U && proactiveOldR > 0U &&
                   in->oldAndHumongousR >= proactiveOldR;

    if (!needYoung && !needOld) {
        return plan;
    }

    if (in->isSingleCore) {
        // Single-core handheld / MCU (e.g. Playdate 50 FPS = 20 ms): execute
        // Young GC synchronously inside VSync slack only when its EWMA fits
        // inside the slack (or free headroom is low), and still allow async
        // Old GC if a background coordinator thread is present.
        if (needYoung) {
            uint64_t budgetNs = effBudgetUs * 1000ULL;
            uint32_t urgentFreeThresh = (in->reserveR <= UINT32_MAX - 4U)
                                            ? (in->reserveR + 4U)
                                            : UINT32_MAX;
            if (in->estimatedYoungGcNs == 0ULL ||
                in->estimatedYoungGcNs <= budgetNs ||
                in->freeR <= urgentFreeThresh) {
                plan.shouldRunSyncYoung = true;
            }
        }
        if (needOld && in->hasBgCoordinator) {
            plan.shouldRequestAsyncOld = true;
        }
    } else if (in->hasBgCoordinator) {
        plan.shouldRequestAsyncYoung = needYoung;
        plan.shouldRequestAsyncOld = needOld;
    }
    return plan;
}

#ifndef HELIX_FRAME_PACING_PURE_ONLY

void HelixFramePacing_NoteActivity(HelixHeap *heap, uint64_t nowNs) {
    if (heap == NULL) {
        return;
    }
    uint64_t until = (nowNs <= UINT64_MAX - HELIX_FRAME_LOOP_HYSTERESIS_NS)
                         ? (nowNs + HELIX_FRAME_LOOP_HYSTERESIS_NS)
                         : UINT64_MAX;
    uint64_t cur = atomic_load_explicit(&heap->frameLoopActiveUntilNs,
                                        memory_order_relaxed);
    while (until > cur && !atomic_compare_exchange_weak_explicit(
                              &heap->frameLoopActiveUntilNs, &cur, until,
                              memory_order_relaxed, memory_order_relaxed)) {
    }
}

bool HelixFramePacing_IsActive(const HelixHeap *heap, uint64_t nowNs) {
    if (heap == NULL) {
        return false;
    }
    uint64_t until = atomic_load_explicit(&heap->frameLoopActiveUntilNs,
                                          memory_order_relaxed);
    return until > 0ULL && nowNs < until;
}

bool HelixFramePacing_IsActiveNow(const HelixHeap *heap) {
    if (heap == NULL) {
        return false;
    }
    uint64_t until = atomic_load_explicit(&heap->frameLoopActiveUntilNs,
                                          memory_order_relaxed);
    if (LIKELY(until == 0ULL)) {
        return false;
    }
    return (uint64_t)Time_current_nanos() < until;
}

void HelixFramePacing_OnFrameHint(HelixHeap *heap, uint64_t rawBudgetUs) {
    if (heap == NULL || !heap->initialized ||
        UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
        return;
    }
    uint64_t nowNs = Time_current_nanos();
    atomic_store_explicit(&heap->lastFrameHintNs, nowNs, memory_order_relaxed);
    atomic_fetch_add_explicit(&heap->frameHintCount, 1ULL,
                              memory_order_relaxed);
    // Keep latency-bounded frame-loop pacing and Eco interactive hysteresis
    // smoothly active across consecutive 30/50/60/120+ FPS frames (including
    // instant action resume after a menu pause), while still dropping back to
    // 0% CPU deep C-state 500 ms after frames stop.
    HelixFramePacing_NoteActivity(heap, nowNs);
    HelixHeap_NoteEcoActivity(heap, nowNs, 0ULL, true);

    if (rawBudgetUs == 0ULL || rawBudgetUs > (uint64_t)INT64_MAX) {
        return;
    }

    bool youngActive =
        atomic_load_explicit(&heap->youngGcActive, memory_order_acquire);
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);

    // Fast path for in-flight concurrent GC: avoid touching region counters or
    // spawning background threads when we only want a bounded assist slice.
    if (youngActive || oldActive) {
        HelixFrameHintInput activeIn = {
            .rawBudgetUs = rawBudgetUs,
            .youngActive = youngActive,
            .oldActive = oldActive,
        };
        HelixFrameHintPlan activePlan =
            HelixFramePacing_PlanHintAction(&activeIn);
        if (activePlan.shouldAssist) {
            (void)HelixAssist_HelpWithinBudget(heap, activePlan.assistBudgetUs);
        }
        return;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    if (committed == 0U || rawBudgetUs < 1000ULL ||
        UNLIKELY(HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        return;
    }

    uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
    uint32_t youngR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        eagerLeafR;
    uint32_t pinnedYoung = HelixHeap_LastNonEvacuableYoungRegions(heap);
    uint32_t rawOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    uint32_t oldR = rawOldR > eagerLeafR ? (rawOldR - eagerLeafR) : 0U;
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t reserveR = HelixHeap_MinFreeReserveForCommitted(heap, committed);

    uint32_t frameMaxYoungR = HelixFramePacing_ComputeMaxYoungRegions(
        heap->heapMaxBytes, committed, heap->regionSize, heap->regionShift);
    uint32_t explicitMaxYoungR = 0U;
    size_t explicitMaxYoungBytes =
        HelixMemoryControl_ExplicitMaxYoungBytes(&heap->memCtrl);
    if (explicitMaxYoungBytes > 0U) {
        size_t r = explicitMaxYoungBytes >> heap->regionShift;
        explicitMaxYoungR = r > (size_t)UINT32_MAX ? UINT32_MAX : (uint32_t)r;
    } else if (heap->maxYoungRatioExplicit && heap->maxYoungRatio > 0.0) {
        double rawR = (double)committed * heap->maxYoungRatio;
        if (rawR > (double)committed) {
            rawR = (double)committed;
        }
        uint32_t r = rawR >= 4.0 ? (uint32_t)rawR : 4U;
        explicitMaxYoungR = r <= committed ? r : committed;
    }

    uint32_t baseDyn =
        HelixCollector_ComputeBaseOldTriggerRegions(heap, committed);
    uint32_t oldMinR =
        atomic_load_explicit(&heap->oldTriggerMinRegions, memory_order_acquire);
    uint32_t effectiveOldTrigger = oldMinR > baseDyn ? oldMinR : baseDyn;

    HelixFrameHintInput probe = {
        .rawBudgetUs = rawBudgetUs,
        .youngActive = false,
        .oldActive = false,
        .youngBlocked =
            atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire),
        .hasUsableRecycledGaps = false,
        .isSingleCore = false,
        .hasBgCoordinator = true,
        .committed = committed,
        .youngR = youngR,
        .pinnedYoungR = pinnedYoung,
        .oldAndHumongousR = oldR,
        .freeR = freeR,
        .reserveR = reserveR,
        .frameMaxYoungR = frameMaxYoungR,
        .explicitMaxYoungR = explicitMaxYoungR,
        .effectiveOldTriggerR = effectiveOldTrigger,
        .estimatedYoungGcNs = atomic_load_explicit(&heap->estimatedYoungGcNs,
                                                   memory_order_relaxed),
    };
    HelixFrameHintPlan probePlan = HelixFramePacing_PlanHintAction(&probe);
    if (!probePlan.shouldRequestAsyncYoung &&
        !probePlan.shouldRequestAsyncOld && !probePlan.shouldRunSyncYoung) {
        // Idle / below proactive threshold: return without lazily spawning
        // background coordinator pthreads (preserves Invariant #4 zero-GC CLI
        // startup cost).
        return;
    }

    bool hasBg = HelixHeap_EnsureBgCoordinator(heap);
    if (hasBg) {
        HelixHeap_EnsureThreadCountsResolved(heap);
    }
    probe.hasBgCoordinator = hasBg;
    probe.isSingleCore = !hasBg || (HelixHeap_LiveNormalGcThreads(heap) <= 1 &&
                                    HelixHeap_LiveChasingGcThreads(heap) <= 1);
    HelixFrameHintPlan plan = HelixFramePacing_PlanHintAction(&probe);
    if (plan.shouldRunSyncYoung) {
        // Never invoke synchronous mutator GC from a registered mutator thread
        // currently in `Unmanaged` state (e.g. a `@blocking` native Metal/SDL
        // callback): `Synchronizer_yield` -> `Admit` would silently flip it
        // back to `Managed` before returning to unmanaged C code!
        MutatorThread *self = currentMutatorThread;
        bool isManagedMutator =
            (self != NULL &&
             atomic_load_explicit(&self->state, memory_order_relaxed) ==
                 GC_MutatorThreadState_Managed);
        if (self == NULL || isManagedMutator) {
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            (void)HelixCollector_CollectYoungIfNoFull(heap, isManagedMutator,
                                                      seenFull);
        }
    }
    if (plan.shouldRequestAsyncYoung || plan.shouldRequestAsyncOld) {
        HelixHeap_RequestAsyncGC(heap, plan.shouldRequestAsyncYoung,
                                 plan.shouldRequestAsyncOld);
    }
}

#endif // !HELIX_FRAME_PACING_PURE_ONLY

#endif // defined(SCALANATIVE_GC_HELIX)

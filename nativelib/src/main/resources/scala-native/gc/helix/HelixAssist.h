#ifndef HELIX_ASSIST_H
#define HELIX_ASSIST_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"

// =============================================================================
// Helix GC Zero-evacAbort Sub-1ms STW Defense & Proportional Mutator Assist
// (Apache-2.0 Clean-Room modularization: HelixAssist.c)
// =============================================================================

// Phase-transition-safe Young CSet sizing & To-Space reservation helpers.
void HelixAssist_ComputeYoungCSetBudget(const HelixHeap *heap,
                                        uint32_t committed, uint32_t freeNow,
                                        uint32_t growableR, uint32_t reserveR,
                                        uint32_t *outMaxYoungCSet,
                                        double *outEstSurv,
                                        uint32_t *outToSpaceBudgetCap);

void HelixAssist_ComputeYoungWeightedBudget(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t *outMaxYoungCSet,
    double *outEstSurv, uint32_t *outToSpaceBudgetCap,
    HelixYoungWeightedBudget *outWeighted);

uint32_t HelixAssist_ComputeYoungToSpaceReserve(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t csetCount, double estSurv,
    uint32_t toSpaceBudgetCap);

uint32_t HelixAssist_ComputeYoungToSpaceReserveWeighted(
    const HelixHeap *heap, uint32_t committed, uint32_t freeNow,
    uint32_t growableR, uint32_t reserveR, uint32_t csetCount, double estSurv,
    uint32_t toSpaceBudgetCap, uint64_t csetResWeightedMilliR);

// Predictive allocation-rate Old GC trigger (regions) factoring both measured
// promotion velocity and live young-allocation-rate × survival pressure so Old
// GC completes before free space runs dry.
uint32_t HelixAssist_ComputeOldTriggerRegions(const HelixHeap *heap,
                                              uint32_t committed,
                                              uint64_t completedOld);

// Open/close phase-gated mutator assist windows with lock-free Dekker drain
// so cursor resets and STW boundaries observe zero in-flight mutator helpers.
void HelixAssist_OpenYoung(HelixHeap *heap);
void HelixAssist_CloseYoung(HelixHeap *heap);
void HelixAssist_OpenOldMark(HelixHeap *heap);
void HelixAssist_CloseOldMark(HelixHeap *heap);
void HelixAssist_OpenOldEvac(HelixHeap *heap);
void HelixAssist_CloseOldEvac(HelixHeap *heap);

// Lock-free read-only probe callable from Unmanaged or Managed state to check
// whether an active GC assist phase is open, has concurrency headroom under
// `HelixPolicy_MaxConcurrentCopyAssist`, has remaining CPU leaky-bucket budget,
// and no STW/TTSP handshake is active. Allows stalled mutators to stay
// Unmanaged across wait slices without bouncing back into Managed state.
bool HelixAssist_CanAcceptMutatorAssist(const HelixHeap *heap);

// Stalled-mutator variant of `HelixAssist_CanAcceptMutatorAssist` for
// `handleAllocationStallEx`: a mutator hard-blocked waiting for free regions
// cannot run application code, so it bypasses only the 50% CPU leaky bucket
// while strictly honoring STW `stopThreads` / `ttspActive` and Law 5
// `HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli`.
bool HelixAssist_CanAcceptStalledMutatorAssist(const HelixHeap *heap);

// Bounded microsecond proportional mutator assist invoked from TLAB slow-path
// allocation pacing before sleeping on `bgDoneCond`. Strictly honors STW
// `stopThreads` (zero TTSP inflation) and a 50% sliding-window CPU leaky bucket
// (preventing GC death spirals). Returns true if useful bounded assist work was
// performed.
bool HelixAssist_TryHelpActiveGC(HelixHeap *heap);

// Stalled-mutator variant of `HelixAssist_TryHelpActiveGC` used inside
// `handleAllocationStallEx`. Bypasses only the 50% CPU leaky bucket so hard-
// stalled mutators finish in-flight Young/Old GC continuously instead of
// sleeping 50% of every 10 ms window; still yields immediately on `stopThreads`
// / `ttspActive`, obeys Law 5 concurrency caps, and records assist CPU for
// unblocked callers.
bool HelixAssist_TryHelpStalledGC(HelixHeap *heap);

// Time-bounded incremental mutator assist invoked strictly during post-render
// VSync idle slack (`HelixFramePacing_OnFrameHint`). Drains active Young/Old GC
// slices up to `min(budgetUs, HELIX_FRAME_HINT_MAX_ASSIST_US)` (bounded
// overshoot of at most one micro-slice; each slice polls `stopThreads` every 16
// objects / 64 KiB chunk) while honoring the sliding-window CPU bucket.
// Returns the number of assist slices completed.
uint32_t HelixAssist_HelpWithinBudget(HelixHeap *heap, uint64_t budgetUs);

// Redline 1:1 Pace-to-Reclaim slow-path mutator assist: bypasses the 50%
// sliding-window leaky-bucket cap strictly when the heap is at ceiling in
// `HELIX_PRESSURE_REDLINE` (`growableR == 0 && freeR <= 2 * reserveR`),
// performing up to `maxSlices` bounded micro-slices while still polling
// `HelixSynchronizer_stopThreads` every 16 objects (zero TTSP inflation).
uint32_t HelixAssist_PaceRedlineSlowPath(HelixHeap *heap, uint32_t maxSlices);

#endif // HELIX_ASSIST_H

// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixPlatformPolicy.c` &
// `HelixFramePacing.c` Proofs
// =============================================================================
// Directly compiles and symbolically verifies PRODUCTION C11 functions:
//   - HelixPlatform_StrategyForKind / ResolvePowerModeFor
//   - HelixPlatform_ComputeBaseNormalThreads / ComputeThreadBudget
//   - HelixPlatform_WorkerSpinParkNs / StwJoinSpinNs
//   - HelixPlatform_ComputeDecayWarmFloor / ComputeTailShrinkTarget
//   - HelixFramePacing_ComputeMaxYoungRegions / CapPromotionAge /
//     PlanHintAction
//
// Proves bit-precisely across all 6 platform strategies, arbitrary CPU
// topologies, heap sizes, and frame budgets:
//   1. Zero signed/unsigned integer overflow, shift UB, or out-of-bounds table
//      indexing across all 6 `HelixPlatformKind` entries (and out-of-range
//      fallback).
//   2. Thread budgets satisfy `1 <= normal <= chasing <= clamp(nprocs, 1, 64)`
//      and P-core reservation strictly holds on heterogeneous multi-cluster
//      topologies (`perfProcs >= 2 && perfProcs < nprocs`) when no explicit
//      thread override is supplied.
//   3. Eco idle spin-park is strictly `0 ns` on every platform (zero idle
//      battery burn), and Embedded Handheld never spins even in Performance
//      mode.
//   4. Decay warm floor & tail-shrink targets are overflow-safe, `target >=
//      minKeep`, and fixed-cap Performance decay returns `committed`.
//   5. `HelixFramePacing_PlanHintAction` enforces strict mutual exclusion
//      between assist and new-GC trigger, clamps `effBudgetUs <= 25 ms` and
//      `assistBudgetUs <= 2.5 ms`, never schedules `shouldRequestAsyncYoung`
//      on single-core hosts, and never triggers GC when `rawBudgetUs <= 0` or
//      `hasUsableRecycledGaps`.
//   6. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): asserts a false postcondition
//      at the end of `main` so CBMC MUST report `VERIFICATION FAILED`.
// =============================================================================

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef SCALANATIVE_GC_HELIX
#define SCALANATIVE_GC_HELIX 1
#endif
#define HELIX_FRAME_PACING_PURE_ONLY 1
#include "HelixPlatformPolicy.c"
#include "HelixFramePacing.c"

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
extern uint64_t nondet_uint64(void);
extern int nondet_int(void);
extern bool nondet_bool(void);
extern uint8_t nondet_uint8(void);
#else
static uint32_t nondet_uint32(void) { return 128U; }
static uint64_t nondet_uint64(void) { return 4000ULL; }
static int nondet_int(void) { return 8; }
static bool nondet_bool(void) { return false; }
static uint8_t nondet_uint8(void) { return 6U; }
#endif

int main(void) {
    // 1. Symbolic platform strategy & power-mode resolution (including
    //    out-of-range kind fallback safety).
    uint32_t rawKind = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(rawKind <= (uint32_t)HELIX_PLATFORM_COUNT + 2U);
#else
    rawKind = (uint32_t)HELIX_PLATFORM_APPLE_MOBILE;
#endif
    const HelixPlatformStrategy *strat =
        HelixPlatform_StrategyForKind((HelixPlatformKind)rawKind);
    assert(strat != NULL);
    assert((unsigned)strat->kind < (unsigned)HELIX_PLATFORM_COUNT);
    assert(strat->workerSpinParkEcoIdleNs == 0ULL);

    int compileDefault = nondet_int();
#ifdef __CPROVER__
    __CPROVER_assume(compileDefault >= -1 && compileDefault <= 4);
#else
    compileDefault = HELIX_POWER_MODE_AUTO;
#endif
    HelixPowerMode pmAuto =
        HelixPlatform_ResolvePowerModeFor(strat, NULL, compileDefault);
    assert(pmAuto == HELIX_POWER_MODE_PERFORMANCE ||
           pmAuto == HELIX_POWER_MODE_ECO);

    // 2. Thread-budget & spin-park invariants across all topologies.
    int nprocs = nondet_int();
    int perfProcs = nondet_int();
    int envThreads = nondet_int();
    int compileThreads = nondet_int();
    bool isEco = nondet_bool();
    bool ecoBoost = nondet_bool();
    int workerId = nondet_int();
#ifdef __CPROVER__
    __CPROVER_assume(nprocs >= -2 && nprocs <= 128);
    __CPROVER_assume(perfProcs >= -2 && perfProcs <= 128);
    __CPROVER_assume(envThreads >= -1 && envThreads <= 80);
    __CPROVER_assume(compileThreads >= -1 && compileThreads <= 80);
    __CPROVER_assume(workerId >= -1 && workerId <= 64);
#else
    nprocs = 10;
    perfProcs = 4;
    envThreads = 0;
    compileThreads = 0;
    isEco = false;
    ecoBoost = false;
    workerId = 0;
#endif

    int baseNorm = HelixPlatform_ComputeBaseNormalThreads(nprocs);
    assert(baseNorm >= 1 && baseNorm <= 16);

    int normal = 0;
    int chasing = 0;
    HelixPlatform_ComputeThreadBudget(strat, nprocs, perfProcs, isEco,
                                      envThreads, compileThreads, &normal,
                                      &chasing);
    int clampedProcs = nprocs < 1 ? 1 : (nprocs > 64 ? 64 : nprocs);
    assert(normal >= 1 && normal <= clampedProcs);
    assert(chasing >= normal && chasing <= clampedProcs);

    if (envThreads <= 0 && compileThreads <= 0 &&
        strat->reservePerfCoreInNormalGc && perfProcs >= 2 &&
        perfProcs < clampedProcs) {
        assert(normal <= perfProcs - 1);
    }
    if (envThreads <= 0 && compileThreads <= 0 && isEco &&
        strat->ecoMaxNormalThreads > 0) {
        assert(normal <= strat->ecoMaxNormalThreads);
    }

    uint64_t spinNs = HelixPlatform_WorkerSpinParkNs(strat, isEco, ecoBoost,
                                                     workerId, normal, chasing);
    if (isEco && !ecoBoost) {
        assert(spinNs == 0ULL);
    }
    if (strat->kind == HELIX_PLATFORM_EMBEDDED_HANDHELD) {
        assert(spinNs == 0ULL);
        assert(HelixPlatform_StwJoinSpinNs(strat, isEco, ecoBoost) == 0ULL);
    }

    // 2b. Continuous millicore thread budget & Law 1 spin scaling.
    uint32_t cpuMilli1 = nondet_uint32();
    uint32_t cpuMilli2 = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(cpuMilli1 <= cpuMilli2);
#else
    cpuMilli1 = 250U;
    cpuMilli2 = 4000U;
#endif
    int mNormal = 0, mChasing = 0;
    HelixPlatform_ComputeThreadBudgetForCpuMilli(
        strat, cpuMilli1, perfProcs, isEco, envThreads, compileThreads,
        &mNormal, &mChasing);
    assert(mNormal >= 1 && mChasing >= mNormal);
    if (cpuMilli1 <= 1000U && envThreads <= 0 && compileThreads <= 0) {
        assert(mNormal == 1 && mChasing == 1);
    }

    uint64_t wsp1 = HelixPlatform_WorkerSpinParkNsForCpuMilli(
        strat, isEco, ecoBoost, workerId, normal, chasing, cpuMilli1);
    uint64_t wsp2 = HelixPlatform_WorkerSpinParkNsForCpuMilli(
        strat, isEco, ecoBoost, workerId, normal, chasing, cpuMilli2);
    assert(wsp1 <= wsp2);
    if (cpuMilli1 <= 2000U) {
        assert(wsp1 == 0ULL);
    }

    uint64_t jsp1 = HelixPlatform_StwJoinSpinNsForCpuMilli(strat, isEco,
                                                           ecoBoost, cpuMilli1);
    uint64_t jsp2 = HelixPlatform_StwJoinSpinNsForCpuMilli(strat, isEco,
                                                           ecoBoost, cpuMilli2);
    assert(jsp1 <= jsp2);
    if (cpuMilli1 <= 1000U) {
        assert(jsp1 == 0ULL);
    }

    // 3. Decay warm floor & tail-shrink target overflow & boundary invariants.
    bool aggressive = nondet_bool();
    bool isFixedCap = nondet_bool();
    uint32_t committed = nondet_uint32();
    uint32_t minKeep = nondet_uint32();
    uint32_t usedR = nondet_uint32();
    uint32_t softCeiling = nondet_uint32();
    uint32_t freeHostPm = nondet_uint32();
    uint32_t goodNeighborPm = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(committed >= 8U && committed <= 262144U);
    __CPROVER_assume(minKeep >= 4U && minKeep <= committed);
    __CPROVER_assume(usedR <= committed);
    __CPROVER_assume(softCeiling <= committed);
    __CPROVER_assume(freeHostPm <= 1000U);
    __CPROVER_assume(goodNeighborPm <= 1000U);
#else
    committed = 256U;
    minKeep = 16U;
    usedR = 64U;
    softCeiling = 0U;
    freeHostPm = 500U;
    goodNeighborPm = 150U;
#endif

    uint32_t warmFloor = HelixPlatform_ComputeDecayWarmFloor(
        strat, isEco, aggressive, isFixedCap, committed, minKeep, usedR);
    if (aggressive) {
        assert(warmFloor <= minKeep);
    } else if (!isEco && isFixedCap) {
        assert(warmFloor == committed);
    }

    uint32_t shrinkTarget = HelixPlatform_ComputeTailShrinkTarget(
        strat, isEco, usedR, minKeep, softCeiling, committed, freeHostPm,
        goodNeighborPm);
    assert(shrinkTarget >= minKeep);

    // 4. Frame-loop nursery soft cap & promotion-age cap invariants.
    uint32_t regionShift = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(regionShift >= 17U && regionShift <= 23U);
#else
    regionShift = 18U;
#endif
    size_t regionSize = (size_t)1U << regionShift;
    size_t heapMaxBytes = (size_t)committed << regionShift;
    uint32_t frameMaxY = HelixFramePacing_ComputeMaxYoungRegions(
        heapMaxBytes, committed, regionSize, regionShift);
    assert(frameMaxY >= 1U && frameMaxY <= committed);
    assert(frameMaxY <= (committed >> 1));

    uint8_t baseAge = nondet_uint8();
    bool flActive = nondet_bool();
    uint8_t cappedAge = HelixFramePacing_CapPromotionAge(baseAge, flActive);
    assert(cappedAge <= baseAge);
    if (flActive) {
        assert(cappedAge <= 2U);
    }

    bool isChasing = nondet_bool();
    bool hasOverride = nondet_bool();
    int effRenderNorm = HelixFramePacing_ApplyRenderCoreReservation(
        normal, perfProcs, flActive, isChasing, hasOverride);
    assert(effRenderNorm >= 1 && effRenderNorm <= normal);
    if (flActive && !isChasing && !hasOverride && perfProcs >= 2 &&
        normal >= perfProcs) {
        assert(effRenderNorm == perfProcs - 1);
    }

    // 5. Pure VSync-slack `HelixFramePacing_PlanHintAction` state-machine
    // proof.
    HelixFrameHintInput in = {0};
    in.rawBudgetUs = nondet_uint64();
    in.youngActive = nondet_bool();
    in.oldActive = nondet_bool();
    in.youngBlocked = nondet_bool();
    in.hasUsableRecycledGaps = nondet_bool();
    in.isSingleCore = nondet_bool();
    in.hasBgCoordinator = nondet_bool();
    in.committed = committed;
    in.youngR = nondet_uint32();
    in.pinnedYoungR = nondet_uint32();
    in.oldAndHumongousR = nondet_uint32();
    in.freeR = nondet_uint32();
    in.reserveR = nondet_uint32();
    in.frameMaxYoungR = frameMaxY;
    in.explicitMaxYoungR = nondet_uint32();
    in.effectiveOldTriggerR = nondet_uint32();
    in.estimatedYoungGcNs = nondet_uint64();
#ifdef __CPROVER__
    __CPROVER_assume(in.youngR <= committed);
    __CPROVER_assume(in.pinnedYoungR <= committed);
    __CPROVER_assume(in.oldAndHumongousR <= committed);
    __CPROVER_assume(in.freeR <= committed);
    __CPROVER_assume(in.reserveR <= committed);
    __CPROVER_assume(in.explicitMaxYoungR <= committed);
    __CPROVER_assume(in.effectiveOldTriggerR <= committed);
#else
    in.rawBudgetUs = 4000ULL;
    in.youngActive = false;
    in.oldActive = false;
    in.youngBlocked = false;
    in.hasUsableRecycledGaps = false;
    in.isSingleCore = true;
    in.hasBgCoordinator = true;
    in.youngR = 24U;
    in.pinnedYoungR = 0U;
    in.oldAndHumongousR = 80U;
    in.freeR = 64U;
    in.reserveR = 8U;
    in.explicitMaxYoungR = 0U;
    in.effectiveOldTriggerR = 90U;
    in.estimatedYoungGcNs = 2000000ULL;
#endif

    HelixFrameHintPlan plan = HelixFramePacing_PlanHintAction(&in);
    assert(plan.effBudgetUs <= HELIX_FRAME_HINT_MAX_BUDGET_US);
    if (in.rawBudgetUs == 0ULL || in.rawBudgetUs > (uint64_t)INT64_MAX) {
        assert(!plan.shouldAssist && !plan.shouldRunSyncYoung &&
               !plan.shouldRequestAsyncYoung && !plan.shouldRequestAsyncOld);
    } else if (in.rawBudgetUs <= HELIX_FRAME_HINT_MAX_BUDGET_US) {
        assert(plan.effBudgetUs == in.rawBudgetUs);
    } else {
        assert(plan.effBudgetUs == HELIX_FRAME_HINT_MAX_BUDGET_US);
    }
    // Unconditional mutual exclusion: never combine assist with new GC, and
    // never request both sync and async Young GC in the same hint.
    assert(!(plan.shouldRunSyncYoung && plan.shouldRequestAsyncYoung));
    assert(!(plan.shouldAssist &&
             (plan.shouldRunSyncYoung || plan.shouldRequestAsyncYoung ||
              plan.shouldRequestAsyncOld)));
    if (plan.shouldAssist) {
        assert(in.youngActive || in.oldActive);
        assert(plan.assistBudgetUs >= 200ULL &&
               plan.assistBudgetUs <= HELIX_FRAME_HINT_MAX_ASSIST_US &&
               plan.assistBudgetUs <= plan.effBudgetUs);
    }
    if (in.isSingleCore) {
        assert(!plan.shouldRequestAsyncYoung);
    }
    if (!in.hasBgCoordinator) {
        assert(!plan.shouldRequestAsyncYoung && !plan.shouldRequestAsyncOld);
    }
    if (in.youngBlocked || in.hasUsableRecycledGaps) {
        assert(!plan.shouldRunSyncYoung && !plan.shouldRequestAsyncYoung);
    }
    if (in.hasUsableRecycledGaps) {
        assert(!plan.shouldRequestAsyncOld);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Gate A negative self-test: assert an intentionally false property
    // ("single-core VSync slack never schedules sync Young GC"). The CBMC gate
    // runner MUST observe VERIFICATION FAILED with a concrete counterexample
    // proving the Playdate sync-Young branch is reachable and non-vacuous.
    assert(!plan.shouldRunSyncYoung);
#endif

    return 0;
}

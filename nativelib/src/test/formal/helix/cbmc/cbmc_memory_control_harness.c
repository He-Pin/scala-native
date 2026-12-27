// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixMemoryControl.c` Pure Proofs
// =============================================================================
// Directly links and symbolically verifies the PRODUCTION pure-function memory
// controller in
// `nativelib/src/main/resources/scala-native/gc/helix/HelixMemoryControl.c`:
//   - HelixMemoryControl_ComputeContainerHeapLimit
//   - HelixMemoryControl_ClampThreadsToCpuQuota
//   - HelixMemoryControl_ComputeNextSoftMaxRegions
//   - HelixMemoryControl_ComputeGrowRegions
//   - HelixMemoryControl_ComputeOldHeadroomTargetRegions
//   - HelixMemoryControl_ComputeEffectiveMaxYoungRegions
//
// Proves bit-precisely across symbolic container limits, CPU quotas, heap
// geometries, GC intensities, and Good-Neighbor memory pressures:
//   1. Zero integer overflow/underflow, zero divide-by-zero, zero invalid shift
//   2. `ComputeContainerHeapLimit` never exceeds `hostMemBytes` (when non-zero)
//      and enforces `>= 256 MiB` reserve on `>= 1 GiB` containers
//   3. `ClampThreadsToCpuQuota` stays strictly in `[1, min(affinity, MAX)]`
//   4. `ComputeNextSoftMaxRegions` stays strictly in `[minR, ceiling]`, backs
//      off on Good-Neighbor `< 12%` free host RAM, and decays on idle ticks
//   5. `ComputeGrowRegions` returns `0` iff `curCommitted >= maxRegions`, else
//      strictly in `[1, maxRegions - curCommitted]`
//   6. `ComputeOldHeadroomTargetRegions` converges to `<= 1.5x + 4` on
//      `>= 16 GiB` live sets and stays bounded by `min(softMaxCeiling, maxR)`
//   7. `ComputeEffectiveMaxYoungRegions` returns `>= 8U`
//   8. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): asserts a false postcondition so
//      CBMC MUST report VERIFICATION FAILED (non-vacuity proof).
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define HELIX_MEMORY_CONTROL_PURE_ONLY 1
#include "HelixMemoryControl.c"

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
extern uint64_t nondet_uint64(void);
extern int nondet_int(void);
extern bool nondet_bool(void);
#else
static uint32_t nondet_uint32(void) { return 256U; }
static uint64_t nondet_uint64(void) { return (uint64_t)2ULL << 30; }
static int nondet_int(void) { return 8; }
static bool nondet_bool(void) { return true; }
#endif

int main(void) {
    // 1. Container heap limit bounds, non-zero & reserve invariants.
    uint64_t hostMem64 = nondet_uint64();
    uint64_t cgMem = nondet_uint64();
    bool hasCgMem = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(hostMem64 >= ((uint64_t)64ULL << 20) &&
                     hostMem64 <= ((uint64_t)1024ULL << 30));
    __CPROVER_assume(cgMem <= ((uint64_t)1024ULL << 30));
#else
    hostMem64 = (uint64_t)16ULL << 30;
    cgMem = (uint64_t)2ULL << 30;
    hasCgMem = true;
#endif
    size_t hostMem = (size_t)hostMem64;
    size_t effMem =
        HelixMemoryControl_ComputeContainerHeapLimit(hostMem, cgMem, hasCgMem);
    assert(effMem > 0U && effMem <= hostMem);
    if (hasCgMem && cgMem > 0ULL) {
        assert((uint64_t)effMem <= cgMem);
    }
    if (hasCgMem && cgMem >= ((uint64_t)1ULL << 30) &&
        cgMem < (uint64_t)hostMem) {
        assert((uint64_t)effMem <= cgMem - ((uint64_t)256ULL << 20));
    }

    // 2. CPU quota thread clamping (including multi-core exact ceil bound and
    //    exact pass-through when !hasQuota).
    int affProcs = nondet_int();
    uint32_t quotaMilli = nondet_uint32();
    bool hasQuota = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(affProcs >= -4 && affProcs <= 128);
    __CPROVER_assume(quotaMilli <= 128000U);
#else
    affProcs = 16;
    quotaMilli = 1500U;
    hasQuota = true;
#endif
    double quotaCores = (double)quotaMilli / 1000.0;
    int effProcs = HelixMemoryControl_ClampThreadsToCpuQuota(
        affProcs, quotaCores, hasQuota);
    int expectedCap =
        affProcs < 1 ? 1
                     : (affProcs > HELIX_MAX_GC_THREADS ? HELIX_MAX_GC_THREADS
                                                        : affProcs);
    assert(effProcs >= 1 && effProcs <= expectedCap);
    if (!hasQuota || quotaMilli == 0U) {
        assert(effProcs == expectedCap);
    } else {
        int ceilQuota = (int)((quotaMilli + 999U) / 1000U);
        int expectedQuota = ceilQuota < expectedCap ? ceilQuota : expectedCap;
        assert(effProcs == expectedQuota);
    }

    // 3. Soft-max closed-loop bounds, Good-Neighbor backoff, idle decay, and
    //    responsiveness under symbolic region geometry.
    uint32_t maxR = nondet_uint32();
    uint32_t minR = nondet_uint32();
    uint32_t softCeil = nondet_uint32();
    uint32_t committed = nondet_uint32();
    uint32_t curSoft = nondet_uint32();
    uint32_t usedR = nondet_uint32();
    uint32_t peakUsedR = nondet_uint32();
    uint32_t gcIntPm = nondet_uint32();
    uint32_t freeHostPm = nondet_uint32();
    uint32_t regShift = nondet_uint32();
    bool isOld = nondet_bool();
    bool isIdle = nondet_bool();
    bool epsFlag = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(maxR >= 16U && maxR <= 65536U);
    __CPROVER_assume(minR >= 4U && minR <= maxR);
    __CPROVER_assume(softCeil >= minR && softCeil <= maxR);
    __CPROVER_assume(committed >= minR && committed <= maxR);
    __CPROVER_assume(curSoft >= minR && curSoft <= softCeil);
    __CPROVER_assume(usedR <= committed);
    __CPROVER_assume(peakUsedR >= usedR && peakUsedR <= committed);
    __CPROVER_assume(gcIntPm <= 1000U);
    __CPROVER_assume(freeHostPm <= 1000U);
    __CPROVER_assume(regShift >= 18U && regShift <= 23U); // 256 KiB .. 8 MiB
#else
    maxR = 4096U;
    minR = 64U;
    softCeil = 2048U;
    committed = 256U;
    curSoft = 512U;
    usedR = 100U;
    peakUsedR = 200U;
    gcIntPm = 120U;
    freeHostPm = 80U;
    regShift = 19U;
    isOld = false;
    isIdle = false;
    epsFlag = false;
#endif
    size_t symRegionSize = (size_t)1U << regShift;
    const uint32_t defaultTargetPm = HELIX_DEFAULT_GC_INTENSITY_PCT * 10U;
    HelixSoftMaxInput sIn = {
        .committed = committed,
        .curSoftMax = curSoft,
        .minRegions = minR,
        .softMaxCeiling = softCeil,
        .maxRegions = maxR,
        .usedRegions = usedR,
        .peakUsedRegions = peakUsedR,
        .gcIntensityPermille = gcIntPm,
        .targetIntensityPermille = defaultTargetPm,
        .youngSurvivalPermille = 250U,
        .youngAllocRateBps = (uint64_t)1024ULL << 20,
        .regionSize = symRegionSize,
        .freeHostMemPermille = freeHostPm,
        .isOldGc = isOld ? 1U : 0U,
        .isIdleTick = isIdle ? 1U : 0U,
    };
    uint32_t nextSoft = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
    assert(nextSoft >= minR && nextSoft <= softCeil);
    if (freeHostPm < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
        assert(nextSoft <= curSoft);
    } else if (isIdle) {
        assert(nextSoft <= curSoft);
    } else if ((uint64_t)peakUsedR * 8ULL >= (uint64_t)committed * 3ULL &&
               gcIntPm > defaultTargetPm && curSoft < softCeil) {
        assert(nextSoft > curSoft);
    }

    // 4. Grow step strict bounds & non-degenerate progress.
    HelixGrowInput gIn = {
        .curCommitted = committed,
        .softMaxRegions = nextSoft,
        .softMaxCeiling = softCeil,
        .maxRegions = maxR,
        .regionSize = symRegionSize,
        .youngGcCount = 1ULL,
        .youngAllocRateBps = (uint64_t)1024ULL << 20,
        .freeHostMemPermille = freeHostPm,
        .epsilonMode = epsFlag ? 1U : 0U,
    };
    uint32_t growBy = HelixMemoryControl_ComputeGrowRegions(&gIn);
    if (committed >= maxR) {
        assert(growBy == 0U);
    } else {
        assert(growBy >= 1U && growBy <= (maxR - committed));
        // For regShift <= 23 (<= 8 MiB regions), maxStep >= 256 MiB / 8 MiB =
        // 32 regions, so any gap <= 32 regions is satisfied exactly.
        if (!epsFlag && committed < nextSoft && (nextSoft - committed) <= 32U) {
            assert(growBy == (nextSoft - committed));
        }
    }

    // 5. Old headroom target: live-set lower bound + 2.56x -> 1.50x
    //    convergence on >= 16 GiB live sets.
    uint32_t oldTarget = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
        usedR, (size_t)8U << 20, 0.65, softCeil, maxR);
    assert(oldTarget <= softCeil);
    if (usedR > 0U && usedR <= softCeil) {
        assert(oldTarget >= usedR);
    }
    if (usedR >= 2048U && softCeil == maxR && maxR >= 65536U &&
        usedR <= 32768U) {
        // 2048+ x 8 MiB >= 16 GiB live -> multiplier converged to 1.50x (+4).
        assert(oldTarget <= (usedR + (usedR >> 1) + 4U));
    }

    // 6. Effective max-young regions lower & upper bounds (symbolic shift).
    uint32_t maxYoungR = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
        (size_t)((uint64_t)8ULL << 30), symRegionSize, regShift, 0U,
        500000000ULL, 300U, nextSoft);
    assert(maxYoungR >= 8U);
    assert(maxYoungR <= (uint32_t)(((uint64_t)2ULL << 30) >> regShift));

    // 7. Container / host anonymous-RSS pressure direct-CLEAN muzzy bypass
    //    (symbolic over all freeHostPm in [0..1000], hasCgMem in {false, true},
    //    and muzzyMode in {-1, 0, 1}).
    int muzzyMode = nondet_int();
#ifdef __CPROVER__
    __CPROVER_assume(muzzyMode >= -1 && muzzyMode <= 1);
#else
    muzzyMode = -1;
#endif
    bool bypassAuto =
        HelixMemoryControl_ShouldBypassMuzzyStage(freeHostPm, hasCgMem);
    bool bypassPureAuto =
        HelixMemoryControl_ShouldBypassMuzzyPure(-1, hasCgMem, freeHostPm);
    bool bypassMode = HelixMemoryControl_ShouldBypassMuzzyPure(
        muzzyMode, hasCgMem, freeHostPm);
    assert(bypassAuto == bypassPureAuto);
    if (hasCgMem && freeHostPm < HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE) {
        assert(bypassAuto);
    }
    if (freeHostPm < HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE) {
        assert(bypassAuto);
    }
    if ((!hasCgMem && freeHostPm >= HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE) ||
        (hasCgMem && freeHostPm >= HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE)) {
        assert(!bypassAuto);
    }
    if (muzzyMode == 0) {
        assert(bypassMode);
    } else if (muzzyMode > 0) {
        assert(!bypassMode);
    } else {
        assert(bypassMode == bypassAuto);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test specifically targeting Good-Neighbor backoff
    // (excluding idle decay): falsely assert Good-Neighbor never reduces
    // softMaxRegions below curSoft; CBMC must synthesize a counterexample.
#ifdef __CPROVER__
    __CPROVER_assume(freeHostPm < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE && !isIdle);
#endif
    assert(nextSoft >= curSoft);
#endif

    return 0;
}

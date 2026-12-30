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
#ifdef HELIX_CBMC_PSI_MODEL
    // Dedicated Linux PSI bit-precise proof model (64-bit & 32-bit ILP32):
    // verifies `ParseLinuxPsi` (concrete multi-line with avg60/avg300 skip +
    // malformed input), `mcParsePsiPercentToPermille` (fully unconstrained
    // 6-byte symbolic buffer), `mcParseLinuxPsiLine` (arbitrary symbolic value
    // bytes & truncation), `ComputeCpuPsiPenaltyPermille`,
    // `ApplyMemoryPsiToFreePermille`, `ShouldSuppressThpCollapseForPsi`, and
    // EWMA sample updaters (including counter regression & UINT64_MAX).
    HelixLinuxPsiSample psiMem;
    static const char psiMemStr[] = "some avg10=12.34 avg60=1.2 total=500000\n"
                                    "full avg10=2.50 avg300=0.0 total=25000\n";
    assert(HelixMemoryControl_ParseLinuxPsi(psiMemStr, sizeof(psiMemStr) - 1U,
                                            &psiMem));
    assert(psiMem.hasSome && psiMem.hasFull);
    assert(psiMem.someAvg10Permille == 123U && psiMem.someTotalUs == 500000ULL);
    assert(psiMem.fullAvg10Permille == 25U && psiMem.fullTotalUs == 25000ULL);

    HelixLinuxPsiSample psiCpu;
    static const char psiCpuStr[] = "some avg10=100.00 total=999\n";
    assert(HelixMemoryControl_ParseLinuxPsi(psiCpuStr, sizeof(psiCpuStr) - 1U,
                                            &psiCpu));
    assert(psiCpu.hasSome && !psiCpu.hasFull);
    assert(psiCpu.someAvg10Permille == 1000U && psiCpu.someTotalUs == 999ULL);

    HelixLinuxPsiSample psiBad;
    static const char psiBadStr[] = "some avg10=bad total=1\n";
    assert(!HelixMemoryControl_ParseLinuxPsi(psiBadStr, sizeof(psiBadStr) - 1U,
                                             &psiBad));

    // Fully unconstrained 0..6 byte symbolic proof of percentage parser.
    char symPctBuf[6] = {
        (char)nondet_int(), (char)nondet_int(), (char)nondet_int(),
        (char)nondet_int(), (char)nondet_int(), (char)nondet_int(),
    };
    uint32_t symPctLen = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symPctLen <= sizeof(symPctBuf));
#else
    memcpy(symPctBuf, "99.95 ", 6U);
    symPctLen = 6U;
#endif
    size_t symPctPos = 0U;
    uint32_t symPctPm = 0U;
    if (mcParsePsiPercentToPermille(symPctBuf, (size_t)symPctLen, &symPctPos,
                                    &symPctPm)) {
        assert(symPctPm <= 1000U);
        assert(symPctPos > 0U && symPctPos <= (size_t)symPctLen);
    }

    // Symbolic single-line PSI token scanner proof (arbitrary bytes & length).
    char symPsiLine[18] = {
        'a',
        'v',
        'g',
        '1',
        '0',
        '=',
        (char)nondet_int(),
        (char)nondet_int(),
        (char)nondet_int(),
        ' ',
        't',
        'o',
        't',
        'a',
        'l',
        '=',
        (char)nondet_int(),
        (char)nondet_int(),
    };
    uint32_t symPsiLen = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symPsiLen <= sizeof(symPsiLine));
#else
    memcpy(symPsiLine + 6U, "1.5", 3U);
    memcpy(symPsiLine + 16U, "42", 2U);
    symPsiLen = 18U;
#endif
    uint32_t symLineAvg = 0U;
    uint64_t symLineTot = 0ULL;
    if (mcParseLinuxPsiLine(symPsiLine, (size_t)symPsiLen, &symLineAvg,
                            &symLineTot)) {
        assert(symLineAvg <= 1000U);
        assert(symLineTot <= 99ULL);
    }

    uint32_t symCpuPsi = nondet_uint32();
    uint32_t symMemSome = nondet_uint32();
    uint32_t symMemFull = nondet_uint32();
    uint32_t symRawFree = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symCpuPsi <= 1000U);
    __CPROVER_assume(symMemSome <= 1000U);
    __CPROVER_assume(symMemFull <= 1000U);
    __CPROVER_assume(symRawFree <= 1000U);
#else
    symCpuPsi = 400U;
    symMemSome = 120U;
    symMemFull = 25U;
    symRawFree = 700U;
#endif
    uint32_t cpuPsiPen =
        HelixMemoryControl_ComputeCpuPsiPenaltyPermille(symCpuPsi);
    assert(cpuPsiPen <= HELIX_OVERSUB_MAX_PENALTY_PERMILLE);
    if (symCpuPsi <= HELIX_CPU_PSI_DEADBAND_PERMILLE) {
        assert(cpuPsiPen == 0U);
    }
    uint32_t effFreePsi = HelixMemoryControl_ApplyMemoryPsiToFreePermille(
        symRawFree, symMemSome, symMemFull);
    assert(effFreePsi <= symRawFree && effFreePsi <= 1000U);
    if (symMemFull >= HELIX_MEM_PSI_CRIT_FULL_PERMILLE) {
        assert(effFreePsi == 0U);
    }
    if (symMemFull >= HELIX_MEM_PSI_HIGH_FULL_PERMILLE ||
        symMemSome >= HELIX_MEM_PSI_HIGH_SOME_PERMILLE) {
        assert(effFreePsi < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE);
    }
    if (symMemSome < HELIX_MEM_PSI_WARN_SOME_PERMILLE &&
        symMemFull < HELIX_MEM_PSI_HIGH_FULL_PERMILLE) {
        assert(effFreePsi == symRawFree);
    }
    bool supThp = HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
        symMemSome, symMemFull);
    if (symMemSome >= HELIX_MEM_PSI_THP_SUPPRESS_SOME_PERMILLE ||
        symMemFull >= HELIX_MEM_PSI_THP_SUPPRESS_FULL_PERMILLE) {
        assert(supThp);
    } else {
        assert(!supThp);
    }

    // Symbolic EWMA sample-updater safety: covers clock-skew (nowNs == t0),
    // symbolic growth / saturation / counter-regression (sB < sA -> 0) over a
    // 500 ms interval (constant dWallUs keeps 64-bit divider CNF small while
    // full symbolic ComputeDeltaPermille is proven in the MemCtl model below),
    // and concrete UINT64_MAX saturation.
    HelixMemoryController psiMc;
    memset(&psiMc, 0, sizeof(psiMc));
    HelixLinuxPsiSample sA;
    sA.someAvg10Permille = symCpuPsi;
    sA.fullAvg10Permille = symMemFull;
    sA.someTotalUs = nondet_uint64();
    sA.fullTotalUs = nondet_uint64();
    sA.hasSome = true;
    sA.hasFull = true;
    const uint64_t t0 = 1000000000ULL;
    HelixLinuxPsiSample sB = sA;
    sB.someAvg10Permille = symMemSome;
    sB.someTotalUs = nondet_uint64();
    sB.fullTotalUs = nondet_uint64();
#ifdef __CPROVER__
    __CPROVER_assume(sA.someTotalUs <= 1000000ULL);
    __CPROVER_assume(sA.fullTotalUs <= 1000000ULL);
    __CPROVER_assume(sB.someTotalUs <= 2000000ULL);
    __CPROVER_assume(sB.fullTotalUs <= 2000000ULL);
#else
    sA.someTotalUs = 1000ULL;
    sA.fullTotalUs = 200ULL;
    sB.someTotalUs = 201000ULL;
    sB.fullTotalUs = 50200ULL;
#endif
    // Initial sample + zero-dt clock-skew check (must not divide by zero).
    HelixMemoryControl_UpdateCpuPsiSampleLocked(&psiMc, &sA, t0);
    HelixMemoryControl_UpdateMemPsiSampleLocked(&psiMc, &sA, t0);
    HelixMemoryControl_UpdateCpuPsiSampleLocked(&psiMc, &sA, t0);
    HelixMemoryControl_UpdateMemPsiSampleLocked(&psiMc, &sA, t0);
    // 500 ms step: symbolic growth, saturation, and counter regression.
    HelixMemoryControl_UpdateCpuPsiSampleLocked(&psiMc, &sB, t0 + 500000000ULL);
    HelixMemoryControl_UpdateMemPsiSampleLocked(&psiMc, &sB, t0 + 500000000ULL);
    assert(HelixMemoryControl_CpuPsiSomePermille(&psiMc) <= 1000U);
    assert(HelixMemoryControl_MemPsiSomePermille(&psiMc) <= 1000U);
    assert(HelixMemoryControl_MemPsiFullPermille(&psiMc) <= 1000U);

    // Concrete UINT64_MAX saturation check (no overflow in delta * 1000).
    HelixMemoryController psiMcMax;
    memset(&psiMcMax, 0, sizeof(psiMcMax));
    HelixLinuxPsiSample sZero = {0U, 0U, 0ULL, 0ULL, true, true};
    HelixLinuxPsiSample sMax = {1000U,      1000U, UINT64_MAX,
                                UINT64_MAX, true,  true};
    HelixMemoryControl_UpdateCpuPsiSampleLocked(&psiMcMax, &sZero, t0);
    HelixMemoryControl_UpdateMemPsiSampleLocked(&psiMcMax, &sZero, t0);
    HelixMemoryControl_UpdateCpuPsiSampleLocked(&psiMcMax, &sMax,
                                                t0 + 500000000ULL);
    HelixMemoryControl_UpdateMemPsiSampleLocked(&psiMcMax, &sMax,
                                                t0 + 500000000ULL);
    assert(HelixMemoryControl_CpuPsiSomePermille(&psiMcMax) <= 1000U);
    assert(HelixMemoryControl_MemPsiSomePermille(&psiMcMax) <= 1000U);
    assert(HelixMemoryControl_MemPsiFullPermille(&psiMcMax) <= 1000U);
#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim high memory full-PSI still leaves
    // effective free RAM >= Good-Neighbor threshold; CBMC must falsify it.
#ifdef __CPROVER__
    __CPROVER_assume(symMemFull >= HELIX_MEM_PSI_HIGH_FULL_PERMILLE);
#endif
    assert(effFreePsi >= HELIX_GOOD_NEIGHBOR_FREE_PERMILLE);
#endif
    return 0;
#endif // HELIX_CBMC_PSI_MODEL

    // 1. Container heap limit bounds, non-zero & reserve invariants (64-bit &
    //    32-bit ILP32 safe, including >= 4 GiB cgroup limits when hostMem==0).
    uint64_t hostMem64 = nondet_uint64();
    uint64_t cgMem = nondet_uint64();
    bool hasCgMem = nondet_bool();
#ifdef __CPROVER__
    uint64_t hostMaxCap = ((uint64_t)1024ULL << 30) < (uint64_t)SIZE_MAX
                              ? ((uint64_t)1024ULL << 30)
                              : (uint64_t)SIZE_MAX;
    __CPROVER_assume(hostMem64 >= ((uint64_t)64ULL << 20) &&
                     hostMem64 <= hostMaxCap);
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
    // Explicit ILP32 >= 4 GiB check when host memory probe returns 0: must
    // saturate at SIZE_MAX without 32-bit truncation wraparound.
    size_t largeCgZeroHost = HelixMemoryControl_ComputeContainerHeapLimit(
        0U, (uint64_t)8ULL << 30, true);
    assert(largeCgZeroHost > 0U);
    assert((uint64_t)largeCgZeroHost <= ((uint64_t)8ULL << 30));

    // Explicit 32-bit ILP32 symbolic proof across hostMem32 in [64 MiB ..
    // UINT32_MAX] and cgMem in [0 .. 1024 GiB]: zero wraparound, reserve
    // enforced at 4.0 GiB even when hostMem32 saturates to UINT32_MAX, and
    // clean UINT32_MAX clamp on >= 6 GiB limits.
    uint32_t symHost32 = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symHost32 >= (64U << 20));
#else
    symHost32 = UINT32_MAX;
#endif
    uint32_t eff32 = HelixMemoryControl_ComputeContainerHeapLimit32(
        symHost32, cgMem, hasCgMem);
    assert(eff32 > 0U && eff32 <= symHost32);
    if (hasCgMem && cgMem > 0ULL) {
        assert((uint64_t)eff32 <= cgMem);
    }
    uint32_t ilp32At4g = HelixMemoryControl_ComputeContainerHeapLimit32(
        UINT32_MAX, (uint64_t)4ULL << 30, true);
    assert(ilp32At4g < UINT32_MAX);
    assert((uint64_t)ilp32At4g <=
           (((uint64_t)4ULL << 30) - ((uint64_t)256ULL << 20)));
    assert(HelixMemoryControl_ComputeContainerHeapLimit32(
               UINT32_MAX, (uint64_t)8ULL << 30, true) == UINT32_MAX);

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
    size_t youngHeapCap = ((uint64_t)8ULL << 30) > (uint64_t)SIZE_MAX
                              ? (size_t)((uint64_t)2ULL << 30)
                              : (size_t)((uint64_t)8ULL << 30);
    uint32_t maxYoungR = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
        youngHeapCap, symRegionSize, regShift, 0U, 500000000ULL, 300U,
        nextSoft);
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

    // 8. Continuous millicore CPU quota, multi-group Windows Job CpuRate,
    //    tightest memory.max / memory.high selection, overflow-free delta
    //    permille, and cgroup / /proc/stat pure integer parsers.
    uint32_t symQuotaMilli = nondet_uint32();
    bool hasCpuQ = nondet_bool();
    uint32_t resQuotaMilli = HelixMemoryControl_ComputeQuotaCpuMilli(
        affProcs, symQuotaMilli, hasCpuQ);
    assert(resQuotaMilli >= HELIX_CPU_MILLI_MIN &&
           resQuotaMilli <= HELIX_CPU_MILLI_MAX);
    int clampedAff = affProcs < 1 ? 1 : (affProcs > 64 ? 64 : affProcs);
    uint32_t affMilli = (uint32_t)clampedAff * HELIX_CPU_MILLI_PER_CORE;
    assert(resQuotaMilli <= affMilli);
    if (!hasCpuQ) {
        assert(resQuotaMilli == affMilli);
    }

    uint32_t winRate = nondet_uint32();
    uint64_t winSysProcs = nondet_uint64();
#ifdef __CPROVER__
    __CPROVER_assume(winRate <= 12000U);
    __CPROVER_assume(winSysProcs <= 512ULL);
#else
    winRate = 250U;
    winSysProcs = 128ULL;
#endif
    uint32_t winMilli = HelixMemoryControl_ComputeWindowsJobCpuMilli(
        winRate, winSysProcs, affProcs);
    assert(winMilli >= HELIX_CPU_MILLI_MIN && winMilli <= affMilli);
    assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(250U, 128ULL, 8) ==
           3200U);
    assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(5000U, 128ULL, 4) ==
           4000U);

    uint64_t symMaxLim = nondet_uint64();
    uint64_t symHighLim = nondet_uint64();
    bool symHasMax = nondet_bool();
    bool symHasHigh = nondet_bool();
    uint64_t tightLim = HelixMemoryControl_SelectTightestMemLimit(
        symMaxLim, symHasMax, symHighLim, symHasHigh);
    if (symHasMax && symMaxLim > 0ULL && symHasHigh && symHighLim > 0ULL) {
        assert(tightLim == (symHighLim < symMaxLim ? symHighLim : symMaxLim));
    } else if (symHasMax && symMaxLim > 0ULL) {
        assert(tightLim == symMaxLim);
    } else if (symHasHigh && symHighLim > 0ULL) {
        assert(tightLim == symHighLim);
    } else {
        assert(tightLim == 0ULL);
    }

    uint64_t dNum = nondet_uint64();
    uint64_t dDen = nondet_uint64();
    uint32_t capPm = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(dDen == 0ULL || dDen == 1000ULL || dDen == 1000000ULL);
    __CPROVER_assume(dNum <= 2000000ULL);
    __CPROVER_assume(capPm <= 1000U);
#else
    capPm = 750U;
#endif
    uint32_t dPm = HelixMemoryControl_ComputeDeltaPermille(dNum, dDen, capPm);
    assert(dPm <= capPm);
    if (dDen == 0ULL || dNum == 0ULL) {
        assert(dPm == 0U);
    }
    assert(HelixMemoryControl_ComputeDeltaPermille(UINT64_MAX, UINT64_MAX,
                                                   capPm) <= capPm);

    // Pure parser boundary proofs (0.25c cgroup v2/v1, cpu.stat v2/v1, steal).
    uint64_t pQ = 0ULL, pP = 0ULL, pThr = 0ULL, pSteal = 0ULL, pTot = 0ULL;
    uint32_t pMilli = 0U;
    static const char v2Quarter[] = "25000 100000\n";
    assert(HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
        v2Quarter, sizeof(v2Quarter) - 1U, &pQ, &pP, &pMilli));
    assert(pQ == 25000ULL && pP == 100000ULL && pMilli == 250U);

    static const char v2Max[] = "max 100000\n";
    assert(!HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
        v2Max, sizeof(v2Max) - 1U, &pQ, &pP, &pMilli));

    static const char v1Q[] = "25000\n";
    static const char v1P[] = "100000\n";
    assert(HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
        v1Q, sizeof(v1Q) - 1U, v1P, sizeof(v1P) - 1U, &pQ, &pP, &pMilli));
    assert(pMilli == 250U);

    static const char statV2[] = "usage_usec 9000\nthrottled_usec 4200\n";
    assert(HelixMemoryControl_ParseCgroupCpuStatThrottledNs(
        statV2, sizeof(statV2) - 1U, true, &pThr));
    assert(pThr == 4200000ULL);

    static const char statV1[] = "nr_periods 10\nthrottled_time 7500000\n";
    assert(HelixMemoryControl_ParseCgroupCpuStatThrottledNs(
        statV1, sizeof(statV1) - 1U, false, &pThr));
    assert(pThr == 7500000ULL);

    static const char procCloud[] = "cpu  100 0 50 600 0 0 0 250 0 0\n";
    assert(HelixMemoryControl_ParseLinuxProcStatSteal(
        procCloud, sizeof(procCloud) - 1U, &pSteal, &pTot));
    assert(pSteal == 250ULL && pTot == 1000ULL);

    // Pure cgroup memory & v2 memory.stat `inactive_file` parser proofs
    // (concrete + arbitrary 0..8 byte symbolic buffer safety).
    uint64_t pMem = 0ULL;
    static const char memMaxStr[] = "max\n";
    assert(!HelixMemoryControl_ParseCgroupMemoryValue(
        memMaxStr, sizeof(memMaxStr) - 1U, &pMem));
    static const char memLimStr[] = "268435456\n";
    assert(HelixMemoryControl_ParseCgroupMemoryValue(
        memLimStr, sizeof(memLimStr) - 1U, &pMem));
    assert(pMem == 268435456ULL);

    char symMemBuf[6] = {
        (char)nondet_int(), (char)nondet_int(), (char)nondet_int(),
        (char)nondet_int(), (char)nondet_int(), (char)nondet_int(),
    };
    uint32_t symMemLen = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symMemLen <= sizeof(symMemBuf));
#else
    memcpy(symMemBuf, "65536\n", 6U);
    symMemLen = 6U;
#endif
    uint64_t symParsedMem = 0ULL;
    if (HelixMemoryControl_ParseCgroupMemoryValue(symMemBuf, (size_t)symMemLen,
                                                  &symParsedMem)) {
        assert(symParsedMem > 0ULL && symParsedMem < (1ULL << 60));
    }

    uint64_t pInact = 0ULL;
    static const char memStatV2[] = "anon 4096\ninactive_file 67108864\n";
    assert(HelixMemoryControl_ParseCgroupV2InactiveFile(
        memStatV2, sizeof(memStatV2) - 1U, &pInact));
    assert(pInact == 67108864ULL);

    char symInactBuf[18] = {
        'i',
        'n',
        'a',
        'c',
        't',
        'i',
        'v',
        'e',
        '_',
        'f',
        'i',
        'l',
        'e',
        ' ',
        (char)nondet_int(),
        (char)nondet_int(),
        (char)nondet_int(),
        (char)nondet_int(),
    };
    uint32_t symInactLen = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symInactLen <= sizeof(symInactBuf));
#else
    memcpy(symInactBuf + 14U, "123\n", 4U);
    symInactLen = 18U;
#endif
    uint64_t symParsedInact = 0ULL;
    if (HelixMemoryControl_ParseCgroupV2InactiveFile(
            symInactBuf, (size_t)symInactLen, &symParsedInact)) {
        assert(symInactLen > 14U);
        assert(symParsedInact <= 9999ULL);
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

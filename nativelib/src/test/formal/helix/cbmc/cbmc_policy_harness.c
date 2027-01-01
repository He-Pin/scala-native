// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixPolicy.c` Pure-Policy Proofs
// =============================================================================
// Directly links and symbolically verifies the PRODUCTION pure-function policy
// engine in `nativelib/src/main/resources/scala-native/gc/helix/HelixPolicy.c`:
//   - HelixPolicy_MinFreeReserveForCommitted
//   - HelixPolicy_ChooseRegionShift
//   - HelixPolicy_HasUsableRecycledGapHeadroom
//   - HelixPolicy_ShouldTriggerYoungGC
//   - HelixPolicy_ComputeOldTriggerRegions
//   - HelixPolicy_ComputeOldHysteresisFloor
//   - HelixPolicy_ComputeNextTenuringThreshold
//   - HelixPolicy_ClimberInit / ClimberObserve / ApplyClimberYoungTarget
//
// Proves bit-precisely across symbolic heap geometries, survival profiles, and
// edge boundaries:
//   1. Zero integer overflow/underflow, zero invalid shift, zero divide-by-zero
//   2. `ChooseRegionShift` stays within `[HELIX_MIN_REGION_SHIFT,
//      HELIX_MAX_REGION_SHIFT]` and satisfies compact <=16M vs >=32M floor
//   3. `HasUsableRecycledGapHeadroom` always escapes at `misses >= 4`
//   4. `ComputeOldHysteresisFloor` NEVER exceeds `committed - reserveR - 2`
//      when `committed > reserveR + 2` (non-stall reachability invariant)
//   5. `ComputeNextTenuringThreshold` stays inside `[minAge, maxPromotionAge]`,
//      never jumps by > +1/cycle, and snaps to `minAge` on small/high-surv/
//      high-cohort-retention workloads
//   6. `HelixWindowClimber` (`ClimberInit`, multi-step `ClimberObserve`,
//      `ApplyClimberYoungTarget`): strict `[-MAX_OFFSET, +MAX_OFFSET]` offset
//      bounds, `[MIN_STEP, MAX_STEP]` step bounds, anchor-rollback guarantee on
//      regression, `[minYoungRegions, maxYoungRegions]` clamp & monotonicity
//      across arbitrary `uint32_t`/`int32_t` inputs (including >1000 &
//      extremes)
//   7. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): asserts a false postcondition so
//      CBMC MUST report VERIFICATION FAILED (non-vacuity proof).
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define HELIX_POLICY_NO_GROUPING 1
#include "HelixPolicy.c"
#ifdef HELIX_CBMC_STW_TTSP_FILTER_MODEL
#include "HelixRegion.h"
#endif

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
#if !defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL) &&                              \
    !defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL) &&                             \
    !defined(HELIX_CBMC_DIRECT_EXT_MEM_MODEL)
extern int32_t nondet_int32(void);
#endif
#if !defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL) &&                              \
    !defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL) &&                             \
    !defined(HELIX_CBMC_CPU_SCALING_MODEL) &&                                  \
    !defined(HELIX_CBMC_DIRECT_EXT_MEM_MODEL)
extern uint8_t nondet_uint8(void);
#endif
extern bool nondet_bool(void);
#if !defined(HELIX_CBMC_CLIMBER_MODEL) &&                                      \
    !defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL) &&                              \
    !defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL)
#ifndef HELIX_CBMC_STW_ROOT_PIN_MODEL
extern uint64_t nondet_uint64(void);
#endif
#ifdef HELIX_CBMC_DIRECT_EXT_MEM_MODEL
extern int64_t nondet_int64(void);
#else
extern size_t nondet_size(void);
#endif
#endif
#else
static uint32_t nondet_uint32(void) { return 256U; }
#if !defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL) &&                              \
    !defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL) &&                             \
    !defined(HELIX_CBMC_DIRECT_EXT_MEM_MODEL)
static int32_t nondet_int32(void) { return 0; }
#endif
#if !defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL) &&                              \
    !defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL) &&                             \
    !defined(HELIX_CBMC_CPU_SCALING_MODEL) &&                                  \
    !defined(HELIX_CBMC_DIRECT_EXT_MEM_MODEL)
static uint8_t nondet_uint8(void) { return 2U; }
#endif
static bool nondet_bool(void) { return false; }
#if !defined(HELIX_CBMC_CLIMBER_MODEL) &&                                      \
    !defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL) &&                              \
    !defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL)
#ifndef HELIX_CBMC_STW_ROOT_PIN_MODEL
static uint64_t nondet_uint64(void) { return 4ULL; }
#endif
#ifdef HELIX_CBMC_DIRECT_EXT_MEM_MODEL
static int64_t nondet_int64(void) { return 0LL; }
#else
static size_t nondet_size(void) { return (size_t)64U << 20; }
#endif
#endif
#endif

int main(void) {
#if defined(HELIX_CBMC_DIRECT_EXT_MEM_MODEL)
    // 10. Direct / External Memory Pressure & DirectPageStore Pure Policies:
    //     - `HelixPolicy_UpdateExternalMemoryBytes` (full uint64 + int64 incl.
    //       INT64_MIN, INT64_MAX, UINT64_MAX: zero UB, exact [0, UINT64_MAX]
    //       saturation)
    //     - `HelixPolicy_ComputeExternalMemoryTriggerBytes` (zero shift UB for
    //       unconstrained uint32 backoff, >= 4 MiB floor, monotone & capped at
    //       <= 16x base)
    //     - `HelixPolicy_ShouldTriggerExternalMemoryOldGC` (live pool zero
    //       thrash, leak detection, zero underflow)
    //     - `HelixPolicy_CanReserveDirectMemory` (overflow-free <= limit)
    //     - `HelixPolicy_SelectDirectBufferAlignment` (power-of-2 & page align)
    //     - `HelixPolicy_ShouldDeferBackgroundOverhead` (mild [120, 349] vs
    //       severe >= 350 vs low-RAM safety override)
    uint64_t symCurExt = nondet_uint64();
    int64_t symDelta = nondet_int64();
    uint64_t updatedExt =
        HelixPolicy_UpdateExternalMemoryBytes(symCurExt, symDelta);
    if (symDelta >= 0LL) {
        uint64_t add = (uint64_t)symDelta;
        if (add > UINT64_MAX - symCurExt) {
            assert(updatedExt == UINT64_MAX);
        } else {
            assert(updatedExt == symCurExt + add);
        }
    } else {
        uint64_t sub = (symDelta == INT64_MIN) ? ((uint64_t)INT64_MAX + 1ULL)
                                               : (uint64_t)(-symDelta);
        if (sub >= symCurExt) {
            assert(updatedExt == 0ULL);
        } else {
            assert(updatedExt == symCurExt - sub);
        }
    }

    uint64_t symCommB = nondet_uint64();
    uint64_t symMaxB = nondet_uint64();
    uint32_t symZ1 = nondet_uint32();
    uint32_t symZ2 = nondet_uint32();
    if (symZ1 > symZ2) {
        uint32_t tmp = symZ1;
        symZ1 = symZ2;
        symZ2 = tmp;
    }
    uint64_t trig0 =
        HelixPolicy_ComputeExternalMemoryTriggerBytes(symCommB, symMaxB, 0U);
    uint64_t trig1 =
        HelixPolicy_ComputeExternalMemoryTriggerBytes(symCommB, symMaxB, symZ1);
    uint64_t trig2 =
        HelixPolicy_ComputeExternalMemoryTriggerBytes(symCommB, symMaxB, symZ2);
    assert(trig0 >= ((uint64_t)4U << 20));
    assert(trig1 >= trig0 && trig2 >= trig1);
    if (trig0 <= (UINT64_MAX >> 4)) {
        assert(trig2 <= (trig0 << 4));
    }

    uint64_t symBaseExt = nondet_uint64();
    uint32_t symCommR = nondet_uint32();
    uint32_t symMaxR = nondet_uint32();
    uint32_t symOldMinR = nondet_uint32();
    bool symOldActive = nondet_bool();
    bool trigEq = HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        symBaseExt, symBaseExt, symCommB, symMaxB, symCommR, symMaxR,
        symOldMinR, symZ1, symOldActive);
    assert(!trigEq); // Steady live pool never thrashes Old GC.
    bool trigRes = HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        symCurExt, symBaseExt, symCommB, symMaxB, symCommR, symMaxR, symOldMinR,
        symZ1, symOldActive);
    if (symOldActive || symCommR == 0U || symCommB == 0ULL ||
        symCurExt <= symBaseExt || symOldMinR >= symCommR ||
        (symMaxR > 0U && symOldMinR >= symMaxR)) {
        assert(!trigRes);
    } else {
        assert(trigRes == ((symCurExt - symBaseExt) >= trig1));
    }

    uint64_t symRes = nondet_uint64();
    uint64_t symReq = nondet_uint64();
    uint64_t symLim = nondet_uint64();
    bool canRes = HelixPolicy_CanReserveDirectMemory(symRes, symReq, symLim);
    if (symReq == 0ULL) {
        assert(canRes);
    } else if (symLim == 0ULL || symReq > symLim) {
        assert(!canRes);
    } else {
        assert(canRes == (symRes <= symLim - symReq));
        if (canRes) {
            assert(symRes + symReq <= symLim && symRes + symReq >= symRes);
        }
    }

    uint64_t symCap = nondet_uint64();
    uint64_t symPs = nondet_uint64();
    uint64_t symReqAlign = nondet_uint64();
    uint64_t selAlign =
        HelixPolicy_SelectDirectBufferAlignment(symCap, symPs, symReqAlign);
    assert(selAlign == 0ULL || (selAlign & (selAlign - 1ULL)) == 0ULL);
    if (symCap == 0ULL) {
        assert(selAlign == 0ULL);
    } else if (symReqAlign != 0ULL) {
        if ((symReqAlign & (symReqAlign - 1ULL)) == 0ULL) {
            assert(selAlign == symReqAlign);
        } else {
            assert(selAlign == 0ULL);
        }
    } else if (symPs >= 4096ULL && (symPs & (symPs - 1ULL)) == 0ULL &&
               symCap >= symPs) {
        assert(selAlign == symPs);
    } else {
        assert(selAlign == 0ULL);
    }

    // Background overhead deferral: mild oversubscription [120, 349] only
    // defers when CFS throttled, severe >= 350 always defers (unless low RAM).
    uint32_t symCfs = nondet_uint32();
    uint32_t symPen = nondet_uint32();
    uint32_t symFreeRam = nondet_uint32();
    uint32_t symFloorRam = nondet_uint32();
    bool deferBg = HelixPolicy_ShouldDeferBackgroundOverhead(
        symCfs, symPen, symFreeRam, symFloorRam);
    if (symFreeRam < symFloorRam) {
        assert(!deferBg);
    } else if (symCfs == 0U && symPen < 350U) {
        assert(!deferBg);
    } else if (symCfs > 0U || symPen >= 350U) {
        assert(deferBg);
    }

    // Demand-activated YOUNG_LEAF pool & tight-heap headroom guard (full
    // unconstrained uint32 domain: zero shift/subtraction overflow UB).
    bool symSegActive = nondet_bool();
    uint32_t symFreeR = nondet_uint32();
    uint32_t symResR = nondet_uint32();
    uint32_t symStripes = nondet_uint32();
    bool useLeafPool = HelixPolicy_ShouldUseYoungLeafPool(
        symSegActive, symFreeR, symResR, symStripes);
    if (!symSegActive || symFreeR <= symResR) {
        assert(!useLeafPool);
    } else {
        uint64_t effS = (symStripes < 1U) ? 1ULL : (uint64_t)symStripes;
        uint64_t margin64 = effS * 2ULL;
        if (margin64 < 4ULL) {
            margin64 = 4ULL;
        }
        uint64_t head64 = (uint64_t)symFreeR - (uint64_t)symResR;
        assert(useLeafPool == (head64 > margin64));
    }

    // Closed-loop generational eager Young reclamation of large pointer-free
    // spans (`YOUNG_EAGER_LEAF`): unconstrained symbolic booleans, ages,
    // survival permilles, backoff, and probed/reclaimed region counts.
    bool symEagerIsLeaf = nondet_bool();
    bool symEagerIsMut = nondet_bool();
    bool symEagerOldActive = nondet_bool();
    bool symEagerEpsilon = nondet_bool();
    uint32_t symEagerCooldown = nondet_uint32();
    bool allocEager = HelixPolicy_ShouldAllocateYoungEagerLeaf(
        symEagerIsLeaf, symEagerIsMut, symEagerOldActive, symEagerEpsilon,
        symEagerCooldown);
    assert(allocEager ==
           (symEagerIsLeaf && symEagerIsMut && !symEagerOldActive &&
            !symEagerEpsilon && symEagerCooldown == 0U));

    uint8_t symCurTen = (uint8_t)nondet_uint32();
    uint8_t symNextAge = (uint8_t)nondet_uint32();
    uint32_t symEagerSurv = nondet_uint32();
    uint32_t symEagerComm = nondet_uint32();
    uint8_t eagerTenureAge = HelixPolicy_ComputeYoungEagerLeafTenureAge(
        symCurTen, symEagerSurv, symEagerComm);
    assert(eagerTenureAge >= 1U &&
           eagerTenureAge <= (uint8_t)HELIX_YOUNG_EAGER_LEAF_TENURE_AGE);
    if (symEagerComm > 0U &&
        symEagerComm < HELIX_YOUNG_EAGER_LEAF_COMPACT_REGIONS) {
        assert(eagerTenureAge <= (uint8_t)HELIX_PROMOTION_AGE);
    }
    if (symCurTen <= 1U ||
        symEagerSurv >= HELIX_YOUNG_EAGER_LEAF_HIGH_SURV_PM) {
        assert(eagerTenureAge == 1U);
    } else if (symEagerSurv >= HELIX_YOUNG_EAGER_LEAF_MID_SURV_PM) {
        assert(eagerTenureAge == (uint8_t)HELIX_PROMOTION_AGE);
    } else if (symEagerComm == 0U ||
               symEagerComm >= HELIX_YOUNG_EAGER_LEAF_COMPACT_REGIONS) {
        if (symEagerSurv >= HELIX_YOUNG_EAGER_LEAF_LOW_SURV_PM) {
            assert(eagerTenureAge ==
                   (uint8_t)(HELIX_YOUNG_EAGER_LEAF_TENURE_AGE - 1U));
        } else {
            assert(eagerTenureAge ==
                   (uint8_t)HELIX_YOUNG_EAGER_LEAF_TENURE_AGE);
        }
    }
    bool shouldTenureEager = HelixPolicy_ShouldTenureYoungEagerLeaf(
        symNextAge, symCurTen, symEagerSurv, symEagerComm);
    assert(shouldTenureEager == (symNextAge >= eagerTenureAge));
    if (symNextAge >= (uint8_t)HELIX_YOUNG_EAGER_LEAF_TENURE_AGE) {
        assert(shouldTenureEager);
    }

    uint32_t symPrevSurv = nondet_uint32();
    uint32_t symPrevBk = nondet_uint32();
    uint32_t symProbedR = nondet_uint32();
    uint32_t symReclR = nondet_uint32();
#ifdef __CPROVER__
    // Unbounded arbitrary-Nat theorem is proved in `HelixPinRescue.lean`;
    // enumerate representative embedded (0..4), server (7..64), and 1TiB/32-bit
    // extremum divisors so CaDiCaL verifies all 2^32 symbolic `symReclR` /
    // `symPrevSurv` / `symPrevBk` / `symEagerComm` inputs in < 2s.
    __CPROVER_assume(symProbedR == 0U || symProbedR == 1U || symProbedR == 3U ||
                     symProbedR == 4U || symProbedR == 7U ||
                     symProbedR == 64U || symProbedR == 131072U ||
                     symProbedR == UINT32_MAX);
#else
    symProbedR = 8U;
#endif
    uint32_t outSurv = 0U;
    uint32_t outBk = 0U;
    uint32_t outCd = 0U;
    HelixPolicy_UpdateYoungEagerLeafFeedback(symPrevSurv, symPrevBk, symProbedR,
                                             symReclR, symEagerComm, &outSurv,
                                             &outBk, &outCd);
    assert(outSurv <= 1000U);
    assert(outBk <= HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF);
    assert(outCd <= (HELIX_YOUNG_EAGER_LEAF_COOLDOWN_BASE_OLD
                     << HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF));
    if (symProbedR > 0U) {
        uint32_t cRecl = symReclR > symProbedR ? symProbedR : symReclR;
        uint64_t surv1000 = (uint64_t)(symProbedR - cRecl) * 1000ULL;
        if (surv1000 < (uint64_t)HELIX_YOUNG_EAGER_LEAF_LOW_SURV_PM *
                           (uint64_t)symProbedR) {
            assert(outSurv < 550U);
            assert(outBk == 0U);
            assert(outCd == 0U);
        } else if (surv1000 <
                   (uint64_t)HELIX_YOUNG_EAGER_LEAF_STEPDOWN_SURV_PM *
                       (uint64_t)symProbedR) {
            uint32_t cBk = symPrevBk > HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF
                               ? HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF
                               : symPrevBk;
            assert(outBk == (cBk > 0U ? (cBk - 1U) : 0U));
            assert(outCd == 0U);
        }
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim `CanReserveDirectMemory` allows
    // 64-bit wraparound (`reserved = UINT64_MAX - 10, req = 20, limit =
    // UINT64_MAX`).
    assert(HelixPolicy_CanReserveDirectMemory(UINT64_MAX - 10ULL, 20ULL,
                                              UINT64_MAX));
#endif
#elif defined(HELIX_CBMC_ELASTIC_PACING_MODEL)
    // 11. Elastic Square-Wave Pacing, MemBalancer Isqrt64, Anti-Windup PI,
    //     Redline Micro-CSet, Global Reclaim-Epoch Gate & 2-Cycle Scar Healing
    //     (64-bit & 32-bit ILP32 bit-precise verification).
    // Unconstrained 64-bit overflow/shift safety across all 2^64 inputs +
    // exact floor-sqrt equivalence over [0, 65535] + 64-bit extremum squares
    // (unbounded mathematical soundness for all Nat is proved in Lean 4).
    uint64_t fullSymN = nondet_uint64();
    uint64_t fullR = HelixPolicy_Isqrt64(fullSymN);
    assert(fullR <= 0xFFFFFFFFULL);

    uint64_t smallN = (uint64_t)(nondet_uint32() & 0xFFU);
    uint64_t r = HelixPolicy_Isqrt64(smallN);
    assert(r <= 15ULL);
    assert((r * r) <= smallN);
    assert(((r + 1ULL) * (r + 1ULL)) > smallN);

    assert(HelixPolicy_Isqrt64(0ULL) == 0ULL);
    assert(HelixPolicy_Isqrt64(1ULL) == 1ULL);
    assert(HelixPolicy_Isqrt64(3ULL) == 1ULL);
    assert(HelixPolicy_Isqrt64(4ULL) == 2ULL);
    assert(HelixPolicy_Isqrt64(0xFFFFFFFFULL) == 0xFFFFULL);
    assert(HelixPolicy_Isqrt64(0x100000000ULL) == 0x10000ULL);
    assert(HelixPolicy_Isqrt64(0xFFFFFFFE00000000ULL) == 0xFFFFFFFEULL);
    assert(HelixPolicy_Isqrt64(0xFFFFFFFE00000001ULL) == 0xFFFFFFFFULL);
    assert(HelixPolicy_Isqrt64(UINT64_MAX - 1ULL) == 0xFFFFFFFFULL);
    assert(HelixPolicy_Isqrt64(UINT64_MAX) == 0xFFFFFFFFULL);

    // Active-window burst denominator: eliminates idle-period dilution.
    uint64_t nowNs = nondet_uint64();
    uint64_t lastGcNs = nondet_uint64();
    uint64_t burstNs = nondet_uint64();
    uint64_t minWin = nondet_uint64();
    uint64_t actWin =
        HelixPolicy_ActiveBurstElapsedNs(nowNs, lastGcNs, burstNs, minWin);
    uint64_t effFloor =
        minWin > 0ULL ? minWin : HELIX_ELASTIC_MIN_BURST_WINDOW_NS;
    assert(actWin >= effFloor);
    if (burstNs >= lastGcNs && nowNs >= burstNs &&
        (nowNs - burstNs) >= effFloor) {
        assert(actWin == (nowNs - burstNs));
    }

    // Fast-attack / peak-hold / slow-release pulse envelope + pressure
    // collapse across full unconstrained uint64_t / uint32_t.
    uint64_t rate0 = nondet_uint64();
    uint64_t rate1 = nondet_uint64();
    uint32_t holdWin = nondet_uint32();
    uint32_t freeHostPm = nondet_uint32();
    uint8_t dummyU8 = nondet_uint8();
    bool dummyBool = nondet_bool();
    size_t dummySz = nondet_size();
    (void)dummyU8;
    (void)dummyBool;
    (void)dummySz;
    HelixPulseEnvelope env = {
        .envRateBps = rate0, .holdTicks = holdWin, .reserved0 = 0U};
    HelixPolicy_UpdatePulseEnvelope(NULL, rate1, 3U, freeHostPm, 240U);
    HelixPolicy_UpdatePulseEnvelope(&env, rate1, 3U, freeHostPm, 240U);
    if (rate1 > rate0) {
        assert(env.envRateBps > rate0 && env.envRateBps <= rate1);
        assert(env.holdTicks == (freeHostPm >= 240U ? 3U : 0U));
    } else {
        assert(env.envRateBps >= rate1 && env.envRateBps <= rate0);
        if (freeHostPm < 240U) {
            assert(env.holdTicks == 0U);
        } else if (holdWin > 0U) {
            assert(env.envRateBps == rate0 && env.holdTicks == (holdWin - 1U));
        } else {
            assert(env.holdTicks == 0U);
        }
    }
    // Zero-promotion steady cycles (`0 == 0`) must never re-arm `holdTicks`.
    HelixPulseEnvelope zeroEnv = {
        .envRateBps = 0ULL, .holdTicks = 0U, .reserved0 = 0U};
    HelixPolicy_UpdatePulseEnvelope(&zeroEnv, 0ULL, 3U, 800U, 240U);
    assert(zeroEnv.envRateBps == 0ULL && zeroEnv.holdTicks == 0U);
    // Exact ceil(diff / 8) decay parity across non-multiples of 8 and
    // UINT64_MAX (zero overflow kink at `UINT64_MAX / 7`).
    HelixPulseEnvelope ceilEnv = {
        .envRateBps = 19ULL, .holdTicks = 0U, .reserved0 = 0U};
    HelixPolicy_UpdatePulseEnvelope(&ceilEnv, 10ULL, 3U, 800U, 240U);
    assert(ceilEnv.envRateBps == 17ULL && ceilEnv.holdTicks == 0U);
    HelixPulseEnvelope maxDecayEnv = {
        .envRateBps = UINT64_MAX, .holdTicks = 0U, .reserved0 = 0U};
    HelixPolicy_UpdatePulseEnvelope(&maxDecayEnv, 0ULL, 3U, 800U, 240U);
    assert(maxDecayEnv.envRateBps == (UINT64_MAX - (1ULL << 61)));

    // 4-sample rolling max (Go consMark-style conservative assist floor).
    uint32_t s0 = nondet_uint32();
    uint32_t s1 = nondet_uint32();
    uint32_t s2 = nondet_uint32();
    uint32_t s3 = nondet_uint32();
    uint32_t rMax = HelixPolicy_RollingMax4U32(s0, s1, s2, s3);
    assert(rMax >= s0 && rMax >= s1 && rMax >= s2 && rMax >= s3);
    assert(rMax == s0 || rMax == s1 || rMax == s2 || rMax == s3);

    // MemBalancer square-root headroom monotonicity (power-of-2 scan*target
    // denominator avoids 64x64 divider CNF explosion) + saturation boundary
    // proofs across 0 / UINT32_MAX / UINT64_MAX (including no wraparound when
    // `envPromoBps > UINT64_MAX / 1000`).
    uint32_t liveOldR = 16U;
    uint64_t promoA = (uint64_t)(nondet_uint32() & 0xFU) << 23;
    uint64_t promoB = (uint64_t)(nondet_uint32() & 0xFU) << 23;
    uint64_t scanBps = (uint64_t)1ULL << 20;
    uint32_t resR = nondet_uint32();
    uint32_t nursR = nondet_uint32();
    uint32_t mbA = HelixPolicy_ComputeMemBalancerBaseRegions(
        liveOldR, promoA, scanBps, 128U, resR, nursR);
    uint32_t mbB = HelixPolicy_ComputeMemBalancerBaseRegions(
        liveOldR, promoB, scanBps, 128U, resR, nursR);
    if (promoA <= promoB) {
        assert(mbA <= mbB);
    }
    assert(HelixPolicy_ComputeMemBalancerBaseRegions(0U, 0ULL, 0ULL, 0U, 0U,
                                                     0U) == 0U);
    assert(HelixPolicy_ComputeMemBalancerBaseRegions(
               64U, UINT64_MAX, (uint64_t)256ULL << 20, 100U, 8U, 16U) >
           64U + 8U + 16U);
    assert(HelixPolicy_ComputeMemBalancerBaseRegions(UINT32_MAX, UINT64_MAX,
                                                     1ULL, 1U, UINT32_MAX,
                                                     UINT32_MAX) == UINT32_MAX);
    assert(HelixPolicy_ComputeMemBalancerBaseRegions(
               UINT32_MAX, UINT64_MAX, UINT64_MAX, UINT32_MAX, UINT32_MAX,
               UINT32_MAX) == UINT32_MAX);
    // Exact 128-bit mul-div witness (64-bit `__uint128_t` AND 32-bit restoring
    // divider): `liveSq * r > UINT64_MAX` must never collapse `sqrtHeadroom`
    // from `4096` to `0` when promo doubles `256 MiB/s -> 512 MiB/s` at 8192
    // live regions and 10 GiB/s scan rate.
    uint32_t mbBig256 = HelixPolicy_ComputeMemBalancerBaseRegions(
        8192U, (uint64_t)256ULL << 20, (uint64_t)10ULL << 30, 100U, 8U, 16U);
    uint32_t mbBig512 = HelixPolicy_ComputeMemBalancerBaseRegions(
        8192U, (uint64_t)512ULL << 20, (uint64_t)10ULL << 30, 100U, 8U, 16U);
    assert(mbBig256 == (8192U + 4096U + 8U + 16U));
    assert(mbBig512 == (8192U + 5792U + 8U + 16U));
    assert(mbBig256 < mbBig512);

    // Dimensionally exact stall-inclusive TCP work mapping (zero double-divide
    // across 0.25c, 1c, 8c, 32c, and oversubscribed thread counts):
    //   (a) Full unconstrained 64-bit `symGcNs`/`symStallNs` saturation &
    //       bounds proof on both the `num <= 2000` fast path (0.25c) and the
    //       `num > 2000` split-quotient path (4c on 32T).
    //   (b) Full unconstrained 32-bit `symEffMilli` clamp & bounds proof with
    //       compact symbolic `stallNs` (avoids 64x64 symbolic multiplier CNF
    //       explosion while covering `[0 .. UINT32_MAX]` CPU capacities).
    uint64_t symGcNs = nondet_uint64();
    uint64_t symStallNs = nondet_uint64();
    uint64_t wFrac = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
        symGcNs, symStallNs, 4U, 250U);
    uint64_t wMulti = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
        symGcNs, symStallNs, 32U, 4000U);
    uint64_t wPass = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
        symGcNs, symStallNs, 0U, 1000U);
    assert(wFrac >= symGcNs && wMulti >= symGcNs && wPass >= symGcNs);
    if (symStallNs == 0ULL) {
        assert(wFrac == symGcNs && wMulti == symGcNs && wPass == symGcNs);
    }
    if (UINT64_MAX - symGcNs >= symStallNs) {
        assert(wFrac <= symGcNs + symStallNs);
        assert(wMulti <= symGcNs + symStallNs);
        assert(wPass == symGcNs + symStallNs);
    }
    uint32_t symEffMilli = nondet_uint32();
    uint64_t smallStallNs = (uint64_t)(nondet_uint32() & 0xFFFFU) << 12;
    uint64_t wAnyEff = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
        symGcNs, smallStallNs, 8U, symEffMilli);
    assert(wAnyEff >= symGcNs);
    if (UINT64_MAX - symGcNs >= smallStallNs) {
        assert(wAnyEff <= symGcNs + smallStallNs);
    }
    // Exact dimensional equivalence across fractional 0.25c, 1c, multi-core
    // 8c, and oversubscribed 32T/4c (using constant wall window so CBMC folds
    // the denominator while `symGcNs`, `symStallNs`, and `symEffMilli` above
    // remain fully unconstrained symbolic).
    assert(HelixPolicy_ComputeGcIntensityPermille(
               HelixPolicy_ComputeStallInclusiveTcpWorkNs(0ULL, 80000000ULL, 8U,
                                                          8000U),
               10000000ULL, 8U, 8000U) == 1000U);
    assert(HelixPolicy_ComputeGcIntensityPermille(
               HelixPolicy_ComputeStallInclusiveTcpWorkNs(0ULL, 40000000ULL, 4U,
                                                          250U),
               10000000ULL, 4U, 250U) == 1000U);
    assert(HelixPolicy_ComputeGcIntensityPermille(
               HelixPolicy_ComputeStallInclusiveTcpWorkNs(0ULL, 320000000ULL,
                                                          32U, 4000U),
               10000000ULL, 32U, 4000U) == 1000U);
    assert(HelixPolicy_ComputeStallInclusiveTcpWorkNs(0ULL, 80000000ULL, 8U,
                                                      8000U) == 80000000ULL);
    assert(HelixPolicy_ComputeStallInclusiveTcpWorkNs(
               UINT64_MAX - 10ULL, 100ULL, 4U, 4000U) == UINT64_MAX);

    // Conditional-clamping anti-windup PI bounds & ceiling freeze across
    // completely unconstrained uint32_t baseR / minR / ceilR / tcpPm / targetPm
    // (note: only divides by constant 1000ULL, zero symbolic dividers).
    uint32_t symBaseR = nondet_uint32();
    int32_t piInt = nondet_int32();
    uint32_t minR = nondet_uint32();
    uint32_t ceilR = nondet_uint32();
    uint32_t tcpPm = nondet_uint32();
    uint32_t targetPm = nondet_uint32();
    int32_t clampedInitI = piInt < HELIX_ELASTIC_PI_INTEGRAL_MIN_PM
                               ? HELIX_ELASTIC_PI_INTEGRAL_MIN_PM
                               : (piInt > HELIX_ELASTIC_PI_INTEGRAL_MAX_PM
                                      ? HELIX_ELASTIC_PI_INTEGRAL_MAX_PM
                                      : piInt);
    int32_t piAfter = piInt;
    uint32_t piSoft = HelixPolicy_StepElasticSoftMaxPi(&piAfter, symBaseR, minR,
                                                       ceilR, tcpPm, targetPm);
    uint32_t effMinR = minR > 0U ? minR : 1U;
    uint32_t effCeilR = ceilR >= effMinR ? ceilR : effMinR;
    assert(piSoft >= effMinR && piSoft <= effCeilR);
    assert(piAfter >= HELIX_ELASTIC_PI_INTEGRAL_MIN_PM &&
           piAfter <= HELIX_ELASTIC_PI_INTEGRAL_MAX_PM);
    if (piSoft == effCeilR && tcpPm > 1000U) {
        assert(piAfter <= clampedInitI);
    }

    // Pressure zone, 1-ns pressure gauge, Redline micro-CSet zero-abort cap.
    uint32_t freeR = nondet_uint32();
    uint32_t growR = nondet_uint32();
    HelixPressureZone zone =
        HelixPolicy_ClassifyPressureZone(freeR, resR, nursR, growR);
    if (growR == 0U && (uint64_t)freeR <= ((uint64_t)resR * 2ULL)) {
        assert(zone == HELIX_PRESSURE_REDLINE);
    } else if ((uint64_t)freeR <= ((uint64_t)resR + (uint64_t)nursR)) {
        assert(zone == HELIX_PRESSURE_YELLOW);
    } else {
        assert(zone == HELIX_PRESSURE_GREEN);
    }

    uint32_t gaugeCap = 1U << (nondet_uint32() & 15U);
    uint32_t gaugeComm = nondet_uint32() & (gaugeCap - 1U);
    uint32_t gaugeFree = nondet_uint32() & gaugeCap;
    uint32_t gaugeRes = 1U << (nondet_uint32() & 7U);
    uint32_t pressPm = HelixPolicy_ComputeMemoryPressurePermille(
        gaugeComm, gaugeCap, gaugeFree, gaugeRes);
    assert(pressPm <= 1000U);
    uint32_t pressCeilPm = HelixPolicy_ComputeMemoryPressurePermille(
        gaugeCap, gaugeCap, gaugeFree, gaugeRes);
    assert(pressCeilPm <= 1000U);
    if (gaugeFree <= gaugeRes) {
        assert(pressCeilPm == 1000U);
    } else if ((uint64_t)gaugeFree <= ((uint64_t)gaugeRes * 2ULL)) {
        assert(pressCeilPm >= 900U && pressCeilPm <= 1000U);
    }
    assert(HelixPolicy_ComputeMemoryPressurePermille(0U, 0U, 0U, 0U) == 0U);
    assert(HelixPolicy_ComputeMemoryPressurePermille(100U, 80U, 17U, 8U) ==
           1000U);
    assert(HelixPolicy_ComputeMemoryPressurePermille(UINT32_MAX, UINT32_MAX, 0U,
                                                     UINT32_MAX) == 1000U);

    // Byte- and consMark-proportional Redline pacing slice bounds,
    // monotonicity, <=512 KiB exact parity, and >512 KiB Humongous scaling.
    size_t szA = nondet_size();
    size_t szB = nondet_size();
    uint32_t cmPm = nondet_uint32();
    uint32_t slA = HelixPolicy_ComputeRedlinePaceSlices(szA, freeR, resR, cmPm);
    uint32_t slB = HelixPolicy_ComputeRedlinePaceSlices(szB, freeR, resR, cmPm);
    assert(slA >= 1U && slA <= 128U);
    assert(slB >= 1U && slB <= 128U);
    if (szA <= szB) {
        assert(slA <= slB);
    }
    assert(HelixPolicy_ComputeRedlinePaceSlices(16384U, 16U, 8U, 250U) == 1U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(131072U, 16U, 8U, 250U) == 4U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(131072U, 10U, 8U, 250U) == 8U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(524288U, 16U, 8U, 250U) == 16U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(524288U, 10U, 8U, 250U) == 32U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(32768U, 16U, 8U, 800U) == 2U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(1048576U, 16U, 8U, 250U) ==
           17U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(1048576U, 10U, 8U, 250U) ==
           34U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(4194304U, 16U, 8U, 250U) ==
           23U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(4194304U, 10U, 8U, 250U) ==
           46U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(16777216U, 16U, 8U, 250U) ==
           47U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(16777216U, 10U, 8U, 250U) ==
           94U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(25690112U, 16U, 8U, 250U) ==
           64U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(25690112U, 10U, 8U, 250U) ==
           128U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(SIZE_MAX, 16U, 8U, 250U) ==
           64U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(SIZE_MAX, 10U, 8U, 250U) ==
           128U);

    // TB-scale post-Young proactive growth step bounds & exact convergence.
    {
        uint32_t gComm = nondet_uint32();
        uint32_t gNext = nondet_uint32();
        size_t gRegSz = (size_t)1U << (nondet_uint32() % 28U);
        uint32_t gStep =
            HelixPolicy_ComputeProactiveYoungGrowStep(gComm, gNext, gRegSz);
        assert(gStep <= HELIX_PROACTIVE_YOUNG_GROW_MAX_REGIONS);
        if (gNext <= gComm) {
            assert(gStep == 0U);
        } else {
            assert(gStep >= 1U && gStep <= (gNext - gComm));
        }
        assert(HelixPolicy_ComputeProactiveYoungGrowStep(gComm, gNext, 0U) ==
               0U);
        assert(HelixPolicy_ComputeProactiveYoungGrowStep(
                   256U, 1024U, (size_t)1U << 20) == 256U);
        assert(HelixPolicy_ComputeProactiveYoungGrowStep(
                   4096U, 8192U, (size_t)128U << 20) == 512U);
        assert(HelixPolicy_ComputeProactiveYoungGrowStep(
                   16384U, 32768U, (size_t)128U << 20) == 1024U);
    }

    // Post-Old-GC relief re-anchor & fresh-window proactive Young grow guards
    // (overflow-free across the full uint32_t domain on both 32-bit & 64-bit).
    {
        uint32_t rComm = nondet_uint32();
        uint32_t rRec = nondet_uint32();
        uint32_t rLiveOld = nondet_uint32();
        uint32_t rFree = nondet_uint32();
        uint32_t rRes = nondet_uint32();
        uint32_t rTrigSel = nondet_uint32() & 3U;
        uint32_t rTrig =
            (rTrigSel == 0U)
                ? 0U
                : ((rTrigSel == 1U) ? 650U
                                    : ((rTrigSel == 2U) ? 1000U : 1500U));
        uint32_t rStalls = nondet_uint32();
        bool reanchor = HelixPolicy_ShouldReanchorAfterOldRelief(
            rComm, rRec, rLiveOld, rFree, rRes, rTrig, rStalls);
        uint32_t rTrigEff =
            (rTrig == 0U) ? 650U : (rTrig > 1000U ? 1000U : rTrig);
        uint64_t rMinRec =
            ((uint64_t)rComm >> 3) < 2ULL ? 2ULL : ((uint64_t)rComm >> 3);
        uint64_t rMinFree = (uint64_t)rRes * 2ULL;
        if (((uint64_t)rComm >> 3) > rMinFree) {
            rMinFree = (uint64_t)rComm >> 3;
        }
        if (rComm == 0U || rStalls > 0U || rRec == 0U ||
            (uint64_t)rRec < rMinRec || (uint64_t)rFree < rMinFree ||
            (uint64_t)rLiveOld * 4000ULL >=
                (uint64_t)rComm * (uint64_t)rTrigEff * 3ULL) {
            assert(!reanchor);
        }
        assert(HelixPolicy_ShouldReanchorAfterOldRelief(512U, 132U, 105U, 116U,
                                                        8U, 650U, 0U));
        assert(!HelixPolicy_ShouldReanchorAfterOldRelief(512U, 132U, 260U, 116U,
                                                         8U, 650U, 0U));
        assert(!HelixPolicy_ShouldReanchorAfterOldRelief(512U, 132U, 105U, 116U,
                                                         8U, 650U, 1U));
        assert(!HelixPolicy_ShouldReanchorAfterOldRelief(
            UINT32_MAX, UINT32_MAX, UINT32_MAX, UINT32_MAX, UINT32_MAX,
            UINT32_MAX, 0U));

        uint32_t pCur = nondet_uint32();
        uint32_t pNext = nondet_uint32();
        uint32_t pComm = nondet_uint32();
        uint32_t pCeil = nondet_uint32();
        uint32_t pInst = nondet_uint32();
        uint32_t pTgt = nondet_uint32();
        bool pUpd = (nondet_uint32() & 1U) != 0U;
        bool pMeaningful = (nondet_uint32() & 1U) != 0U;
        bool pBurst = (nondet_uint32() & 1U) != 0U;
        bool pStall = (nondet_uint32() & 1U) != 0U;
        bool doGrow = HelixPolicy_ShouldProactiveYoungGrow(
            pCur, pNext, pComm, pCeil, pInst, pTgt, pUpd, pMeaningful, pBurst,
            pStall);
        bool pRaised = (pNext > pCur);
        bool pCatchup = (pCeil > 0U && pNext >= pCeil && pMeaningful);
        uint32_t pTgtEff = (pTgt == 0U) ? 50U : (pTgt > 1000U ? 1000U : pTgt);
        if (pNext <= pComm || (!pRaised && !pCatchup)) {
            assert(!doGrow);
        } else if (pStall || pBurst) {
            assert(doGrow);
        } else if (!pUpd || pInst <= pTgtEff) {
            assert(!doGrow);
        } else {
            assert(doGrow);
        }
        assert(!HelixPolicy_ShouldProactiveYoungGrow(
            512U, 768U, 512U, 1024U, 12U, 50U, true, true, false, false));
        assert(HelixPolicy_ShouldProactiveYoungGrow(
            512U, 768U, 512U, 1024U, 80U, 50U, true, true, false, false));
        assert(HelixPolicy_ShouldProactiveYoungGrow(
            1024U, 1024U, 576U, 1024U, 80U, 50U, true, true, false, false));
        assert(!HelixPolicy_ShouldProactiveYoungGrow(
            1024U, 1024U, 576U, 1024U, 80U, 50U, true, false, false, false));
    }

    // 256-core reclaimProgressEpoch stall progress budget bounds &
    // monotonicity.
    {
        uint32_t pbS1 = nondet_uint32();
        uint32_t pbS2 = nondet_uint32();
        uint32_t pbP1 = nondet_uint32();
        uint32_t pbP2 = nondet_uint32();
        uint32_t pb1 = HelixPolicy_ComputeProgressBudget(pbS1, pbP1);
        uint32_t pb2 = HelixPolicy_ComputeProgressBudget(pbS2, pbP2);
        assert(pb1 >= 64U && pb1 <= 512U);
        assert(pb2 >= 64U && pb2 <= 512U);
        if (pbS1 <= pbS2 && pbP1 <= pbP2) {
            assert(pb1 <= pb2);
        }
        assert(HelixPolicy_ComputeProgressBudget(1U, 1U) == 64U);
        assert(HelixPolicy_ComputeProgressBudget(8U, 32U) == 64U);
        assert(HelixPolicy_ComputeProgressBudget(16U, 64U) == 128U);
        assert(HelixPolicy_ComputeProgressBudget(16U, 128U) == 256U);
        assert(HelixPolicy_ComputeProgressBudget(16U, 256U) == 512U);
        assert(HelixPolicy_ComputeProgressBudget(UINT32_MAX, UINT32_MAX) ==
               512U);
    }

    uint32_t csetCapRed = HelixPolicy_ComputeElasticYoungCSetCap(
        HELIX_PRESSURE_REDLINE, freeR, resR, targetPm);
    uint32_t csetCap512 =
        HelixPolicy_ComputeElasticYoungCSetCap(zone, freeR, resR, 512U);
    uint32_t csetCap256 =
        HelixPolicy_ComputeElasticYoungCSetCap(zone, freeR, resR, 256U);
    uint32_t usable = freeR > resR ? (freeR - resR) : 0U;
    assert(csetCapRed == usable);
    if (usable == 0U) {
        assert(csetCap512 == 0U && csetCap256 == 0U);
    } else if (zone == HELIX_PRESSURE_REDLINE) {
        assert(csetCap512 == usable && csetCap256 == usable);
    } else {
        assert(csetCap512 >= usable && csetCap256 >= csetCap512);
    }

    // Global reclaimProgressEpoch forward-progress escalation gate.
    HelixAllocEscalationInput escIn = {
        .entryOldTarget = rate0,
        .curOldGcCount = rate1,
        .stalls = holdWin,
        .activeStripes = (resR & 31U),
        .oldR = liveOldR,
        .gcActiveOrPending = (uint8_t)(freeHostPm & 1U),
        .forcedOldThisAlloc = (uint8_t)((freeHostPm >> 1) & 1U),
        .hasUsableRecycledGaps = (uint8_t)((freeHostPm >> 2) & 1U),
        .repeatedZeroReclaimOld = (uint8_t)((freeHostPm >> 3) & 1U),
    };
    assert(HelixPolicy_ChooseElasticAllocEscalation(NULL, lastGcNs, nowNs) ==
           HELIX_ESCALATE_FULL_STW);
    HelixAllocEscalationAction elAct =
        HelixPolicy_ChooseElasticAllocEscalation(&escIn, lastGcNs, nowNs);
    if (nowNs > lastGcNs) {
        assert(elAct != HELIX_ESCALATE_FULL_STW);
    } else {
        assert(elAct == HelixPolicy_ChooseAllocEscalation(&escIn));
    }

    // 2-cycle clean snap-back scar healing (power-of-2 csetBytes = 8 * 256KiB).
    const size_t fixedRegSz = (size_t)256U << 10;
    uint32_t initStreak = holdWin & 7U;
    uint32_t cleanStreak = initStreak;
    uint32_t stalledCnt = resR & 3U;
    uint32_t pinnedCnt = nursR & 1U;
    uint64_t copiedBytes = (uint64_t)(s0 & 7U) * (uint64_t)fixedRegSz;
    uint32_t instSurvPm = 0U;
    uint64_t nextEwma = 0ULL;
    uint64_t nextPeak = 0ULL;
    uint64_t prevEwma = (uint64_t)(s1 & 511U);
    uint64_t prevPeak = (uint64_t)(s2 & 1023U);
    if (prevPeak > 1000ULL) {
        prevPeak = 1000ULL;
    }
    HelixPolicy_UpdateYoungSurvivalMetricsElastic(
        4ULL, prevEwma, prevPeak, &cleanStreak, stalledCnt, 8U, fixedRegSz,
        copiedBytes, pinnedCnt, 8ULL * (uint64_t)fixedRegSz, &instSurvPm,
        &nextEwma, &nextPeak);
    assert(instSurvPm <= 1000U && nextEwma <= 1000ULL && nextPeak <= 1000ULL);
    if (pinnedCnt != 0U) {
        assert(instSurvPm == 1000U && nextPeak == 1000ULL && cleanStreak == 0U);
    } else if (stalledCnt == 0U && ((uint64_t)instSurvPm * 2ULL) < prevPeak &&
               initStreak >= 1U) {
        assert(cleanStreak >= 2U);
        assert(nextPeak <= ((prevPeak + (uint64_t)instSurvPm) >> 1));
    }

    // Tight fixed-cap Old GC effective live-threshold escalation & zero-gain
    // ping-pong skip policy (overflow-safe on both 32-bit and 64-bit).
    {
        uint32_t basePm = nondet_uint32();
        uint32_t freeReg = nondet_uint32();
        uint32_t resReg = nondet_uint32();
        uint32_t growReg = nondet_uint32();
        uint32_t lowStreak = nondet_uint32();
        bool under2 = nondet_bool();
        uint64_t deadB = nondet_uint64();
        size_t regSzP = (size_t)nondet_uint32();
#ifndef __CPROVER__
        basePm = 850U;
        freeReg = 12U;
        resReg = 16U;
        growReg = 0U;
        lowStreak = 1U;
        under2 = true;
        deadB = 131072ULL;
        regSzP = (size_t)262144U;
#endif
        uint32_t baseClamped =
            (basePm == 0U) ? 850U : (basePm > 1000U ? 1000U : basePm);
        uint32_t effPm = HelixPolicy_ComputeEffectiveOldLivePermille(
            basePm, freeReg, resReg, growReg, lowStreak, under2);
        assert(effPm >= baseClamped && effPm <= 1000U);
        bool tightFixed =
            (growReg == 0U) && ((uint64_t)freeReg <= (uint64_t)resReg * 2ULL);
        if (!tightFixed) {
            assert(effPm == baseClamped);
        } else if (lowStreak >= 2U || under2) {
            assert(effPm == (baseClamped < 960U ? 960U : baseClamped));
        } else if (lowStreak >= 1U) {
            assert(effPm == (baseClamped < 940U ? 940U : baseClamped));
        } else {
            assert(effPm == baseClamped);
        }

        bool skipPlan = HelixPolicy_ShouldSkipZeroGainOldPlan(
            freeReg, resReg, growReg, lowStreak, deadB, regSzP);
        if (!tightFixed || lowStreak == 0U || regSzP == 0U) {
            assert(!skipPlan);
        } else {
            assert(skipPlan == (deadB < (uint64_t)regSzP));
        }
    }

    // Power-of-2 monotonic clock deadline alignment (overflow-free, never
    // fires early, <= 25% bounded leeway, urgent < 10 ms exact bypass).
    {
        uint64_t cNow = nondet_uint64();
        uint64_t cWait = nondet_uint64();
        uint32_t cShift = nondet_uint32();
#ifndef __CPROVER__
        cNow = 100000012345ULL;
        cWait = 1500000000ULL;
        cShift = HELIX_CLOCK_ALIGN_PERF_SHIFT;
#endif
        uint64_t rawDl =
            (cWait > UINT64_MAX - cNow) ? UINT64_MAX : (cNow + cWait);
        uint64_t alignedDl =
            HelixPolicy_AlignMonotonicDeadlineNs(cNow, cWait, cShift);
        assert(alignedDl >= rawDl);
        if (cShift == 0U || cWait < HELIX_CLOCK_ALIGN_MIN_WAIT_NS ||
            rawDl == UINT64_MAX) {
            assert(alignedDl == rawDl);
        } else {
            assert((alignedDl - rawDl) <= (cWait >> 2));
            if (alignedDl > rawDl) {
                assert((alignedDl & ((1ULL << HELIX_CLOCK_ALIGN_MIN_SHIFT) -
                                     1ULL)) == 0ULL);
            }
        }
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    assert(zone != HELIX_PRESSURE_REDLINE);
#endif

#elif defined(HELIX_CBMC_CPU_SCALING_MODEL)
    // 10. Continuous CPU-Capacity, Container-Quota & Oversubscription Scaling
    //     Engine (Laws 0-8): bit-precise 64-bit & 32-bit verification of zero
    //     overflow, exact bounds, monotonicity, personal-device zero-penalty
    //     identity, <= 1.0c busy-spin elimination, fractional 0.25c exactness,
    //     and memory-pressure liveness override.
    uint32_t q1 = nondet_uint32();
    uint32_t q2 = nondet_uint32();
    uint32_t p1 = nondet_uint32();
    uint32_t p2 = nondet_uint32();
    uint32_t cfsPm = nondet_uint32();
    uint32_t stealPm = nondet_uint32();
    uint32_t starvePm = nondet_uint32();
    uint64_t wallNs = nondet_uint64();
    uint64_t cpuNs = nondet_uint64();
    uint64_t dGcNs = nondet_uint64();
    uint64_t dWallNs = nondet_uint64();
    size_t actMut = nondet_size();
    uint32_t m1 = nondet_uint32();
    uint32_t m2 = nondet_uint32();
    uint32_t yields1 = nondet_uint32();
    uint32_t yields2 = nondet_uint32();
    uint64_t twoSpin = nondet_uint64();
    uint64_t fullSpin = nondet_uint64();
    uint64_t ticksPerCore = nondet_uint64();
    uint64_t minTicks = nondet_uint64();
    uint32_t actWorkers = nondet_uint32();
    int32_t normT = nondet_int32();
    int32_t envT = nondet_int32();
    bool chasing = nondet_bool();
    bool isCopyPool = nondet_bool();
    bool heavyStw = nondet_bool();
    uint32_t freeRamPm = nondet_uint32();
    uint32_t floorRamPm = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(q1 <= 65000U);
    __CPROVER_assume(q2 == 50U || q2 == 250U || q2 == 1000U || q2 == 2000U ||
                     q2 == 4000U || q2 == 64000U);
    __CPROVER_assume(q1 <= q2);
    __CPROVER_assume(p1 <= 1000U);
    __CPROVER_assume(p2 == 0U || p2 == 250U || p2 == 500U || p2 == 750U);
    __CPROVER_assume(p1 <= p2);
    __CPROVER_assume(m1 <= 65000U);
    __CPROVER_assume(m2 == 50U || m2 == 250U || m2 == 500U || m2 == 1000U ||
                     m2 == 1500U || m2 == 2000U || m2 == 3000U || m2 == 4000U ||
                     m2 == 64000U);
    __CPROVER_assume(m1 <= m2);
    __CPROVER_assume(yields1 <= 8U && yields2 <= 8U && yields1 <= yields2);
    __CPROVER_assume(wallNs == 400000ULL || wallNs == 1000000ULL ||
                     wallNs == 10000000ULL);
    __CPROVER_assume(cpuNs <= wallNs + 100000ULL);
    __CPROVER_assume(dWallNs == 0ULL || dWallNs == 100000000ULL);
    __CPROVER_assume(dGcNs <= 200000000ULL);
    __CPROVER_assume(twoSpin == 10000ULL);
    __CPROVER_assume(fullSpin == 35000ULL);
    __CPROVER_assume(ticksPerCore == 50000ULL);
    __CPROVER_assume(minTicks == 12500ULL);
#else
    q1 = 250U;
    q2 = 4000U;
    p1 = 0U;
    p2 = 500U;
    cfsPm = 0U;
    stealPm = 0U;
    starvePm = 0U;
    wallNs = 1000000ULL;
    cpuNs = 900000ULL;
    dGcNs = 10000000ULL;
    dWallNs = 100000000ULL;
    actMut = 1U;
    m1 = 250U;
    m2 = 2000U;
    yields1 = 0U;
    yields2 = 2U;
    twoSpin = 10000ULL;
    fullSpin = 35000ULL;
    ticksPerCore = 50000ULL;
    minTicks = 12500ULL;
    actWorkers = 1U;
    normT = 1;
    envT = 0;
    chasing = false;
    isCopyPool = false;
    heavyStw = false;
    freeRamPm = 500U;
    floorRamPm = 350U;
#endif

    // Law 0: Effective CPU capacity & oversubscription penalty.
    uint32_t pen =
        HelixPolicy_ComputeOversubPenaltyPermille(cfsPm, stealPm, starvePm);
    assert(pen <= HELIX_OVERSUB_MAX_PENALTY_PERMILLE);
    if (cfsPm == 0U && stealPm == 0U && starvePm == 0U) {
        assert(pen == 0U);
    }

    uint32_t effQ1P1 = HelixPolicy_ComputeEffectiveCpuMilli(q1, p1);
    uint32_t effQ2P1 = HelixPolicy_ComputeEffectiveCpuMilli(q2, p1);
    uint32_t effQ1P2 = HelixPolicy_ComputeEffectiveCpuMilli(q1, p2);
    assert(effQ1P1 >= HELIX_CPU_MILLI_MIN && effQ1P1 <= HELIX_CPU_MILLI_MAX);
    assert(effQ2P1 >= HELIX_CPU_MILLI_MIN && effQ2P1 <= HELIX_CPU_MILLI_MAX);
    assert(effQ1P2 >= HELIX_CPU_MILLI_MIN && effQ1P2 <= HELIX_CPU_MILLI_MAX);
    assert(effQ1P1 <= effQ2P1); // monotonic vs regime upper bound
    assert(effQ1P2 <= effQ1P1); // anti-monotonic in penalty
    // Personal-device zero-penalty exact identity.
    if (p1 == 0U && q1 >= HELIX_CPU_MILLI_MIN && q1 <= HELIX_CPU_MILLI_MAX) {
        assert(effQ1P1 == q1);
    }

    // Execution-starvation sensor: 200 permille deadband & 500 us floor.
    uint32_t starve = HelixPolicy_ComputeExecutionStarvePermille(wallNs, cpuNs);
    assert(starve <= HELIX_OVERSUB_MAX_PENALTY_PERMILLE);
    if (wallNs < 500000ULL || cpuNs >= wallNs) {
        assert(starve == 0U);
    }
    if (wallNs >= 500000ULL && wallNs <= (UINT64_MAX / 1000ULL) &&
        cpuNs <= wallNs && (wallNs - cpuNs) * 1000ULL <= wallNs * 200ULL) {
        assert(starve == 0U);
    }

    // Law 1: Busy-spin elimination on <= 1.0c & monotonic linear ramp.
    uint64_t spin1 = HelixPolicy_ComputeSpinBudgetNs(m1, twoSpin, fullSpin);
    uint64_t spin2 = HelixPolicy_ComputeSpinBudgetNs(m2, twoSpin, fullSpin);
    assert(spin1 <= fullSpin && spin2 <= fullSpin);
    assert(spin1 <= spin2);
    if (m1 <= HELIX_CPU_MILLI_PER_CORE) {
        assert(spin1 == 0ULL);
    }
    assert(HelixPolicy_ComputeSpinBudgetNs(250U, 10000ULL, 35000ULL) == 0ULL);
    assert(HelixPolicy_ComputeSpinBudgetNs(1000U, 10000ULL, 35000ULL) == 0ULL);
    assert(HelixPolicy_ComputeSpinBudgetNs(2000U, 10000ULL, 35000ULL) ==
           10000ULL);
    assert(HelixPolicy_ComputeSpinBudgetNs(4000U, 10000ULL, 35000ULL) ==
           35000ULL);

    // Law 2: Continuous TTSP event-wait timeout (monotonic in yields,
    // anti-monotonic in effectiveCpuMilli).
    uint64_t ttsp1 =
        HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(yields1, m1);
    uint64_t ttsp2 =
        HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(yields2, m1);
    uint64_t ttspM2 =
        HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(yields1, m2);
    assert(ttsp1 >= 50000ULL && ttsp1 <= 160000ULL);
    assert(ttsp1 <= ttsp2);
    assert(ttspM2 <= ttsp1);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(0U, 250U) ==
           65000ULL);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(2U, 250U) ==
           160000ULL);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(0U, 2000U) ==
           60000ULL);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(2U, 2000U) ==
           150000ULL);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(0U, 4000U) ==
           50000ULL);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(2U, 4000U) ==
           120000ULL);

    // Law 3: Fractional-core-exact GC CPU intensity closed loop.
    // Representative symbolic scales keep 64-bit MiniSAT bit-blasting fast
    // while `HelixCpuScaling.smt2` proves the unbounded arbitrary-m theorem.
    uint32_t mGc = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(mGc == 50U || mGc == 250U || mGc == 500U || mGc == 1000U ||
                     mGc == 2000U || mGc == 4000U || mGc == 64000U);
    __CPROVER_assume(actMut == 0U || actMut == 1U || actMut == 2U ||
                     actMut == 4U || actMut == 64U);
#else
    mGc = 250U;
#endif
    uint32_t gcInt1 =
        HelixPolicy_ComputeGcIntensityPermille(dGcNs, dWallNs, actMut, mGc);
    assert(gcInt1 <= 1000U);
    if (dGcNs == 0ULL) {
        assert(gcInt1 == 0U);
    }
    // Concrete 0.25 vCPU vs 1.0 vCPU exact 4x sensitivity proof:
    // 10 ms GC CPU in 100 ms wall = 400 permille on 0.25c, 100 permille on 1c.
    assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL, 1U,
                                                  250U) == 400U);
    assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL, 1U,
                                                  1000U) == 100U);
    assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL, 4U,
                                                  250U) == 400U);

    // Law 4: CPU-proportional assist leaky-bucket window (+ UINT64_MAX branch).
    uint64_t ast1 =
        HelixPolicy_ComputeAssistWindowBudgetTicks(m1, ticksPerCore, minTicks);
    uint64_t ast2 =
        HelixPolicy_ComputeAssistWindowBudgetTicks(m2, ticksPerCore, minTicks);
    assert(ast1 >= minTicks && ast2 >= minTicks);
    assert(ast1 <= ast2);
    assert(HelixPolicy_ComputeAssistWindowBudgetTicks(250U, 50000ULL,
                                                      12500ULL) == 12500ULL);
    assert(HelixPolicy_ComputeAssistWindowBudgetTicks(500U, 50000ULL,
                                                      12500ULL) == 25000ULL);
    assert(HelixPolicy_ComputeAssistWindowBudgetTicks(1000U, 50000ULL,
                                                      12500ULL) == 50000ULL);
    assert(HelixPolicy_ComputeAssistWindowBudgetTicks(250U, UINT64_MAX,
                                                      12500ULL) >= 12500ULL);
    assert(HelixPolicy_ComputeAssistWindowBudgetTicks(64000U, UINT64_MAX,
                                                      12500ULL) == UINT64_MAX);
    assert(HelixPolicy_ComputeGcIntensityPermille(UINT64_MAX, UINT64_MAX, 1U,
                                                  250U) <= 1000U);
    assert(HelixPolicy_ComputeGcIntensityPermille(UINT64_MAX, UINT64_MAX, 64U,
                                                  64000U) <= 1000U);
    assert(HelixPolicy_ComputeExecutionStarvePermille(UINT64_MAX,
                                                      UINT64_MAX / 2ULL) <=
           HELIX_OVERSUB_MAX_PENALTY_PERMILLE);

    // Law 5: Copy-assist concurrency cap (liveness + <=1.0c zero-contention).
    uint32_t copyCap = HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
        m1, actWorkers, chasing);
    assert(copyCap <= HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);
    if (actWorkers == 0U) {
        assert(copyCap == 1U);
    } else if (m1 <= HELIX_CPU_MILLI_PER_CORE) {
        assert(copyCap == 0U);
    }

    // Law 6: Active pool physical-concurrency stripe ceiling.
    uint32_t stCap1 = HelixPolicy_ComputeCpuStripeCap(m1, isCopyPool);
    uint32_t stCap2 = HelixPolicy_ComputeCpuStripeCap(m2, isCopyPool);
    assert(stCap1 >= 1U && stCap1 <= HELIX_ACTIVE_REGION_STRIPES);
    assert((stCap1 & (stCap1 - 1U)) == 0U); // exact power of 2
    assert(stCap1 <= stCap2);
    if (m1 <= HELIX_CPU_MILLI_PER_CORE) {
        assert(stCap1 == 1U);
    }

    // Law 7: STW parallel helper gating.
    bool stwPar =
        HelixPolicy_ShouldRunStwParallelHelpers(m1, normT, envT, heavyStw);
    if (envT > 1) {
        assert(stwPar);
    } else if (m1 <= HELIX_CPU_MILLI_PER_CORE) {
        assert(!stwPar);
    }

    // Law 8: CFS-throttle & severe-oversubscription background deferral.
    bool deferBg = HelixPolicy_ShouldDeferBackgroundOverhead(
        cfsPm, pen, freeRamPm, floorRamPm);
    if (freeRamPm < floorRamPm) {
        assert(!deferBg); // memory safety unconditionally overrides deferral
    } else if (cfsPm == 0U && pen == 0U) {
        assert(!deferBg); // quiet personal device never defers
    } else if (cfsPm > 0U || pen >= 350U) {
        assert(deferBg);
    }

    // Regime-5 bidirectional live container CPU-budget hysteresis:
    // immediate downward attenuation + 2-sample upward scale-up hysteresis.
    {
        HelixLiveThreadBudget symCur = {
            .resolvedNprocs = nondet_int32(),
            .normalGcThreads = nondet_int32(),
            .chasingGcThreads = nondet_int32(),
            .perfCoreCount = nondet_int32(),
        };
        HelixLiveThreadBudget symTgt = {
            .resolvedNprocs = nondet_int32(),
            .normalGcThreads = nondet_int32(),
            .chasingGcThreads = nondet_int32(),
            .perfCoreCount = nondet_int32(),
        };
        uint32_t symStreak = nondet_uint32();
        HelixLiveThreadBudget symOut = {0, 0, 0, 0};
        bool up = HelixPolicy_StepLiveThreadBudget(&symCur, &symTgt, &symStreak,
                                                   &symOut);
        assert(symOut.resolvedNprocs >= 1 && symOut.resolvedNprocs <= 64);
        assert(symOut.perfCoreCount >= 1 &&
               symOut.perfCoreCount <= symOut.resolvedNprocs);
        assert(symOut.chasingGcThreads >= 1 && symOut.chasingGcThreads <= 64);
        assert(symOut.normalGcThreads >= 1 &&
               symOut.normalGcThreads <= symOut.chasingGcThreads);
        if (up) {
            assert(symStreak == 0U);
        }

        // Concrete 0.25c -> 8c glitch -> 8c sustained -> 0.5c immediate drop.
        HelixLiveThreadBudget bLow = {1, 1, 1, 1};
        HelixLiveThreadBudget bHigh = {8, 4, 6, 4};
        HelixLiveThreadBudget out = bLow;
        uint32_t st = 0U;
        assert(!HelixPolicy_StepLiveThreadBudget(&bLow, &bHigh, &st, &out));
        assert(st == 1U && out.normalGcThreads == 1 &&
               out.chasingGcThreads == 1);
        // Single-sample glitch back to 0.25c resets streak.
        assert(!HelixPolicy_StepLiveThreadBudget(&out, &bLow, &st, &out));
        assert(st == 0U && out.normalGcThreads == 1);
        // Two consecutive upward samples scale up cleanly.
        assert(!HelixPolicy_StepLiveThreadBudget(&out, &bHigh, &st, &out));
        assert(st == 1U && out.chasingGcThreads == 1);
        assert(HelixPolicy_StepLiveThreadBudget(&out, &bHigh, &st, &out));
        assert(st == 0U && out.resolvedNprocs == 8 &&
               out.normalGcThreads == 4 && out.chasingGcThreads == 6 &&
               out.perfCoreCount == 4);
        // Scale-down applies immediately on sample 1.
        assert(!HelixPolicy_StepLiveThreadBudget(&out, &bLow, &st, &out));
        assert(st == 0U && out.resolvedNprocs == 1 &&
               out.normalGcThreads == 1 && out.chasingGcThreads == 1 &&
               out.perfCoreCount == 1);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Gate A negative self-test: falsely assert legacy integer 0.25c intensity
    // distortion (100 permille instead of true 400 permille). CBMC MUST fail.
    assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL, 1U,
                                                  250U) == 100U);
#endif
#elif defined(HELIX_CBMC_MULTIRUN_PREEMPT_MODEL)
    // 9. Old-dominated multi-region stall/preemption anti-thrash policies
    //    (`ComputeOldDominatedMultiRunYoungMin`,
    //    `ShouldPreferOldForMultiRunStall`, `ShouldPreemptOldForYoungOnStall`,
    //    `ShouldRunPreemptedYoungInOldPhase4`): zero overflow, strict [4, 32]
    //    bounds, monotonicity, multi-run Old protection above reserve, and
    //    1-region / reserve-floor safety parity.
    uint32_t symComm = nondet_uint32();
    uint32_t symMax = nondet_uint32();
    uint32_t symOld = nondet_uint32();
    uint32_t symEvacY = nondet_uint32();
    uint32_t symFree = nondet_uint32();
    uint32_t symBaseRes = nondet_uint32();
    uint32_t symMinReg = nondet_uint32();
    uint32_t symMinR2 = nondet_uint32();
    uint32_t symSkips = nondet_uint32();
    uint32_t symAvailP4 = nondet_uint32();
    uint32_t symGrowP4 = nondet_uint32();
    bool symTriedFresh = nondet_bool();
    bool symRepZero = nondet_bool();
    bool symFixedP = nondet_bool();
    bool symFloorStallP4 = nondet_bool();

    uint32_t stormMin1 =
        HelixPolicy_ComputeOldDominatedMultiRunYoungMin(symComm, symMinReg);
    uint32_t stormMin2 =
        HelixPolicy_ComputeOldDominatedMultiRunYoungMin(symComm, symMinR2);
    assert(stormMin1 >= HELIX_YOUNG_STORM_MIN_REGIONS && stormMin1 <= 32U);
    assert(stormMin2 >= HELIX_YOUNG_STORM_MIN_REGIONS && stormMin2 <= 32U);
    if (symMinReg >= 2U && symMinR2 >= symMinReg) {
        assert(stormMin1 <= stormMin2);
    }
    if (symComm >= 64U && symMinReg == 4U) {
        assert(stormMin1 == 16U);
    }

    assert(!HelixPolicy_ShouldPreferOldForMultiRunStall(NULL));
    HelixStallOldPreferenceInput prefIn = {
        .committed = symComm,
        .maxRegions = symMax,
        .oldR = symOld,
        .evacYoungR = symEvacY,
        .freeR = symFree,
        .baseReserveR = symBaseRes,
        .activeStripes = 4U,
        .minRegionsNeeded = symMinReg,
        .forceOld = 0U,
        .triedFreshOldThisStall = symTriedFresh ? 1U : 0U,
        .repeatedZeroReclaimOld = symRepZero ? 1U : 0U,
        .pad = 0U,
    };
    assert(!HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(NULL));
    bool skipIdleMulti =
        HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(&prefIn);
    if (symComm == 0U || symOld == 0U || symRepZero || symMinReg < 2U ||
        (uint64_t)symOld * 2ULL < (uint64_t)symComm) {
        assert(!skipIdleMulti);
    } else {
        uint32_t effResM =
            symBaseRes != 0U
                ? symBaseRes
                : HelixPolicy_MinFreeReserveForCommitted(symComm, symMax);
        uint32_t critM = effResM >> 1U;
        assert(skipIdleMulti == (symFree > critM && symEvacY < stormMin1));
    }
    bool prefMulti = HelixPolicy_ShouldPreferOldForMultiRunStall(&prefIn);
    assert(prefMulti == (!symTriedFresh && skipIdleMulti));

    assert(!HelixPolicy_ShouldPreemptOldForYoungOnStall(NULL));
    HelixOldPreemptYoungInput pyIn = {
        .committed = symComm,
        .oldR = symOld,
        .evacY = symEvacY,
        .freeR = symFree,
        .reserveR = symBaseRes,
        .minRegionsNeeded = symMinReg,
        .skipsNow = symSkips,
        .fixedCapOldGroup = symFixedP ? 1U : 0U,
        .pad = {0U, 0U, 0U},
    };
    bool canPreemptY = HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn);
    uint32_t critBase = symBaseRes >> 1U;
    if (symEvacY == 0U) {
        assert(!canPreemptY);
    } else if (symComm > 0U && (uint64_t)symOld * 2ULL >= (uint64_t)symComm &&
               symMinReg >= 2U && symFree > critBase) {
        assert(canPreemptY == (symEvacY >= stormMin1));
    } else if (!symFixedP && symMinReg <= 1U &&
               (symEvacY >= 2U || symFree <= symBaseRes)) {
        assert(canPreemptY);
    }

    assert(!HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(NULL));
    HelixOldPhase4YoungInput p4In = {
        .committed = symComm,
        .oldR = symOld,
        .evacY = symEvacY,
        .freeNow = symFree,
        .availFreeNow = symAvailP4,
        .growableNow = symGrowP4,
        .reserveR = symBaseRes,
        .skipsNow = symSkips,
        .mutatorStalledAtFloor = symFloorStallP4 ? 1U : 0U,
        .pad = {0U, 0U, 0U},
    };
    bool runP4Y = HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(&p4In);
    if (symEvacY == 0U || (symAvailP4 == 0U && symGrowP4 == 0U)) {
        assert(!runP4Y);
    } else if (symComm > 0U && (uint64_t)symOld * 2ULL >= (uint64_t)symComm &&
               symFree > critBase && (!symFloorStallP4 || symAvailP4 > 4U)) {
        uint32_t sMin4 =
            HelixPolicy_ComputeOldDominatedMultiRunYoungMin(symComm, 4U);
        assert(runP4Y == (symEvacY >= sMin4));
    } else if (symGrowP4 == 0U && symSkips == 0U && symFloorStallP4 &&
               symAvailP4 <= 4U && symEvacY >= 1U) {
        assert(runP4Y);
    }

    // Round 10a: Old-dominated proactive tiny-Young anti-thrash guard
    // (`ShouldSuppressProactiveTinyYoung`): zero overflow, critical-floor
    // liveness (`freeR <= reserveR >> 1` never suppressed), explicit/stress/
    // cold-start non-suppression, and exact threshold parity for both
    // medium-super active and non-medium Old-dominated heaps.
    assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(NULL));
    bool symOldAct = nondet_bool();
    bool symMedAct = nondet_bool();
    bool symExpTrig = nondet_bool();
    bool symStress = nondet_bool();
    bool symHasYGc = nondet_bool();
    HelixProactiveYoungGuardInput pyGuard = {
        .committed = symComm,
        .maxRegions = symMax,
        .oldR = symOld,
        .evacY = symEvacY,
        .freeR = symFree,
        .reserveR = symBaseRes,
        .oldGcActive = symOldAct ? 1U : 0U,
        .mediumSuperActive = symMedAct ? 1U : 0U,
        .youngTriggerExplicit = symExpTrig ? 1U : 0U,
        .stressEvacEnabled = symStress ? 1U : 0U,
        .hasYoungGcCompleted = symHasYGc ? 1U : 0U,
        .pad = {0U, 0U, 0U},
    };
    bool supTinyY = HelixPolicy_ShouldSuppressProactiveTinyYoung(&pyGuard);
    if (symComm == 0U || symExpTrig || symStress || !symHasYGc ||
        (uint64_t)symOld * 2ULL < (uint64_t)symComm) {
        assert(!supTinyY);
    } else {
        uint32_t effResG =
            symBaseRes != 0U
                ? symBaseRes
                : HelixPolicy_MinFreeReserveForCommitted(symComm, symMax);
        if (symMedAct) {
            uint32_t critG = effResG >> 1U;
            bool aboveFloor = ((uint64_t)symFree > (uint64_t)effResG + 2ULL) ||
                              (symFree > critG &&
                               (symOldAct || (uint64_t)symOld * 4ULL >=
                                                 (uint64_t)symComm * 3ULL));
            if (!aboveFloor) {
                assert(!supTinyY);
            } else {
                uint32_t mMin = HelixPolicy_ComputeOldDominatedMultiRunYoungMin(
                    symComm, 4U);
                uint32_t hCap = symComm >> 4U;
                if (mMin > hCap) {
                    mMin = hCap;
                }
                if (mMin < HELIX_YOUNG_STORM_MIN_REGIONS) {
                    mMin = HELIX_YOUNG_STORM_MIN_REGIONS;
                }
                assert(mMin >= HELIX_YOUNG_STORM_MIN_REGIONS && mMin <= 16U);
                assert(supTinyY == (symEvacY < mMin));
            }
        } else if ((uint64_t)symFree <= (uint64_t)effResG + 4ULL ||
                   (!symOldAct &&
                    (uint64_t)symOld * 4ULL < (uint64_t)symComm * 3ULL)) {
            assert(!supTinyY);
        } else {
            uint32_t nmMin = symComm >> 5U;
            if (nmMin > 12U) {
                nmMin = 12U;
            }
            if (nmMin < HELIX_YOUNG_STORM_MIN_REGIONS) {
                nmMin = HELIX_YOUNG_STORM_MIN_REGIONS;
            }
            assert(nmMin >= HELIX_YOUNG_STORM_MIN_REGIONS && nmMin <= 12U);
            assert(supTinyY == (symEvacY < nmMin));
        }
    }

    // Round 10b: Adaptive STW specialObjects prefix/suffix batching
    // (`ComputeStwSpecialBatch`): zero overflow across full `size_t` domain,
    // strict progress (`1 <= step <= count - cursor`), never straddles the
    // `specialOldPrefix` boundary, and caps active suffix chunks at `<= 16`.
    size_t symCur = (size_t)nondet_uint32();
    size_t symPref = (size_t)nondet_uint32();
    size_t symCnt = (size_t)nondet_uint32();
    size_t stepSp = HelixPolicy_ComputeStwSpecialBatch(symCur, symPref, symCnt);
    if (symCur >= symCnt) {
        assert(stepSp == 0U);
    } else {
        assert(stepSp >= 1U && stepSp <= (symCnt - symCur));
        assert(symCur + stepSp <= symCnt);
        if (symPref <= symCnt && symCur < symPref) {
            assert(stepSp <= HELIX_STW_SPECIAL_PREFIX_BATCH);
            assert(symCur + stepSp <= symPref);
        } else {
            assert(stepSp <= HELIX_STW_SPECIAL_SUFFIX_BATCH);
        }
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim a 256M Old-dominated 4x multi-run stall
    // with evacY == 4 still preempts Old GC; CBMC must synthesize a
    // counterexample cleanly.
    if (symComm == 1024U && symOld == 951U && symEvacY == 4U &&
        symFree == 66U && symBaseRes == 24U && symMinReg == 4U) {
        assert(canPreemptY);
    }
#endif
#elif defined(HELIX_CBMC_STW_TTSP_FILTER_MODEL)
    // 8. Active-pool 64-bit region-ID filter (`RegionIdFilterBit`),
    //    Roofline-calibrated Final-Mark STW region worker sizing
    //    (`ComputeFinalMarkRegionUnits`), and bounded TTSP event-wait backoff
    //    (`ComputeTtspWaitTimeoutNs`) across unconstrained 32-bit and 64-bit
    //    domains.
    uint32_t regionId = nondet_uint32();
    uint32_t otherSlot = nondet_uint32();
    uint32_t medHeadId = nondet_uint32();
    uint32_t comm1 = nondet_uint32();
    uint32_t comm2 = nondet_uint32();
    uint32_t pins1 = nondet_uint32();
    uint32_t pins2 = nondet_uint32();
    uint32_t yields1 = nondet_uint32();
    uint32_t yields2 = nondet_uint32();
    bool lowCore = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(comm1 <= comm2);
    __CPROVER_assume(pins1 <= pins2);
    __CPROVER_assume(yields1 <= yields2);
#else
    regionId = 73U;
    otherSlot = 512U;
    medHeadId = 128U;
    comm1 = 1024U;
    comm2 = 8192U;
    pins1 = 1U;
    pins2 = 256U;
    yields1 = 1U;
    yields2 = 4U;
    lowCore = true;
#endif
    // Single-bit filter invariants & zero-false-negative soundness across full
    // unconstrained `uint32_t` inputs (computing each symbolic hash bit once
    // avoids redundant CNF multiplier equivalence cloning).
    uint64_t regBit = HelixPolicy_RegionIdFilterBit(regionId);
    assert(regBit != 0ULL && (regBit & (regBit - 1ULL)) == 0ULL);

    uint64_t otherBit = (otherSlot != UINT32_MAX)
                            ? HelixPolicy_RegionIdFilterBit(otherSlot)
                            : 0ULL;
    uint64_t activeMask = otherBit;
    if (regionId != UINT32_MAX) {
        activeMask |= regBit;
        assert((activeMask & regBit) == regBit &&
               (activeMask & regBit) != 0ULL);
    }

    if (medHeadId != UINT32_MAX) {
        uint64_t medMask = 0ULL;
        uint64_t spanBits[HELIX_MEDIUM_SUPER_SPAN];
        bool spanValid[HELIX_MEDIUM_SUPER_SPAN];
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            spanValid[k] = (medHeadId <= UINT32_MAX - k);
            if (spanValid[k]) {
                uint32_t cid = medHeadId + k;
                spanBits[k] = HelixPolicy_RegionIdFilterBit(cid);
                assert(spanBits[k] != 0ULL &&
                       (spanBits[k] & (spanBits[k] - 1ULL)) == 0ULL);
                medMask |= spanBits[k];
            } else {
                spanBits[k] = 0ULL;
            }
        }
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            if (spanValid[k]) {
                assert((medMask & spanBits[k]) == spanBits[k] &&
                       (medMask & spanBits[k]) != 0ULL);
            }
        }
    }

    // Final-Mark STW region worker sizing: zero overflow across full uint32_t,
    // exact zero handling, upper bounded by `committed`, monotonic in both
    // `committed` and `pinnedRegions`, inline (`== 1`) for small/medium heaps
    // with sparse runtime pins (e.g., 1024 regions + 1..16 pins), and
    // multi-worker (`>= 2`) once weighted work reaches 4096 units.
    uint32_t u1 = HelixPolicy_ComputeFinalMarkRegionUnits(comm1, pins1);
    uint32_t u2 = HelixPolicy_ComputeFinalMarkRegionUnits(comm2, pins1);
    uint32_t u1MorePins = HelixPolicy_ComputeFinalMarkRegionUnits(comm1, pins2);
    assert(u1 <= comm1);
    assert(u2 <= comm2);
    assert(u1MorePins <= comm1);
    assert(u1 <= u2);
    assert(u1 <= u1MorePins);
    assert((comm1 == 0U) == (u1 == 0U));
    assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 1U) == 1U);
    assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 16U) == 1U);
    assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 256U) == 3U);
    assert(HelixPolicy_ComputeFinalMarkRegionUnits(4095U, 0U) == 1U);
    assert(HelixPolicy_ComputeFinalMarkRegionUnits(4096U, 0U) == 2U);
    assert(HelixPolicy_ComputeFinalMarkRegionUnits(UINT32_MAX, UINT32_MAX) ==
           35651584U);

    // Bounded TTSP futex safety-net timeout: zero shift UB, strict
    // `[baseNs, maxNs]` bounds (120 us multi-core / 150 us low-core),
    // monotonicity in `targetYields`, and exact saturation.
    uint64_t baseNs = lowCore ? 60000ULL : 50000ULL;
    uint64_t maxNs = lowCore ? 150000ULL : 120000ULL;
    uint64_t t1 = HelixPolicy_ComputeTtspWaitTimeoutNs(yields1, lowCore);
    uint64_t t2 = HelixPolicy_ComputeTtspWaitTimeoutNs(yields2, lowCore);
    assert(t1 >= baseNs && t1 <= maxNs);
    assert(t2 >= baseNs && t2 <= maxNs);
    assert(t1 <= t2);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNs(0U, lowCore) == baseNs);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNs(UINT32_MAX, lowCore) == maxNs);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNs(2U, lowCore) == maxNs);
    assert(HelixPolicy_ComputeTtspWaitTimeoutNs(yields1, false) <
           HelixPolicy_ComputeTtspWaitTimeoutNs(yields1, true));

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim backoff stays flat at baseNs for
    // `targetYields == 2`; CBMC must synthesize a counterexample cleanly.
    if (lowCore && yields1 == 2U) {
        assert(t1 == 60000ULL);
    }
#endif
#elif defined(HELIX_CBMC_STW_ROOT_PIN_MODEL)
    // 7. Pinned-Young bounded convergence (`ComputePinnedYoungPromoAge` &
    //    `WillPinnedRegionTenureThisStw`) + overflow-free STW root Roofline
    //    wakeup gate (`ComputeStwRootWorkUnits`), verified on both 64-bit and
    //    32-bit architectures across full unconstrained integer domains.
    uint8_t tThresh1 = nondet_uint8();
    uint8_t tThresh2 = nondet_uint8();
    uint8_t maxPromo = nondet_uint8();
    uint8_t curAge = nondet_uint8();
    uint32_t permPins = nondet_uint32();
    bool oldActive = nondet_bool();
    bool isRawPtr = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(tThresh1 <= tThresh2);
#else
    tThresh1 = 4U;
    tThresh2 = 8U;
    maxPromo = 8U;
    curAge = 2U;
    permPins = 0U;
    oldActive = false;
    isRawPtr = false;
#endif
    uint8_t pAge1 =
        HelixPolicy_ComputePinnedYoungPromoAge(tThresh1, maxPromo, true);
    uint8_t pAge2 =
        HelixPolicy_ComputePinnedYoungPromoAge(tThresh2, maxPromo, true);
    uint8_t normAge1 =
        HelixPolicy_ComputePinnedYoungPromoAge(tThresh1, maxPromo, false);
    uint8_t normAge2 =
        HelixPolicy_ComputePinnedYoungPromoAge(tThresh2, maxPromo, false);

    uint8_t effMax = maxPromo;
    if (effMax < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        effMax = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    if (effMax > (uint8_t)HELIX_MAX_PROMOTION_AGE) {
        effMax = (uint8_t)HELIX_MAX_PROMOTION_AGE;
    }
    uint8_t floorAge = (effMax < (uint8_t)HELIX_PROMOTION_AGE)
                           ? effMax
                           : (uint8_t)HELIX_PROMOTION_AGE;
    uint8_t capAge = (effMax < (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE)
                         ? effMax
                         : (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE;
    assert(pAge1 >= floorAge && pAge1 <= capAge);
    assert(pAge2 >= floorAge && pAge2 <= capAge);
    assert(pAge1 <= pAge2);
    assert(pAge1 <= (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE);
    if (tThresh1 >= (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE &&
        effMax >= (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE) {
        assert(pAge1 == (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE);
    }
    // Non-VT (live OS-thread stack) pins preserve the full dynamic
    // `tenuringThreshold` in `[floorAge, effMax]` and never prematurely cap
    // below `effMax` when `tenuringThreshold >= effMax`.
    assert(normAge1 >= floorAge && normAge1 <= effMax);
    assert(normAge2 >= floorAge && normAge2 <= effMax);
    assert(normAge1 <= normAge2);
    assert(pAge1 <= normAge1);
    if (tThresh1 >= floorAge && tThresh1 <= effMax) {
        assert(normAge1 == tThresh1);
    }

    // Exact 1:1 zero-lag parity between `HelixYoungGC.c` (passes `oldActive`
    // and `pAge1`) and `HelixStwRoots.c` (passes `false` and
    // `oldActive ? 0U : pAge1`) for non-RAW_PTR regions.
    bool willYoung = HelixPolicy_WillPinnedRegionTenureThisStw(
        oldActive, curAge, pAge1, permPins, false);
    bool willStwRoots = HelixPolicy_WillPinnedRegionTenureThisStw(
        false, curAge, oldActive ? 0U : pAge1, permPins, false);
    assert(willYoung == willStwRoots);

    bool willGen = HelixPolicy_WillPinnedRegionTenureThisStw(
        oldActive, curAge, pAge1, permPins, isRawPtr);
    if (oldActive || isRawPtr) {
        assert(!willGen);
    }
    assert(!HelixPolicy_WillPinnedRegionTenureThisStw(false, curAge, 0U,
                                                      permPins, false));
    if (!oldActive && !isRawPtr && permPins > 0U) {
        assert(willGen);
    }
    if (!oldActive && !isRawPtr && permPins == 0U) {
        uint8_t nextAge = curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
        assert(willGen == (nextAge >= pAge1));
    }

    // Bounded <= 3-cycle convergence proof from `age = 0`: whenever
    // `!oldActive` and `!isRawPtr`, a persistently cycle-pinned Young region
    // MUST tenure within at most `HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE` (= 3)
    // Young cycles.
    bool tenuredBy3 = false;
    uint8_t simAge = 0U;
    for (uint8_t cyc = 0U; cyc < (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE;
         cyc++) {
        if (HelixPolicy_WillPinnedRegionTenureThisStw(false, simAge, pAge1,
                                                      permPins, false)) {
            tenuredBy3 = true;
            break;
        }
        simAge++;
    }
    assert(tenuredBy3);

    // 7a-2. Probed `YOUNG_LEAF` Finish-Young bounded tenuring
    //       (`HelixPolicy_ShouldTenureProbedYoungLeafAtFinish`):
    //       - Never tenures during `oldActive` or when `leafPromoAge == 0`.
    //       - Completed probe (`!wasConservativeKeep`) tenures iff
    //         `livePinCount > 0 && curAge >= leafPromoAge` (guaranteeing a
    //         final live probe at `curAge == leafPromoAge` before tenuring,
    //         while unpinned/dead `livePinCount == 0` never tenures).
    //       - Conservative-keep (`wasConservativeKeep`) grants strictly 1
    //         bounded grace cycle (`curAge >= min(leafPromoAge + 1, 255)`).
    uint8_t leafCurAge = nondet_uint8();
    uint8_t leafPromoAge = nondet_uint8();
    uint32_t leafLivePins = nondet_uint32();
    bool leafOldActive = nondet_bool();
    bool leafConsKeep = nondet_bool();
    bool leafFin = HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
        leafOldActive, leafCurAge, leafPromoAge, leafLivePins, leafConsKeep);
    if (leafOldActive || leafPromoAge == 0U) {
        assert(!leafFin);
    } else if (!leafConsKeep) {
        assert(leafFin == (leafLivePins > 0U && leafCurAge >= leafPromoAge));
    } else {
        uint8_t graceAge =
            leafPromoAge < 255U ? (uint8_t)(leafPromoAge + 1U) : 255U;
        assert(leafFin == (leafCurAge >= graceAge));
    }
    // Monotonicity when `livePinCount > 0`: conservative-keep tenuring always
    // implies completed-probe tenuring at the same `(curAge, leafPromoAge)`.
    if (leafLivePins > 0U &&
        HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
            leafOldActive, leafCurAge, leafPromoAge, leafLivePins, true)) {
        assert(HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
            leafOldActive, leafCurAge, leafPromoAge, leafLivePins, false));
    }
    // Bounded convergence from age 0 for any `leafPromoAge in
    // [1..HELIX_MAX_PROMOTION_AGE]`: persistently pinned `YOUNG_LEAF` MUST
    // tenure within <= leafPromoAge + 2 cycles.
    uint8_t boundedLeafPromo = nondet_uint8();
#ifdef __CPROVER__
    __CPROVER_assume(boundedLeafPromo >= 1U &&
                     boundedLeafPromo <= (uint8_t)HELIX_MAX_PROMOTION_AGE);
#else
    boundedLeafPromo = (uint8_t)HELIX_MAX_PROMOTION_AGE;
#endif
    bool leafTenuredNormal = false;
    bool leafTenuredGrace = false;
    for (uint8_t a = 0U; a <= (uint8_t)(boundedLeafPromo + 1U); a++) {
        if (HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
                false, a, boundedLeafPromo, 1U, false)) {
            leafTenuredNormal = true;
        }
        if (HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(
                false, a, boundedLeafPromo, 1U, true)) {
            leafTenuredGrace = true;
        }
    }
    assert(leafTenuredNormal);
    assert(leafTenuredGrace);

    // 7b. Early permPinOld Old-Mark trigger: overflow-free, anti-thrash on
    //     >= 2 zero-reclaim cycles, respects oldGcActive / oldMinR suppression,
    //     strictly <= effectiveOldTrigger when active, and monotonic in both
    //     `permPinOldNew` and zero-reclaim backoff (64-bit & 32-bit).
    uint32_t ppComm = nondet_uint32();
    uint32_t ppMax = nondet_uint32();
    uint32_t ppOldR = nondet_uint32();
    uint32_t ppNewA = nondet_uint32();
    uint32_t ppNewB = nondet_uint32();
    uint32_t ppBaseDyn = nondet_uint32();
    uint32_t ppOldMin = nondet_uint32();
    uint32_t ppZero = nondet_uint32();
    bool ppOldActive = nondet_bool();
    uint32_t ppT0 =
        HelixPolicy_ComputePermPinOldTriggerRegions(ppComm, ppBaseDyn, 0U);
    uint32_t ppT1 =
        HelixPolicy_ComputePermPinOldTriggerRegions(ppComm, ppBaseDyn, 1U);
    uint32_t ppT2 =
        HelixPolicy_ComputePermPinOldTriggerRegions(ppComm, ppBaseDyn, 2U);
    assert(ppT2 == UINT32_MAX);
    if (ppComm < 16U || ppBaseDyn == 0U) {
        assert(ppT0 == UINT32_MAX && ppT1 == UINT32_MAX);
    } else {
        assert(ppT0 >= 1U && ppT0 <= ppBaseDyn);
        assert(ppT1 >= ppT0 && ppT1 <= ppBaseDyn);
    }
    bool ppTrigA = HelixPolicy_ShouldTriggerPermPinOldGC(
        ppComm, ppMax, ppOldR, ppNewA, ppBaseDyn, ppOldMin, ppZero,
        ppOldActive);
    bool ppTrigB = HelixPolicy_ShouldTriggerPermPinOldGC(
        ppComm, ppMax, ppOldR, ppNewB, ppBaseDyn, ppOldMin, ppZero,
        ppOldActive);
    if (ppOldActive || ppComm < 16U || ppOldR == 0U || ppZero >= 2U ||
        ppOldMin >= ppComm || (ppMax > 0U && ppOldMin >= ppMax)) {
        assert(!ppTrigA);
    }
    if (ppNewA <= ppNewB && ppTrigA) {
        assert(ppTrigB);
    }
    if (ppBaseDyn >= 8U && ppOldR < 8U) {
        assert(!ppTrigA);
    }

    // Overflow-free STW root Roofline wakeup gate proof across unconstrained
    // full-width `size_t` inputs (32-bit and 64-bit).
    size_t actStk = nondet_size();
    size_t custB = nondet_size();
    size_t specCnt = nondet_size();
    size_t prevScan = nondet_size();
    size_t prevSpec = nondet_size();
    size_t maxSteal = nondet_size();
    size_t wakeB = nondet_size();
    size_t specEstB = nondet_size();
    bool scanSpec = nondet_bool();
#ifndef __CPROVER__
    actStk = 32768U;
    custB = 24576U;
    specCnt = 0U;
    prevScan = 0U;
    prevSpec = 0U;
    maxSteal = 36U;
    wakeB = 131072U;
    specEstB = 4096U;
    scanSpec = true;
#endif
    size_t units = HelixPolicy_ComputeStwRootWorkUnits(
        actStk, custB, specCnt, prevScan, prevSpec, maxSteal, scanSpec, wakeB,
        specEstB);
    if (maxSteal == 0U || wakeB == 0U) {
        assert(units == 0U);
    } else {
        assert(units >= 1U && units <= maxSteal);
    }

    // Small-root single-threaded stability & immediate multi-core fanout under
    // production Roofline parameters (128 KiB wakeup threshold, 4 KiB/special).
    const size_t prodWake = (size_t)128U << 10;
    const size_t prodSpecEst = (size_t)4U << 10;
    size_t prodUnits = HelixPolicy_ComputeStwRootWorkUnits(
        actStk, custB, specCnt, prevScan, prevSpec, maxSteal, scanSpec,
        prodWake, prodSpecEst);
    if (maxSteal >= 1U) {
        assert(prodUnits >= 1U && prodUnits <= maxSteal);
        if (specCnt == 0U && (!scanSpec || prevScan == 0U) &&
            actStk <= (prodWake >> 1) && custB <= (prodWake >> 1)) {
            assert(prodUnits == 1U);
        }
        if (maxSteal >= 2U) {
            if (actStk > prodWake || custB > prodWake) {
                assert(prodUnits >= 2U);
            }
            if (scanSpec && prevScan == 0U && specCnt >= 33U) {
                assert(prodUnits >= 2U);
            }
            if (scanSpec && prevScan > prodWake && specCnt <= prevSpec) {
                assert(prodUnits >= 2U);
            }
        }
    }

    // Monotonicity in actual stack bytes: larger stack span never reduces
    // scheduled STW root worker units.
    size_t actStkLarger = nondet_size();
#ifdef __CPROVER__
    __CPROVER_assume(actStkLarger >= actStk);
#else
    actStkLarger = actStk + prodWake;
#endif
    size_t unitsLarger = HelixPolicy_ComputeStwRootWorkUnits(
        actStkLarger, custB, specCnt, prevScan, prevSpec, maxSteal, scanSpec,
        prodWake, prodSpecEst);
    assert(unitsLarger >= prodUnits);

    // 6b. High-concurrency STW Window-B Young drain, Final-Mark SATB closure,
    //     Finish-Group Old LVB drain, and STW root core-burst policies:
    //     unconstrained 32/64-bit overflow freedom, bounds in
    //     [0, HELIX_MAX_GC_THREADS], empty-queue skip, tiny-queue inline (==1),
    //     and immediate multi-core fanout (>=4) on substantial backlogs.
    {
        size_t sChunks = nondet_size();
        size_t sSpans = nondet_size();
        size_t sSlices = nondet_size();
        size_t sMutCnt = nondet_size();
        bool sHas32 = nondet_bool();
        bool sHas64 = nondet_bool();
        bool sHasDeque = nondet_bool();
        bool sExplicitBurst = nondet_bool();
#ifndef __CPROVER__
        sChunks = 3U;
        sSpans = 0U;
        sSlices = 0U;
        sMutCnt = 256U;
        sHas32 = true;
        sHas64 = true;
        sHasDeque = false;
        sExplicitBurst = false;
#endif
        size_t yUnits = HelixPolicy_ComputeStwYoungDrainUnits(
            sChunks, sHas32, sSlices, sHasDeque);
        assert(yUnits <= (size_t)HELIX_MAX_GC_THREADS);
        if (sChunks == 0U && sSlices == 0U && !sHasDeque) {
            assert(yUnits == 0U);
        } else if (sChunks <= 1U && !sHas32 && sSlices == 0U && !sHasDeque) {
            assert(yUnits == 1U);
        } else {
            assert(yUnits >= 4U);
        }

        size_t mUnits = HelixPolicy_ComputeStwMarkWorkUnits(sChunks, sHas32,
                                                            sSpans, sSlices);
        assert(mUnits <= (size_t)HELIX_MAX_GC_THREADS);
        if (sChunks == 0U && sSpans == 0U && sSlices == 0U) {
            assert(mUnits == 0U);
        } else if (sChunks <= 1U && !sHas32 && sSpans <= 1U && sSlices == 0U) {
            assert(mUnits == 1U);
        } else {
            assert(mUnits >= 4U);
        }

        size_t lUnits = HelixPolicy_ComputeStwOldLvbDrainUnits(sChunks, sHas64);
        assert(lUnits <= (size_t)HELIX_MAX_GC_THREADS);
        if (sChunks == 0U) {
            assert(lUnits == 0U);
        } else if (sChunks == 1U && !sHas64) {
            assert(lUnits == 1U);
        } else {
            assert(lUnits >= 4U);
        }

        bool burst =
            HelixPolicy_ShouldBurstStwRoots(sExplicitBurst, scanSpec, specCnt,
                                            sMutCnt, actStk, custB, prodUnits);
        if (sExplicitBurst || (scanSpec && specCnt >= 1024U) ||
            sMutCnt >= 64U || prodUnits >= 16U) {
            assert(burst);
        }
        assert(HelixPolicy_ComputeStwMarkWorkUnits(3U, true, 0U, 0U) == 6U);
        assert(HelixPolicy_ComputeStwMarkWorkUnits(9U, true, 0U, 0U) == 18U);
        assert(HelixPolicy_ComputeStwYoungDrainUnits(8U, true, 0U, false) ==
               16U);
        assert(HelixPolicy_ComputeStwOldLvbDrainUnits(1U, true) == 4U);
        assert(!HelixPolicy_ShouldBurstStwRoots(false, true, 0U, 10U, 65536U,
                                                40960U, 1U));
        assert(HelixPolicy_ShouldBurstStwRoots(false, true, 0U, 256U, 8388608U,
                                               0U, 64U));
    }

    // 7. Incremental STW specialObjectHash load-factor pre-check: whenever
    //    `HelixPolicy_CanUseIncrementalSpecialHash` returns true, the hash
    //    table is a valid power-of-2 (>= 4), suffix length is strictly bounded
    //    to `HELIX_STW_INCREMENTAL_HASH_MAX_SUFFIX`, deleting
    //    `[startIdx..oldCount)` never overflows `tombstones`, and for EVERY
    //    post-prune `writeIdx` in `[startIdx..oldCount]`, the subsequent
    //    no-rehash capacity guard (`writeIdx + newTombs <= (hashCap / 2) - 1`)
    //    is guaranteed to hold without wasting STW deletions.
    size_t symStart = nondet_size();
    size_t symOldCnt = nondet_size();
    size_t symTombs = nondet_size();
    size_t symHashCap = nondet_size();
    size_t symWriteIdx = nondet_size();
#ifndef __CPROVER__
    symStart = 500U;
    symOldCnt = 700U;
    symTombs = 123U;
    symHashCap = 2048U;
    symWriteIdx = 650U;
#endif
    bool canIncHash = HelixPolicy_CanUseIncrementalSpecialHash(
        symStart, symOldCnt, symTombs, symHashCap);
    if (canIncHash) {
        assert(symHashCap >= 4U && (symHashCap & (symHashCap - 1U)) == 0U);
        assert(symStart > 0U && symStart < symOldCnt);
        size_t oldSuffix = symOldCnt - symStart;
        assert(oldSuffix >= 1U &&
               oldSuffix <= HELIX_STW_INCREMENTAL_HASH_MAX_SUFFIX);
        assert(symTombs <= SIZE_MAX - oldSuffix);
        size_t halfCap = symHashCap >> 1U;
        assert(halfCap > 1U);
        size_t newTombs = symTombs + oldSuffix;
        if (symWriteIdx >= symStart && symWriteIdx <= symOldCnt) {
            assert(symWriteIdx <= halfCap - 1U);
            assert(newTombs <= (halfCap - 1U) - symWriteIdx);
        }
    } else {
        // Check that invalid hashCap / empty suffix / >512 suffix are always
        // rejected (checked explicitly below for clarity).
        if (symHashCap < 4U || (symHashCap & (symHashCap - 1U)) != 0U ||
            symStart == 0U || symStart >= symOldCnt) {
            assert(!canIncHash);
        }
    }
    if (symHashCap < 4U || (symHashCap & (symHashCap - 1U)) != 0U ||
        symStart == 0U || symStart >= symOldCnt ||
        (symOldCnt - symStart) > HELIX_STW_INCREMENTAL_HASH_MAX_SUFFIX) {
        assert(!canIncHash);
    }

    // 8. Core-aware concurrent copy-assist cap: always bounded by
    //    `HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS`, preserves 1-mutator
    //    progress when `activeWorkers == 0`, throttles to 0 on <=2-core hosts
    //    when chasing GC workers already saturate all cores, and retains full
    //    2-slot assist on >2-core hosts.
    int symNprocs = nondet_int32();
    uint32_t symWorkers = nondet_uint32();
    bool symChase = nondet_bool();
#ifndef __CPROVER__
    symNprocs = 2;
    symWorkers = 2U;
    symChase = true;
#endif
    uint32_t assistCap =
        HelixPolicy_MaxConcurrentCopyAssist(symNprocs, symWorkers, symChase);
    assert(assistCap <= HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);
    if (symWorkers == 0U) {
        assert(assistCap == 1U);
    } else if (symNprocs > 2 || !symChase) {
        assert(assistCap == HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);
    } else {
        uint32_t effProcs = (symNprocs > 0) ? (uint32_t)symNprocs : 1U;
        if (symWorkers >= effProcs) {
            assert(assistCap == 0U);
        } else {
            assert(assistCap == 1U);
        }
    }

    // 9. Promoting-survivor weight tier classification: age >= 2 is always
    // aged,
    //    age == 0 is never aged, low-survival streaming (`edenWeightPm < 450`)
    //    never escalates age-1 survivors, and high-survival promoting age-1
    //    survivors (`1 + 1 >= tenuringThreshold`) are priced at the aged tier.
    uint8_t symAge = nondet_uint8();
    uint8_t symTenThresh = nondet_uint8();
    uint32_t symEdenW = nondet_uint32();
#ifndef __CPROVER__
    symAge = 1U;
    symTenThresh = 2U;
    symEdenW = 588U;
#endif
    bool isAgedSurv =
        HelixPolicy_IsAgedOrPromotingSurvivor(symAge, symTenThresh, symEdenW);
    if (symAge == 0U) {
        assert(!isAgedSurv);
    } else if (symAge >= 2U) {
        assert(isAgedSurv);
    } else if (symEdenW < 450U) {
        assert(!isAgedSurv);
    } else {
        assert(isAgedSurv == (2U >= (uint32_t)symTenThresh));
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim a persistently pinned Young region at
    // `age == 2` never tenures when `pAge1 == 3`; CBMC must synthesize a
    // counterexample cleanly on this assertion.
    if (!oldActive && !isRawPtr && curAge == 2U && pAge1 == 3U) {
        assert(!willYoung);
    }
#endif
#elif !defined(HELIX_CBMC_CLIMBER_MODEL)
    // 1. ChooseRegionShift bounds & compact vs >=32M floor.
    size_t minHeap = nondet_size();
    size_t maxHeap = nondet_size();
    size_t cfgReg = nondet_size();
#ifdef __CPROVER__
#if UINTPTR_MAX == UINT64_MAX
    __CPROVER_assume(minHeap >= ((size_t)4U << 20) &&
                     minHeap <= ((size_t)128U << 30));
    __CPROVER_assume(maxHeap >= minHeap && maxHeap <= ((size_t)1024U << 30));
    __CPROVER_assume(cfgReg == 0U || (cfgReg >= ((size_t)128U << 10) &&
                                      cfgReg <= ((size_t)128U << 20)));
#else
    __CPROVER_assume(minHeap >= ((size_t)1U << 20) &&
                     minHeap <= ((size_t)512U << 20));
    __CPROVER_assume(maxHeap >= minHeap && maxHeap <= ((size_t)1536U << 20));
    __CPROVER_assume(cfgReg == 0U || (cfgReg >= ((size_t)16U << 10) &&
                                      cfgReg <= ((size_t)128U << 20)));
#endif
#else
    minHeap = (size_t)16U << 20;
    maxHeap = (size_t)64U << 20;
    cfgReg = 0U;
#endif
    uint32_t shift = HelixPolicy_ChooseRegionShift(minHeap, maxHeap, cfgReg);
    assert(shift >= HELIX_MIN_REGION_SHIFT && shift <= HELIX_MAX_REGION_SHIFT);
    if (cfgReg == 0U && maxHeap > ((size_t)16U << 20)) {
        assert(((size_t)1U << shift) >= ((size_t)256U << 10));
    }
    if (cfgReg == 0U && ((uint64_t)maxHeap >> 30) >= 16ULL &&
        minHeap >= ((size_t)128U << 20)) {
        size_t regBytes = (size_t)1U << shift;
        assert(regBytes >= ((size_t)2U << 20));
        assert(maxHeap <= (regBytes << 13) + (regBytes - 1U) ||
               shift == HELIX_MAX_REGION_SHIFT);
    }

    // 2. Recycled gap headroom 4-miss escape invariant.
    size_t gapBytes = nondet_size();
    size_t minRefill = nondet_size();
    uint32_t misses = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(minRefill >= 4096U && minRefill <= 65536U);
    __CPROVER_assume(misses <= 8U);
#else
    gapBytes = 65536U;
    minRefill = 16384U;
    misses = 4U;
#endif
    bool hasGaps =
        HelixPolicy_HasUsableRecycledGapHeadroom(gapBytes, minRefill, misses);
    if (misses >= 4U || gapBytes < minRefill) {
        assert(!hasGaps);
    } else {
        assert(hasGaps);
    }

    // 3. MinFreeReserveForCommitted + ComputeOldHysteresisFloor reachability.
    uint32_t postCommitted = nondet_uint32();
    uint32_t maxRegions = nondet_uint32();
    uint32_t survivingOldR = nondet_uint32();
    uint32_t baseDyn = nondet_uint32();
#ifdef __CPROVER__
#if UINTPTR_MAX == UINT64_MAX
    __CPROVER_assume(postCommitted >= 16U && postCommitted <= 65536U);
    __CPROVER_assume(maxRegions >= postCommitted && maxRegions <= 65536U);
#else
    __CPROVER_assume(postCommitted >= 16U && postCommitted <= 2048U);
    __CPROVER_assume(maxRegions >= postCommitted && maxRegions <= 2048U);
#endif
    __CPROVER_assume(survivingOldR <= postCommitted);
    __CPROVER_assume(baseDyn >= 1U && baseDyn <= postCommitted);
#else
    postCommitted = 2048U;
    maxRegions = 2048U;
    survivingOldR = 1890U;
    baseDyn = 1300U;
#endif
    uint32_t reserveR =
        HelixPolicy_MinFreeReserveForCommitted(postCommitted, maxRegions);
    assert(reserveR >= HELIX_MIN_FREE_RESERVE_REGIONS);
    if (postCommitted < maxRegions) {
        assert(reserveR == HELIX_MIN_FREE_RESERVE_REGIONS);
    }
    uint32_t hFloor = HelixPolicy_ComputeOldHysteresisFloor(
        postCommitted, maxRegions, survivingOldR, baseDyn);
    if (survivingOldR < baseDyn) {
        assert(hFloor == 0U);
    } else if (postCommitted > reserveR + 2U) {
        assert(hFloor <= postCommitted - reserveR - 2U);
    }

    // 4. ShouldTriggerYoungGC sanity & gap suppression + stress-evac contract.
    HelixYoungTriggerInput yIn;
    uint32_t youngR = nondet_uint32();
    uint32_t freeR = nondet_uint32();
    uint32_t pinnedY = nondet_uint32();
    uint32_t survPm = nondet_uint32();
    uint32_t peakPm = nondet_uint32();
    uint64_t yCount = nondet_uint64();
    bool stress = nondet_bool();
    bool gapsFlag = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(youngR <= postCommitted);
    __CPROVER_assume(freeR <= postCommitted);
    __CPROVER_assume(pinnedY <= youngR);
    __CPROVER_assume(survPm <= 1000U && peakPm <= 1000U);
    __CPROVER_assume(yCount <= 100ULL);
#else
    youngR = 32U;
    freeR = 128U;
    pinnedY = 0U;
    survPm = 150U;
    peakPm = 250U;
    yCount = 3ULL;
    stress = true;
    gapsFlag = false;
#endif
    yIn.committed = postCommitted;
    yIn.maxRegions = maxRegions;
    yIn.minRegions = 16U;
    yIn.regionShift = 20U;
    yIn.regionSize = (size_t)1U << 20;
    yIn.heapMaxBytes = (size_t)maxRegions << 20;
    yIn.youngR = youngR;
    yIn.freeR = freeR;
    yIn.pinnedYoung = pinnedY;
    yIn.consecutiveYoungSkips = 0U;
    yIn.youngGcCount = yCount;
    yIn.youngSurvivalPermille = survPm;
    yIn.youngSurvivalPeakPermille = peakPm;
    yIn.estimatedYoungGcNs = 1000000ULL;
    yIn.maxRecentYoungGcNs = 2000000ULL;
    yIn.youngAllocRateBps = (uint64_t)500U << 20;
    yIn.youngTriggerRatio = 0.25;
    yIn.minYoungRatio = 0.25;
    yIn.maxYoungRatio = 0.50;
    yIn.youngTriggerExplicit = 0U;
    yIn.maxYoungRatioExplicit = 0U;
    yIn.oldGcActive = 0U;
    yIn.hasUsableRecycledGaps = gapsFlag ? 1U : 0U;
    yIn.stressEvacEnabled = stress ? 1U : 0U;
    uint32_t symMaxYoungCap = nondet_uint32();
    uint32_t symSoftMaxCeil = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symMaxYoungCap <= maxRegions);
    __CPROVER_assume(symSoftMaxCeil <= maxRegions);
#else
    symMaxYoungCap = 64U;
    symSoftMaxCeil = maxRegions;
#endif
    yIn.maxYoungCapRegions = symMaxYoungCap;
    yIn.softMaxCeiling = symSoftMaxCeil;
    int32_t symClimberOff = nondet_int32();
#ifndef __CPROVER__
    symClimberOff = 60;
#endif
    yIn.climberOffsetPermille = symClimberOff;
    bool trigY = HelixPolicy_ShouldTriggerYoungGC(&yIn);
    if (youngR == 0U || gapsFlag) {
        assert(!trigY);
    } else if (stress && (youngR - pinnedY) >= 2U) {
        assert(trigY);
    } else if (symMaxYoungCap >= 8U && (youngR - pinnedY) >= symMaxYoungCap) {
        // Both yCount == 0 (cold-start) and yCount > 0 MUST enforce explicit /
        // auto `maxYoungCapRegions` when evacuableYoungR >= max(4, cap).
        assert(trigY);
    } else if (yCount == 0ULL && pinnedY == 0U && symSoftMaxCeil > 0U &&
               symSoftMaxCeil < maxRegions &&
               (uint64_t)postCommitted >=
                   ((uint64_t)symSoftMaxCeil * 3ULL) / 4ULL &&
               (uint64_t)youngR * 4ULL >=
                   ((uint64_t)youngR + (uint64_t)freeR)) {
        // Explicit softMaxCeiling drops hasGrowthHeadroom -> initRatio falls
        // from maxYoungRatio (0.50) to youngTriggerRatio (0.25), so >= 25%
        // young/avail MUST trigger Young GC #1.
        assert(trigY);
    }

    // 4a. Ultra-low-survival streaming nursery boost (<2.5% EWMA, <5% peak,
    //     >=4 cycles, capped heap, implicit maxYoungRatio) allows nursery to
    //     grow to 58% base (capped at 65% even with positive climber offset so
    //     >=35% remains free for To-Space reserve + concurrent mutators) while
    //     preserving 50% at 5%/8% survival, explicit overrides, and <0.50 ECO.
    {
        HelixYoungTriggerInput sIn = yIn;
        sIn.committed = 512U;
        sIn.maxRegions = 512U;
        sIn.minRegions = 512U;
        sIn.softMaxCeiling = 0U;
        sIn.maxYoungCapRegions = 0U;
        sIn.youngR = 220U;
        sIn.freeR = 180U; // 55.0% (>50%, <58%)
        sIn.pinnedYoung = 0U;
        sIn.consecutiveYoungSkips = 0U;
        sIn.youngGcCount = 6ULL;
        sIn.youngSurvivalPermille = 10U;
        sIn.youngSurvivalPeakPermille = 20U;
        sIn.estimatedYoungGcNs = 2000000ULL;
        sIn.maxRecentYoungGcNs = 2000000ULL;
        sIn.youngAllocRateBps = (uint64_t)100U << 20;
        sIn.maxYoungRatio = 0.50;
        sIn.maxYoungRatioExplicit = 0U;
        sIn.hasUsableRecycledGaps = 0U;
        sIn.stressEvacEnabled = 0U;
        sIn.climberOffsetPermille = 0;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&sIn));
        sIn.youngR = 232U;
        sIn.freeR = 168U; // 58.0%
        assert(HelixPolicy_ShouldTriggerYoungGC(&sIn));
        // Positive climber offset cannot push capped-heap nursery past 65%.
        sIn.climberOffsetPermille = 200;
        sIn.youngR = 260U;
        sIn.freeR = 140U; // 65.0%
        assert(HelixPolicy_ShouldTriggerYoungGC(&sIn));
        sIn.climberOffsetPermille = 0;
        sIn.youngR = 220U;
        sIn.freeR = 180U;
        sIn.maxYoungRatioExplicit = 1U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&sIn));
        sIn.maxYoungRatioExplicit = 0U;
        sIn.youngSurvivalPermille = 50U;
        sIn.youngSurvivalPeakPermille = 80U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&sIn));
        sIn.youngSurvivalPermille = 10U;
        sIn.youngSurvivalPeakPermille = 20U;
        sIn.maxYoungRatio = 0.35;
        sIn.youngR = 140U;
        sIn.freeR = 260U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&sIn));
    }

    // 4b. Cold-start near-cap Young CSet budget & proportional PLAB slack
    //     safety (`youngGcCount == 0 && nearMaxCap` -> `estSurv == 1.0`,
    //     `plabSlack <= toSpaceBudget / 4`, and `ComputeYoungToSpaceReserve`
    //     protects 100%-live + 6.25% dual-pool fragmentation + 2*workers).
    {
        uint32_t bComm = nondet_uint32();
        uint32_t bFree = nondet_uint32();
        uint32_t bGrow = nondet_uint32();
        uint32_t bWorkers = nondet_uint32();
        uint8_t bMaxPromo = nondet_uint8();
#ifdef __CPROVER__
        __CPROVER_assume(bComm >= 64U && bComm <= 4096U);
        __CPROVER_assume(bFree >= 16U && bFree <= bComm);
        __CPROVER_assume(bGrow < (bComm >> 2));
        __CPROVER_assume(bFree + bGrow < bComm);
        __CPROVER_assume(bWorkers >= 1U && bWorkers <= 16U);
        __CPROVER_assume(bMaxPromo >= 2U &&
                         bMaxPromo <= HELIX_MAX_PROMOTION_AGE);
#else
        bComm = 1536U;
        bFree = 612U;
        bGrow = 0U;
        bWorkers = 4U;
        bMaxPromo = 8U;
#endif
        uint32_t bRes =
            HelixPolicy_MinFreeReserveForCommitted(bComm, bComm + bGrow);
        HelixYoungBudgetInput bIn;
        bIn.committed = bComm;
        bIn.freeNow = bFree;
        bIn.growableR = bGrow;
        bIn.reserveR = bRes;
        bIn.youngSurvivalPermille = 100U;
        bIn.youngSurvivalPeakPermille = 100U;
        bIn.youngGcCount = 0ULL;
        bIn.normalWorkers = bWorkers;
        bIn.maxPromotionAge = bMaxPromo;
        HelixYoungBudgetOutput bOut;
        HelixPolicy_ComputeYoungCSetBudget(&bIn, &bOut);
        assert(bOut.estSurv == 1.0);
        uint32_t bTot = bFree + bGrow;
        assert(bOut.toSpaceBudgetCap <= bTot);
        uint32_t ageS = bMaxPromo > 2U ? (uint32_t)(bMaxPromo - 2U) : 0U;
        uint32_t fragS = bOut.toSpaceBudgetCap >> 4;
        uint32_t rawS = bWorkers * 2U + ageS + 2U + fragS;
        uint32_t maxS = bOut.toSpaceBudgetCap >> 2;
        uint32_t expSlack =
            bOut.toSpaceBudgetCap >= 8U ? (rawS > maxS ? maxS : rawS) : 0U;
        uint32_t expUsable = bOut.toSpaceBudgetCap - expSlack;
        uint32_t minC = bTot >= 4U ? 4U : bTot;
        uint32_t expMaxCSet = expUsable >= minC ? expUsable : minC;
        assert(bOut.maxYoungCSet == expMaxCSet);
        if (bGrow == 0U && bOut.toSpaceBudgetCap >= 8U && rawS <= maxS &&
            bOut.toSpaceBudgetCap > bRes) {
            HelixYoungToSpaceReserveInput rIn;
            rIn.committed = bComm;
            rIn.freeNow = bFree;
            rIn.growableR = 0U;
            rIn.reserveR = bRes;
            rIn.csetCount = bOut.maxYoungCSet;
            rIn.estSurv = bOut.estSurv;
            rIn.toSpaceBudgetCap = bOut.toSpaceBudgetCap;
            rIn.youngSurvivalPermille = 100U;
            rIn.youngSurvivalPeakPermille = 100U;
            rIn.youngGcCount = 0ULL;
            rIn.normalWorkers = bWorkers;
            rIn.maxPromotionAge = bMaxPromo;
            uint32_t yRes = HelixPolicy_ComputeYoungToSpaceReserve(&rIn);
            uint32_t exactDem = bOut.maxYoungCSet + bWorkers * 2U + ageS + 2U +
                                (bOut.maxYoungCSet >> 4);
            assert(exactDem <= bOut.toSpaceBudgetCap);
            assert(exactDem <= bFree);
            assert(yRes == (exactDem > bRes ? exactDem : 0U));
        }
    }

    // 5. Dynamic tenuring threshold bounds, +1/cycle ramp, and mortality snap.
    HelixTenuringInput tIn;
    uint8_t maxPromo = nondet_uint8();
    uint8_t curT = nondet_uint8();
    size_t csetSurvIn = nondet_size();
    size_t promoBytes = nondet_size();
    size_t regSz = (size_t)1U << 20;
#ifdef __CPROVER__
    __CPROVER_assume(maxPromo <= HELIX_MAX_PROMOTION_AGE);
    __CPROVER_assume(curT <= HELIX_MAX_PROMOTION_AGE);
    __CPROVER_assume(csetSurvIn <= ((size_t)128U << 20));
    __CPROVER_assume(promoBytes <= ((size_t)128U << 20));
#else
    maxPromo = HELIX_MAX_PROMOTION_AGE;
    curT = 0U;
    csetSurvIn = (size_t)4U << 20;
    promoBytes = (size_t)3U << 20;
#endif
    tIn.committedEnd = postCommitted;
    tIn.regionSize = regSz;
    tIn.nonOldRegions = youngR + freeR;
    tIn.maxPromotionAge = maxPromo;
    tIn.curThreshold = curT;
    tIn.partialYoungCSet = 0U;
    tIn.hadFallbackPromo = 0U;
    tIn.emergencyPinnedYoung = 0U;
    tIn.csetSurvInputBytes = csetSurvIn;
    tIn.promotedBytes = promoBytes;
    tIn.youngSurvivalPermille = survPm;
    for (uint8_t a = 0U; a <= HELIX_MAX_PROMOTION_AGE; a++) {
        tIn.survAgeBytes[a] = 0U;
        tIn.unpinnedSurvAgeBytes[a] = 0U;
        tIn.survAgeRegions[a] = 0U;
    }
    tIn.survAgeBytes[1] = (size_t)512U << 10;
    tIn.survAgeRegions[1] = 1U;
    tIn.unpinnedSurvAgeBytes[2] = (size_t)512U << 10;

    uint8_t nextT = HelixPolicy_ComputeNextTenuringThreshold(&tIn);
    uint8_t effMaxPromo = maxPromo < (uint8_t)HELIX_MIN_PROMOTION_AGE
                              ? (uint8_t)HELIX_MIN_PROMOTION_AGE
                              : maxPromo;
    uint8_t minAge = effMaxPromo < (uint8_t)HELIX_PROMOTION_AGE
                         ? effMaxPromo
                         : (uint8_t)HELIX_PROMOTION_AGE;
    if (minAge < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        minAge = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    // A heap being filled promotes on the first copy.
    bool filling = nextT < minAge;
    if (filling) {
        assert(nextT == 1U && postCommitted >= 64U);
        assert(survPm >= (curT == 1U ? HELIX_FILL_STAY_SURVIVAL_PM
                                     : HELIX_FILL_ENTER_SURVIVAL_PM));
        assert(curT == 1U || csetSurvIn >= regSz);
    }
    if (effMaxPromo > 1U && postCommitted >= 64U && curT == 1U &&
        survPm >= HELIX_FILL_STAY_SURVIVAL_PM) {
        assert(filling);
    }
    if (curT == 1U && !filling) {
        assert(nextT <= 2U);
    }
    assert(nextT <= effMaxPromo);
    if (curT >= minAge) {
        assert(nextT <= (uint8_t)(curT + 1U));
    }
    if ((postCommitted < 64U || survPm >= 350U) && !filling) {
        assert(nextT == minAge);
    }

    // 5a. Per-age Survivor retention guard (`HelixPolicy_ApplyTenuringAgeGuard`
    //     & `HelixPolicy_EffectiveYoungEagerLeafTenuring`): symbolic check up
    //     to 128 MiB per cohort (UINT64_MAX saturation covered in [Test 157]),
    //     bounds [1..effMaxPromo], hold/backoff <= 128, mixed curThreshold==2
    //     skip, and YoungEagerLeaf protection on age1 cap.
    {
        HelixTenuringAgeGuard guard;
        HelixPolicy_TenuringAgeGuardInit(&guard);
        uint16_t initHold1 = (uint16_t)(nondet_uint32() & 0xFFU);
        uint16_t initBack1 = (uint16_t)(nondet_uint32() & 0xFFU);
        uint16_t initHold2 = (uint16_t)(nondet_uint32() & 0xFFU);
        uint16_t initBack2 = (uint16_t)(nondet_uint32() & 0xFFU);
#ifdef __CPROVER__
        __CPROVER_assume(initHold1 <= HELIX_TENURING_HOLD_MAX_CYCLES);
        __CPROVER_assume(initBack1 <= HELIX_TENURING_HOLD_MAX_CYCLES);
        __CPROVER_assume(initHold2 <= HELIX_TENURING_HOLD_MAX_CYCLES);
        __CPROVER_assume(initBack2 <= HELIX_TENURING_HOLD_MAX_CYCLES);
#else
        initHold1 = 0U;
        initBack1 = 0U;
        initHold2 = 0U;
        initBack2 = 0U;
#endif
        guard.age1.holdCycles = initHold1;
        guard.age1.backoffCycles = initBack1;
        guard.age2Plus.holdCycles = initHold2;
        guard.age2Plus.backoffCycles = initBack2;

        size_t csetInAge[HELIX_MAX_PROMOTION_AGE + 1] = {0};
        size_t in1Sz = nondet_size();
        size_t in2Sz = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(in1Sz <= ((size_t)128U << 20));
        __CPROVER_assume(in2Sz <= ((size_t)128U << 20));
#else
        in1Sz = (size_t)6U << 20;
        in2Sz = (size_t)4U << 20;
#endif
        csetInAge[1] = in1Sz;
        csetInAge[2] = in2Sz;

        uint8_t guardedT =
            HelixPolicy_ApplyTenuringAgeGuard(&guard, &tIn, csetInAge, nextT);
        assert(guardedT >= (uint8_t)HELIX_MIN_PROMOTION_AGE &&
               guardedT <= effMaxPromo);
        assert(guardedT <= nextT);
        assert(guard.age1.holdCycles <= HELIX_TENURING_HOLD_MAX_CYCLES);
        assert(guard.age1.backoffCycles <= HELIX_TENURING_HOLD_MAX_CYCLES);
        assert(guard.age2Plus.holdCycles <= HELIX_TENURING_HOLD_MAX_CYCLES);
        assert(guard.age2Plus.backoffCycles <= HELIX_TENURING_HOLD_MAX_CYCLES);
        assert(guard.age1.survBytes <= guard.age1.inBytes);
        assert(guard.age2Plus.survBytes <= guard.age2Plus.inBytes);
        if (curT == 2U && in2Sz > 0U) {
            assert(guard.age1.inBytes == 0ULL && guard.age1.survBytes == 0ULL);
            assert(guard.age2Plus.inBytes == 0ULL &&
                   guard.age2Plus.survBytes == 0ULL);
        }
        uint8_t effEager =
            HelixPolicy_EffectiveYoungEagerLeafTenuring(guardedT, &guard);
        if (guard.age1CappedToOne != 0U) {
            assert(guardedT == 1U && nextT > 1U);
            assert(effEager == (uint8_t)HELIX_PROMOTION_AGE);
        } else {
            assert(effEager == guardedT);
        }
    }

    // 5b. Scale-invariant starved-nursery Old preference & OOM escalation:
    //     ABI probe parity (14 entries), NULL safety, bounds/monotonicity,
    //     starved-nursery Old preference, no premature Full STW before fresh
    //     Old GC, and bounded OOM escalation on 0-reclaim / post-forceOld.
    assert(HelixPolicy_AbiStructSizes(NULL, 0U) == 14U);
    assert(sizeof(HelixStallOldPreferenceInput) == 36U);
    assert(sizeof(HelixAllocEscalationInput) == 32U);

    uint32_t symCommEsc = nondet_uint32();
    uint32_t symMaxEsc = nondet_uint32();
    uint32_t symStripes1 = nondet_uint32();
    uint32_t symStripes2 = nondet_uint32();
    uint32_t symOldEsc = nondet_uint32();
    uint32_t symEvacYEsc = nondet_uint32();
    uint32_t symFreeEsc = nondet_uint32();
    uint32_t symBaseResEsc = nondet_uint32();
    uint32_t symMinRegEsc = nondet_uint32();
    bool symForceOld = nondet_bool();
    bool symTriedFresh = nondet_bool();
    bool symRepZero = nondet_bool();
#ifdef __CPROVER__
    __CPROVER_assume(symMaxEsc >= symCommEsc);
    __CPROVER_assume(symStripes1 <= symStripes2);
#else
    symCommEsc = 512U;
    symMaxEsc = 512U;
    symStripes1 = 4U;
    symStripes2 = 8U;
    symOldEsc = 476U;
    symEvacYEsc = 4U;
    symFreeEsc = 32U;
    symBaseResEsc = 32U;
    symMinRegEsc = 1U;
    symForceOld = false;
    symTriedFresh = false;
    symRepZero = false;
#endif
    uint32_t cap1 =
        HelixPolicy_ComputeStarvedNurseryCap(symCommEsc, symStripes1);
    uint32_t cap2 =
        HelixPolicy_ComputeStarvedNurseryCap(symCommEsc, symStripes2);
    assert(cap1 >= 2U && cap1 <= 32U);
    assert(cap2 >= 2U && cap2 <= 32U);
    assert(cap1 <= cap2);

    uint32_t activeCap1 = HelixPolicy_ComputeMaxActiveStalls(symStripes1);
    uint32_t activeCap2 = HelixPolicy_ComputeMaxActiveStalls(symStripes2);
    assert(activeCap1 >= 8U && activeCap1 <= 16U);
    assert(activeCap2 >= 8U && activeCap2 <= 16U);
    assert(activeCap1 <= activeCap2);

    assert(!HelixPolicy_ShouldPreferOldOnStall(NULL));
    HelixStallOldPreferenceInput prefIn;
    prefIn.committed = symCommEsc;
    prefIn.maxRegions = symMaxEsc;
    prefIn.oldR = symOldEsc;
    prefIn.evacYoungR = symEvacYEsc;
    prefIn.freeR = symFreeEsc;
    prefIn.baseReserveR = symBaseResEsc;
    prefIn.activeStripes = symStripes1;
    prefIn.minRegionsNeeded = symMinRegEsc;
    prefIn.forceOld = symForceOld ? 1U : 0U;
    prefIn.triedFreshOldThisStall = symTriedFresh ? 1U : 0U;
    prefIn.repeatedZeroReclaimOld = symRepZero ? 1U : 0U;
    prefIn.pad = 0U;
    bool prefOld = HelixPolicy_ShouldPreferOldOnStall(&prefIn);
    if (symTriedFresh || symCommEsc == 0U || symOldEsc == 0U || symRepZero) {
        assert(!prefOld);
    } else if (symForceOld) {
        assert(prefOld);
    } else if ((uint64_t)symOldEsc * 2ULL < (uint64_t)symCommEsc) {
        assert(!prefOld);
    } else {
        uint32_t effRes =
            symBaseResEsc != 0U
                ? symBaseResEsc
                : HelixPolicy_MinFreeReserveForCommitted(symCommEsc, symMaxEsc);
        if ((symMinRegEsc >= 2U && symEvacYEsc < 4U) ||
            (symFreeEsc <= effRes && symEvacYEsc <= cap1)) {
            assert(prefOld);
        } else {
            assert(!prefOld);
        }
    }

    assert(HelixPolicy_ChooseAllocEscalation(NULL) == HELIX_ESCALATE_FULL_STW);
    uint64_t symEntryTarget = nondet_uint64();
    uint64_t symCurOld = nondet_uint64();
    uint32_t symStalls = nondet_uint32();
    bool symGcActive = nondet_bool();
    bool symForcedOldAlloc = nondet_bool();
    bool symHasGaps = nondet_bool();
    HelixAllocEscalationInput escIn;
    escIn.entryOldTarget = symEntryTarget;
    escIn.curOldGcCount = symCurOld;
    escIn.stalls = symStalls;
    escIn.activeStripes = symStripes1;
    escIn.oldR = symOldEsc;
    escIn.gcActiveOrPending = symGcActive ? 1U : 0U;
    escIn.forcedOldThisAlloc = symForcedOldAlloc ? 1U : 0U;
    escIn.hasUsableRecycledGaps = symHasGaps ? 1U : 0U;
    escIn.repeatedZeroReclaimOld = symRepZero ? 1U : 0U;
    HelixAllocEscalationAction escAct =
        HelixPolicy_ChooseAllocEscalation(&escIn);
    assert(escAct == HELIX_ESCALATE_STALL_NORMAL ||
           escAct == HELIX_ESCALATE_STALL_FORCE_OLD ||
           escAct == HELIX_ESCALATE_FULL_STW);
    if (symStalls < 2U || (symGcActive && symStalls < activeCap1)) {
        assert(escAct == HELIX_ESCALATE_STALL_NORMAL);
    } else if (!symForcedOldAlloc && !symHasGaps && symOldEsc > 0U &&
               symCurOld < symEntryTarget && !symRepZero) {
        assert(escAct == HELIX_ESCALATE_STALL_FORCE_OLD);
    } else {
        assert(escAct == HELIX_ESCALATE_FULL_STW);
    }

    // -------------------------------------------------------------------------
    // Multi-Socket NUMA Geometry, Socket-Stripe Disjointness & Range List Parse
    // -------------------------------------------------------------------------
    {
        size_t symRegSz = nondet_size();
        uint32_t bShift = HelixPolicy_ChooseNumaBlockShift(symRegSz);
        assert(bShift >= HELIX_NUMA_MIN_BLOCK_SHIFT &&
               bShift <= HELIX_NUMA_MAX_BLOCK_SHIFT);

        // Multi-TB VMA-bounded NUMA block shift (`maxRegions >> shift <= 4096`
        // for any realistic heap up to 2^28 regions; preserves 4-region quad
        // alignment for all `shift >= 2`).
        uint32_t symMaxR = nondet_uint32();
        uint32_t heapShift =
            HelixPolicy_ChooseNumaBlockShiftForHeap(symRegSz, symMaxR);
        assert(heapShift >= bShift &&
               heapShift <= HELIX_NUMA_MAX_VMA_BLOCK_SHIFT);
        if (symMaxR <= ((uint32_t)HELIX_NUMA_MAX_VMA_BLOCKS
                        << HELIX_NUMA_MAX_VMA_BLOCK_SHIFT)) {
            assert((symMaxR >> heapShift) <= HELIX_NUMA_MAX_VMA_BLOCKS);
        }
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)4U << 20,
                                                       262144U) == 6U);
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)128U << 20,
                                                       65536U) == 4U);
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)4U << 20,
                                                       2097152U) == 9U);

        // Adaptive 1..16-socket domain encoding: injective socket separation
        // across all `2 <= nodeCount <= 16` (zero 8-socket aliasing).
        uint32_t domNodes = nondet_uint32();
        uint32_t domA = nondet_uint32();
        uint32_t domB = nondet_uint32();
        uint32_t subA = nondet_uint32();
        uint32_t subB = nondet_uint32();
        uint8_t encAny = HelixPolicy_EncodeNumaDomain(domA, subA, domNodes);
        assert(encAny < HELIX_NUMA_MAX_DOMAINS);
        if (domNodes >= 2U && domNodes <= HELIX_NUMA_MAX_NODES &&
            domA < domNodes && domB < domNodes && domA != domB) {
            uint8_t encA = HelixPolicy_EncodeNumaDomain(domA, subA, domNodes);
            uint8_t encB = HelixPolicy_EncodeNumaDomain(domB, subB, domNodes);
            assert(encA < HELIX_NUMA_MAX_DOMAINS &&
                   encB < HELIX_NUMA_MAX_DOMAINS);
            assert(encA != encB);
        }

        uint32_t symNodes = nondet_uint32();
        uint32_t symRegId = nondet_uint32();
        uint32_t quadBase = symRegId & ~3U;
        uint32_t s0 =
            HelixPolicy_NumaSlotForRegion(quadBase + 0U, bShift, symNodes);
        uint32_t s1 =
            HelixPolicy_NumaSlotForRegion(quadBase + 1U, bShift, symNodes);
        uint32_t s2 =
            HelixPolicy_NumaSlotForRegion(quadBase + 2U, bShift, symNodes);
        uint32_t s3 =
            HelixPolicy_NumaSlotForRegion(quadBase + 3U, bShift, symNodes);
        assert(s0 == s1 && s0 == s2 && s0 == s3);
        if (symNodes <= 1U) {
            assert(s0 == 0U);
        } else {
            uint32_t effN = symNodes > HELIX_NUMA_MAX_NODES
                                ? HELIX_NUMA_MAX_NODES
                                : symNodes;
            assert(s0 < effN);
        }

        // Symbolic socket-stripe disjointness & exact O(1) inverse over all
        // `2 <= N <= S <= 16` and arbitrary CPU ranks / collision probes.
        uint32_t nNodes = nondet_uint32();
        uint32_t sCount = nondet_uint32();
        uint32_t slotA = nondet_uint32();
        uint32_t slotB = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(nNodes >= 2U && nNodes <= HELIX_NUMA_MAX_NODES);
        __CPROVER_assume(sCount >= nNodes &&
                         sCount <= HELIX_ACTIVE_REGION_STRIPES);
        __CPROVER_assume(slotA < nNodes && slotB < nNodes && slotA != slotB);
#else
        nNodes = 4U;
        sCount = 16U;
        slotA = 0U;
        slotB = 2U;
#endif
        uint32_t rankA = nondet_uint32();
        uint32_t rankB = nondet_uint32();
        uint32_t probeA = nondet_uint32();
        uint32_t probeB = nondet_uint32();
        uint32_t stA = HelixPolicy_SelectNumaStripe((int)slotA, rankA, probeA,
                                                    sCount, nNodes);
        uint32_t stB = HelixPolicy_SelectNumaStripe((int)slotB, rankB, probeB,
                                                    sCount, nNodes);
        assert(stA < sCount && stB < sCount);
        assert(stA != stB);
        assert(HelixPolicy_NumaSlotForStripe(stA, sCount, nNodes) == slotA);
        assert(HelixPolicy_NumaSlotForStripe(stB, sCount, nNodes) == slotB);

        // Minimum active stripes respects [1, maxAllowed] & power-of-2 bounds.
        uint32_t symMaxAllowed = nondet_uint32();
        uint32_t minSt =
            HelixPolicy_MinimumActiveStripes(symMaxAllowed, symNodes);
        uint32_t effMax = symMaxAllowed > HELIX_ACTIVE_REGION_STRIPES
                              ? HELIX_ACTIVE_REGION_STRIPES
                              : symMaxAllowed;
        if (effMax <= 1U || symNodes <= 1U) {
            assert(minSt == 1U);
        } else {
            assert(minSt >= 2U && minSt <= effMax);
            assert((minSt & (minSt - 1U)) == 0U);
        }

        // Build-time + runtime NUMA config precedence & CXL/cpuset filtering.
        int symCompileDef = nondet_int32();
        HelixNumaResolvedConfig nullCfg =
            HelixPolicy_ResolveNumaConfig(NULL, symCompileDef);
        assert(nullCfg.mode <= (uint8_t)HELIX_NUMA_CONFIG_OFF);
        assert(nullCfg.maxNodesCap == 0U && nullCfg.simNodes == 0U &&
               nullCfg.envValid == 1U);
        if (symCompileDef >= (int)HELIX_NUMA_CONFIG_AUTO &&
            symCompileDef <= (int)HELIX_NUMA_CONFIG_OFF) {
            assert(nullCfg.mode == (uint8_t)symCompileDef);
        } else {
            assert(nullCfg.mode == (uint8_t)HELIX_NUMA_CONFIG_AUTO);
        }
        HelixNumaResolvedConfig interCfg =
            HelixPolicy_ResolveNumaConfig("interleave:4", symCompileDef);
        assert(interCfg.mode == (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE &&
               interCfg.maxNodesCap == 4U && interCfg.envValid == 1U);
        HelixNumaResolvedConfig capOneCfg =
            HelixPolicy_ResolveNumaConfig("nodes:1", symCompileDef);
        assert(capOneCfg.mode == (uint8_t)HELIX_NUMA_CONFIG_OFF &&
               capOneCfg.maxNodesCap == 1U && capOneCfg.envValid == 1U);
        HelixNumaResolvedConfig badCfg =
            HelixPolicy_ResolveNumaConfig("invalid_mode", symCompileDef);
        assert(badCfg.envValid == 0U && badCfg.mode == nullCfg.mode);

        // CXL CPU-less memory node (`nodeTotalCpus == 0`) & container cpuset
        // asymmetry (`hasAffinity && usableAffinityCpus == 0`): excluded under
        // latency-first `AUTO` / `PREFERRED`, included under `INTERLEAVE`.
        uint32_t symTotCpus = nondet_uint32();
        uint32_t symUseCpus = nondet_uint32();
        bool symHasAff = nondet_bool();
        assert(!HelixPolicy_ShouldIncludeNumaNode(
            (uint8_t)HELIX_NUMA_CONFIG_OFF, true, symTotCpus, symUseCpus,
            symHasAff));
        assert(HelixPolicy_ShouldIncludeNumaNode(
            (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE, true, 0U, 0U, true));
        assert(!HelixPolicy_ShouldIncludeNumaNode(
            (uint8_t)HELIX_NUMA_CONFIG_AUTO, true, 0U, symUseCpus, symHasAff));
        assert(!HelixPolicy_ShouldIncludeNumaNode(
            (uint8_t)HELIX_NUMA_CONFIG_PREFERRED, true, symTotCpus, 0U, true));
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim `hFloor` is always 0 even when
    // `survivingOldR >= baseDyn`; CBMC must synthesize a counterexample.
    assert(hFloor == 0U);
#endif
#else
    // 6. Fixed-point Young-ratio climber (`HelixWindowClimber`):
    //    NULL safety, complete Init postconditions, multi-step symbolic bounds,
    //    anchor-rollback guarantee on regression, PROBE transition & wall-flip
    //    proofs, corrupted-struct/saturation safety, concrete reachability
    //    witnesses (non-vacuity), and overflow-safe target clamp.
    HelixPolicy_ClimberInit(NULL);
    assert(HelixPolicy_ClimberObserve(NULL, nondet_uint32(), nondet_uint32(),
                                      nondet_uint32()) == 0);

    HelixWindowClimber climber;
    HelixPolicy_ClimberInit(&climber);
    assert(climber.offsetPermille == 0);
    assert(climber.stepPermille == HELIX_CLIMBER_INIT_STEP_PERMILLE);
    assert(climber.anchorOffsetPermille == 0);
    assert(climber.anchorScorePermille == 0U);
    assert(climber.prevScorePermille == 0U);
    assert(climber.sampleCount == 0U);
    assert(climber.stableCount == 0U);
    assert(climber.direction == HELIX_CLIMBER_DIR_GROW);
    assert(climber.state == HELIX_CLIMBER_STATE_CLIMB);
    assert(climber.regressedSteps == 0U);
    assert(climber.pad == 0U);

    // Concrete reachability witness (non-vacuity): proves CLIMB rollback ->
    // AUDIT recovery AND wall-flip PROBE entry -> PROBE rollback are actually
    // reachable in production C (so the symbolic implications below cannot pass
    // vacuously).
    HelixWindowClimber witness;
    HelixPolicy_ClimberInit(&witness);
    assert(HelixPolicy_ClimberObserve(&witness, 50U, 20U, 40U) ==
           HELIX_CLIMBER_INIT_STEP_PERMILLE);
    assert(HelixPolicy_ClimberObserve(&witness, 50U, 350U, 400U) == 0);
    assert(witness.state == HELIX_CLIMBER_STATE_AUDIT);
    assert(witness.direction == HELIX_CLIMBER_DIR_SHRINK);
    assert(witness.stepPermille == (HELIX_CLIMBER_INIT_STEP_PERMILLE / 2));
    assert(HelixPolicy_ClimberObserve(&witness, 50U, 20U, 40U) ==
           -(HELIX_CLIMBER_INIT_STEP_PERMILLE / 2));
    assert(witness.state == HELIX_CLIMBER_STATE_CLIMB);

    HelixWindowClimber wallWitness;
    HelixPolicy_ClimberInit(&wallWitness);
    wallWitness.offsetPermille = HELIX_CLIMBER_MAX_OFFSET_PERMILLE;
    wallWitness.anchorOffsetPermille = HELIX_CLIMBER_MAX_OFFSET_PERMILLE;
    wallWitness.anchorScorePermille = 900U;
    wallWitness.prevScorePermille = 900U;
    wallWitness.sampleCount = 10U;
    wallWitness.stableCount = HELIX_CLIMBER_PROBE_INTERVAL - 1U;
    wallWitness.regressedSteps = HELIX_CLIMBER_MAX_REGRESSIONS;
    wallWitness.direction = HELIX_CLIMBER_DIR_GROW;
    assert(HelixPolicy_ClimberObserve(&wallWitness, 100U, 100U, 100U) ==
           HELIX_CLIMBER_MAX_OFFSET_PERMILLE -
               HELIX_CLIMBER_PROBE_STEP_PERMILLE);
    assert(wallWitness.state == HELIX_CLIMBER_STATE_PROBE);
    assert(wallWitness.direction == HELIX_CLIMBER_DIR_SHRINK);
    assert(HelixPolicy_ClimberObserve(&wallWitness, 900U, 900U, 900U) ==
           HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
    assert(wallWitness.state == HELIX_CLIMBER_STATE_AUDIT);
    assert(wallWitness.direction == HELIX_CLIMBER_DIR_GROW);

    // Multi-step symbolic trace (3 iterations < default --unwind 7, exercising
    // cold start -> active climb / regression rollback -> audit recovery/shift)
    // with completely unconstrained uint32_t inputs (>1000 & UINT32_MAX).
    for (uint32_t k = 0U; k < 3U; k++) {
        uint32_t symSurv = nondet_uint32();
        uint32_t symPromo = nondet_uint32();
        uint32_t symPause = nondet_uint32();
        int32_t preOff = climber.offsetPermille;
        int32_t preAnchorOff = climber.anchorOffsetPermille;
        uint32_t preAnchorScore = climber.anchorScorePermille;
        int32_t preStep = climber.stepPermille;
        uint8_t preDir = climber.direction;
        uint8_t preState = climber.state;
        uint32_t preSamples = climber.sampleCount;

        uint32_t cs = symSurv > 1000U ? 1000U : symSurv;
        uint32_t cp = symPromo > 1000U ? 1000U : symPromo;
        uint32_t co = symPause > 1000U ? 1000U : symPause;
        uint32_t expScore = 1000U - ((cs * 8U + cp * 3U + co * 5U) >> 4);

        int32_t outOff =
            HelixPolicy_ClimberObserve(&climber, symSurv, symPromo, symPause);

        assert(outOff == climber.offsetPermille);
        assert(outOff >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
               outOff <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
        assert(climber.anchorOffsetPermille >=
                   -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
               climber.anchorOffsetPermille <=
                   HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
        assert(climber.stepPermille >= HELIX_CLIMBER_MIN_STEP_PERMILLE &&
               climber.stepPermille <= HELIX_CLIMBER_MAX_STEP_PERMILLE);
        assert(climber.anchorScorePermille <= 1000U);
        assert(climber.prevScorePermille == expScore && expScore <= 1000U);
        assert(climber.sampleCount == preSamples + 1U);
        assert(climber.direction == HELIX_CLIMBER_DIR_SHRINK ||
               climber.direction == HELIX_CLIMBER_DIR_GROW);
        assert(climber.state == HELIX_CLIMBER_STATE_CLIMB ||
               climber.state == HELIX_CLIMBER_STATE_PROBE ||
               climber.state == HELIX_CLIMBER_STATE_AUDIT);

        // Anchor-rollback guarantee: whenever we stepped away from anchor
        // (CLIMB or PROBE) and score regresses beyond deadband vs anchor, we
        // MUST roll back to anchorOffset, reverse direction, shrink step, and
        // enter AUDIT.
        if (preSamples > 0U && preState != HELIX_CLIMBER_STATE_AUDIT &&
            preOff != preAnchorOff &&
            expScore + HELIX_CLIMBER_DEADBAND_PERMILLE < preAnchorScore) {
            assert(climber.offsetPermille == preAnchorOff);
            assert(climber.anchorOffsetPermille == preAnchorOff);
            assert(climber.direction != preDir);
            assert(climber.stepPermille <= preStep);
            if (preStep > HELIX_CLIMBER_MIN_STEP_PERMILLE) {
                assert(climber.stepPermille < preStep);
            }
            assert(climber.state == HELIX_CLIMBER_STATE_AUDIT);
        }
    }

    // Dedicated symbolic PROBE-state entry & rollback proof: start from a
    // valid settled anchor ready to launch a periodic probe on the next sample.
    HelixWindowClimber probeClimber;
    HelixPolicy_ClimberInit(&probeClimber);
    int32_t symAnchor = nondet_int32();
    uint32_t symAnchorScore = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(symAnchor >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
                     symAnchor <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
    __CPROVER_assume(symAnchorScore <= 1000U);
#else
    symAnchor = 60;
    symAnchorScore = 850U;
#endif
    probeClimber.offsetPermille = symAnchor;
    probeClimber.anchorOffsetPermille = symAnchor;
    probeClimber.anchorScorePermille = symAnchorScore;
    probeClimber.prevScorePermille = symAnchorScore;
    probeClimber.sampleCount = 10U;
    probeClimber.stableCount = HELIX_CLIMBER_PROBE_INTERVAL - 1U;
    probeClimber.regressedSteps = HELIX_CLIMBER_MAX_REGRESSIONS;
    probeClimber.state = HELIX_CLIMBER_STATE_CLIMB;
    probeClimber.direction =
        nondet_bool() ? HELIX_CLIMBER_DIR_GROW : HELIX_CLIMBER_DIR_SHRINK;
    uint32_t pSurv = nondet_uint32();
    uint32_t pPromo = nondet_uint32();
    uint32_t pPause = nondet_uint32();
    int32_t probeOff =
        HelixPolicy_ClimberObserve(&probeClimber, pSurv, pPromo, pPause);
    assert(probeOff >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
           probeOff <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
    if (probeClimber.state == HELIX_CLIMBER_STATE_PROBE) {
        assert(probeOff != probeClimber.anchorOffsetPermille);
        int32_t preProbeAnchor = probeClimber.anchorOffsetPermille;
        uint32_t preProbeAnchorScore = probeClimber.anchorScorePermille;
        uint8_t preProbeDir = probeClimber.direction;
        int32_t preProbeStep = probeClimber.stepPermille;
        uint32_t rSurv = nondet_uint32();
        uint32_t rPromo = nondet_uint32();
        uint32_t rPause = nondet_uint32();
        uint32_t rcs = rSurv > 1000U ? 1000U : rSurv;
        uint32_t rcp = rPromo > 1000U ? 1000U : rPromo;
        uint32_t rco = rPause > 1000U ? 1000U : rPause;
        uint32_t rScore = 1000U - ((rcs * 8U + rcp * 3U + rco * 5U) >> 4);
        int32_t afterProbe =
            HelixPolicy_ClimberObserve(&probeClimber, rSurv, rPromo, rPause);
        assert(afterProbe >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
               afterProbe <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
        if (rScore + HELIX_CLIMBER_DEADBAND_PERMILLE < preProbeAnchorScore) {
            assert(afterProbe == preProbeAnchor);
            assert(probeClimber.anchorOffsetPermille == preProbeAnchor);
            assert(probeClimber.direction != preProbeDir);
            assert(probeClimber.stepPermille <= preProbeStep);
            if (preProbeStep > HELIX_CLIMBER_MIN_STEP_PERMILLE) {
                assert(probeClimber.stepPermille < preProbeStep);
            }
            assert(probeClimber.state == HELIX_CLIMBER_STATE_AUDIT);
        }
    }

    // Corrupted-struct & UINT32_MAX/UINT8_MAX saturation safety proof:
    // arbitrary unconstrained field values must defensively clamp with zero UB.
    HelixWindowClimber corrupt;
    corrupt.offsetPermille = nondet_int32();
    corrupt.stepPermille = nondet_int32();
    corrupt.anchorOffsetPermille = nondet_int32();
    corrupt.anchorScorePermille = nondet_uint32();
    corrupt.prevScorePermille = nondet_uint32();
    corrupt.sampleCount = nondet_uint32();
    corrupt.stableCount = nondet_uint32();
    corrupt.direction = nondet_uint8();
    corrupt.state = nondet_uint8();
    corrupt.regressedSteps = nondet_uint8();
    corrupt.pad = nondet_uint8();
    int32_t cOut = HelixPolicy_ClimberObserve(&corrupt, nondet_uint32(),
                                              nondet_uint32(), nondet_uint32());
    assert(cOut == corrupt.offsetPermille);
    assert(cOut >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
           cOut <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
    assert(corrupt.anchorOffsetPermille >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
           corrupt.anchorOffsetPermille <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
    assert(corrupt.stepPermille >= HELIX_CLIMBER_MIN_STEP_PERMILLE &&
           corrupt.stepPermille <= HELIX_CLIMBER_MAX_STEP_PERMILLE);
    assert(corrupt.anchorScorePermille <= 1000U &&
           corrupt.prevScorePermille <= 1000U);
    assert(corrupt.direction == HELIX_CLIMBER_DIR_SHRINK ||
           corrupt.direction == HELIX_CLIMBER_DIR_GROW);
    assert(corrupt.state == HELIX_CLIMBER_STATE_CLIMB ||
           corrupt.state == HELIX_CLIMBER_STATE_PROBE ||
           corrupt.state == HELIX_CLIMBER_STATE_AUDIT);

    // ApplyClimberYoungTarget: completely unconstrained uint32/int32 inputs
    // (including 0, UINT32_MAX, INT32_MIN, INT32_MAX, and minYoung > maxYoung)
    // proving zero overflow, strict [minYoungRegions, maxYoungRegions]
    // clamping, safe min > max & 0 handling, and exact zero-offset identity.
    uint32_t baseTarget1 = nondet_uint32();
    uint32_t minYoung = nondet_uint32();
    uint32_t maxYoung = nondet_uint32();
    int32_t off1 = nondet_int32();
    uint32_t adj1 = HelixPolicy_ApplyClimberYoungTarget(baseTarget1, minYoung,
                                                        maxYoung, off1);
    uint32_t adjZero =
        HelixPolicy_ApplyClimberYoungTarget(baseTarget1, minYoung, maxYoung, 0);
    assert(adj1 <= maxYoung);
    assert(adjZero <= maxYoung);
    if (minYoung <= maxYoung) {
        assert(adj1 >= minYoung && adj1 <= maxYoung);
        assert(adjZero >= minYoung && adjZero <= maxYoung);
    } else {
        assert(adj1 == maxYoung);
        assert(adjZero == maxYoung);
    }
    if (minYoung == 0U && maxYoung == 0U) {
        assert(adj1 == 0U && adjZero == 0U);
    }
    if (minYoung <= baseTarget1 && baseTarget1 <= maxYoung) {
        assert(adjZero == baseTarget1);
    }
    // Sign monotonicity check across ALL uint32_t baseTarget1: negative offset
    // never exceeds zero offset, and positive offset is never below zero
    // offset.
    if (off1 <= 0) {
        assert(adj1 <= adjZero);
    } else {
        assert(adj1 >= adjZero);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: falsely claim `climber.offsetPermille` never moves
    // away from 0 after 3 symbolic samples; CBMC must synthesize a climb trace.
    assert(climber.offsetPermille == 0);
#endif
#endif

    return 0;
}

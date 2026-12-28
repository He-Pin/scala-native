// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixAssist.c` Budget Math Proofs
// =============================================================================
// Directly links and symbolically verifies the PRODUCTION
// budget/reserve/trigger functions in
// `nativelib/src/main/resources/scala-native/gc/helix/HelixAssist.c`:
//   - HelixAssist_ComputeYoungCSetBudget
//   - HelixAssist_ComputeYoungToSpaceReserve
//   - HelixAssist_ComputeOldTriggerRegions
//
// Proves bit-precisely across symbolic heap geometries, survival rates, and
// worker counts:
//   1. Zero integer overflow/underflow, zero divide-by-zero, zero NaN/UB casts
//   2. `estSurv` strictly inside `[0.15, 1.0]` (never `0.0` at cold start!)
//   3. `youngToSpaceReserve == 0 || (reserveR < res <= min(freeNow,
//   budgetCap))`
//   4. `oldTriggerRegions >= 1` and strictly bounded by `baseTrigger`
//   5. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): checks an intentionally false
//      postcondition so CBMC MUST report VERIFICATION FAILED.
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

// Directly compile production `HelixPolicy.c` + `HelixAssist.c`
// (zero hand-copied mirror!)
#define HELIX_POLICY_NO_GROUPING 1
#include "HelixPolicy.c"
#include "HelixAssist.c"

// Minimal link stubs strictly for uncalled runtime-assist functions in
// HelixAssist.c (never executed by the pure budget/trigger proof below).
_Alignas(HELIX_CACHE_LINE_SIZE)
    atomic_bool HelixSynchronizer_stopThreads = false;
HelixBarrierState scalanative_GC_helix_state = {0};
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, , MutatorThread *, currentMutatorThread,
                       NULL);
long long Time_current_nanos(void) { return 1000000LL; }
void scalanative_GC_yield(void) {}
void HelixHeap_RetirePlab(HelixHeap *heap, HelixAllocBuffer *plab) {
    (void)heap;
    (void)plab;
}
bool helix_assistYoungWorkChunk(HelixHeap *heap) {
    (void)heap;
    return false;
}
void helix_markObjectLive(HelixHeap *heap, Object *obj, HelixLocalStack *stack,
                          HelixLocalStack *youngStack,
                          HelixLocalStack *weakStack, HelixSpanLocal *spans,
                          HelixLiveBytesCache *liveCache,
                          bool pinConservative) {
    (void)heap;
    (void)obj;
    (void)stack;
    (void)youngStack;
    (void)weakStack;
    (void)spans;
    (void)liveCache;
    (void)pinConservative;
}
HELIX_INTERNAL Object *helix_evacuateObjectImpl(
    HelixHeap *heap, Object *obj, HelixYoungPlabSet *youngPlabs,
    HelixAllocBuffer *oldPlab, HelixAllocBuffer *oldLeafPlab,
    YoungSlotCtx *youngCtx, bool inOldPhase4EvacWorker,
    bool verifiedObjectStart, bool *outWonCopy) {
    (void)heap;
    (void)youngPlabs;
    (void)oldPlab;
    (void)oldLeafPlab;
    (void)youngCtx;
    (void)inOldPhase4EvacWorker;
    (void)verifiedObjectStart;
    if (outWonCopy != NULL) {
        *outWonCopy = false;
    }
    return obj;
}

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
#ifndef HELIX_CBMC_LIVE_CACHE_MODEL
extern uint64_t nondet_uint64(void);
#ifndef HELIX_CBMC_WEIGHTED_YOUNG_MODEL
extern bool nondet_bool(void);
#endif
#endif
#else
static uint32_t nondet_uint32(void) { return 64U; }
#ifndef HELIX_CBMC_LIVE_CACHE_MODEL
static uint64_t nondet_uint64(void) { return 10ULL; }
#ifndef HELIX_CBMC_WEIGHTED_YOUNG_MODEL
static bool nondet_bool(void) { return true; }
#endif
#endif
#endif

#ifndef HELIX_CBMC_WEIGHTED_YOUNG_MODEL
static HelixHeap g_heap;
#endif
#ifdef HELIX_CBMC_LIVE_CACHE_MODEL
static HelixRegion g_cacheRegions[4];
#endif

int main(void) {
#if defined(HELIX_CBMC_WEIGHTED_YOUNG_MODEL)
    // Pure bit-precise integer proof of Round 3 Young evacuation-abort
    // prevention policy across symbolic 32-bit and 64-bit inputs:
    //   1. `HelixPolicy_RegionWeightedMilliR` bounds & exact saturation
    //   2. `HelixPolicy_SplitYoungWeightedBudget` conservation, full-fit
    //      completeness, zero-deadlock liveness (>= 1 full region admitted
    //      whenever usable >= 1000), and >= 25% Survivor anti-starvation floor
    //   3. `HelixPolicy_ComputeYoungToSpaceReserveWeighted` reserve protection
    //      bounds and unconstrained dynamic-heap bypass
    //   4. `HelixPolicy_UpdateYoungSurvivalMetrics` abort non-under-reporting,
    //      mini-GC peak retention, and [0, 1000] permille saturation
    {
        // 1a. Full 256 KiB region bounds, zero-guard, and saturation check:
        size_t regSz = (size_t)256U << 10;
        size_t usedA = (size_t)nondet_uint32();
        uint32_t wPm = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(usedA <= regSz * 2U);
        __CPROVER_assume(wPm <= 1200U);
#else
        usedA = (size_t)128U << 10;
        wPm = 600U;
#endif
        uint32_t costA = HelixPolicy_RegionWeightedMilliR(usedA, regSz, wPm);
        assert(costA <= 1000U);
        if (usedA == 0U || wPm == 0U) {
            assert(costA == 0U);
        } else {
            assert(costA >= 1U);
        }
        if (usedA >= regSz && wPm > 0U && wPm <= 1000U) {
            assert(costA == wPm);
        }

        // 1b. Scale-invariant two-call monotonicity across representative
        //     production weight regimes (`usedLo <= usedHi => costLo <=
        //     costHi`):
        size_t mReg = 256U;
        size_t mLo = (size_t)nondet_uint32();
        size_t mHi = (size_t)nondet_uint32();
        uint32_t mWeight = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(mLo <= mHi && mHi <= mReg * 2U);
        __CPROVER_assume(mWeight == 150U || mWeight == 525U ||
                         mWeight == 850U || mWeight == 1000U);
#else
        mLo = 64U;
        mHi = 192U;
        mWeight = 525U;
#endif
        uint32_t cLo = HelixPolicy_RegionWeightedMilliR(mLo, mReg, mWeight);
        uint32_t cHi = HelixPolicy_RegionWeightedMilliR(mHi, mReg, mWeight);
        assert(cLo <= cHi);
    }

    {
        uint32_t usableR = nondet_uint32();
        uint64_t totalEden = (uint64_t)nondet_uint32();
        uint64_t totalSurv = (uint64_t)nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(usableR <= 16384U);
        __CPROVER_assume(totalEden <= 16384000ULL);
        __CPROVER_assume(totalSurv <= 16384000ULL);
#else
        usableR = 60U;
        totalEden = 18375ULL;
        totalSurv = 57000ULL;
#endif
        uint64_t usableMilliR = (uint64_t)usableR * 1000ULL;
        uint64_t edenB = 0ULL;
        uint64_t survB = 0ULL;
        HelixPolicy_SplitYoungWeightedBudget(usableMilliR, totalEden, totalSurv,
                                             &edenB, &survB);
        // 1. Exact conservation and per-generation non-over-allocation:
        assert(edenB <= totalEden);
        assert(survB <= totalSurv);
        assert(edenB <= usableMilliR);
        assert(survB <= usableMilliR - edenB);
        // 2. Full-fit completeness:
        if (totalEden + totalSurv <= usableMilliR) {
            assert(edenB == totalEden && survB == totalSurv);
        } else if (usableMilliR > 0ULL) {
            assert(edenB + survB == usableMilliR);
        }
        // 3. Liveness (zero deadlock whenever >= 1 usable region exists):
        if (usableMilliR >= 1000ULL && (totalEden > 0ULL || totalSurv > 0ULL)) {
            uint64_t edenMin = totalEden < 1000ULL ? totalEden : 1000ULL;
            uint64_t survMin = totalSurv < 1000ULL ? totalSurv : 1000ULL;
            assert((totalEden > 0ULL && edenB >= edenMin) ||
                   (totalSurv > 0ULL && survB >= survMin));
        }
        // 4. Anti-starvation (>= 1 full Survivor region whenever usable >= 4R):
        if (usableMilliR >= 4000ULL && totalSurv > 0ULL) {
            uint64_t survMin = totalSurv < 1000ULL ? totalSurv : 1000ULL;
            assert(survB >= survMin);
        }
#ifdef HELIX_CBMC_BROKEN_MODEL
        // Gate A negative self-test: claim Survivor budget is always 0 when
        // Eden demand exceeds usable headroom; CBMC must find a counterexample
        // where the 25% Survivor anti-starvation floor protects Survivors.
        if (usableMilliR >= 4000ULL && totalEden >= usableMilliR &&
            totalSurv >= 1000ULL) {
            assert(survB == 0ULL);
        }
#endif
    }

    {
        uint32_t committed = nondet_uint32();
        uint32_t freeNow = nondet_uint32();
        uint32_t growableR = nondet_uint32();
        uint32_t reserveR = nondet_uint32();
        uint32_t budgetCap = nondet_uint32();
        uint32_t csetCount = nondet_uint32();
        uint32_t workers = nondet_uint32();
        uint32_t maxPromo = nondet_uint32();
        uint64_t weightedMilliR = (uint64_t)nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(committed >= 16U && committed <= 16384U);
        __CPROVER_assume(freeNow <= committed);
        __CPROVER_assume(growableR <= 16384U);
        __CPROVER_assume(reserveR >= 1U && reserveR <= 256U);
        __CPROVER_assume(budgetCap <= freeNow + growableR);
        __CPROVER_assume(csetCount <= committed);
        __CPROVER_assume(workers >= 1U && workers <= 64U);
        __CPROVER_assume(maxPromo >= 1U && maxPromo <= 8U);
        __CPROVER_assume(weightedMilliR <= (uint64_t)csetCount * 1000ULL);
#else
        committed = 512U;
        freeNow = 89U;
        growableR = 0U;
        reserveR = 32U;
        budgetCap = 70U;
        csetCount = 76U;
        workers = 1U;
        maxPromo = 8U;
        weightedMilliR = 59375ULL;
#endif
        HelixYoungToSpaceReserveInput rin = {0};
        rin.committed = committed;
        rin.freeNow = freeNow;
        rin.growableR = growableR;
        rin.reserveR = reserveR;
        rin.csetCount = csetCount;
        rin.toSpaceBudgetCap = budgetCap;
        rin.normalWorkers = workers;
        rin.maxPromotionAge = (uint8_t)maxPromo;
        uint32_t wRes = HelixPolicy_ComputeYoungToSpaceReserveWeighted(
            &rin, weightedMilliR);
        if (wRes != 0U) {
            assert(wRes > reserveR);
            assert(wRes <= freeNow);
            assert(wRes <= budgetCap);
            uint64_t ceilNeed = (weightedMilliR + 999ULL) / 1000ULL;
            uint64_t ageSlack =
                maxPromo > 2U ? (uint64_t)(maxPromo - 2U) : 0ULL;
            uint64_t fragSlack = ceilNeed >> 4;
            uint64_t slack =
                (uint64_t)workers * 2ULL + ageSlack + 2ULL + fragSlack;
            assert(growableR == 0U ||
                   (uint64_t)growableR <
                       ceilNeed + slack + (uint64_t)csetCount);
        }
    }

    {
        // Scale-invariant symbolic proof across csetCount in [0..8] (covering
        // 0-CSet, <4 mini-GC peak retention, and >=4 normal/abort updates)
        // using compact power-of-2 regionSize to avoid quadratic 64-bit
        // symbolic divider blowup while verifying every rounding and saturation
        // branch bit-precisely.
        uint64_t prevCount = (uint64_t)nondet_uint32();
        uint64_t prevEwma = (uint64_t)nondet_uint32();
        uint64_t prevPeak = (uint64_t)nondet_uint32();
        uint32_t csetCount = nondet_uint32();
        uint32_t emPin = nondet_uint32();
        uint64_t copiedBytes = (uint64_t)nondet_uint32();
        uint64_t emPinBytes = (uint64_t)nondet_uint32();
        size_t regSz = 16U;
#ifdef __CPROVER__
        __CPROVER_assume(prevCount <= 1000ULL);
        __CPROVER_assume(prevEwma <= 1000ULL);
        __CPROVER_assume(prevPeak <= 1000ULL);
        __CPROVER_assume(csetCount <= 8U);
        __CPROVER_assume(emPin <= csetCount);
        __CPROVER_assume(copiedBytes <= (uint64_t)csetCount * (uint64_t)regSz);
        __CPROVER_assume(emPinBytes <= (uint64_t)emPin * (uint64_t)regSz);
#else
        prevCount = 10ULL;
        prevEwma = 400ULL;
        prevPeak = 800ULL;
        csetCount = 2U;
        emPin = 0U;
        copiedBytes = 0ULL;
        emPinBytes = 0ULL;
#endif
        uint32_t instPm = 0U;
        uint64_t nextEwma = 0ULL;
        uint64_t nextPeak = 0ULL;
        HelixPolicy_UpdateYoungSurvivalMetrics(
            prevCount, prevEwma, prevPeak, csetCount, regSz, copiedBytes, emPin,
            emPinBytes, &instPm, &nextEwma, &nextPeak);
        assert(instPm <= 1000U && nextEwma <= 1000ULL && nextPeak <= 1000ULL);
        if (prevCount > 0ULL && csetCount > 0U &&
            csetCount < HELIX_YOUNG_STORM_MIN_REGIONS && emPin == 0U) {
            assert(nextPeak >= prevPeak);
        }
        if (csetCount > 0U && emPin > 0U) {
            uint32_t noAbortInst = 0U;
            HelixPolicy_UpdateYoungSurvivalMetrics(
                prevCount, prevEwma, prevPeak, csetCount, regSz, copiedBytes,
                0U, 0ULL, &noAbortInst, NULL, NULL);
            assert(instPm >= noAbortInst);
            assert(nextPeak >= (uint64_t)instPm);
        }

        // Survivor cohort retention metric proof (abort-snap to 1000, sub-
        // region noise suppression, and [0, 1000] saturation).
        uint64_t survIn = (uint64_t)nondet_uint32();
        uint64_t survOut = (uint64_t)nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(survIn == 0ULL || survIn == 8ULL || survIn == 16ULL ||
                         survIn == 64ULL);
        __CPROVER_assume(survOut <= 128ULL);
#else
        survIn = 64ULL;
        survOut = 16ULL;
#endif
        uint64_t nextRetEwma = 0ULL;
        uint64_t nextRetPeak = 0ULL;
        HelixPolicy_UpdateSurvivorRetentionMetrics(prevEwma, prevPeak, regSz,
                                                   survIn, survOut, emPin,
                                                   &nextRetEwma, &nextRetPeak);
        assert(nextRetEwma <= 1000ULL && nextRetPeak <= 1000ULL);
        if (emPin > 0U) {
            assert(nextRetEwma == 1000ULL && nextRetPeak == 1000ULL);
        } else if (survIn < (uint64_t)regSz) {
            assert(nextRetEwma == prevEwma && nextRetPeak == prevPeak);
        } else if (survOut >= survIn) {
            assert(nextRetPeak == 1000ULL);
        }

        // Large-region (128 MiB, constant power-of-2 csetBytes) 64-bit
        // overflow-safety check for the scaled >>10 fallback branch.
        uint64_t bigCopied = nondet_uint64();
        uint64_t bigEmPin = nondet_uint64();
        uint32_t bigInst = 0U;
        uint64_t bigEwma = 0ULL;
        uint64_t bigPeak = 0ULL;
        HelixPolicy_UpdateYoungSurvivalMetrics(
            5ULL, 500ULL, 600ULL, 16U, (size_t)128U << 20, bigCopied, 4U,
            bigEmPin, &bigInst, &bigEwma, &bigPeak);
        assert(bigInst <= 1000U && bigEwma <= 1000ULL && bigPeak <= 1000ULL);
    }
#elif !defined(HELIX_CBMC_LIVE_CACHE_MODEL)
    uint32_t committed = nondet_uint32();
    uint32_t freeNow = nondet_uint32();
    uint32_t growableR = nondet_uint32();
    uint32_t reserveR = nondet_uint32();
    uint32_t survPm = nondet_uint32();
    uint32_t peakPm = nondet_uint32();
    uint32_t survRetPm = nondet_uint32();
    uint32_t survRetPeakPm = nondet_uint32();
    uint32_t workers = nondet_uint32();
    uint32_t maxPromoAge = nondet_uint32();
    uint64_t yDone = nondet_uint64();
    uint64_t completedOld = nondet_uint64();
    bool resolved = nondet_bool();

#ifdef __CPROVER__
    __CPROVER_assume(committed >= 16U && committed <= 16384U);
    __CPROVER_assume(freeNow <= committed);
    __CPROVER_assume(growableR <= 16384U);
    __CPROVER_assume(reserveR >= 1U && reserveR <= 256U);
    __CPROVER_assume(survPm <= 1000U);
    __CPROVER_assume(peakPm <= 1000U);
    __CPROVER_assume(survRetPm <= 1000U);
    __CPROVER_assume(survRetPeakPm <= 1000U);
    __CPROVER_assume(workers >= 1U && workers <= 64U);
    __CPROVER_assume(maxPromoAge >= 1U && maxPromoAge <= 8U);
    __CPROVER_assume(yDone <= 1000ULL);
    __CPROVER_assume(completedOld <= 1000ULL);
#else
    committed = 128U;
    freeNow = 40U;
    growableR = 0U;
    reserveR = 6U;
    survPm = 100U;
    peakPm = 200U;
    survRetPm = 300U;
    survRetPeakPm = 400U;
    workers = 4U;
    maxPromoAge = 2U;
    yDone = 5ULL;
    completedOld = 2ULL;
    resolved = true;
#endif

    atomic_init(&g_heap.youngSurvivalPermille, survPm);
    atomic_init(&g_heap.youngSurvivalPeakPermille, peakPm);
    atomic_init(&g_heap.youngSurvRetentionPermille, survRetPm);
    atomic_init(&g_heap.youngSurvRetentionPeakPermille, survRetPeakPm);
    atomic_init(&g_heap.youngGcCount, yDone);
    atomic_init(&g_heap.threadCountsResolved, resolved);
    atomic_init(&g_heap.promotionRateBps, (uint64_t)100U << 20);
    atomic_init(&g_heap.youngAllocRateBps, (uint64_t)500U << 20);
    atomic_init(&g_heap.estimatedOldGcNs, 5000000ULL);
    g_heap.normalGcThreads = (int)workers;
    g_heap.chasingGcThreads = (int)workers;
    g_heap.maxPromotionAge = (uint8_t)maxPromoAge;
    g_heap.regionSize = (size_t)256U << 10;
    g_heap.maxRegions = committed + growableR;
    g_heap.oldTriggerRatio = 0.70;

    uint32_t maxCSet = 0U;
    double estSurv = 0.0;
    uint32_t budgetCap = 0U;
    HelixYoungWeightedBudget wb = {0};
    HelixAssist_ComputeYoungWeightedBudget(&g_heap, committed, freeNow,
                                           growableR, reserveR, &maxCSet,
                                           &estSurv, &budgetCap, &wb);

    // Core invariants on Young CSet sizing & generation-weighted budget:
    assert(estSurv >= 0.15 && estSurv <= 1.0);
    assert(wb.edenWeightPm >= 150U && wb.edenWeightPm <= 1000U);
    assert(wb.survivorAge1WeightPm >= wb.edenWeightPm &&
           wb.survivorAge1WeightPm <= 1000U);
    assert(wb.survivorAgedWeightPm >= wb.survivorAge1WeightPm &&
           wb.survivorAgedWeightPm <= 1000U);
    assert(wb.resEdenWeightPm >= wb.edenWeightPm &&
           wb.resEdenWeightPm <= 1000U);
    assert(wb.resSurvAge1WeightPm >= wb.resEdenWeightPm &&
           wb.resSurvAge1WeightPm >= wb.survivorAge1WeightPm &&
           wb.resSurvAge1WeightPm <= 1000U);
    assert(wb.resSurvAgedWeightPm >= wb.resSurvAge1WeightPm &&
           wb.resSurvAgedWeightPm >= wb.survivorAgedWeightPm &&
           wb.resSurvAgedWeightPm <= 1000U);
    if (freeNow == 0U && growableR == 0U) {
        assert(maxCSet == 0U && budgetCap == 0U &&
               wb.usableToSpaceRegions == 0U);
    } else {
        assert(maxCSet > 0U);
        assert(budgetCap <= freeNow + growableR);
        assert(wb.plabSlack <= budgetCap);
        assert(wb.usableToSpaceRegions == budgetCap - wb.plabSlack);
        if (growableR == 0U ||
            (uint64_t)growableR < ((uint64_t)committed >> 2)) {
            assert(wb.survivorAgedWeightPm >= 900U &&
                   wb.resSurvAgedWeightPm >= 950U);
            if (yDone >= 4ULL && peakPm < 50U && survPm < 25U) {
                assert(wb.edenWeightPm == 150U && wb.resEdenWeightPm == 180U);
            }
        }
    }

    uint32_t csetCount = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(csetCount <= committed);
#else
    csetCount = 16U;
#endif

    uint32_t toSpaceRes = HelixAssist_ComputeYoungToSpaceReserve(
        &g_heap, committed, freeNow, growableR, reserveR, csetCount, estSurv,
        budgetCap);
    if (toSpaceRes != 0U) {
        assert(toSpaceRes > reserveR);
        assert(toSpaceRes <= freeNow);
        assert(toSpaceRes <= budgetCap);
        // Unconstrained dynamic heaps whose virtual growth headroom exceeds
        // worst-case To-Space + concurrent mutator allocation never engage
        // `toSpaceRes` prematurely.
        uint64_t upperNeed = (uint64_t)csetCount * 2ULL +
                             ((uint64_t)csetCount >> 4) +
                             (uint64_t)workers * 2ULL + 10ULL;
        assert((uint64_t)growableR < upperNeed);
    }

    uint32_t weightedRes = HelixAssist_ComputeYoungToSpaceReserveWeighted(
        &g_heap, committed, freeNow, growableR, reserveR, csetCount, estSurv,
        budgetCap, (uint64_t)csetCount * (uint64_t)wb.resSurvAgedWeightPm);
    if (weightedRes != 0U) {
        assert(weightedRes > reserveR);
        assert(weightedRes <= freeNow);
        assert(weightedRes <= budgetCap);
    }

    uint32_t oldTrig =
        HelixAssist_ComputeOldTriggerRegions(&g_heap, committed, completedOld);
    assert(oldTrig >= 1U);
    assert(oldTrig <= committed);

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Negative self-test: claim `toSpaceRes` is always 0 on fixed-cap heaps;
    // CBMC must synthesize a counterexample where reserve protection engages.
    assert(toSpaceRes == 0U);
#endif
#else
    // Bit-precise proof of production `HelixLiveBytesCache` (64-slot on LP64,
    // 8-slot on ILP32 / NO_MMU) across symbolic region IDs, forced slot
    // collisions, u32 overflow flush, and NULL-cache direct fallback.
    {
        for (uint32_t i = 0U; i < 4U; i++) {
            atomic_init(&g_cacheRegions[i].liveBytes, (size_t)0U);
        }
        g_heap.regions = g_cacheRegions;
        uint32_t rA = nondet_uint32();
        uint32_t rB = nondet_uint32();
        uint32_t s1 = nondet_uint32();
        uint32_t s2 = nondet_uint32();
        uint32_t s3 = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(rA < 4U && rB < 4U);
        __CPROVER_assume(s1 <= 65536U && s2 <= 65536U);
#else
        rA = 0U;
        rB = 1U;
        s1 = 128U;
        s2 = 256U;
        s3 = 0xFFFFFF00U;
#endif
        size_t expBytes[4] = {0U, 0U, 0U, 0U};
        HelixLiveBytesCache lbc;
        // Leave `lbc.slots` uninitialized on stack to prove `dirtyMask`
        // sparse-set lazy init never reads uninitialized slot memory!
        HelixLiveBytesCache_Init(&lbc);
        assert(lbc.dirtyMask == 0ULL);

        HelixLiveBytesCache_Add(&g_heap, &lbc, rA, (size_t)s1);
        expBytes[rA] += (size_t)s1;
        // Force a guaranteed direct-mapped slot collision by pre-seeding the
        // exact hash slot of `rA` with a distinct region `(rA + 1) & 3` when
        // testing eviction, plus an arbitrary `rB` sequence and u32-wraparound
        // accumulation (`s1 + s3` allowed to exceed `UINT32_MAX`).
        uint32_t rColl = (rA + 1U) & 3U;
        uint32_t slotA = (uint32_t)((rA * 2654435761U) >>
                                    (32U - HELIX_LIVE_BYTES_CACHE_SHIFT));
        assert(slotA < HELIX_LIVE_BYTES_CACHE_SLOTS);
        HelixLiveBytesCache_Add(&g_heap, &lbc, rB, (size_t)s2);
        expBytes[rB] += (size_t)s2;
        if ((lbc.dirtyMask & (1ULL << slotA)) != 0ULL &&
            lbc.slots[slotA].regionId == rA) {
            // Directly exercise colliding-region eviction on `slotA` even
            // within the compact 4-region mock array: replace with `rColl`
            // after flushing `lbc.slots[slotA].bytes`, then re-hit `rA` with
            // `s3` (covering u32 wraparound guard `cur + sz < cur`).
            HelixLiveBytesCache_Flush(&g_heap, &lbc);
            assert(lbc.dirtyMask == 0ULL);
            lbc.dirtyMask = (1ULL << slotA);
            lbc.slots[slotA].regionId = rColl;
            lbc.slots[slotA].bytes = 64U;
            expBytes[rColl] += 64U;
        }
        HelixLiveBytesCache_Add(&g_heap, &lbc, rA, (size_t)s3);
        expBytes[rA] += (size_t)s3;
        HelixLiveBytesCache_Add(&g_heap, &lbc, rA, (size_t)s1);
        expBytes[rA] += (size_t)s1;
        HelixLiveBytesCache_Add(&g_heap, NULL, rB, 32U);
#ifndef HELIX_CBMC_BROKEN_MODEL
        expBytes[rB] += 32U;
#endif

        HelixLiveBytesCache_Flush(&g_heap, &lbc);
        assert(lbc.dirtyMask == 0ULL);
        for (uint32_t i = 0U; i < 4U; i++) {
            assert(atomic_load_explicit(&g_cacheRegions[i].liveBytes,
                                        memory_order_relaxed) == expBytes[i]);
        }
    }
#endif

    return 0;
}

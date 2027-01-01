#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixPolicy.h"
#ifndef HELIX_POLICY_NO_GROUPING
#include "HelixGrouping.h"
#include <stdlib.h>
#include <string.h>
#endif

size_t HelixPolicy_AbiStructSizes(size_t *outSizes, size_t count) {
    const size_t vals[14] = {
        sizeof(HelixYoungTriggerInput),
        sizeof(HelixYoungBudgetInput),
        sizeof(HelixYoungBudgetOutput),
        sizeof(HelixOldTriggerInput),
        sizeof(HelixTenuringInput),
        (size_t)HELIX_MAX_PROMOTION_AGE,
        (size_t)HELIX_MAX_GROUPS,
        sizeof(HelixWindowClimber),
        (size_t)HELIX_CLIMBER_MAX_OFFSET_PERMILLE,
        (size_t)HELIX_CLIMBER_DEADBAND_PERMILLE,
        (size_t)HELIX_CLIMBER_PROBE_STEP_PERMILLE,
        (size_t)HELIX_CLIMBER_PROBE_INTERVAL,
        sizeof(HelixStallOldPreferenceInput),
        sizeof(HelixAllocEscalationInput),
    };
    if (outSizes != NULL) {
        size_t n = count < 14U ? count : 14U;
        for (size_t i = 0U; i < n; i++) {
            outSizes[i] = vals[i];
        }
    }
    return 14U;
}

uint32_t HelixPolicy_MinFreeReserveForCommitted(uint32_t committed,
                                                uint32_t maxRegions) {
    if (committed < maxRegions) {
        return HELIX_MIN_FREE_RESERVE_REGIONS;
    }
    uint32_t scaled = committed >> 4; // 6.25%
    return scaled > HELIX_MIN_FREE_RESERVE_REGIONS
               ? scaled
               : HELIX_MIN_FREE_RESERVE_REGIONS;
}

uint32_t HelixPolicy_ChooseRegionShiftEx(size_t minHeapBytes,
                                         size_t maxHeapBytes,
                                         size_t configuredRegionSize,
                                         bool allowMicroRegions) {
    const uint32_t minShift = allowMicroRegions
                                  ? HELIX_MICRO_REGION_SHIFT
                                  : HELIX_STANDARD_MIN_REGION_SHIFT;
    size_t targetBytes;
    if (configuredRegionSize > 0U) {
        targetBytes = configuredRegionSize;
    } else {
        size_t avgHeapBytes = (minHeapBytes >> 1) + (maxHeapBytes >> 1);
        targetBytes = avgHeapBytes >> HELIX_TARGET_REGION_COUNT_SHIFT;
        size_t initialCap = minHeapBytes >> HELIX_MIN_INITIAL_REGIONS_SHIFT;
        // A reference array above half a region is allocated straight into an
        // Old space. After its death it still keeps the young objects it
        // points at alive until the next Old GC. With 512 KiB regions that
        // already happens to a hash table above 256 KiB, so a 32 MiB initial
        // heap starts with 32 regions of 1 MiB instead of 64 smaller ones.
        if (minHeapBytes >= HELIX_LARGE_INITIAL_REGION_MIN_HEAP &&
            initialCap < HELIX_LARGE_INITIAL_REGION_BYTES) {
            initialCap = HELIX_LARGE_INITIAL_REGION_BYTES;
        }
        if (initialCap > 0U && targetBytes > initialCap) {
            targetBytes = initialCap;
        }
        if (allowMicroRegions && maxHeapBytes <= ((size_t)16U << 20)) {
            // 32-bit / Playdate / MCU micro-regions (16-64 KiB on 1-16 MiB
            // heaps): yields 64-256 regions with ~0.2% descriptor overhead and
            // cuts pin/grouping quantization waste 2-8x vs 128 KiB regions.
            if (maxHeapBytes <= ((size_t)2U << 20)) {
                targetBytes = ((size_t)16U << 10);
            } else if (maxHeapBytes <= ((size_t)8U << 20)) {
                targetBytes = ((size_t)32U << 10);
            } else {
                targetBytes = ((size_t)64U << 10);
            }
        } else {
            // Compact <= 16 MB heaps use 128 KB regions (128 regions at 16 MB,
            // 32-64 regions at 4-8 MB) to halve pin & grouping quantization
            // waste; >= 32 MB heaps keep >= 256 KB regions to minimize
            // region-loop work.
            if (maxHeapBytes > ((size_t)16U << 20) &&
                targetBytes < ((size_t)256U << 10)) {
                targetBytes = ((size_t)256U << 10);
            }
        }
        // >= 16 GiB elastic server heaps (minHeap >= 128 MiB) enforce an
        // 8,192-region ceiling floor (`maxHeapBytes >> 13`: >= 2 MiB @ 16G,
        // >= 4 MiB @ 32G, >= 8 MiB @ 64G, >= 16 MiB @ 128G, capped at 128 MiB)
        // so server workloads retain 2 MiB+ THP-aligned regions and <= 8,192
        // STW region walks, while small-initial CLIs (32-64 MiB on large-RAM
        // hosts) keep 1 MiB regions and >= 32 of them initially.
        if (((uint64_t)maxHeapBytes >> 30) >= 16ULL &&
            minHeapBytes >= ((size_t)128U << 20)) {
            size_t largeFloor = maxHeapBytes >> 13;
            if (targetBytes < largeFloor) {
                targetBytes = largeFloor;
            }
        }
    }

    uint32_t shift = minShift;
    while (shift < HELIX_MAX_REGION_SHIFT &&
           ((size_t)1U << shift) < targetBytes) {
        shift++;
    }

    // Ensure maxRegions fits within 16-bit CRDT region IDs (up to 8 TB at
    // 128 MB regions; larger heaps gracefully overflow CRDT to -1).
    while (shift < HELIX_MAX_REGION_SHIFT &&
           (maxHeapBytes >> shift) > HELIX_CRDT_MAX_REGIONS) {
        shift++;
    }
    return shift;
}

uint32_t HelixPolicy_ChooseRegionShift(size_t minHeapBytes, size_t maxHeapBytes,
                                       size_t configuredRegionSize) {
#if (UINTPTR_MAX == UINT32_MAX) || defined(SCALANATIVE_GC_HELIX_NO_MMU) ||     \
    defined(SCALANATIVE_GC_HELIX_EMBEDDED) || defined(TARGET_PLAYDATE)
    return HelixPolicy_ChooseRegionShiftEx(minHeapBytes, maxHeapBytes,
                                           configuredRegionSize, true);
#else
    return HelixPolicy_ChooseRegionShiftEx(minHeapBytes, maxHeapBytes,
                                           configuredRegionSize, false);
#endif
}

bool HelixPolicy_HasUsableRecycledGapHeadroom(size_t recycledGapBytes,
                                              size_t tlabMinRefillSize,
                                              uint32_t recycledGapMisses) {
    return recycledGapBytes >= tlabMinRefillSize && recycledGapMisses < 4U;
}

bool HelixPolicy_ShouldTriggerYoungGC(const HelixYoungTriggerInput *in) {
    if (in == NULL || in->committed == 0U || in->youngR == 0U ||
        in->regionSize == 0U) {
        return false;
    }
    if (in->hasUsableRecycledGaps != 0U) {
        return false;
    }
    if (in->youngTriggerExplicit != 0U) {
        return ((double)in->youngR / (double)in->committed) >=
               in->youngTriggerRatio;
    }
    uint32_t reserveR =
        HelixPolicy_MinFreeReserveForCommitted(in->committed, in->maxRegions);
    uint32_t effectiveMaxR =
        (in->softMaxCeiling > 0U && in->softMaxCeiling < in->maxRegions)
            ? in->softMaxCeiling
            : in->maxRegions;
    uint64_t growthThresh = ((uint64_t)effectiveMaxR * 3ULL) / 4ULL;
    bool hasGrowthHeadroom = (uint64_t)in->committed < growthThresh;
    uint32_t evacuableYoungR =
        in->youngR > in->pinnedYoung ? (in->youngR - in->pinnedYoung) : 0U;
    if (in->stressEvacEnabled != 0U && evacuableYoungR >= 2U) {
        return true;
    }
    uint64_t reserveLimit = (uint64_t)reserveR + 2ULL;
    if ((uint64_t)in->freeR <= reserveLimit) {
        if (evacuableYoungR > 0U) {
            // Avoid machine-gunning 1-3 region Young GCs (each costing 2 STW
            // handshakes and ticking survivor age every <1 ms -> premature
            // promotion cascade) while free headroom is still above reserveR
            // and Old GC is already reclaiming regions.
            if (in->oldGcActive != 0U &&
                (uint64_t)in->freeR > (uint64_t)reserveR &&
                evacuableYoungR < HELIX_YOUNG_STORM_MIN_REGIONS) {
                return false;
            }
            return true;
        }
        return in->consecutiveYoungSkips == 0U && !hasGrowthHeadroom &&
               in->oldGcActive == 0U;
    }

    uint64_t availR64 = (uint64_t)in->youngR + (uint64_t)in->freeR;
    uint32_t nurseryCapR = UINT32_MAX;
    uint64_t autoCapBytes = 0ULL;
    if (in->maxYoungCapRegions > 0U) {
        nurseryCapR = in->maxYoungCapRegions < 8U ? 8U : in->maxYoungCapRegions;
    } else if (in->maxYoungRatioExplicit == 0U && in->regionShift < 63U) {
        uint64_t heapMax64 = (uint64_t)in->heapMaxBytes;
        autoCapBytes =
            (heapMax64 > (32ULL << 30))
                ? (8ULL << 30)
                : ((heapMax64 > (16ULL << 30)) ? (4ULL << 30) : (2ULL << 30));
        uint64_t capR64 = autoCapBytes >> in->regionShift;
        if (capR64 >= 8ULL && capR64 <= (uint64_t)UINT32_MAX) {
            nurseryCapR = (uint32_t)capR64;
        }
    }

    if (in->youngGcCount == 0ULL) {
        if (in->pinnedYoung > 0U && evacuableYoungR < 4U) {
            return false;
        }
        // Cold-start calibration cap: never allow Young GC #0 to bypass
        // `nurseryCapR` (explicit `maxYoungCapRegions` or auto 2/4/8 GiB
        // large-heap ceiling). In auto mode (`maxYoungCapRegions == 0U` and
        // `maxYoungRatioExplicit == 0U`) on >= 4 GiB heaps, cap Young GC #0 at
        // `autoCapBytes / 2` (1 GiB @ 4-16G, 2 GiB @ 32G, 4 GiB @ 64G+) so
        // `youngSurvivalPermille` and `estimatedYoungGcNs` are calibrated
        // before multi-GB 100%-live prefill bursts accumulate; explicit user
        // `maxYoungCapRegions` always takes precedence.
        uint32_t coldCapR = nurseryCapR;
#if SIZE_MAX > UINT32_MAX
        if (in->maxYoungCapRegions == 0U && in->maxYoungRatioExplicit == 0U &&
            (uint64_t)in->heapMaxBytes >= ((uint64_t)4ULL << 30) &&
            autoCapBytes > 0ULL) {
            uint64_t calibCapR64 = (autoCapBytes >> 1) >> in->regionShift;
            if (calibCapR64 >= 8ULL && calibCapR64 < (uint64_t)coldCapR) {
                coldCapR = (uint32_t)calibCapR64;
            }
        }
#endif
        if (coldCapR != UINT32_MAX && evacuableYoungR >= coldCapR) {
            return true;
        }
        double initRatio =
            hasGrowthHeadroom ? in->maxYoungRatio : in->youngTriggerRatio;
        return availR64 > 0ULL &&
               ((double)in->youngR / (double)availR64) >= initRatio;
    }
    if (evacuableYoungR < 4U) {
        return false;
    }

    if (hasGrowthHeadroom) {
        double effGrowthRatio = in->maxYoungRatio;
        bool ultraEphemeral =
            (in->maxYoungRatioExplicit == 0U && in->youngGcCount >= 4ULL &&
             in->youngSurvivalPermille < 25U &&
             in->youngSurvivalPeakPermille < 50U);
        if (ultraEphemeral && effGrowthRatio >= 0.50 && effGrowthRatio < 0.60) {
            effGrowthRatio = 0.60;
        }
        double rawTarget = (double)availR64 * effGrowthRatio;
        uint32_t targetYoungR =
            !(rawTarget > 0.0)
                ? 0U
                : (rawTarget >= (double)UINT32_MAX ? UINT32_MAX
                                                   : (uint32_t)rawTarget);
        if ((uint64_t)in->committed < (uint64_t)in->minRegions * 4ULL) {
            double rawWarm = (double)in->committed * effGrowthRatio;
            uint32_t warmTarget =
                !(rawWarm > 0.0)
                    ? 0U
                    : (rawWarm >= (double)UINT32_MAX ? UINT32_MAX
                                                     : (uint32_t)rawWarm);
            if (warmTarget > targetYoungR) {
                targetYoungR = warmTarget;
            }
        }
        if (targetYoungR > nurseryCapR) {
            targetYoungR = nurseryCapR;
        }
        if (targetYoungR < 8U) {
            targetYoungR = 8U;
        }
        int32_t effClimberOff = in->climberOffsetPermille;
        if (ultraEphemeral && effClimberOff < 0) {
            effClimberOff = 0;
        }
        if (effClimberOff != 0 && in->maxYoungRatioExplicit == 0U) {
            uint32_t climbMax = nurseryCapR >= 8U ? nurseryCapR : 8U;
            targetYoungR = HelixPolicy_ApplyClimberYoungTarget(
                targetYoungR, 8U, climbMax, effClimberOff);
        }
        // Keep `targetYoungR` <= 62% of committed non-Old space (with >=
        // max(reserveLimit, 32) free regions remaining at trigger), while never
        // tightening below the baseline 50% growth target on small heaps.
        if (ultraEphemeral) {
            uint64_t baseHalf64 = availR64 >> 1;
            uint64_t pctCap64 = (availR64 * 62ULL) / 100ULL;
            uint64_t runwayFloor64 =
                reserveLimit > 32ULL ? reserveLimit : 32ULL;
            uint64_t safeTarget64 =
                availR64 > runwayFloor64 ? (availR64 - runwayFloor64) : 8ULL;
            if (safeTarget64 < baseHalf64) {
                safeTarget64 = baseHalf64;
            }
            if (pctCap64 < safeTarget64) {
                safeTarget64 = pctCap64;
            }
            if (safeTarget64 < (uint64_t)targetYoungR) {
                targetYoungR =
                    safeTarget64 > 8ULL ? (uint32_t)safeTarget64 : 8U;
            }
        }
        return evacuableYoungR >= targetYoungR;
    }

    double ewmaSurv = (double)in->youngSurvivalPermille / 1000.0;
    double peakSurv = (double)in->youngSurvivalPeakPermille / 1000.0;
    double rawSurv = ewmaSurv > peakSurv ? ewmaSurv : peakSurv;

    uint64_t evacAvailR64 = (uint64_t)evacuableYoungR + (uint64_t)in->freeR;
    double rawMinYoung = (double)evacAvailR64 * in->minYoungRatio;
    uint32_t minYoungR =
        !(rawMinYoung > 0.0)
            ? 0U
            : (rawMinYoung >= (double)UINT32_MAX ? UINT32_MAX
                                                 : (uint32_t)rawMinYoung);
    uint32_t minCapR = nurseryCapR >> 1;
    if (minCapR >= 4U && minYoungR > minCapR) {
        minYoungR = minCapR;
    }
    if (minYoungR < 4U) {
        minYoungR = 4U;
    }
    if (evacuableYoungR < minYoungR) {
        return false;
    }
    bool ephemeralSteady = (ewmaSurv < 0.20 && peakSurv < 0.35);
    double effMaxYoungRatio = in->maxYoungRatio;
    if (!hasGrowthHeadroom && in->maxYoungRatioExplicit == 0U &&
        in->youngGcCount >= 4ULL && ewmaSurv < 0.025 && peakSurv < 0.05 &&
        effMaxYoungRatio >= 0.50 && effMaxYoungRatio < 0.58) {
        effMaxYoungRatio = 0.58;
    }
    double rawMaxYoung = (double)evacAvailR64 * effMaxYoungRatio;
    uint32_t maxYoungR =
        !(rawMaxYoung > 0.0)
            ? 0U
            : (rawMaxYoung >= (double)UINT32_MAX ? UINT32_MAX
                                                 : (uint32_t)rawMaxYoung);
    if (maxYoungR > nurseryCapR) {
        maxYoungR = nurseryCapR;
    }
    if (maxYoungR < 8U) {
        maxYoungR = 8U;
    }
    if (in->climberOffsetPermille != 0 && in->maxYoungRatioExplicit == 0U) {
        uint32_t climbMin = minYoungR > 8U ? minYoungR : 8U;
        uint32_t climbMax = nurseryCapR >= climbMin ? nurseryCapR : climbMin;
        if (evacAvailR64 > reserveLimit) {
            uint64_t safeHeadroom64 = evacAvailR64 - reserveLimit;
            if (safeHeadroom64 < (uint64_t)climbMax) {
                climbMax = safeHeadroom64 > (uint64_t)climbMin
                               ? (uint32_t)safeHeadroom64
                               : climbMin;
            }
        }
        // On capped heaps (`!hasGrowthHeadroom`), keep climber-expanded nursery
        // <= 65% of available non-Old space so at least 35% remains free at
        // trigger (covering `activeYoungToSpaceReserve` + concurrent mutator
        // allocation runway without triggering `young_gc` allocation stalls).
        if (effMaxYoungRatio <= 0.65) {
            uint64_t runwayCap64 = (evacAvailR64 * 65ULL) / 100ULL;
            if (runwayCap64 < (uint64_t)climbMax) {
                climbMax = runwayCap64 > (uint64_t)climbMin
                               ? (uint32_t)runwayCap64
                               : climbMin;
            }
        }
        maxYoungR = HelixPolicy_ApplyClimberYoungTarget(
            maxYoungR, climbMin, climbMax, in->climberOffsetPermille);
    }
    if (evacuableYoungR >= maxYoungR) {
        return true;
    }

    double spikeFactor = rawSurv >= 0.35 ? 1.25 : 2.0;
    double estSurv = rawSurv * spikeFactor;
    if (!hasGrowthHeadroom && in->maxYoungRatioExplicit == 0U &&
        in->committed <= 2048U && in->youngGcCount <= 3ULL && rawSurv >= 0.05 &&
        estSurv < 0.45) {
        estSurv = 0.45;
    }
    if (estSurv < 0.05) {
        estSurv = 0.05;
    }
    if (estSurv > 1.0) {
        estSurv = 1.0;
    }

    double regSize = (double)in->regionSize;
    double youngBytes = (double)evacuableYoungR * regSize;
    double availBytes = (double)evacAvailR64 * regSize;
    double totalFreeBytes = (double)in->freeR * regSize;
    double usableFreeBytes =
        in->freeR > reserveR ? (double)(in->freeR - reserveR) * regSize : 0.0;

    double estToSpace = youngBytes * estSurv;
    if (estToSpace < regSize) {
        estToSpace = regSize;
    }

    uint64_t estGcNs = in->estimatedYoungGcNs;
    if (!ephemeralSteady && in->maxRecentYoungGcNs > estGcNs) {
        estGcNs = in->maxRecentYoungGcNs;
    }
    double mutatorCapFrac = ephemeralSteady ? 0.25 : 0.40;
    double estMutatorAlloc =
        (double)in->youngAllocRateBps * ((double)estGcNs / 1e9) * 1.5;
    if (estMutatorAlloc > availBytes * mutatorCapFrac) {
        estMutatorAlloc = availBytes * mutatorCapFrac;
    }

    double minHeadroom = availBytes * 0.12;
    if (minHeadroom < 2.0 * regSize) {
        minHeadroom = 2.0 * regSize;
    }
    double neededHeadroom =
        estMutatorAlloc > minHeadroom ? estMutatorAlloc : minHeadroom;

    return (neededHeadroom >= usableFreeBytes) ||
           ((estToSpace + neededHeadroom) >= totalFreeBytes);
}

void HelixPolicy_ComputeYoungCSetBudget(const HelixYoungBudgetInput *in,
                                        HelixYoungBudgetOutput *out) {
    uint64_t totalFreeHeadroom64 =
        (uint64_t)in->freeNow + (uint64_t)in->growableR;
    uint32_t totalFreeHeadroom = totalFreeHeadroom64 > (uint64_t)UINT32_MAX
                                     ? UINT32_MAX
                                     : (uint32_t)totalFreeHeadroom64;
    if (totalFreeHeadroom == 0U) {
        out->maxYoungCSet = 0U;
        out->estSurv = 1.0;
        out->toSpaceBudgetCap = 0U;
        return;
    }
    if (totalFreeHeadroom >= in->committed) {
        double estFast = (double)in->youngSurvivalPermille / 1000.0;
        double minFastFloor = (in->youngGcCount == 0ULL) ? 0.55 : 0.15;
        if (estFast < minFastFloor) {
            estFast = minFastFloor;
        }
        if (estFast > 1.0) {
            estFast = 1.0;
        }
        out->maxYoungCSet = UINT32_MAX;
        out->estSurv = estFast;
        out->toSpaceBudgetCap = totalFreeHeadroom;
        return;
    }

    double ewmaSurv = (double)in->youngSurvivalPermille / 1000.0;
    double peakSurv = (double)in->youngSurvivalPeakPermille / 1000.0;
    double estSurv = ewmaSurv * 1.5;
    if (peakSurv > estSurv) {
        estSurv = peakSurv;
    }

    // Treat heaps within 25% of `maxRegions` (e.g. right after TryShrinkTail
    // trims 3..200 tail regions below `maxRegions`) identically to fixed-cap
    // heaps so Young CSet sizing never falls off a binary cliff from 0.50 down
    // to 0.15 when virtual growth headroom is nearly exhausted.
    bool nearMaxCap = (in->growableR == 0U) || ((uint64_t)in->growableR <
                                                ((uint64_t)in->committed >> 2));

    double floorSurv;
    if (in->youngGcCount == 0ULL) {
        // Cold-start cycle #0 has no empirical survival history yet: on fixed
        // or near-ceiling heaps (`nearMaxCap`) where virtual growth cannot
        // absorb a 100%-live prefill burst, enforce `floorSurv = 1.0` so
        // `maxYoungCSet <= usableToSpace` guarantees zero Young Evac Abort.
        floorSurv = nearMaxCap ? 1.0 : 0.55;
    } else if (nearMaxCap && in->committed <= 512U &&
               in->maxPromotionAge <= 2U && in->youngGcCount >= 4ULL &&
               peakSurv < 0.25 && ewmaSurv < 0.15) {
        floorSurv = 0.20;
    } else if (nearMaxCap && in->committed <= 512U &&
               in->maxPromotionAge <= 2U && in->youngGcCount >= 4ULL &&
               peakSurv < 0.35) {
        floorSurv = 0.35;
    } else if (nearMaxCap && in->committed <= 2048U) {
        floorSurv = 0.50;
    } else if (nearMaxCap) {
        floorSurv = 0.30;
    } else {
        floorSurv = 0.15;
    }
    if (estSurv < floorSurv) {
        estSurv = floorSurv;
    }
    if (estSurv > 1.0) {
        estSurv = 1.0;
    }

    uint32_t guaranteedToSpace =
        totalFreeHeadroom < in->reserveR ? totalFreeHeadroom : in->reserveR;
    uint32_t sharedHeadroom = totalFreeHeadroom > in->reserveR
                                  ? (totalFreeHeadroom - in->reserveR)
                                  : 0U;
    uint32_t gcShare =
        nearMaxCap ? (uint32_t)(((uint64_t)sharedHeadroom * 2ULL) / 3ULL)
                   : (sharedHeadroom >> 1);
    uint32_t toSpaceBudget = guaranteedToSpace + gcShare;

    uint32_t plabSlack = 0U;
    if (nearMaxCap && toSpaceBudget >= 8U) {
        uint32_t workers = in->normalWorkers > 0U ? in->normalWorkers : 1U;
        uint32_t ageSlack =
            in->maxPromotionAge > 2U ? (in->maxPromotionAge - 2U) : 0U;
        // Account for chasing-mode worker expansion (`2 * normalWorkers`),
        // age-stratified survivor pools, and `6.25%` (`toSpaceBudget >> 4`)
        // dual-pool (`OLD`/`OLD_LEAF`/`SURVIVOR`) PLAB tail fragmentation,
        // capped at 25% of `toSpaceBudget` so >= 75% remains usable To-Space.
        uint64_t fragSlack = (uint64_t)(toSpaceBudget >> 4);
        uint64_t slack64 =
            (uint64_t)workers * 2ULL + (uint64_t)ageSlack + 2ULL + fragSlack;
        uint32_t maxSlack = toSpaceBudget >> 2;
        plabSlack = slack64 > (uint64_t)maxSlack ? maxSlack : (uint32_t)slack64;
    }
    uint32_t usableToSpace =
        toSpaceBudget > plabSlack ? (toSpaceBudget - plabSlack) : 0U;

    double rawMaxCSet = (double)usableToSpace / estSurv;
    uint32_t maxCSet = !(rawMaxCSet > 0.0) ? 0U
                                           : (rawMaxCSet >= (double)UINT32_MAX
                                                  ? UINT32_MAX
                                                  : (uint32_t)rawMaxCSet);
    uint32_t minCSet = totalFreeHeadroom >= 4U ? 4U : totalFreeHeadroom;
    if (maxCSet < minCSet) {
        maxCSet = minCSet;
    }

    out->maxYoungCSet = maxCSet;
    out->estSurv = estSurv;
    out->toSpaceBudgetCap = toSpaceBudget;
}

static double helixYoungReserveSpikeFloor(uint32_t committed,
                                          uint8_t maxPromotionAge,
                                          uint64_t youngGcCount,
                                          double ewmaSurv, double peakSurv) {
    if (committed <= 512U && maxPromotionAge <= 2U && youngGcCount >= 4ULL &&
        peakSurv < 0.25 && ewmaSurv < 0.15) {
        return 0.24;
    }
    if (committed <= 512U && maxPromotionAge <= 2U && youngGcCount >= 4ULL &&
        peakSurv < 0.35) {
        return 0.40;
    }
    if (committed <= 2048U) {
        return 0.55;
    }
    return 0.35;
}

void HelixPolicy_ComputeYoungWeightedBudget(
    const HelixYoungBudgetInput *in, const HelixYoungBudgetOutput *baseOut,
    uint32_t survRetentionPermille, uint32_t survRetentionPeakPermille,
    HelixYoungWeightedBudget *out) {
    if (out == NULL) {
        return;
    }
    out->edenWeightPm = 1000U;
    out->survivorAge1WeightPm = 1000U;
    out->survivorAgedWeightPm = 1000U;
    out->resEdenWeightPm = 1000U;
    out->resSurvAge1WeightPm = 1000U;
    out->resSurvAgedWeightPm = 1000U;
    out->plabSlack = 0U;
    out->plabSlackRaw = 0U;
    out->usableToSpaceRegions = 0U;
    out->minCSet = 0U;
    out->usableToSpaceMilliR = 0ULL;
    out->applyWeightedCap = 0U;
    if (in == NULL || baseOut == NULL) {
        return;
    }

    uint64_t totalFreeHeadroom64 =
        (uint64_t)in->freeNow + (uint64_t)in->growableR;
    uint32_t totalFreeHeadroom = totalFreeHeadroom64 > (uint64_t)UINT32_MAX
                                     ? UINT32_MAX
                                     : (uint32_t)totalFreeHeadroom64;
    if (totalFreeHeadroom == 0U) {
        return;
    }

    bool nearMaxCap = (in->growableR == 0U) || ((uint64_t)in->growableR <
                                                ((uint64_t)in->committed >> 2));
    uint32_t ewmaPm =
        in->youngSurvivalPermille > 1000U ? 1000U : in->youngSurvivalPermille;
    uint32_t peakPm = in->youngSurvivalPeakPermille > 1000U
                          ? 1000U
                          : in->youngSurvivalPeakPermille;
    uint32_t edenRawPm = (ewmaPm * 3U + 1U) >> 1;
    if (peakPm > edenRawPm) {
        edenRawPm = peakPm;
    }
    if (edenRawPm > 1000U) {
        edenRawPm = 1000U;
    }

    // Because Survivors are now priced explicitly by age tier and measured
    // cohort retention, Eden does not need to carry the blended-Survivor 0.50
    // worst-case floor when recent Young survival is demonstrably low.
    uint32_t edenFloorPm;
    if (in->youngGcCount == 0ULL) {
        edenFloorPm = nearMaxCap ? 1000U : 550U;
    } else if (nearMaxCap && in->youngGcCount >= 4ULL && peakPm < 50U &&
               ewmaPm < 25U) {
        edenFloorPm = 150U;
    } else if (nearMaxCap && in->youngGcCount >= 4ULL && peakPm < 250U &&
               ewmaPm < 150U) {
        edenFloorPm = 200U;
    } else if (nearMaxCap && in->committed <= 2048U &&
               in->youngGcCount >= 4ULL && peakPm < 350U) {
        edenFloorPm = 350U;
    } else if (nearMaxCap && in->committed <= 2048U) {
        edenFloorPm = 450U;
    } else if (nearMaxCap) {
        edenFloorPm = 300U;
    } else {
        edenFloorPm = 150U;
    }
    uint32_t edenPm = edenRawPm > edenFloorPm ? edenRawPm : edenFloorPm;
    if (edenPm < 150U) {
        edenPm = 150U;
    }
    if (edenPm > 1000U) {
        edenPm = 1000U;
    }

    uint32_t resEdenFloorPm;
    if (in->youngGcCount >= 4ULL && peakPm < 50U && ewmaPm < 25U) {
        resEdenFloorPm = 180U;
    } else if (in->youngGcCount >= 4ULL && peakPm < 250U && ewmaPm < 150U) {
        resEdenFloorPm = 240U;
    } else if (in->committed <= 2048U && in->youngGcCount >= 4ULL &&
               peakPm < 350U) {
        resEdenFloorPm = 400U;
    } else if (in->committed <= 2048U) {
        resEdenFloorPm = 500U;
    } else {
        resEdenFloorPm = 350U;
    }
    uint32_t resEdenPm = edenPm > resEdenFloorPm ? edenPm : resEdenFloorPm;
    if (resEdenPm > 1000U) {
        resEdenPm = 1000U;
    }

    uint32_t survRetEwma =
        survRetentionPermille > 1000U ? 1000U : survRetentionPermille;
    uint32_t survRetPeak =
        survRetentionPeakPermille > 1000U ? 1000U : survRetentionPeakPermille;
    uint32_t retBurst = (survRetEwma * 5U + 3U) / 4U;
    if (retBurst > 1000U) {
        retBurst = 1000U;
    }
    uint32_t estSurvRetPm = survRetPeak > retBurst ? survRetPeak : retBurst;

    // Age-1 Survivors often hold short request-scoped cohorts whose survival
    // tracks measured cohort retention (`estSurvRetPm`), avoiding premature
    // partial CSets and reserve inflation on streaming workloads. Aged
    // Survivors (`age >= 2`) have already survived two Young collections and
    // routinely retain 90-100% occupancy into promotion, so budget them
    // conservatively on near-cap heaps to prevent To-Space evacuation aborts.
    uint32_t age1Floor = nearMaxCap ? 450U : 400U;
    uint32_t survAge1Pm = estSurvRetPm > age1Floor ? estSurvRetPm : age1Floor;
    if (survAge1Pm < edenPm) {
        survAge1Pm = edenPm;
    }
    if (survAge1Pm > 1000U) {
        survAge1Pm = 1000U;
    }
    uint32_t resAge1Floor = nearMaxCap ? 500U : 450U;
    uint32_t resSurvAge1Pm =
        estSurvRetPm > resAge1Floor ? estSurvRetPm : resAge1Floor;
    if (resSurvAge1Pm < resEdenPm) {
        resSurvAge1Pm = resEdenPm;
    }
    if (resSurvAge1Pm < survAge1Pm) {
        resSurvAge1Pm = survAge1Pm;
    }
    if (resSurvAge1Pm > 1000U) {
        resSurvAge1Pm = 1000U;
    }

    uint32_t agedFloor =
        nearMaxCap ? (estSurvRetPm >= 750U ? 1000U : 900U) : 800U;
    uint32_t survAgedPm = survAge1Pm > agedFloor ? survAge1Pm : agedFloor;
    if (survAgedPm > 1000U) {
        survAgedPm = 1000U;
    }
    uint32_t resAgedFloor =
        nearMaxCap ? (estSurvRetPm >= 750U ? 1000U : 950U) : 850U;
    uint32_t resSurvAgedPm =
        resSurvAge1Pm > resAgedFloor ? resSurvAge1Pm : resAgedFloor;
    if (resSurvAgedPm < survAgedPm) {
        resSurvAgedPm = survAgedPm;
    }
    if (resSurvAgedPm > 1000U) {
        resSurvAgedPm = 1000U;
    }

    uint32_t workers = in->normalWorkers > 0U ? in->normalWorkers : 1U;
    uint32_t ageSlack =
        in->maxPromotionAge > 2U ? (uint32_t)(in->maxPromotionAge - 2U) : 0U;
    uint64_t rawSlack64 = (uint64_t)workers + (uint64_t)ageSlack + 2ULL;
    uint32_t plabSlackRaw =
        rawSlack64 > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)rawSlack64;
    uint32_t plabSlack = 0U;
    if (nearMaxCap && baseOut->toSpaceBudgetCap >= 8U) {
        uint32_t maxSlack = baseOut->toSpaceBudgetCap >> 2;
        plabSlack = rawSlack64 > (uint64_t)maxSlack ? maxSlack : plabSlackRaw;
    }
    uint32_t usableR = baseOut->toSpaceBudgetCap > plabSlack
                           ? (baseOut->toSpaceBudgetCap - plabSlack)
                           : 0U;

    out->edenWeightPm = edenPm;
    out->survivorAge1WeightPm = survAge1Pm;
    out->survivorAgedWeightPm = survAgedPm;
    out->resEdenWeightPm = resEdenPm;
    out->resSurvAge1WeightPm = resSurvAge1Pm;
    out->resSurvAgedWeightPm = resSurvAgedPm;
    out->plabSlack = plabSlack;
    out->plabSlackRaw = plabSlackRaw;
    out->usableToSpaceRegions = usableR;
    out->minCSet = totalFreeHeadroom >= 4U ? 4U : totalFreeHeadroom;
    out->usableToSpaceMilliR = (uint64_t)usableR * 1000ULL;
    out->applyWeightedCap =
        (nearMaxCap && totalFreeHeadroom < in->committed) ? 1U : 0U;
}

uint32_t HelixPolicy_RegionWeightedMilliR(size_t usedBytes, size_t regionSize,
                                          uint32_t weightPm) {
    if (usedBytes == 0U || regionSize == 0U || weightPm == 0U) {
        return 0U;
    }
    if (weightPm > 1000U) {
        weightPm = 1000U;
    }
    uint32_t usedMilliR;
    if (usedBytes >= regionSize) {
        usedMilliR = 1000U;
    } else {
        uint64_t u64 = (uint64_t)usedBytes;
        uint64_t r64 = (uint64_t)regionSize;
        if (u64 <= (UINT64_MAX - r64) / 1000ULL) {
            usedMilliR = (uint32_t)((u64 * 1000ULL + r64 - 1ULL) / r64);
        } else {
            usedMilliR = 1000U;
        }
        if (usedMilliR == 0U) {
            usedMilliR = 1U;
        }
        if (usedMilliR > 1000U) {
            usedMilliR = 1000U;
        }
    }
    uint32_t cost = (usedMilliR * weightPm + 999U) / 1000U;
    if (cost == 0U) {
        cost = 1U;
    }
    return cost <= 1000U ? cost : 1000U;
}

void HelixPolicy_SplitYoungWeightedBudget(uint64_t usableToSpaceMilliR,
                                          uint64_t totalEdenDemandMilliR,
                                          uint64_t totalSurvDemandMilliR,
                                          uint64_t *outEdenBudgetMilliR,
                                          uint64_t *outSurvBudgetMilliR) {
    uint64_t edenB = 0ULL;
    uint64_t survB = 0ULL;
    if (usableToSpaceMilliR > 0ULL) {
        if (totalEdenDemandMilliR <= usableToSpaceMilliR &&
            totalSurvDemandMilliR <=
                usableToSpaceMilliR - totalEdenDemandMilliR) {
            // Everything fits safely within To-Space headroom.
            edenB = totalEdenDemandMilliR;
            survB = totalSurvDemandMilliR;
        } else if (totalSurvDemandMilliR == 0ULL) {
            edenB = usableToSpaceMilliR;
        } else if (totalEdenDemandMilliR == 0ULL) {
            survB = usableToSpaceMilliR;
        } else if (usableToSpaceMilliR < 4000ULL) {
            // Very tight headroom (< 4 regions): avoid splitting a single
            // region below 1000 milliregions so at least one whole region can
            // always be admitted.
            edenB = totalEdenDemandMilliR < usableToSpaceMilliR
                        ? totalEdenDemandMilliR
                        : usableToSpaceMilliR;
            survB = usableToSpaceMilliR - edenB;
        } else {
            // Prioritize high-yield Eden reclamation while reserving at least
            // 25% (>= 1 full region) for Survivor forward progress so aged
            // Survivors never starve across consecutive partial Young GCs.
            uint64_t survFloor = usableToSpaceMilliR >> 2;
            if (totalSurvDemandMilliR < survFloor) {
                survFloor = totalSurvDemandMilliR;
            }
            uint64_t maxEden = usableToSpaceMilliR - survFloor;
            edenB = totalEdenDemandMilliR < maxEden ? totalEdenDemandMilliR
                                                    : maxEden;
            survB = usableToSpaceMilliR - edenB;
        }
    }
    if (outEdenBudgetMilliR != NULL) {
        *outEdenBudgetMilliR = edenB;
    }
    if (outSurvBudgetMilliR != NULL) {
        *outSurvBudgetMilliR = survB;
    }
}

uint32_t HelixPolicy_ComputeYoungToSpaceReserve(
    const HelixYoungToSpaceReserveInput *in) {
    if (in->toSpaceBudgetCap <= in->reserveR || in->csetCount == 0U) {
        return 0U;
    }
    double ewmaSurvRes = (double)in->youngSurvivalPermille / 1000.0;
    double peakSurvRes = (double)in->youngSurvivalPeakPermille / 1000.0;
    double spikeFloor =
        helixYoungReserveSpikeFloor(in->committed, in->maxPromotionAge,
                                    in->youngGcCount, ewmaSurvRes, peakSurvRes);
    double resSurv = in->estSurv > spikeFloor ? in->estSurv : spikeFloor;
    if (resSurv > 1.0) {
        resSurv = 1.0;
    }
    double exactNeed = (double)in->csetCount * resSurv;
    uint64_t ceilNeed = exactNeed >= (double)UINT32_MAX ? (uint64_t)UINT32_MAX
                                                        : (uint64_t)exactNeed;
    if ((double)ceilNeed < exactNeed && ceilNeed < (uint64_t)UINT32_MAX) {
        ceilNeed++;
    }
    uint32_t workers = in->normalWorkers > 0U ? in->normalWorkers : 1U;
    uint32_t ageSlack =
        in->maxPromotionAge > 2U ? (in->maxPromotionAge - 2U) : 0U;
    uint64_t fragSlack = ceilNeed >> 4;
    uint64_t neededReserve64 = ceilNeed + (uint64_t)workers * 2ULL +
                               (uint64_t)ageSlack + 2ULL + fragSlack;

    // On unconstrained dynamic heaps (e.g. 128M -> 4G), virtual growth headroom
    // alone covers both worst-case To-Space evacuation and concurrent mutator
    // allocations (`neededReserve64 + csetCount`), so return 0 to avoid
    // triggering premature heap growth. Once `growableR` drops near the
    // `maxRegions` ceiling (e.g. right after `TryShrinkTail` shrinks 3..200
    // regions below `maxRegions`), engage `activeYoungToSpaceReserve` smoothly
    // so concurrent mutators cannot burn through `freeNow + growableR` and
    // force a Young Evacuation Abort + multi-ms `rescuePinnedCSetRegionsSTW`.
    if (in->growableR > 0U &&
        (uint64_t)in->growableR >= neededReserve64 + (uint64_t)in->csetCount) {
        return 0U;
    }

    if (neededReserve64 > (uint64_t)in->toSpaceBudgetCap) {
        neededReserve64 = (uint64_t)in->toSpaceBudgetCap;
    }
    if (neededReserve64 > (uint64_t)in->freeNow) {
        neededReserve64 = (uint64_t)in->freeNow;
    }
    uint32_t neededReserve = (uint32_t)neededReserve64;
    return neededReserve > in->reserveR ? neededReserve : 0U;
}

uint32_t HelixPolicy_ComputeYoungToSpaceReserveWeighted(
    const HelixYoungToSpaceReserveInput *in, uint64_t csetResWeightedMilliR) {
    if (in == NULL || in->toSpaceBudgetCap <= in->reserveR ||
        in->csetCount == 0U) {
        return 0U;
    }
    uint64_t ceilNeed = (csetResWeightedMilliR <= UINT64_MAX - 999ULL)
                            ? ((csetResWeightedMilliR + 999ULL) / 1000ULL)
                            : (csetResWeightedMilliR / 1000ULL);
    uint32_t workers = in->normalWorkers > 0U ? in->normalWorkers : 1U;
    uint32_t ageSlack =
        in->maxPromotionAge > 2U ? (uint32_t)(in->maxPromotionAge - 2U) : 0U;
    uint64_t fragSlack = ceilNeed >> 4;
    uint64_t slack =
        (uint64_t)workers * 2ULL + (uint64_t)ageSlack + 2ULL + fragSlack;
    uint64_t neededReserve64 =
        (ceilNeed <= UINT64_MAX - slack) ? (ceilNeed + slack) : UINT64_MAX;

    if (in->growableR > 0U &&
        neededReserve64 <= UINT64_MAX - (uint64_t)in->csetCount &&
        (uint64_t)in->growableR >= neededReserve64 + (uint64_t)in->csetCount) {
        return 0U;
    }

    if (neededReserve64 > (uint64_t)in->toSpaceBudgetCap) {
        neededReserve64 = (uint64_t)in->toSpaceBudgetCap;
    }
    if (neededReserve64 > (uint64_t)in->freeNow) {
        neededReserve64 = (uint64_t)in->freeNow;
    }
    uint32_t neededReserve = (uint32_t)neededReserve64;
    return neededReserve > in->reserveR ? neededReserve : 0U;
}

void HelixPolicy_UpdateYoungSurvivalMetrics(
    uint64_t prevYoungCount, uint64_t prevEwma, uint64_t prevPeak,
    uint32_t csetCount, size_t regionSize, uint64_t copiedBytes,
    uint32_t emergencyPinnedYoung, uint64_t emergencyPinnedUsedBytes,
    uint32_t *outInstPermille, uint64_t *outNextEwma, uint64_t *outNextPeak) {
    if (prevEwma > 1000ULL) {
        prevEwma = 1000ULL;
    }
    if (prevPeak > 1000ULL) {
        prevPeak = 1000ULL;
    }
    if (csetCount == 0U || regionSize == 0U) {
        if (outInstPermille != NULL) {
            *outInstPermille = 0U;
        }
        if (outNextEwma != NULL) {
            *outNextEwma = prevEwma;
        }
        if (outNextPeak != NULL) {
            *outNextPeak = prevPeak;
        }
        return;
    }

    uint64_t rSz = (uint64_t)regionSize;
    uint64_t csetBytes = ((uint64_t)csetCount <= UINT64_MAX / rSz)
                             ? ((uint64_t)csetCount * rSz)
                             : UINT64_MAX;
    uint64_t effectiveBytes = copiedBytes;
    if (emergencyPinnedYoung > 0U) {
        // An aborted Young evacuation leaves uncopied live objects in
        // emergency-pinned regions; include their occupied bytes so survival
        // telemetry never under-reports after an OOM abort.
        if (emergencyPinnedUsedBytes >= csetBytes ||
            effectiveBytes >= csetBytes - emergencyPinnedUsedBytes) {
            effectiveBytes = csetBytes;
        } else {
            effectiveBytes += emergencyPinnedUsedBytes;
        }
    }

    uint32_t instPm;
    if (effectiveBytes >= csetBytes) {
        instPm = 1000U;
    } else {
        uint64_t half = csetBytes >> 1;
        if (effectiveBytes <= (UINT64_MAX - half) / 1000ULL) {
            instPm = (uint32_t)((effectiveBytes * 1000ULL + half) / csetBytes);
        } else {
            uint64_t effScaled = effectiveBytes >> 10;
            uint64_t denomScaled = csetBytes >> 10;
            if (denomScaled == 0ULL) {
                instPm = 1000U;
            } else {
                uint64_t halfScaled = denomScaled >> 1;
                instPm = (uint32_t)((effScaled * 1000ULL + halfScaled) /
                                    denomScaled);
            }
        }
        if (instPm > 1000U) {
            instPm = 1000U;
        }
    }

    uint64_t nextEwma;
    uint64_t nextPeak;
    if (prevYoungCount == 0ULL) {
        nextEwma = (uint64_t)instPm;
        nextPeak = (uint64_t)instPm;
    } else if (csetCount < HELIX_YOUNG_STORM_MIN_REGIONS &&
               emergencyPinnedYoung == 0U) {
        // Tiny preemptive mini-collections (< 4 regions during tight Old GC)
        // dampen EWMA drift and never decay `youngSurvivalPeakPermille`
        // downward so subsequent full-sized Young GCs keep accurate burst
        // headroom protection.
        nextEwma = (prevEwma * 3ULL + (uint64_t)instPm) / 4ULL;
        nextPeak = (uint64_t)instPm > prevPeak ? (uint64_t)instPm : prevPeak;
    } else {
        nextEwma = (prevEwma + (uint64_t)instPm) / 2ULL;
        uint64_t decayedPeak = (prevPeak * 85ULL) / 100ULL;
        nextPeak =
            (uint64_t)instPm > decayedPeak ? (uint64_t)instPm : decayedPeak;
    }
    if (nextEwma > 1000ULL) {
        nextEwma = 1000ULL;
    }
    if (nextPeak > 1000ULL) {
        nextPeak = 1000ULL;
    }

    if (outInstPermille != NULL) {
        *outInstPermille = instPm;
    }
    if (outNextEwma != NULL) {
        *outNextEwma = nextEwma;
    }
    if (outNextPeak != NULL) {
        *outNextPeak = nextPeak;
    }
}

void HelixPolicy_UpdateSurvivorRetentionMetrics(
    uint64_t prevEwma, uint64_t prevPeak, size_t regionSize,
    uint64_t csetSurvInputBytes, uint64_t cohortSurvOutputBytes,
    uint32_t emergencyPinnedYoung, uint64_t *outNextEwma,
    uint64_t *outNextPeak) {
    if (prevEwma > 1000ULL) {
        prevEwma = 1000ULL;
    }
    if (prevPeak > 1000ULL) {
        prevPeak = 1000ULL;
    }
    uint64_t nextEwma = prevEwma;
    uint64_t nextPeak = prevPeak;

    if (emergencyPinnedYoung > 0U) {
        // Any Young evacuation abort immediately snaps Survivor retention
        // protection to 100% until subsequent clean cycles prove lower demand.
        nextEwma = 1000ULL;
        nextPeak = 1000ULL;
    } else if (regionSize > 0U && csetSurvInputBytes >= (uint64_t)regionSize) {
        uint32_t instPm;
        if (cohortSurvOutputBytes >= csetSurvInputBytes) {
            instPm = 1000U;
        } else {
            uint64_t half = csetSurvInputBytes >> 1;
            if (cohortSurvOutputBytes <= (UINT64_MAX - half) / 1000ULL) {
                instPm = (uint32_t)((cohortSurvOutputBytes * 1000ULL + half) /
                                    csetSurvInputBytes);
            } else {
                uint64_t outScaled = cohortSurvOutputBytes >> 10;
                uint64_t inScaled = csetSurvInputBytes >> 10;
                if (inScaled == 0ULL) {
                    instPm = 1000U;
                } else {
                    uint64_t halfScaled = inScaled >> 1;
                    instPm = (uint32_t)((outScaled * 1000ULL + halfScaled) /
                                        inScaled);
                }
            }
            if (instPm > 1000U) {
                instPm = 1000U;
            }
        }
        nextEwma = (prevEwma + (uint64_t)instPm) / 2ULL;
        uint64_t decayedPeak = (prevPeak * 85ULL) / 100ULL;
        nextPeak =
            (uint64_t)instPm > decayedPeak ? (uint64_t)instPm : decayedPeak;
        if (nextEwma > 1000ULL) {
            nextEwma = 1000ULL;
        }
        if (nextPeak > 1000ULL) {
            nextPeak = 1000ULL;
        }
    }

    if (outNextEwma != NULL) {
        *outNextEwma = nextEwma;
    }
    if (outNextPeak != NULL) {
        *outNextPeak = nextPeak;
    }
}

uint32_t HelixPolicy_ComputeOldTriggerRegions(const HelixOldTriggerInput *in) {
    if (in == NULL || in->committed == 0U || in->regionSize == 0U) {
        return 1U;
    }
    double rawBase = (double)in->committed * in->oldTriggerRatio;
    uint32_t baseTrigger = !(rawBase >= 1.0) ? 1U
                                             : (rawBase >= (double)in->committed
                                                    ? in->committed
                                                    : (uint32_t)rawBase);
    if (baseTrigger < 1U) {
        baseTrigger = 1U;
    }
    uint32_t effectiveMaxR =
        (in->softMaxCeiling > 0U && in->softMaxCeiling < in->maxRegions)
            ? in->softMaxCeiling
            : in->maxRegions;
    uint64_t growthThresh = ((uint64_t)effectiveMaxR * 3ULL) / 4ULL;
    if (in->completedOld == 0ULL && (uint64_t)in->committed < growthThresh) {
        return baseTrigger;
    }
    double promoBps = (double)in->promotionRateBps;
    double allocBps = (double)in->youngAllocRateBps;
    double ewmaSurv = (double)in->youngSurvivalPermille / 1000.0;
    if (ewmaSurv > 1.0) {
        ewmaSurv = 1.0;
    }
    double predPromoBps =
        (ewmaSurv >= 0.20) ? (allocBps * ewmaSurv * 0.35) : 0.0;
    double effPromoBps = promoBps > predPromoBps ? promoBps : predPromoBps;

    double estSec;
    if (in->completedOld == 0ULL) {
        // Multi-GB cold-start Old GC #1 lead-time estimate (~1.5 GiB/s mark +
        // first-group evacuation throughput, capped at 2.0s; `leadRegions` is
        // still bounded to `<= baseTrigger / 3` below so small heaps never
        // over-trigger prematurely).
        double committedBytes = (double)in->committed * (double)in->regionSize;
        estSec = committedBytes / (1.5 * 1024.0 * 1024.0 * 1024.0);
        if (estSec < 0.002) {
            estSec = 0.002;
        }
        if (estSec > 2.000) {
            estSec = 2.000;
        }
    } else {
        estSec = (double)in->estimatedOldGcNs / 1e9;
    }
    double leadBytes = effPromoBps * estSec * 1.5;
    double rawLead = leadBytes / (double)in->regionSize;
    uint32_t leadRegions =
        !(rawLead > 0.0) ? 0U
                         : (rawLead >= (double)baseTrigger ? baseTrigger
                                                           : (uint32_t)rawLead);
    if (leadRegions > baseTrigger / 3U) {
        leadRegions = baseTrigger / 3U;
    }
    return baseTrigger > leadRegions ? (baseTrigger - leadRegions) : 1U;
}

uint32_t HelixPolicy_ComputeOldHysteresisFloor(uint32_t postCommitted,
                                               uint32_t maxRegions,
                                               uint32_t survivingOldR,
                                               uint32_t baseDyn) {
    if (survivingOldR < baseDyn) {
        return 0U;
    }
    uint32_t headroom =
        postCommitted > survivingOldR ? (postCommitted - survivingOldR) : 0U;
    uint32_t step = headroom / 4U;
    if (step < 2U) {
        step = 2U;
    }
    uint64_t rawFloor = (uint64_t)survivingOldR + (uint64_t)step;
    uint32_t hysteresisFloor =
        rawFloor > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)rawFloor;
    uint32_t reserveR =
        HelixPolicy_MinFreeReserveForCommitted(postCommitted, maxRegions);
    uint64_t reservePlus2 = (uint64_t)reserveR + 2ULL;
    uint32_t maxCap = (uint64_t)postCommitted > reservePlus2
                          ? (uint32_t)((uint64_t)postCommitted - reservePlus2)
                          : postCommitted;
    if (hysteresisFloor > maxCap) {
        hysteresisFloor = maxCap;
    }
    return hysteresisFloor;
}

uint32_t HelixPolicy_ComputePermPinOldTriggerRegions(
    uint32_t committed, uint32_t effectiveOldTrigger,
    uint32_t consecutiveZeroReclaimOldGcs) {
    // PITFALL: In-place tenuring of permanently-pinned Young regions promotes
    // entire regions to OLD with `promotedBytes == 0`, so the normal promotion-
    // rate Old trigger predictor stays blind while dead pinned regions bloat
    // RSS and force partial Young CSets. Trigger an early Old Mark once newly
    // permanently-pinned OLD regions since the last Final-Mark/Full-STW reach
    // ~1/3 of `effectiveOldTrigger` (floored at clamp(committed/8, 8, 32) so
    // tiny bootstrap heaps and 1-stripe immortal singletons never false-fire),
    // backing off 2x after 1 zero-reclaim Old GC and deferring completely to
    // `effectiveOldTrigger` after >= 2 consecutive zero-reclaim cycles so live
    // pinned datasets never thrash.
    if (committed < 16U || effectiveOldTrigger == 0U ||
        consecutiveZeroReclaimOldGcs >= 2U) {
        return UINT32_MAX;
    }
    uint32_t minFloor = committed >> 3;
    if (minFloor < 8U) {
        minFloor = 8U;
    }
    if (minFloor > 32U) {
        minFloor = 32U;
    }
    // ~31.25% (5/16) via overflow-free shift-add (zero hardware divide on
    // embedded Cortex-M7 and bit-precise linear CNF in CBMC).
    uint32_t thresh = (effectiveOldTrigger >> 2) + (effectiveOldTrigger >> 4);
    if (thresh < minFloor) {
        thresh = minFloor;
    }
    if (consecutiveZeroReclaimOldGcs == 1U) {
        uint64_t backed = (uint64_t)thresh * 2ULL;
        thresh = backed > (uint64_t)effectiveOldTrigger ? effectiveOldTrigger
                                                        : (uint32_t)backed;
    }
    if (thresh > effectiveOldTrigger) {
        thresh = effectiveOldTrigger;
    }
    return thresh;
}

bool HelixPolicy_ShouldTriggerPermPinOldGC(
    uint32_t committed, uint32_t maxRegions, uint32_t oldR,
    uint32_t permPinOldNew, uint32_t baseDyn, uint32_t oldMinR,
    uint32_t consecutiveZeroReclaimOldGcs, bool oldGcActive) {
    if (oldGcActive || committed < 16U || oldR == 0U || permPinOldNew == 0U ||
        consecutiveZeroReclaimOldGcs >= 2U) {
        return false;
    }
    // Respect explicit proactive Old GC suppression / saturated post-Old
    // hysteresis (`oldTriggerMinRegions >= committed` or `>= maxRegions`).
    if (oldMinR >= committed || (maxRegions > 0U && oldMinR >= maxRegions)) {
        return false;
    }
    uint32_t effectiveOldTrigger = oldMinR > baseDyn ? oldMinR : baseDyn;
    if (effectiveOldTrigger > committed) {
        effectiveOldTrigger = committed;
    }
    if (effectiveOldTrigger == 0U) {
        return false;
    }
    uint32_t thresh = HelixPolicy_ComputePermPinOldTriggerRegions(
        committed, effectiveOldTrigger, consecutiveZeroReclaimOldGcs);
    uint32_t effPermPin = permPinOldNew <= oldR ? permPinOldNew : oldR;
    return effPermPin >= thresh;
}

uint64_t HelixPolicy_UpdateExternalMemoryBytes(uint64_t current,
                                               int64_t delta) {
    if (delta >= 0) {
        uint64_t add = (uint64_t)delta;
        return (UINT64_MAX - current < add) ? UINT64_MAX : (current + add);
    }
    // Well-defined modulo-2^64 unsigned magnitude avoids signed overflow UB
    // when `delta == INT64_MIN`.
    uint64_t sub = (uint64_t)0ULL - (uint64_t)delta;
    return (current <= sub) ? 0ULL : (current - sub);
}

uint64_t HelixPolicy_ComputeExternalMemoryTriggerBytes(
    uint64_t committedBytes, uint64_t maxHeapBytes,
    uint32_t consecutiveZeroExtOldGcs) {
    uint64_t base = committedBytes >> 2; // 25% of committed managed heap
    uint64_t cap = maxHeapBytes >> 1;    // 50% of max managed heap
    if (cap < HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES) {
        cap = HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES;
    }
    if (base < HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES) {
        base = HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES;
    }
    if (base > cap) {
        base = cap;
    }
    uint32_t shift =
        consecutiveZeroExtOldGcs > HELIX_EXTERNAL_MEM_MAX_BACKOFF_SHIFT
            ? HELIX_EXTERNAL_MEM_MAX_BACKOFF_SHIFT
            : consecutiveZeroExtOldGcs;
    if (base > (UINT64_MAX >> shift)) {
        return UINT64_MAX;
    }
    return base << shift;
}

bool HelixPolicy_ShouldTriggerExternalMemoryOldGC(
    uint64_t externalBytes, uint64_t externalBaselineBytes,
    uint64_t committedBytes, uint64_t maxHeapBytes, uint32_t committed,
    uint32_t maxRegions, uint32_t oldMinR, uint32_t consecutiveZeroExtOldGcs,
    bool oldGcActive) {
    if (oldGcActive || committed == 0U || committedBytes == 0ULL ||
        externalBytes <= externalBaselineBytes) {
        return false;
    }
    if (oldMinR >= committed || (maxRegions > 0U && oldMinR >= maxRegions)) {
        return false;
    }
    uint64_t delta = externalBytes - externalBaselineBytes;
    uint64_t trigger = HelixPolicy_ComputeExternalMemoryTriggerBytes(
        committedBytes, maxHeapBytes, consecutiveZeroExtOldGcs);
    return delta >= trigger;
}

bool HelixPolicy_CanReserveDirectMemory(uint64_t reservedBytes,
                                        uint64_t requestBytes,
                                        uint64_t limitBytes) {
    if (requestBytes == 0ULL) {
        return true;
    }
    if (requestBytes > limitBytes) {
        return false;
    }
    return reservedBytes <= (limitBytes - requestBytes);
}

uint64_t HelixPolicy_SelectDirectBufferAlignment(uint64_t capacity,
                                                 uint64_t pageSize,
                                                 uint64_t requestedAlignment) {
    if (capacity == 0ULL) {
        return 0ULL;
    }
    if (requestedAlignment != 0ULL) {
        if ((requestedAlignment & (requestedAlignment - 1ULL)) != 0ULL) {
            return 0ULL;
        }
        return requestedAlignment;
    }
    if (pageSize >= 4096ULL && (pageSize & (pageSize - 1ULL)) == 0ULL &&
        capacity >= pageSize) {
        return pageSize;
    }
    return 0ULL;
}

bool HelixPolicy_ShouldUseYoungLeafPool(bool segregationActive, uint32_t freeR,
                                        uint32_t reserveR,
                                        uint32_t activeStripes) {
    if (!segregationActive) {
        return false;
    }
    uint32_t stripes = activeStripes < 1U ? 1U : activeStripes;
    uint32_t margin =
        (stripes > (UINT32_MAX >> 1U)) ? UINT32_MAX : (stripes << 1U);
    if (margin < 4U) {
        margin = 4U;
    }
    return (freeR > reserveR) && ((freeR - reserveR) > margin);
}

bool HelixPolicy_ShouldAllocateYoungEagerLeaf(bool isLeaf, bool isMutatorAlloc,
                                              bool oldGcActive, bool isEpsilon,
                                              uint32_t cooldownOldGcs) {
    return isLeaf && isMutatorAlloc && !oldGcActive && !isEpsilon &&
           cooldownOldGcs == 0U;
}

uint8_t HelixPolicy_ComputeYoungEagerLeafTenureAge(uint8_t curTenuring,
                                                   uint32_t eagerSurvPermille,
                                                   uint32_t committedRegions) {
    if (curTenuring <= 1U ||
        eagerSurvPermille >= HELIX_YOUNG_EAGER_LEAF_HIGH_SURV_PM) {
        return 1U;
    }
    uint8_t maxAge = (committedRegions > 0U &&
                      committedRegions < HELIX_YOUNG_EAGER_LEAF_COMPACT_REGIONS)
                         ? (uint8_t)HELIX_PROMOTION_AGE
                         : (uint8_t)HELIX_YOUNG_EAGER_LEAF_TENURE_AGE;
    uint8_t rawAge;
    if (eagerSurvPermille >= HELIX_YOUNG_EAGER_LEAF_MID_SURV_PM) {
        rawAge = (uint8_t)HELIX_PROMOTION_AGE;
    } else if (eagerSurvPermille >= HELIX_YOUNG_EAGER_LEAF_LOW_SURV_PM) {
        rawAge = (uint8_t)(HELIX_YOUNG_EAGER_LEAF_TENURE_AGE - 1U);
    } else {
        rawAge = (uint8_t)HELIX_YOUNG_EAGER_LEAF_TENURE_AGE;
    }
    return rawAge < maxAge ? rawAge : maxAge;
}

bool HelixPolicy_ShouldTenureYoungEagerLeaf(uint8_t nextAge,
                                            uint8_t curTenuring,
                                            uint32_t eagerSurvPermille,
                                            uint32_t committedRegions) {
    return nextAge >= HelixPolicy_ComputeYoungEagerLeafTenureAge(
                          curTenuring, eagerSurvPermille, committedRegions);
}

void HelixPolicy_UpdateYoungEagerLeafFeedback(
    uint32_t prevSurvPm, uint32_t prevBackoff, uint32_t probedRegions,
    uint32_t reclaimedRegions, uint32_t committedRegions,
    uint32_t *outNextSurvPm, uint32_t *outNextBackoff,
    uint32_t *outCooldownOldGcs) {
    uint32_t prevClamped = prevSurvPm > 1000U ? 1000U : prevSurvPm;
    uint32_t curBackoff = prevBackoff > HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF
                              ? HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF
                              : prevBackoff;
    uint32_t nextSurvPm = prevClamped;
    uint32_t nextBackoff = curBackoff;
    uint32_t cooldown = 0U;
    if (probedRegions > 0U) {
        uint32_t clampedRecl =
            reclaimedRegions > probedRegions ? probedRegions : reclaimedRegions;
        uint32_t survived = probedRegions - clampedRecl;
        uint32_t instPm = (uint32_t)(((uint64_t)survived * 1000ULL) /
                                     (uint64_t)probedRegions);
        if (instPm < HELIX_YOUNG_EAGER_LEAF_LOW_SURV_PM) {
            nextSurvPm = (prevClamped * 4U + instPm * 6U) / 10U;
            nextBackoff = 0U;
            cooldown = 0U;
        } else if (instPm < HELIX_YOUNG_EAGER_LEAF_STEPDOWN_SURV_PM) {
            nextSurvPm = (prevClamped * 6U + instPm * 4U) / 10U;
            nextBackoff = curBackoff > 0U ? (curBackoff - 1U) : 0U;
            cooldown = 0U;
        } else {
            nextSurvPm = (prevClamped * 6U + instPm * 4U) / 10U;
            uint32_t minProbeR = 4U;
            if (committedRegions > 0U && committedRegions < 32U) {
                uint32_t scaled = committedRegions >> 3;
                minProbeR = scaled > 1U ? scaled : 1U;
            }
            if (nextSurvPm >= HELIX_YOUNG_EAGER_LEAF_BYPASS_SURV_PM &&
                probedRegions >= minProbeR) {
                cooldown = HELIX_YOUNG_EAGER_LEAF_COOLDOWN_BASE_OLD
                           << curBackoff;
                nextBackoff = curBackoff < HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF
                                  ? (curBackoff + 1U)
                                  : HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF;
            }
        }
    }
    if (outNextSurvPm != NULL) {
        *outNextSurvPm = nextSurvPm;
    }
    if (outNextBackoff != NULL) {
        *outNextBackoff = nextBackoff;
    }
    if (outCooldownOldGcs != NULL) {
        *outCooldownOldGcs = cooldown;
    }
}

uint32_t HelixPolicy_ComputeStarvedNurseryCap(uint32_t committed,
                                              uint32_t activeStripes) {
    uint32_t stripes = activeStripes < 1U ? 1U : activeStripes;
    if (stripes > 16U) {
        stripes = 16U;
    }
    uint32_t stripeCap = stripes * 2U;
    if (stripeCap < 4U) {
        stripeCap = 4U;
    }
    uint32_t heapCap = committed >> 4; // 6.25% of committed
    if (heapCap < 2U) {
        heapCap = 2U;
    }
    return stripeCap < heapCap ? stripeCap : heapCap;
}

uint32_t HelixPolicy_ComputeMaxActiveStalls(uint32_t activeStripes) {
    uint32_t stripes = activeStripes < 1U ? 1U : activeStripes;
    if (stripes > 16U) {
        stripes = 16U;
    }
    uint32_t scaled = stripes * 2U;
    if (scaled < 8U) {
        return 8U;
    }
    return scaled > 16U ? 16U : scaled;
}

bool HelixPolicy_ShouldPreferOldOnStall(
    const HelixStallOldPreferenceInput *in) {
    if (in == NULL || in->triedFreshOldThisStall != 0U || in->committed == 0U ||
        in->oldR == 0U || in->repeatedZeroReclaimOld != 0U) {
        return false;
    }
    if (in->forceOld != 0U) {
        return true;
    }
    bool oldDominates = (uint64_t)in->oldR * 2ULL >= (uint64_t)in->committed;
    if (!oldDominates) {
        return false;
    }
    if (in->minRegionsNeeded >= 2U && in->evacYoungR < 4U) {
        return true;
    }
    uint32_t reserveR = in->baseReserveR;
    if (reserveR == 0U) {
        reserveR = HelixPolicy_MinFreeReserveForCommitted(in->committed,
                                                          in->maxRegions);
    }
    if (in->freeR <= reserveR) {
        uint32_t starveCap = HelixPolicy_ComputeStarvedNurseryCap(
            in->committed, in->activeStripes);
        if (in->evacYoungR <= starveCap) {
            return true;
        }
    }
    return false;
}

uint32_t
HelixPolicy_ComputeOldDominatedMultiRunYoungMin(uint32_t committed,
                                                uint32_t minRegionsNeeded) {
    if (committed == 0U) {
        return HELIX_YOUNG_STORM_MIN_REGIONS;
    }
    uint32_t target = 16U;
    if (minRegionsNeeded >= 2U) {
        target = (minRegionsNeeded > 8U) ? 32U : (minRegionsNeeded * 4U);
    }
    uint32_t cap = committed >> 2U;
    if (target > cap) {
        target = cap;
    }
    if (target < HELIX_YOUNG_STORM_MIN_REGIONS) {
        target = HELIX_YOUNG_STORM_MIN_REGIONS;
    }
    return target;
}

bool HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(
    const HelixStallOldPreferenceInput *in) {
    if (in == NULL || in->committed == 0U || in->oldR == 0U ||
        in->repeatedZeroReclaimOld != 0U || in->minRegionsNeeded < 2U) {
        return false;
    }
    if ((uint64_t)in->oldR * 2ULL < (uint64_t)in->committed) {
        return false;
    }
    uint32_t reserveR = in->baseReserveR;
    if (reserveR == 0U) {
        reserveR = HelixPolicy_MinFreeReserveForCommitted(in->committed,
                                                          in->maxRegions);
    }
    uint32_t critFloor = reserveR >> 1U;
    if (in->freeR <= critFloor) {
        return false;
    }
    uint32_t minY = HelixPolicy_ComputeOldDominatedMultiRunYoungMin(
        in->committed, in->minRegionsNeeded);
    return in->evacYoungR < minY;
}

bool HelixPolicy_ShouldPreferOldForMultiRunStall(
    const HelixStallOldPreferenceInput *in) {
    if (in == NULL || in->triedFreshOldThisStall != 0U) {
        return false;
    }
    return HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(in);
}

bool HelixPolicy_ShouldPreemptOldForYoungOnStall(
    const HelixOldPreemptYoungInput *in) {
    if (in == NULL || in->evacY == 0U) {
        return false;
    }
    bool oldDominates = (in->committed > 0U &&
                         (uint64_t)in->oldR * 2ULL >= (uint64_t)in->committed);
    uint32_t critFloor = in->reserveR >> 1U;
    if (oldDominates && in->minRegionsNeeded >= 2U && in->freeR > critFloor) {
        uint32_t stormMin = HelixPolicy_ComputeOldDominatedMultiRunYoungMin(
            in->committed, in->minRegionsNeeded);
        return in->evacY >= stormMin;
    }
    if (in->fixedCapOldGroup != 0U) {
        return (in->evacY >= HELIX_YOUNG_STORM_MIN_REGIONS) ||
               (in->skipsNow == 0U &&
                ((in->evacY >= 2U && in->minRegionsNeeded <= in->evacY) ||
                 (in->minRegionsNeeded <= 1U && in->evacY >= 1U &&
                  in->freeR <= in->reserveR)));
    }
    if (in->minRegionsNeeded <= 1U) {
        return (in->evacY >= 2U) || (in->freeR <= in->reserveR);
    }
    return (in->evacY >= HELIX_YOUNG_STORM_MIN_REGIONS) ||
           (in->evacY >= 2U && in->minRegionsNeeded <= in->evacY) ||
           (in->freeR == 0U);
}

bool HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(
    const HelixOldPhase4YoungInput *in) {
    if (in == NULL || in->evacY == 0U ||
        (in->availFreeNow == 0U && in->growableNow == 0U)) {
        return false;
    }
    bool oldDominates = (in->committed > 0U &&
                         (uint64_t)in->oldR * 2ULL >= (uint64_t)in->committed);
    uint32_t critFloor = in->reserveR >> 1U;
    if (oldDominates && in->freeNow > critFloor &&
        (in->mutatorStalledAtFloor == 0U || in->availFreeNow > 4U)) {
        uint32_t stormMin =
            HelixPolicy_ComputeOldDominatedMultiRunYoungMin(in->committed, 4U);
        return in->evacY >= stormMin;
    }
    if (in->growableNow == 0U) {
        return (in->evacY >= HELIX_YOUNG_STORM_MIN_REGIONS) ||
               (in->skipsNow == 0U &&
                ((in->evacY >= 2U && in->availFreeNow <= 2U) ||
                 (in->mutatorStalledAtFloor != 0U && in->evacY >= 1U)));
    }
    return (in->evacY >= HELIX_YOUNG_STORM_MIN_REGIONS) ||
           (in->skipsNow == 0U && in->availFreeNow <= in->reserveR);
}

bool HelixPolicy_ShouldSuppressProactiveTinyYoung(
    const HelixProactiveYoungGuardInput *in) {
    if (in == NULL || in->committed == 0U || in->youngTriggerExplicit != 0U ||
        in->stressEvacEnabled != 0U || in->hasYoungGcCompleted == 0U) {
        return false;
    }
    if ((uint64_t)in->oldR * 2ULL < (uint64_t)in->committed) {
        return false;
    }
    uint32_t reserveR = in->reserveR;
    if (reserveR == 0U) {
        reserveR = HelixPolicy_MinFreeReserveForCommitted(in->committed,
                                                          in->maxRegions);
    }
    if (in->mediumSuperActive != 0U) {
        uint32_t critFloor = reserveR >> 1U;
        bool aboveFloor =
            ((uint64_t)in->freeR > (uint64_t)reserveR + 2ULL) ||
            (in->freeR > critFloor &&
             (in->oldGcActive != 0U ||
              (uint64_t)in->oldR * 4ULL >= (uint64_t)in->committed * 3ULL));
        if (!aboveFloor) {
            return false;
        }
        uint32_t minBatch =
            HelixPolicy_ComputeOldDominatedMultiRunYoungMin(in->committed, 4U);
        uint32_t heapCap = in->committed >> 4U;
        if (minBatch > heapCap) {
            minBatch = heapCap;
        }
        if (minBatch < HELIX_YOUNG_STORM_MIN_REGIONS) {
            minBatch = HELIX_YOUNG_STORM_MIN_REGIONS;
        }
        return in->evacY < minBatch;
    }
    if ((uint64_t)in->freeR <= (uint64_t)reserveR + 4ULL) {
        return false;
    }
    bool veryOldHeavy =
        (in->oldGcActive != 0U) ||
        ((uint64_t)in->oldR * 4ULL >= (uint64_t)in->committed * 3ULL);
    if (!veryOldHeavy) {
        return false;
    }
    uint32_t minBatch = in->committed >> 5U;
    if (minBatch > 12U) {
        minBatch = 12U;
    }
    if (minBatch < HELIX_YOUNG_STORM_MIN_REGIONS) {
        minBatch = HELIX_YOUNG_STORM_MIN_REGIONS;
    }
    return in->evacY < minBatch;
}

size_t HelixPolicy_ComputeStwSpecialBatch(size_t cursor,
                                          size_t specialOldPrefix,
                                          size_t specialCount) {
    if (cursor >= specialCount) {
        return 0U;
    }
    size_t remTotal = specialCount - cursor;
    if (specialOldPrefix <= specialCount && cursor < specialOldPrefix) {
        size_t remPrefix = specialOldPrefix - cursor;
        size_t step = remPrefix < HELIX_STW_SPECIAL_PREFIX_BATCH
                          ? remPrefix
                          : HELIX_STW_SPECIAL_PREFIX_BATCH;
        return step < remTotal ? step : remTotal;
    }
    return remTotal < HELIX_STW_SPECIAL_SUFFIX_BATCH
               ? remTotal
               : HELIX_STW_SPECIAL_SUFFIX_BATCH;
}

bool HelixPolicy_CanUseIncrementalSpecialHash(size_t startIdx, size_t oldCount,
                                              size_t tombstones,
                                              size_t hashCap) {
    if (hashCap < 4U || (hashCap & (hashCap - 1U)) != 0U || startIdx == 0U ||
        startIdx >= oldCount) {
        return false;
    }
    size_t oldSuffix = oldCount - startIdx;
    if (oldSuffix > HELIX_STW_INCREMENTAL_HASH_MAX_SUFFIX) {
        return false;
    }
    if (startIdx <= (SIZE_MAX - 64U) / 2U && oldSuffix > startIdx * 2U + 64U) {
        return false;
    }
    // Pre-verify worst-case post-delete + post-reinsert load factor before
    // emitting any serial hash deletions inside STW:
    // - Deleting `[startIdx..oldCount)` leaves `startIdx` live slots and
    //   `tombstones + oldSuffix` tombstones.
    // - Re-inserting `suffixLen <= oldSuffix` surviving entries leaves at most
    //   `startIdx + (tombstones + oldSuffix) + suffixLen <= oldCount +
    //   tombstones + oldSuffix` occupied/tombstone slots, which must remain
    //   strictly below `hashCap / 2` (`+ 1 <= hashCap / 2`).
    size_t halfCap = hashCap >> 1U;
    if (halfCap <= 1U) {
        return false;
    }
    size_t limit = halfCap - 1U;
    if (oldCount > limit || tombstones > limit - oldCount ||
        oldSuffix > limit - oldCount - tombstones) {
        return false;
    }
    return true;
}

static inline uint32_t helixClampCpuMilli(uint32_t cpuMilli) {
    if (cpuMilli < HELIX_CPU_MILLI_MIN) {
        return HELIX_CPU_MILLI_MIN;
    }
    if (cpuMilli > HELIX_CPU_MILLI_MAX) {
        return HELIX_CPU_MILLI_MAX;
    }
    return cpuMilli;
}

static inline uint64_t helixMulDivFloorU64(uint64_t val, uint64_t num,
                                           uint64_t den) {
    // Exact floor((val * num) / den) for 0 <= num <= den without uint64_t
    // overflow (safe across 32-bit, 64-bit, MSVC, and freestanding Cortex-M7).
    if (val <= (UINT64_MAX / 2000ULL) && num <= 2000ULL) {
        return (val * num) / den;
    }
    uint64_t q = val / den;
    uint64_t r = val % den;
    return q * num + (r * num) / den;
}

uint32_t HelixPolicy_ComputeEffectiveCpuMilli(uint32_t quotaCpuMilli,
                                              uint32_t oversubPenaltyPermille) {
    uint32_t q = helixClampCpuMilli(quotaCpuMilli);
    uint32_t pen = oversubPenaltyPermille;
    if (pen > HELIX_OVERSUB_MAX_PENALTY_PERMILLE) {
        pen = HELIX_OVERSUB_MAX_PENALTY_PERMILLE;
    }
    if (pen == 0U) {
        return q;
    }
    // `q <= 64000` and `(1000 - pen) <= 1000`, so product `<= 64,000,000` fits
    // strictly inside `uint32_t` (avoiding 64-bit software division on 32-bit
    // Cortex-M7).
    uint32_t scaled = (q * (1000U - pen)) / 1000U;
    if (scaled < HELIX_CPU_MILLI_MIN) {
        return HELIX_CPU_MILLI_MIN;
    }
    return scaled;
}

uint32_t
HelixPolicy_ComputeOversubPenaltyPermille(uint32_t cfsThrottlePermille,
                                          uint32_t stealPermille,
                                          uint32_t starveEwmaPermille) {
    uint32_t p = cfsThrottlePermille;
    if (stealPermille > p) {
        p = stealPermille;
    }
    if (starveEwmaPermille > p) {
        p = starveEwmaPermille;
    }
    if (p > HELIX_OVERSUB_MAX_PENALTY_PERMILLE) {
        p = HELIX_OVERSUB_MAX_PENALTY_PERMILLE;
    }
    return p;
}

uint32_t HelixPolicy_ComputeExecutionStarvePermille(uint64_t wallNs,
                                                    uint64_t cpuNs) {
    // Only sample non-trivial compute intervals (>= 500 us) so coarse kernel
    // thread-CPU clock ticks never produce false starvation readings.
    if (wallNs < 500000ULL || cpuNs >= wallNs) {
        return 0U;
    }
    uint64_t lostNs = wallNs - cpuNs;
    uint64_t rawLossPm;
    if (lostNs <= (UINT64_MAX / 1000ULL)) {
        rawLossPm = (lostNs * 1000ULL) / wallNs;
    } else {
        uint64_t denom = wallNs / 1000ULL;
        rawLossPm = denom > 0ULL ? (lostNs / denom) : 1000ULL;
    }
    if (rawLossPm <= (uint64_t)HELIX_STARVE_DEADBAND_PERMILLE) {
        return 0U;
    }
    uint64_t pen = rawLossPm - (uint64_t)HELIX_STARVE_DEADBAND_PERMILLE;
    if (pen > (uint64_t)HELIX_OVERSUB_MAX_PENALTY_PERMILLE) {
        pen = (uint64_t)HELIX_OVERSUB_MAX_PENALTY_PERMILLE;
    }
    return (uint32_t)pen;
}

uint64_t HelixPolicy_ComputeSpinBudgetNs(uint32_t effectiveCpuMilli,
                                         uint64_t twoCoreBudget,
                                         uint64_t fullCoreBudget) {
    // Law 1 (Busy-Spin Elimination Without Parallel Partner):
    // When `m_eff <= 1000` (<= 1.0 vCPU), no sibling core exists to advance a
    // waiting peer concurrently; spinning strictly degrades TTSP and burns CFS
    // quota with 0 probability of earlier wakeup.
    if (fullCoreBudget < twoCoreBudget) {
        fullCoreBudget = twoCoreBudget;
    }
    if (effectiveCpuMilli <= HELIX_CPU_MILLI_PER_CORE) {
        return 0ULL;
    }
    if (effectiveCpuMilli <= 2U * HELIX_CPU_MILLI_PER_CORE) {
        uint64_t delta =
            (uint64_t)(effectiveCpuMilli - HELIX_CPU_MILLI_PER_CORE);
        return helixMulDivFloorU64(twoCoreBudget, delta,
                                   (uint64_t)HELIX_CPU_MILLI_PER_CORE);
    }
    if (effectiveCpuMilli < 4U * HELIX_CPU_MILLI_PER_CORE) {
        uint64_t delta =
            (uint64_t)(effectiveCpuMilli - 2U * HELIX_CPU_MILLI_PER_CORE);
        uint64_t span = fullCoreBudget - twoCoreBudget;
        return twoCoreBudget +
               helixMulDivFloorU64(span, delta,
                                   (uint64_t)(2U * HELIX_CPU_MILLI_PER_CORE));
    }
    return fullCoreBudget;
}

uint64_t
HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(uint32_t targetYields,
                                                uint32_t effectiveCpuMilli) {
    // Law 2: Continuously interpolate safety-net event-wait timeout across
    // effective CPU capacity:
    //   m <= 1000 (0.25c..1c) : base=65 us, max=160 us (minimal hrtimer churn)
    //   m == 2000 (2c)        : base=60 us, max=150 us
    //   m >= 4000 (4c+)       : base=50 us, max=120 us
    uint64_t baseNs;
    uint64_t maxNs;
    if (effectiveCpuMilli <= HELIX_CPU_MILLI_PER_CORE) {
        baseNs = 65000ULL;
        maxNs = 160000ULL;
    } else if (effectiveCpuMilli <= 2U * HELIX_CPU_MILLI_PER_CORE) {
        uint64_t delta =
            (uint64_t)(effectiveCpuMilli - HELIX_CPU_MILLI_PER_CORE);
        baseNs = 65000ULL - (5000ULL * delta) / 1000ULL;
        maxNs = 160000ULL - (10000ULL * delta) / 1000ULL;
    } else if (effectiveCpuMilli < 4U * HELIX_CPU_MILLI_PER_CORE) {
        uint64_t delta =
            (uint64_t)(effectiveCpuMilli - 2U * HELIX_CPU_MILLI_PER_CORE);
        baseNs = 60000ULL - (10000ULL * delta) / 2000ULL;
        maxNs = 150000ULL - (30000ULL * delta) / 2000ULL;
    } else {
        baseNs = 50000ULL;
        maxNs = 120000ULL;
    }
    uint32_t shift = targetYields > 2U ? 2U : targetYields;
    uint64_t timeoutNs = baseNs << shift;
    if (timeoutNs > maxNs) {
        timeoutNs = maxNs;
    }
    return timeoutNs;
}

uint32_t HelixPolicy_ComputeGcIntensityPermille(uint64_t deltaGcCpuNs,
                                                uint64_t deltaWallNs,
                                                size_t activeMutators,
                                                uint32_t effectiveCpuMilli) {
    // Law 3: Measure GC CPU share against the TRUE continuous process CPU
    // capacity `min(activeMutators * 1000, effectiveCpuMilli) / 1000`, so a
    // 0.25 vCPU container (250 mCPU) sees exact 4x-higher CPU pressure instead
    // of mis-estimating 1.0 full core.
    if (deltaGcCpuNs == 0ULL) {
        return 0U;
    }
    if (deltaWallNs == 0ULL) {
        return 1000U;
    }
    uint32_t effCapMilli = helixClampCpuMilli(effectiveCpuMilli);
    uint64_t mutCount = activeMutators > 0U ? (uint64_t)activeMutators : 1ULL;
    if (mutCount > (uint64_t)HELIX_MAX_GC_THREADS) {
        mutCount = (uint64_t)HELIX_MAX_GC_THREADS;
    }
    uint32_t mutMilli =
        (uint32_t)(mutCount * (uint64_t)HELIX_CPU_MILLI_PER_CORE);
    uint32_t denomMilli = mutMilli < effCapMilli ? mutMilli : effCapMilli;

    uint64_t denomNs;
    if (deltaWallNs <= (UINT64_MAX / (uint64_t)HELIX_CPU_MILLI_MAX)) {
        denomNs = (deltaWallNs * (uint64_t)denomMilli) /
                  (uint64_t)HELIX_CPU_MILLI_PER_CORE;
    } else {
        uint64_t wallDiv = deltaWallNs / (uint64_t)HELIX_CPU_MILLI_PER_CORE;
        if (denomMilli > HELIX_CPU_MILLI_PER_CORE &&
            wallDiv > (UINT64_MAX / (uint64_t)HELIX_CPU_MILLI_MAX)) {
            denomNs = UINT64_MAX;
        } else {
            denomNs = wallDiv * (uint64_t)denomMilli;
        }
    }
    if (denomNs == 0ULL || deltaGcCpuNs >= denomNs) {
        return 1000U;
    }
    uint64_t pm;
    if (deltaGcCpuNs <= (UINT64_MAX / 1000ULL)) {
        pm = (deltaGcCpuNs * 1000ULL) / denomNs;
    } else {
        uint64_t dScaled = denomNs / 1000ULL;
        pm = dScaled > 0ULL ? (deltaGcCpuNs / dScaled) : 1000ULL;
    }
    return pm > 1000ULL ? 1000U : (uint32_t)pm;
}

uint64_t HelixPolicy_ComputeAssistWindowBudgetTicks(uint32_t effectiveCpuMilli,
                                                    uint64_t ticksPerCore,
                                                    uint64_t minTicks) {
    // Law 4: Scale the 10ms assist leaky-bucket window linearly with continuous
    // `effectiveCpuMilli / 1000` so 0.25 vCPU receives 1.25ms/10ms (50% of its
    // true 2.5ms quota) rather than 5.0ms/10ms (200% of container quota).
    uint32_t m = helixClampCpuMilli(effectiveCpuMilli);
    uint64_t scaled;
    if (ticksPerCore <= (UINT64_MAX / (uint64_t)HELIX_CPU_MILLI_MAX)) {
        scaled =
            (ticksPerCore * (uint64_t)m) / (uint64_t)HELIX_CPU_MILLI_PER_CORE;
    } else {
        uint64_t q = ticksPerCore / (uint64_t)HELIX_CPU_MILLI_PER_CORE;
        uint64_t r = ticksPerCore % (uint64_t)HELIX_CPU_MILLI_PER_CORE;
        if (m > HELIX_CPU_MILLI_PER_CORE &&
            q > (UINT64_MAX / (uint64_t)HELIX_CPU_MILLI_MAX)) {
            scaled = UINT64_MAX;
        } else {
            uint64_t lo =
                (r * (uint64_t)m) / (uint64_t)HELIX_CPU_MILLI_PER_CORE;
            uint64_t hi = q * (uint64_t)m;
            scaled = (hi > UINT64_MAX - lo) ? UINT64_MAX : (hi + lo);
        }
    }
    return scaled < minTicks ? minTicks : scaled;
}

uint32_t HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
    uint32_t effectiveCpuMilli, uint32_t activeWorkers, bool chasingMode) {
    // Law 5 (Core-Headroom-Conserving Copy-Assist Cap):
    // Always permit 1 assister when no background worker is running (liveness).
    // When `m_eff <= 1000` (<= 1.0 vCPU), the single active GC thread already
    // saturates 100% of available CPU/quota, so adding mutator copy-assisters
    // only increases preemption and CFS burst burn.
    if (activeWorkers == 0U) {
        return 1U;
    }
    uint32_t m = helixClampCpuMilli(effectiveCpuMilli);
    if (m <= HELIX_CPU_MILLI_PER_CORE) {
        return 0U;
    }
    if (chasingMode) {
        uint64_t workerMilli =
            (uint64_t)activeWorkers * (uint64_t)HELIX_CPU_MILLI_PER_CORE;
        if (workerMilli >= (uint64_t)m) {
            return 0U;
        }
        uint64_t spareMilli = (uint64_t)m - workerMilli;
        uint64_t spareSlots = (spareMilli + HELIX_CPU_MILLI_PER_CORE - 1ULL) /
                              HELIX_CPU_MILLI_PER_CORE;
        if (spareSlots > (uint64_t)HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS) {
            return HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS;
        }
        return (uint32_t)spareSlots;
    }
    // Non-chasing multi-core path: ramp smoothly 1 -> 2 across (1.0c, 1.5c+].
    if (m < 1500U) {
        return 1U;
    }
    return HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS;
}

uint32_t HelixPolicy_ComputeCpuStripeCap(uint32_t effectiveCpuMilli,
                                         bool isGcCopyPool) {
    // Law 6 (Active Pool Physical Concurrency Coupling):
    // On `m_eff <= 1000` (0.25c..1.0c), at most 1 CPU can execute a CAS at any
    // instant; capping stripes to 1 eliminates 4-8x active tail fragmentation.
    // Above 1.0c, scale stripes to next power-of-2 of ceil(m_eff / 1000),
    // clamped to [1, HELIX_ACTIVE_REGION_STRIPES].
    uint32_t m = helixClampCpuMilli(effectiveCpuMilli);
    if (m <= HELIX_CPU_MILLI_PER_CORE) {
        return 1U;
    }
    uint32_t wholeCores =
        (m + HELIX_CPU_MILLI_PER_CORE - 1U) / HELIX_CPU_MILLI_PER_CORE;
    uint32_t cap = 1U;
    while (cap < wholeCores && cap < HELIX_ACTIVE_REGION_STRIPES) {
        cap <<= 1U;
    }
    if (isGcCopyPool && cap > 8U && wholeCores <= 8U) {
        cap = 8U;
    }
    return cap;
}

bool HelixPolicy_ShouldRunStwParallelHelpers(uint32_t effectiveCpuMilli,
                                             int normalGcThreads,
                                             int envGcThreads,
                                             bool heavyStwWork) {
    // Law 7: Explicit `GC_HELIX_THREADS > 1` always wins. On `<= 1.0` effective
    // core, waking a helper cannot speed STW and only risks preemption. Between
    // 1.0c and 2.0c with single-thread normal mode, keep lightweight STW phases
    // inline on the coordinator unless the STW phase carries substantial
    // parallel work (`heavyStwWork`: `workUnits >= 4`).
    if (envGcThreads > 1) {
        return true;
    }
    if (effectiveCpuMilli <= HELIX_CPU_MILLI_PER_CORE) {
        return false;
    }
    if (!heavyStwWork && normalGcThreads <= 1 &&
        effectiveCpuMilli <= 2U * HELIX_CPU_MILLI_PER_CORE) {
        return false;
    }
    return true;
}

bool HelixPolicy_ShouldDeferBackgroundOverhead(uint32_t cfsThrottlePermille,
                                               uint32_t oversubPenaltyPermille,
                                               uint32_t freeHostMemPermille,
                                               uint32_t memoryPressureFloorPm) {
    // Law 8: Never suppress background reclamation under genuine memory
    // pressure (`freeHostMemPermille < memoryPressureFloorPm`). When RAM is
    // healthy, defer speculative pre-touch / non-urgent decay while the
    // container is actively hitting CFS bandwidth throttling or severe
    // host oversubscription (`>= 35%` penalty).
    if (freeHostMemPermille < memoryPressureFloorPm) {
        return false;
    }
    return cfsThrottlePermille > 0U || oversubPenaltyPermille >= 350U;
}

static inline int helixClampBudgetInt(int v, int lo, int hi) {
    if (v < lo) {
        return lo;
    }
    if (v > hi) {
        return hi;
    }
    return v;
}

static inline HelixLiveThreadBudget
helixSanitizeLiveThreadBudget(const HelixLiveThreadBudget *in) {
    HelixLiveThreadBudget b;
    if (in == NULL) {
        b.resolvedNprocs = 1;
        b.normalGcThreads = 1;
        b.chasingGcThreads = 1;
        b.perfCoreCount = 1;
        return b;
    }
    b.resolvedNprocs = helixClampBudgetInt(in->resolvedNprocs, 1, 64);
    b.perfCoreCount =
        helixClampBudgetInt(in->perfCoreCount, 1, b.resolvedNprocs);
    b.chasingGcThreads = helixClampBudgetInt(in->chasingGcThreads, 1, 64);
    b.normalGcThreads =
        helixClampBudgetInt(in->normalGcThreads, 1, b.chasingGcThreads);
    return b;
}

bool HelixPolicy_StepLiveThreadBudget(const HelixLiveThreadBudget *current,
                                      const HelixLiveThreadBudget *target,
                                      uint32_t *ioScaleUpStreak,
                                      HelixLiveThreadBudget *outNext) {
    HelixLiveThreadBudget cur = helixSanitizeLiveThreadBudget(current);
    HelixLiveThreadBudget tgt = helixSanitizeLiveThreadBudget(target);
    bool anyDown = (tgt.resolvedNprocs < cur.resolvedNprocs) ||
                   (tgt.normalGcThreads < cur.normalGcThreads) ||
                   (tgt.chasingGcThreads < cur.chasingGcThreads) ||
                   (tgt.perfCoreCount < cur.perfCoreCount);
    bool anyUp = (tgt.resolvedNprocs > cur.resolvedNprocs) ||
                 (tgt.normalGcThreads > cur.normalGcThreads) ||
                 (tgt.chasingGcThreads > cur.chasingGcThreads) ||
                 (tgt.perfCoreCount > cur.perfCoreCount);

    HelixLiveThreadBudget next = cur;
    bool scaledUp = false;
    uint32_t streak = (ioScaleUpStreak != NULL) ? (*ioScaleUpStreak) : 0U;

    if (anyDown) {
        // Immediate downward attenuation: never oversubscribe a shrunk quota.
        streak = 0U;
        next.resolvedNprocs = tgt.resolvedNprocs < cur.resolvedNprocs
                                  ? tgt.resolvedNprocs
                                  : cur.resolvedNprocs;
        next.chasingGcThreads = tgt.chasingGcThreads < cur.chasingGcThreads
                                    ? tgt.chasingGcThreads
                                    : cur.chasingGcThreads;
        next.normalGcThreads = tgt.normalGcThreads < cur.normalGcThreads
                                   ? tgt.normalGcThreads
                                   : cur.normalGcThreads;
        next.perfCoreCount = tgt.perfCoreCount < cur.perfCoreCount
                                 ? tgt.perfCoreCount
                                 : cur.perfCoreCount;
        next = helixSanitizeLiveThreadBudget(&next);
    } else if (anyUp) {
        if (streak < UINT32_MAX) {
            streak++;
        }
        if (streak >= HELIX_CPU_SCALE_UP_HYSTERESIS) {
            streak = 0U;
            next = tgt;
            scaledUp = true;
        }
    } else {
        streak = 0U;
    }

    if (ioScaleUpStreak != NULL) {
        *ioScaleUpStreak = streak;
    }
    if (outNext != NULL) {
        *outNext = next;
    }
    return scaledUp;
}

uint32_t HelixPolicy_MaxConcurrentCopyAssist(int resolvedNprocs,
                                             uint32_t activeWorkers,
                                             bool chasingMode) {
    if (activeWorkers == 0U) {
        return 1U;
    }
    if (resolvedNprocs <= 2 && chasingMode) {
        uint32_t effectiveProcs =
            resolvedNprocs > 0 ? (uint32_t)resolvedNprocs : 1U;
        if (activeWorkers >= effectiveProcs) {
            return 0U;
        }
        return 1U;
    }
    return HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS;
}

bool HelixPolicy_IsAgedOrPromotingSurvivor(uint8_t regionAge,
                                           uint8_t tenuringThreshold,
                                           uint32_t edenWeightPm) {
    if (regionAge >= 2U) {
        return true;
    }
    if (regionAge >= 1U && edenWeightPm >= 450U) {
        uint32_t nextAge = (uint32_t)regionAge + 1U;
        return nextAge >= (uint32_t)tenuringThreshold;
    }
    return false;
}

HelixAllocEscalationAction
HelixPolicy_ChooseAllocEscalation(const HelixAllocEscalationInput *in) {
    if (in == NULL) {
        return HELIX_ESCALATE_FULL_STW;
    }
    uint32_t activeCap = HelixPolicy_ComputeMaxActiveStalls(in->activeStripes);
    if (in->stalls < 2U ||
        (in->gcActiveOrPending != 0U && in->stalls < activeCap)) {
        return HELIX_ESCALATE_STALL_NORMAL;
    }
    if (in->forcedOldThisAlloc == 0U && in->hasUsableRecycledGaps == 0U &&
        in->oldR > 0U && in->curOldGcCount < in->entryOldTarget &&
        in->repeatedZeroReclaimOld == 0U) {
        return HELIX_ESCALATE_STALL_FORCE_OLD;
    }
    return HELIX_ESCALATE_FULL_STW;
}

uint8_t HelixPolicy_ComputeNextTenuringThreshold(const HelixTenuringInput *in) {
    uint8_t maxPromo = in->maxPromotionAge;
    if (maxPromo < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        maxPromo = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    if (maxPromo > (uint8_t)HELIX_MAX_PROMOTION_AGE) {
        maxPromo = (uint8_t)HELIX_MAX_PROMOTION_AGE;
    }
    uint8_t minAge = (maxPromo < (uint8_t)HELIX_PROMOTION_AGE)
                         ? maxPromo
                         : (uint8_t)HELIX_PROMOTION_AGE;
    if (minAge < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        minAge = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    uint8_t curThresh = in->curThreshold;
    uint64_t cohortSurv = 0ULL;
    for (uint8_t a = 2U; a <= (uint8_t)HELIX_MAX_PROMOTION_AGE; a++) {
        uint64_t add = (uint64_t)in->unpinnedSurvAgeBytes[a];
        cohortSurv =
            (UINT64_MAX - cohortSurv < add) ? UINT64_MAX : (cohortSurv + add);
    }
    if (curThresh >= 2U) {
        uint64_t add = (uint64_t)in->promotedBytes;
        cohortSurv =
            (UINT64_MAX - cohortSurv < add) ? UINT64_MAX : (cohortSurv + add);
    }
    // Overflow-free exact check for `cohortSurv * 100 >= csetSurvInputBytes *
    // 75` (equivalent to `cohortSurv * 4 >= csetSurvInputBytes * 3`).
    uint64_t csetIn = (uint64_t)in->csetSurvInputBytes;
    uint64_t thresh75 =
        (csetIn / 4ULL) * 3ULL + (((csetIn % 4ULL) * 3ULL + 3ULL) / 4ULL);
    bool highCohortRetention =
        in->partialYoungCSet == 0U && in->emergencyPinnedYoung == 0U &&
        in->hadFallbackPromo == 0U &&
        in->csetSurvInputBytes >= in->regionSize && cohortSurv >= thresh75;

    // Filling the heap: almost everything allocated lives on, and the cohort
    // that was kept back a cycle lived on too. Copying it a second time finds
    // no garbage, so promote on the first copy until survival drops. What a
    // wrong guess promotes is bounded by the survival of the next cycle.
    bool filling = maxPromo > 1U && in->committedEnd >= 64U &&
                   ((curThresh == 1U && in->youngSurvivalPermille >=
                                            HELIX_FILL_STAY_SURVIVAL_PM) ||
                    (highCohortRetention && in->youngSurvivalPermille >=
                                                HELIX_FILL_ENTER_SURVIVAL_PM));
    if (filling) {
        return 1U;
    }

    uint8_t effMaxAge = maxPromo;
    if ((in->committedEnd < 64U || in->youngSurvivalPermille >= 350ULL ||
         highCohortRetention) &&
        effMaxAge > minAge) {
        effMaxAge = minAge;
    }
    if (effMaxAge < minAge) {
        effMaxAge = minAge;
    }

    uint64_t nonOldBytes =
        (uint64_t)in->nonOldRegions * (uint64_t)in->regionSize;
    uint64_t targetSurvBytes = nonOldBytes / 4ULL;
    if (in->nonOldRegions >= 16U &&
        targetSurvBytes < 2ULL * (uint64_t)in->regionSize) {
        targetSurvBytes = 2ULL * (uint64_t)in->regionSize;
    }
    uint64_t cumSurv = 0ULL;
    uint8_t nextThresh = effMaxAge;
    for (uint8_t a = 1U; a < effMaxAge; a++) {
        uint64_t ageFootprint = (uint64_t)in->survAgeBytes[a];
        if (in->committedEnd < 128U) {
            uint64_t regFootprint =
                (uint64_t)in->survAgeRegions[a] * (uint64_t)in->regionSize;
            if (regFootprint > ageFootprint) {
                ageFootprint = regFootprint;
            }
        }
        cumSurv = (UINT64_MAX - cumSurv < ageFootprint)
                      ? UINT64_MAX
                      : (cumSurv + ageFootprint);
        if (cumSurv > targetSurvBytes) {
            nextThresh = a;
            break;
        }
    }
    if (curThresh < (uint8_t)HELIX_MAX_PROMOTION_AGE &&
        nextThresh > (uint8_t)(curThresh + 1U)) {
        nextThresh = (uint8_t)(curThresh + 1U);
    }
    if (nextThresh < minAge) {
        nextThresh = minAge;
    }
    if (nextThresh > maxPromo) {
        nextThresh = maxPromo;
    }
    return nextThresh;
}

static inline uint64_t helixSatAddU64(uint64_t a, uint64_t b) {
    return (UINT64_MAX - a < b) ? UINT64_MAX : (a + b);
}

static inline uint64_t helixThresh75U64(uint64_t x) {
    // Exact overflow-free ceil(3 * x / 4) for `surv * 4 >= in * 3`.
    return (x / 4ULL) * 3ULL + (((x % 4ULL) * 3ULL + 3ULL) / 4ULL);
}

static inline void helixUpdateTenuringAgeBucket(HelixTenuringAgeBucket *b,
                                                uint64_t sampleIn,
                                                uint64_t rawOut,
                                                uint64_t regionBytes) {
    // Skip updates while this bucket's hold is active (its previous trigger
    // cleared inBytes/survBytes so re-probing after hold expiry measures fresh
    // cycles only).
    if (b->holdCycles > 0U) {
        return;
    }
    b->inBytes >>= 1;
    b->survBytes >>= 1;
    if (sampleIn == 0ULL) {
        return;
    }
    uint64_t sampleOut = rawOut > sampleIn ? sampleIn : rawOut;
    b->inBytes = helixSatAddU64(b->inBytes, sampleIn);
    b->survBytes = helixSatAddU64(b->survBytes, sampleOut);
    if (regionBytes > 0ULL && b->inBytes >= regionBytes) {
        if (b->survBytes >= helixThresh75U64(b->inBytes)) {
            uint32_t nextBackoff =
                (b->backoffCycles == 0U)
                    ? (uint32_t)HELIX_TENURING_HOLD_INIT_CYCLES
                    : ((uint32_t)b->backoffCycles * 2U);
            if (nextBackoff > (uint32_t)HELIX_TENURING_HOLD_MAX_CYCLES) {
                nextBackoff = (uint32_t)HELIX_TENURING_HOLD_MAX_CYCLES;
            }
            b->backoffCycles = (uint16_t)nextBackoff;
            b->holdCycles = (uint16_t)nextBackoff;
            b->inBytes = 0ULL;
            b->survBytes = 0ULL;
        } else {
            // Re-probed or steady-state bucket is worth copying again: reset
            // backoff so any later phase shift starts back at 8 cycles.
            b->backoffCycles = 0U;
        }
    }
}

void HelixPolicy_TenuringAgeGuardInit(HelixTenuringAgeGuard *guard) {
    if (guard == NULL) {
        return;
    }
    *guard = (HelixTenuringAgeGuard){0};
}

uint8_t HelixPolicy_ApplyTenuringAgeGuard(
    HelixTenuringAgeGuard *guard, const HelixTenuringInput *in,
    const size_t csetSurvInputAgeBytes[HELIX_MAX_PROMOTION_AGE + 1],
    uint8_t baseThreshold) {
    if (guard == NULL || in == NULL) {
        return baseThreshold;
    }
    uint8_t maxPromo = in->maxPromotionAge;
    if (maxPromo < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        maxPromo = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    if (maxPromo > (uint8_t)HELIX_MAX_PROMOTION_AGE) {
        maxPromo = (uint8_t)HELIX_MAX_PROMOTION_AGE;
    }
    uint8_t nextThresh = baseThreshold;
    if (nextThresh < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        nextThresh = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    if (nextThresh > maxPromo) {
        nextThresh = maxPromo;
    }

    // Tick down active hold timers unconditionally so holds always expire in
    // bounded cycles (8..128), even while curThreshold == 1 or during partial/
    // pinned cycles.
    bool age1WasHeld = (guard->age1.holdCycles > 0U);
    if (age1WasHeld) {
        guard->age1.holdCycles--;
    }
    bool age2WasHeld = (guard->age2Plus.holdCycles > 0U);
    if (age2WasHeld) {
        guard->age2Plus.holdCycles--;
    }

    // Clean-cycle accounting gate: no partial CSet, no emergency pin, no
    // fallback promotion, compact-scaled committed regions >= 64, and current
    // threshold >= 2.
    bool cleanCycle =
        (csetSurvInputAgeBytes != NULL && in->partialYoungCSet == 0U &&
         in->emergencyPinnedYoung == 0U && in->hadFallbackPromo == 0U &&
         in->committedEnd >= 64U && in->curThreshold >= 2U &&
         in->regionSize > 0U);
    if (cleanCycle) {
        _Static_assert(HELIX_MAX_PROMOTION_AGE == 8U,
                       "Unrolled per-age survivor sums require "
                       "HELIX_MAX_PROMOTION_AGE == 8");
        uint64_t in1 = (uint64_t)csetSurvInputAgeBytes[1];
        uint64_t in2Plus = helixSatAddU64(
            helixSatAddU64(helixSatAddU64((uint64_t)csetSurvInputAgeBytes[2],
                                          (uint64_t)csetSurvInputAgeBytes[3]),
                           helixSatAddU64((uint64_t)csetSurvInputAgeBytes[4],
                                          (uint64_t)csetSurvInputAgeBytes[5])),
            helixSatAddU64(helixSatAddU64((uint64_t)csetSurvInputAgeBytes[6],
                                          (uint64_t)csetSurvInputAgeBytes[7]),
                           (uint64_t)csetSurvInputAgeBytes[8]));
        // Right after threshold drops from > 2 to 2 (or whenever age >= 2
        // survivors share a curThreshold == 2 CSet), `promotedBytes` mixes
        // age-1 and age-2+ survivors: skip BOTH ledgers to avoid
        // misattribution.
        bool mixedDropToTwo = (in->curThreshold == 2U && in2Plus > 0ULL);
        if (!mixedDropToTwo) {
            uint64_t surv2 = (uint64_t)in->unpinnedSurvAgeBytes[2];
            uint64_t surv3Plus = helixSatAddU64(
                helixSatAddU64((uint64_t)in->unpinnedSurvAgeBytes[3],
                               (uint64_t)in->unpinnedSurvAgeBytes[4]),
                helixSatAddU64(
                    helixSatAddU64((uint64_t)in->unpinnedSurvAgeBytes[5],
                                   (uint64_t)in->unpinnedSurvAgeBytes[6]),
                    helixSatAddU64((uint64_t)in->unpinnedSurvAgeBytes[7],
                                   (uint64_t)in->unpinnedSurvAgeBytes[8])));
            uint64_t promo = (uint64_t)in->promotedBytes;
            uint64_t regBytes = (uint64_t)in->regionSize;

            if (in->curThreshold == 2U) {
                // `in2Plus == 0`: promotedBytes belongs strictly to age 1 -> 2.
                if (!age1WasHeld) {
                    helixUpdateTenuringAgeBucket(&guard->age1, in1,
                                                 helixSatAddU64(surv2, promo),
                                                 regBytes);
                }
                if (!age2WasHeld) {
                    helixUpdateTenuringAgeBucket(&guard->age2Plus, 0ULL, 0ULL,
                                                 regBytes);
                }
            } else {
                // `curThreshold >= 3`: age 1 -> 2 lands strictly in
                // `unpinnedSurvAgeBytes[2]`; age 2+ lands in
                // `unpinnedSurvAgeBytes[3..MAX] + promotedBytes`.
                if (!age1WasHeld) {
                    helixUpdateTenuringAgeBucket(&guard->age1, in1, surv2,
                                                 regBytes);
                }
                if (!age2WasHeld) {
                    helixUpdateTenuringAgeBucket(
                        &guard->age2Plus, in2Plus,
                        helixSatAddU64(surv3Plus, promo), regBytes);
                }
            }
        }
    }

    bool age1Active = (in->committedEnd >= 64U && guard->age1.holdCycles > 0U);
    bool age2Active =
        (in->committedEnd >= 64U && guard->age2Plus.holdCycles > 0U);
    bool age1ForcedOne = (age1Active && nextThresh > 1U);
    if (age1ForcedOne) {
        nextThresh = 1U;
    } else if (age2Active && nextThresh > 2U) {
        nextThresh = 2U;
    }

    // Track whether the age-1 guard (not heap-filling or maxPromotionAge == 1)
    // forced threshold to 1 so large pointer-free arrays still see 2.
    guard->age1CappedToOne = age1ForcedOne ? 1U : 0U;
    return nextThresh;
}

uint8_t HelixPolicy_EffectiveYoungEagerLeafTenuring(
    uint8_t curTenuring, const HelixTenuringAgeGuard *guard) {
    if (curTenuring <= 1U && guard != NULL && guard->age1CappedToOne != 0U) {
        return (uint8_t)HELIX_PROMOTION_AGE;
    }
    return curTenuring;
}

uint8_t HelixPolicy_ComputePinnedYoungPromoAge(uint8_t tenuringThreshold,
                                               uint8_t maxPromotionAge,
                                               bool hasSuspendedStackPin) {
    uint8_t maxPromo = maxPromotionAge;
    if (maxPromo < (uint8_t)HELIX_MIN_PROMOTION_AGE) {
        maxPromo = (uint8_t)HELIX_MIN_PROMOTION_AGE;
    }
    if (maxPromo > (uint8_t)HELIX_MAX_PROMOTION_AGE) {
        maxPromo = (uint8_t)HELIX_MAX_PROMOTION_AGE;
    }
    uint8_t floorAge = (maxPromo < (uint8_t)HELIX_PROMOTION_AGE)
                           ? maxPromo
                           : (uint8_t)HELIX_PROMOTION_AGE;
    uint8_t promoAge = tenuringThreshold;
    if (promoAge < floorAge) {
        promoAge = floorAge;
    }
    if (promoAge > maxPromo) {
        promoAge = maxPromo;
    }
    if (hasSuspendedStackPin &&
        promoAge > (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE) {
        promoAge = (uint8_t)HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE;
    }
    return promoAge;
}

bool HelixPolicy_WillPinnedRegionTenureThisStw(bool oldActive, uint8_t curAge,
                                               uint8_t pinnedPromoAge,
                                               uint32_t permanentPinCount,
                                               bool isRawPtrRegion) {
    if (oldActive || isRawPtrRegion || pinnedPromoAge == 0U) {
        return false;
    }
    uint8_t nextAge = curAge < 255U ? (uint8_t)(curAge + 1U) : 255U;
    return (nextAge >= pinnedPromoAge) || (permanentPinCount > 0U);
}

bool HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(bool oldActive,
                                                     uint8_t curAge,
                                                     uint8_t effPromoAge,
                                                     uint32_t livePinCount,
                                                     bool conservativeKeep) {
    if (oldActive || effPromoAge == 0U) {
        return false;
    }
    if (conservativeKeep) {
        uint8_t cap = (effPromoAge < 255U) ? (uint8_t)(effPromoAge + 1U) : 255U;
        return curAge >= cap;
    }
    return livePinCount > 0U && curAge >= effPromoAge;
}

size_t HelixPolicy_ComputeStwRootWorkUnits(
    size_t actualStackBytes, size_t customBytes, size_t specialCount,
    size_t prevScanBytes, size_t prevSpecialCount, size_t maxStealable,
    bool scanSpecials, size_t wakeupBytes, size_t specialEstBytes) {
    if (maxStealable == 0U || wakeupBytes == 0U) {
        return 0U;
    }
    size_t baseBytes = (SIZE_MAX - actualStackBytes < customBytes)
                           ? SIZE_MAX
                           : (actualStackBytes + customBytes);
    size_t estScanBytes = baseBytes;
    if (scanSpecials) {
        if (prevScanBytes > 0U && specialCount <= prevSpecialCount) {
            if (prevScanBytes > estScanBytes) {
                estScanBytes = prevScanBytes;
            }
        } else if (specialCount > 0U && specialEstBytes > 0U) {
            size_t specEst = (specialCount > SIZE_MAX / specialEstBytes)
                                 ? SIZE_MAX
                                 : (specialCount * specialEstBytes);
            estScanBytes = (SIZE_MAX - estScanBytes < specEst)
                               ? SIZE_MAX
                               : (estScanBytes + specEst);
        }
    }
    size_t units;
    if (estScanBytes == 0U) {
        units = 1U;
    } else if (estScanBytes > SIZE_MAX - (wakeupBytes - 1U)) {
        units = maxStealable;
    } else {
        units = (estScanBytes + (wakeupBytes - 1U)) / wakeupBytes;
    }
    if (units == 0U) {
        units = 1U;
    }
    if (units > maxStealable) {
        units = maxStealable;
    }
    return units;
}

size_t HelixPolicy_ComputeEffectiveStwSpecialCount(size_t specialCount,
                                                   uint64_t prevSkipped,
                                                   uint64_t prevResumed,
                                                   bool canSkipCache) {
    if (!canSkipCache || specialCount == 0U) {
        return specialCount;
    }
    // PITFALL: Discount O(1) cache-skipped (`youngCleanHandle` /
    // `oldPinHandle`) and resumed (`curHandle == NULL`) specials ONLY on passes
    // that actually run O(1) skipping (`canSkipCache == true`). Never discount
    // `Init-Old-Mark` or `Full-STW`, which must walk every suspended stack.
    // Each skipped entry reads ~64B of metadata (~1/64 of a 4 KiB full stack
    // walk); keeping full weight on `unskipped` guarantees immediate burst
    // wakeup whenever >= 1024 uncached or newly suspended virtual threads
    // appear.
    uint64_t fastTotal = (UINT64_MAX - prevSkipped < prevResumed)
                             ? UINT64_MAX
                             : (prevSkipped + prevResumed);
    size_t fastCapped = (fastTotal >= (uint64_t)specialCount)
                            ? specialCount
                            : (size_t)fastTotal;
    size_t unskipped = specialCount - fastCapped;
    size_t fastEquiv =
        fastCapped >> 6; // 64B metadata / 4096B full stack = 1/64
    return unskipped + fastEquiv;
}

size_t HelixPolicy_ComputeStwYoungDrainUnits(size_t chunkCount,
                                             bool hasAtLeast32Items,
                                             size_t arraySlices,
                                             bool hasDequeWork) {
    if (chunkCount == 0U && arraySlices == 0U && !hasDequeWork) {
        return 0U;
    }
    if (chunkCount <= 1U && !hasAtLeast32Items && arraySlices == 0U &&
        !hasDequeWork) {
        return 1U;
    }
    const size_t sat = (size_t)HELIX_MAX_GC_THREADS;
    size_t raw = chunkCount >= sat ? sat : chunkCount;
    raw = (arraySlices >= sat - raw) ? sat : (raw + arraySlices);
    if (raw < 2U) {
        raw = 2U;
    }
    size_t units = (raw > sat / 2U) ? sat : (raw * 2U);
    if (units < 4U) {
        units = 4U;
    }
    return units;
}

size_t HelixPolicy_ComputeStwMarkWorkUnits(size_t queueChunks,
                                           bool hasAtLeast32Items,
                                           size_t spanUnits,
                                           size_t arraySlices) {
    if (queueChunks == 0U && spanUnits == 0U && arraySlices == 0U) {
        return 0U;
    }
    if (queueChunks <= 1U && !hasAtLeast32Items && spanUnits <= 1U &&
        arraySlices == 0U) {
        return 1U;
    }
    const size_t sat = (size_t)HELIX_MAX_GC_THREADS;
    size_t raw = queueChunks >= sat ? sat : queueChunks;
    raw = (spanUnits >= sat - raw) ? sat : (raw + spanUnits);
    raw = (arraySlices >= sat - raw) ? sat : (raw + arraySlices);
    if (raw < 2U) {
        raw = 2U;
    }
    size_t units = (raw > sat / 2U) ? sat : (raw * 2U);
    if (units < 4U) {
        units = 4U;
    }
    return units;
}

size_t HelixPolicy_ComputeStwOldLvbDrainUnits(size_t chunkCount,
                                              bool hasAtLeast64Items) {
    if (chunkCount == 0U) {
        return 0U;
    }
    if (chunkCount == 1U && !hasAtLeast64Items) {
        return 1U;
    }
    const size_t sat = (size_t)HELIX_MAX_GC_THREADS;
    size_t raw = chunkCount >= sat ? sat : chunkCount;
    if (raw < 2U) {
        raw = 2U;
    }
    size_t units = (raw > sat / 2U) ? sat : (raw * 2U);
    if (units < 4U) {
        units = 4U;
    }
    return units;
}

bool HelixPolicy_ShouldBurstStwRoots(bool explicitBurst, bool scanSpecials,
                                     size_t effSpecialCount,
                                     size_t mutatorCount,
                                     size_t actualStackBytes,
                                     size_t customBytes, size_t workUnits) {
    if (explicitBurst) {
        return true;
    }
    if (scanSpecials && effSpecialCount >= 1024U) {
        return true;
    }
    size_t totalBytes = (SIZE_MAX - actualStackBytes < customBytes)
                            ? SIZE_MAX
                            : (actualStackBytes + customBytes);
    return mutatorCount >= 64U || totalBytes >= ((size_t)256U << 10) ||
           workUnits >= 16U;
}

static uint32_t helix_climber_score(uint32_t surv, uint32_t promo,
                                    uint32_t pauseOv) {
    // Linear weighted fixed-point objective in [0, 1000] (higher is better):
    // 50.0% Young reclamation efficiency (1000 - survival), penalized by
    // 18.75% (3/16) premature promotion and 31.25% (5/16) Young GC pause
    // overhead. Uses power-of-two shift (`>> 4`) for zero-division O(1)
    // determinism on 32-bit/embedded CPUs and fast CBMC verification.
    uint32_t penalty = (surv * 8U + promo * 3U + pauseOv * 5U) >> 4;
    return 1000U - penalty;
}

static uint32_t helix_climber_ewma_anchor(uint32_t cur, uint32_t sample) {
    // Symmetric rounded 25% EWMA with +/-1 minimum step so steady anchor
    // observations converge cleanly to the true baseline without ratcheting
    // permanently upward on transient spikes or freezing above slow drifts.
    if (sample > cur) {
        uint32_t diff = sample - cur;
        uint32_t step = (diff + 2U) >> 2;
        return cur + (step > 0U ? step : 1U);
    }
    if (sample < cur) {
        uint32_t diff = cur - sample;
        uint32_t step = (diff + 2U) >> 2;
        return cur - (step > 0U ? step : 1U);
    }
    return cur;
}

static int32_t helix_climber_clamp_offset(int32_t off) {
    if (off < -HELIX_CLIMBER_MAX_OFFSET_PERMILLE) {
        return -HELIX_CLIMBER_MAX_OFFSET_PERMILLE;
    }
    if (off > HELIX_CLIMBER_MAX_OFFSET_PERMILLE) {
        return HELIX_CLIMBER_MAX_OFFSET_PERMILLE;
    }
    return off;
}

static int32_t helix_climber_clamp_step(int32_t step) {
    if (step < HELIX_CLIMBER_MIN_STEP_PERMILLE) {
        return HELIX_CLIMBER_MIN_STEP_PERMILLE;
    }
    if (step > HELIX_CLIMBER_MAX_STEP_PERMILLE) {
        return HELIX_CLIMBER_MAX_STEP_PERMILLE;
    }
    return step;
}

static int32_t helix_climber_half_step(int32_t step) {
    int32_t clamped = helix_climber_clamp_step(step);
    return helix_climber_clamp_step((int32_t)((uint32_t)clamped >> 1));
}

static int32_t helix_climber_damp_step(int32_t step) {
    int32_t clamped = helix_climber_clamp_step(step);
    return helix_climber_clamp_step((int32_t)(((uint32_t)clamped * 3U) >> 2));
}

static uint8_t helix_climber_flip_dir(uint8_t dir) {
    return (dir == HELIX_CLIMBER_DIR_GROW) ? HELIX_CLIMBER_DIR_SHRINK
                                           : HELIX_CLIMBER_DIR_GROW;
}

static int32_t helix_climber_dir_sign(uint8_t dir) {
    return (dir == HELIX_CLIMBER_DIR_GROW) ? 1 : -1;
}

static uint8_t helix_climber_shift_dir(uint32_t surv, uint8_t fallbackDir) {
    if (surv >= HELIX_CLIMBER_HIGH_SURV_PERMILLE) {
        return HELIX_CLIMBER_DIR_SHRINK;
    }
    if (surv <= HELIX_CLIMBER_LOW_SURV_PERMILLE) {
        return HELIX_CLIMBER_DIR_GROW;
    }
    return fallbackDir;
}

static bool helix_climber_at_wall_in_dir(int32_t offset, uint8_t dir) {
    return (offset >= HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
            dir == HELIX_CLIMBER_DIR_GROW) ||
           (offset <= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
            dir == HELIX_CLIMBER_DIR_SHRINK);
}

void HelixPolicy_ClimberInit(HelixWindowClimber *c) {
    if (c == NULL) {
        return;
    }
    c->offsetPermille = 0;
    c->stepPermille = HELIX_CLIMBER_INIT_STEP_PERMILLE;
    c->anchorOffsetPermille = 0;
    c->anchorScorePermille = 0U;
    c->prevScorePermille = 0U;
    c->sampleCount = 0U;
    c->stableCount = 0U;
    c->direction = HELIX_CLIMBER_DIR_GROW;
    c->state = HELIX_CLIMBER_STATE_CLIMB;
    c->regressedSteps = 0U;
    c->pad = 0U;
}

int32_t HelixPolicy_ClimberObserve(HelixWindowClimber *c,
                                   uint32_t survivalPermille,
                                   uint32_t promotionPermille,
                                   uint32_t pauseOverheadPermille) {
    if (c == NULL) {
        return 0;
    }

    uint32_t s = survivalPermille > 1000U ? 1000U : survivalPermille;
    uint32_t p = promotionPermille > 1000U ? 1000U : promotionPermille;
    uint32_t o = pauseOverheadPermille > 1000U ? 1000U : pauseOverheadPermille;
    uint32_t score = helix_climber_score(s, p, o);

    // Defensive clamp of state invariants so corrupted or manually-populated
    // structs never trigger signed overflow or out-of-range outputs.
    c->offsetPermille = helix_climber_clamp_offset(c->offsetPermille);
    c->anchorOffsetPermille =
        helix_climber_clamp_offset(c->anchorOffsetPermille);
    c->stepPermille = helix_climber_clamp_step(c->stepPermille);
    if (c->anchorScorePermille > 1000U) {
        c->anchorScorePermille = 1000U;
    }
    if (c->prevScorePermille > 1000U) {
        c->prevScorePermille = 1000U;
    }
    if (c->direction != HELIX_CLIMBER_DIR_SHRINK &&
        c->direction != HELIX_CLIMBER_DIR_GROW) {
        c->direction = HELIX_CLIMBER_DIR_GROW;
    }
    if (c->state != HELIX_CLIMBER_STATE_CLIMB &&
        c->state != HELIX_CLIMBER_STATE_PROBE &&
        c->state != HELIX_CLIMBER_STATE_AUDIT) {
        c->state = HELIX_CLIMBER_STATE_CLIMB;
    }

    // Cold-start sample: plant initial anchor and launch first bounded step.
    if (c->sampleCount == 0U) {
        c->anchorOffsetPermille = c->offsetPermille;
        c->anchorScorePermille = score;
        c->prevScorePermille = score;
        c->sampleCount = 1U;
        c->stableCount = 0U;
        c->regressedSteps = 0U;
        c->stepPermille = HELIX_CLIMBER_INIT_STEP_PERMILLE;
        c->direction = helix_climber_shift_dir(s, HELIX_CLIMBER_DIR_GROW);
        if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
            c->direction = helix_climber_flip_dir(c->direction);
        }
        c->offsetPermille = helix_climber_clamp_offset(
            c->offsetPermille +
            helix_climber_dir_sign(c->direction) * c->stepPermille);
        c->state = HELIX_CLIMBER_STATE_CLIMB;
        return c->offsetPermille;
    }

    if (c->sampleCount < UINT32_MAX) {
        c->sampleCount++;
    }

    const uint32_t oldAnchorScore = c->anchorScorePermille;
    c->prevScorePermille = score;

    // -------------------------------------------------------------------------
    // AUDIT state: verify anchor score after rollback; if anchor score is no
    // longer achievable (or jumped upward dramatically), stand down stale
    // anchor and restart climbing for the new workload phase.
    // -------------------------------------------------------------------------
    if (c->state == HELIX_CLIMBER_STATE_AUDIT) {
        bool auditFailed =
            (score + HELIX_CLIMBER_DEADBAND_PERMILLE < oldAnchorScore);
        bool majorUpShift =
            (score >= oldAnchorScore + HELIX_CLIMBER_SHIFT_THRESHOLD_PERMILLE);
        if (auditFailed || majorUpShift) {
            c->anchorOffsetPermille = c->offsetPermille;
            c->anchorScorePermille = score;
            c->stepPermille = HELIX_CLIMBER_INIT_STEP_PERMILLE;
            c->regressedSteps = 0U;
            c->stableCount = 0U;
            c->direction = helix_climber_shift_dir(s, c->direction);
            if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
                c->direction = helix_climber_flip_dir(c->direction);
            }
            c->offsetPermille = helix_climber_clamp_offset(
                c->offsetPermille +
                helix_climber_dir_sign(c->direction) * c->stepPermille);
            c->state = HELIX_CLIMBER_STATE_CLIMB;
            return c->offsetPermille;
        }

        // Anchor score confirmed within deadband: smoothly track true anchor
        // baseline with symmetric 25% EWMA and keep anchorOffset synchronized.
        c->anchorOffsetPermille = c->offsetPermille;
        c->anchorScorePermille =
            helix_climber_ewma_anchor(oldAnchorScore, score);
        c->state = HELIX_CLIMBER_STATE_CLIMB;
        if (c->regressedSteps < HELIX_CLIMBER_MAX_REGRESSIONS) {
            // Only one side of anchor has regressed; probe reversed direction
            // using the already-halved step unless blocked by a boundary wall.
            if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
                c->regressedSteps = HELIX_CLIMBER_MAX_REGRESSIONS;
                c->stableCount = 1U;
            } else {
                c->stableCount = 0U;
                c->offsetPermille = helix_climber_clamp_offset(
                    c->offsetPermille +
                    helix_climber_dir_sign(c->direction) * c->stepPermille);
            }
        } else {
            // Both directions regressed (or probe regressed): settle cleanly
            // at anchor until periodic PROBE_INTERVAL fires.
            c->stableCount = 1U;
        }
        return c->offsetPermille;
    }

    // -------------------------------------------------------------------------
    // PROBE state: evaluate periodic low-amplitude exploration step strictly
    // against the smoothed anchor score (prevents a single prior lucky sample
    // in prevScore from falsely rolling back an anchor-improving probe).
    // -------------------------------------------------------------------------
    if (c->state == HELIX_CLIMBER_STATE_PROBE) {
        bool regressed =
            (score + HELIX_CLIMBER_DEADBAND_PERMILLE < oldAnchorScore);
        bool improved =
            (!regressed) &&
            (score >= oldAnchorScore + HELIX_CLIMBER_IMPROVE_EPSILON_PERMILLE);

        if (improved) {
            c->anchorOffsetPermille = c->offsetPermille;
            c->anchorScorePermille = score;
            c->regressedSteps = 0U;
            c->stableCount = 0U;
            if (score >=
                oldAnchorScore + HELIX_CLIMBER_EXTERNAL_JUMP_PERMILLE) {
                c->stepPermille = HELIX_CLIMBER_INIT_STEP_PERMILLE;
                c->direction = helix_climber_shift_dir(s, c->direction);
                if (helix_climber_at_wall_in_dir(c->offsetPermille,
                                                 c->direction)) {
                    c->direction = helix_climber_flip_dir(c->direction);
                }
            } else {
                // Start probe-discovered refinement smoothly at probe amplitude
                // (if the probe just reached a boundary wall and improved, keep
                // direction so clamping settles cleanly at the newly proven
                // wall).
                c->stepPermille = HELIX_CLIMBER_PROBE_STEP_PERMILLE;
            }
            c->offsetPermille = helix_climber_clamp_offset(
                c->offsetPermille +
                helix_climber_dir_sign(c->direction) * c->stepPermille);
            c->state = HELIX_CLIMBER_STATE_CLIMB;
            return c->offsetPermille;
        }

        if (regressed) {
            c->offsetPermille = c->anchorOffsetPermille;
            c->direction = helix_climber_flip_dir(c->direction);
            c->stepPermille = helix_climber_half_step(c->stepPermille);
            if (c->regressedSteps < UINT8_MAX) {
                c->regressedSteps++;
            }
            c->stableCount = 0U;
            c->state = HELIX_CLIMBER_STATE_AUDIT;
            return c->offsetPermille;
        }

        // Neutral probe: return to proven anchor, alternate next probe side.
        c->offsetPermille = c->anchorOffsetPermille;
        c->direction = helix_climber_flip_dir(c->direction);
        c->stepPermille = helix_climber_half_step(c->stepPermille);
        c->regressedSteps = HELIX_CLIMBER_MAX_REGRESSIONS;
        c->stableCount = 0U;
        c->state = HELIX_CLIMBER_STATE_CLIMB;
        return c->offsetPermille;
    }

    // -------------------------------------------------------------------------
    // CLIMB state (Sub-mode A): parked/settled at anchor -> watch for phase
    // shifts, smoothly track baseline via symmetric EWMA, or launch periodic
    // low-amplitude probe after PROBE_INTERVAL.
    // -------------------------------------------------------------------------
    if (c->offsetPermille == c->anchorOffsetPermille) {
        bool majorDrop =
            (score + HELIX_CLIMBER_SHIFT_THRESHOLD_PERMILLE <= oldAnchorScore);
        bool majorRise =
            (score >= oldAnchorScore + HELIX_CLIMBER_SHIFT_THRESHOLD_PERMILLE);
        if (majorDrop || majorRise) {
            c->anchorOffsetPermille = c->offsetPermille;
            c->anchorScorePermille = score;
            c->stepPermille = HELIX_CLIMBER_INIT_STEP_PERMILLE;
            c->regressedSteps = 0U;
            c->stableCount = 0U;
            c->direction = helix_climber_shift_dir(
                s, helix_climber_flip_dir(c->direction));
            if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
                c->direction = helix_climber_flip_dir(c->direction);
            }
            c->offsetPermille = helix_climber_clamp_offset(
                c->offsetPermille +
                helix_climber_dir_sign(c->direction) * c->stepPermille);
            c->state = HELIX_CLIMBER_STATE_CLIMB;
            return c->offsetPermille;
        }

        if (score + HELIX_CLIMBER_DEADBAND_PERMILLE < oldAnchorScore) {
            // Moderate drop while stationary at anchor: damp anchor reference
            // halfway toward observed score and immediately launch a probe.
            c->anchorScorePermille = (oldAnchorScore + score) >> 1;
            c->stableCount = 0U;
            c->direction = helix_climber_shift_dir(s, c->direction);
            if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
                c->direction = helix_climber_flip_dir(c->direction);
            }
            c->offsetPermille = helix_climber_clamp_offset(
                c->offsetPermille + helix_climber_dir_sign(c->direction) *
                                        HELIX_CLIMBER_PROBE_STEP_PERMILLE);
            c->state = HELIX_CLIMBER_STATE_PROBE;
            return c->offsetPermille;
        }

        c->anchorScorePermille =
            helix_climber_ewma_anchor(oldAnchorScore, score);
        if (c->stableCount < UINT32_MAX) {
            c->stableCount++;
        }
        if (c->stableCount >= HELIX_CLIMBER_PROBE_INTERVAL) {
            c->stableCount = 0U;
            if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
                c->direction = helix_climber_flip_dir(c->direction);
            }
            c->offsetPermille = helix_climber_clamp_offset(
                c->offsetPermille + helix_climber_dir_sign(c->direction) *
                                        HELIX_CLIMBER_PROBE_STEP_PERMILLE);
            c->state = HELIX_CLIMBER_STATE_PROBE;
        }
        return c->offsetPermille;
    }

    // -------------------------------------------------------------------------
    // CLIMB state (Sub-mode B): active step away from anchor. Compare strictly
    // against oldAnchorScore so sub-deadband noise rebounds cannot trigger
    // spurious drift into boundary walls.
    // -------------------------------------------------------------------------
    bool regressed = (score + HELIX_CLIMBER_DEADBAND_PERMILLE < oldAnchorScore);
    bool improved =
        (!regressed) &&
        (score >= oldAnchorScore + HELIX_CLIMBER_IMPROVE_EPSILON_PERMILLE);

    if (regressed) {
        c->offsetPermille = c->anchorOffsetPermille;
        c->direction = helix_climber_flip_dir(c->direction);
        c->stepPermille = helix_climber_half_step(c->stepPermille);
        if (c->regressedSteps < UINT8_MAX) {
            c->regressedSteps++;
        }
        c->stableCount = 0U;
        c->state = HELIX_CLIMBER_STATE_AUDIT;
        return c->offsetPermille;
    }

    if (improved) {
        c->anchorOffsetPermille = c->offsetPermille;
        c->anchorScorePermille = score;
        c->regressedSteps = 0U;
        c->stableCount = 0U;
        uint32_t gain = score - oldAnchorScore;
        if (score >= oldAnchorScore + HELIX_CLIMBER_EXTERNAL_JUMP_PERMILLE) {
            c->stepPermille = HELIX_CLIMBER_INIT_STEP_PERMILLE;
            c->direction = helix_climber_shift_dir(s, c->direction);
            if (helix_climber_at_wall_in_dir(c->offsetPermille, c->direction)) {
                c->direction = helix_climber_flip_dir(c->direction);
            }
        } else if (gain >= HELIX_CLIMBER_GAIN_WIDE_PERMILLE) {
            c->stepPermille = helix_climber_clamp_step(
                c->stepPermille + HELIX_CLIMBER_WIDEN_LARGE_PERMILLE);
        } else if (gain >= HELIX_CLIMBER_GAIN_MILD_PERMILLE) {
            c->stepPermille = helix_climber_clamp_step(
                c->stepPermille + HELIX_CLIMBER_WIDEN_SMALL_PERMILLE);
        }
        c->offsetPermille = helix_climber_clamp_offset(
            c->offsetPermille +
            helix_climber_dir_sign(c->direction) * c->stepPermille);
        return c->offsetPermille;
    }

    // Neutral plateau (within deadband, no meaningful improvement).
    if (score >= oldAnchorScore) {
        c->anchorOffsetPermille = c->offsetPermille;
        c->anchorScorePermille = score;
        if (c->stepPermille > HELIX_CLIMBER_MIN_STEP_PERMILLE &&
            c->regressedSteps < HELIX_CLIMBER_MAX_REGRESSIONS) {
            // A wide step can straddle a unimodal peak (equal score on both
            // sides): bisect inward by halving step and flipping direction.
            c->stepPermille = helix_climber_half_step(c->stepPermille);
            c->direction = helix_climber_flip_dir(c->direction);
            if (c->regressedSteps < UINT8_MAX) {
                c->regressedSteps++;
            }
            c->stableCount = 0U;
            if (!helix_climber_at_wall_in_dir(c->offsetPermille,
                                              c->direction)) {
                c->offsetPermille = helix_climber_clamp_offset(
                    c->offsetPermille +
                    helix_climber_dir_sign(c->direction) * c->stepPermille);
            } else {
                // Anchor now equals offset at wall; next call enters Sub-mode A
                // for periodic inward probing.
                c->regressedSteps = HELIX_CLIMBER_MAX_REGRESSIONS;
                c->stableCount = 1U;
            }
        } else {
            // Anchor now equals offset; subsequent calls enter parked Sub-mode
            // A where periodic PROBE_INTERVAL fires cleanly.
            c->stepPermille = helix_climber_half_step(c->stepPermille);
            c->regressedSteps = HELIX_CLIMBER_MAX_REGRESSIONS;
            if (c->stableCount < UINT32_MAX) {
                c->stableCount++;
            }
        }
        return c->offsetPermille;
    }

    c->stepPermille = helix_climber_damp_step(c->stepPermille);
    if (c->stableCount < UINT32_MAX) {
        c->stableCount++;
    }
    if (c->stableCount >= HELIX_CLIMBER_NEUTRAL_CONFIRM_SAMPLES) {
        c->offsetPermille = c->anchorOffsetPermille;
        c->direction = helix_climber_flip_dir(c->direction);
        if (c->regressedSteps < UINT8_MAX) {
            c->regressedSteps++;
        }
        c->stableCount = 0U;
        c->state = HELIX_CLIMBER_STATE_AUDIT;
    }
    return c->offsetPermille;
}

uint32_t HelixPolicy_ApplyClimberYoungTarget(uint32_t baseTargetRegions,
                                             uint32_t minYoungRegions,
                                             uint32_t maxYoungRegions,
                                             int32_t offsetPermille) {
    int32_t clampedOff = helix_climber_clamp_offset(offsetPermille);
    uint64_t base64 = (uint64_t)baseTargetRegions;
    uint64_t scaled;
    if (clampedOff == 0) {
        scaled = base64;
    } else if (clampedOff > 0) {
        uint64_t delta = (base64 * (uint64_t)clampedOff + 500ULL) / 1000ULL;
        scaled = base64 + delta;
    } else {
        uint64_t neg = (uint64_t)(-clampedOff);
        uint64_t delta = (base64 * neg + 499ULL) / 1000ULL;
        scaled = base64 > delta ? (base64 - delta) : 0ULL;
    }
    if (scaled < (uint64_t)minYoungRegions) {
        scaled = (uint64_t)minYoungRegions;
    }
    if (scaled > (uint64_t)maxYoungRegions) {
        scaled = (uint64_t)maxYoungRegions;
    }
    return (uint32_t)scaled;
}

uint32_t HelixPolicy_ComputeFinalMarkRegionUnits(uint32_t committed,
                                                 uint32_t pinnedRegions) {
    if (committed == 0U) {
        return 0U;
    }
    uint64_t clampedPinned =
        (uint64_t)(pinnedRegions > committed ? committed : pinnedRegions);
    uint64_t weighted = (uint64_t)committed + (clampedPinned << 4);
    if (weighted < 4096ULL) {
        return 1U;
    }
    uint64_t units = (weighted + 2047ULL) >> 11;
    return units > (uint64_t)committed ? committed : (uint32_t)units;
}

uint64_t HelixPolicy_ComputeTtspWaitTimeoutNs(uint32_t targetYields,
                                              bool lowCore) {
    return HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(
        targetYields, lowCore ? (2U * HELIX_CPU_MILLI_PER_CORE)
                              : (4U * HELIX_CPU_MILLI_PER_CORE));
}

uint32_t HelixPolicy_ChooseNumaBlockShift(size_t regionSize) {
    uint32_t shift = HELIX_NUMA_MIN_BLOCK_SHIFT;
    while (shift < HELIX_NUMA_MAX_BLOCK_SHIFT && regionSize > 0U &&
           regionSize < (HELIX_NUMA_TARGET_BLOCK_BYTES >> shift)) {
        shift++;
    }
    return shift;
}

uint32_t HelixPolicy_ChooseNumaBlockShiftForHeap(size_t regionSize,
                                                 uint32_t maxRegions) {
    uint32_t shift = HelixPolicy_ChooseNumaBlockShift(regionSize);
    // Bound total `MPOL_PREFERRED` NUMA block runs to <= 4096 VMAs (< 7% of
    // Linux default `vm.max_map_count = 65530`) on 1–8 TiB heaps even when
    // smaller regions are configured.
    while (shift < HELIX_NUMA_MAX_VMA_BLOCK_SHIFT &&
           (maxRegions >> shift) > HELIX_NUMA_MAX_VMA_BLOCKS) {
        shift++;
    }
    return shift;
}

uint8_t HelixPolicy_EncodeNumaDomain(uint32_t node, uint32_t subGroup,
                                     uint32_t nodeCount) {
    // Partition the 4-bit domain index [0..15] adaptively between physical
    // socket/node bits and intra-socket L3/CCX subgroup bits so 2-, 4-, 8-,
    // and 16-socket hosts never suffer cross-socket domain aliasing.
    if (nodeCount <= 1U) {
        return (uint8_t)(subGroup & HELIX_NUMA_DOMAIN_MASK);
    }
    if (nodeCount <= 2U) {
        return (uint8_t)((((node & 1U) << 3) | (subGroup & 7U)) &
                         HELIX_NUMA_DOMAIN_MASK);
    }
    if (nodeCount <= 4U) {
        return (uint8_t)((((node & 3U) << 2) | (subGroup & 3U)) &
                         HELIX_NUMA_DOMAIN_MASK);
    }
    if (nodeCount <= 8U) {
        return (uint8_t)((((node & 7U) << 1) | (subGroup & 1U)) &
                         HELIX_NUMA_DOMAIN_MASK);
    }
    return (uint8_t)(node & HELIX_NUMA_DOMAIN_MASK);
}

uint32_t HelixPolicy_NumaSlotForRegion(uint32_t regionId, uint32_t blockShift,
                                       uint32_t nodeCount) {
    if (nodeCount <= 1U) {
        return 0U;
    }
    if (nodeCount > HELIX_NUMA_MAX_NODES) {
        nodeCount = HELIX_NUMA_MAX_NODES;
    }
    if (blockShift < HELIX_NUMA_MIN_BLOCK_SHIFT) {
        blockShift = HELIX_NUMA_MIN_BLOCK_SHIFT;
    } else if (blockShift > HELIX_NUMA_MAX_VMA_BLOCK_SHIFT) {
        blockShift = HELIX_NUMA_MAX_VMA_BLOCK_SHIFT;
    }
    return (regionId >> blockShift) % nodeCount;
}

void HelixPolicy_BuildNumaWordMasks(
    uint32_t nodeCount, uint32_t blockShift,
    uint64_t outMasks[HELIX_NUMA_MAX_NODES][HELIX_NUMA_MAX_NODES]) {
    if (outMasks == NULL) {
        return;
    }
    for (uint32_t p = 0U; p < HELIX_NUMA_MAX_NODES; p++) {
        for (uint32_t s = 0U; s < HELIX_NUMA_MAX_NODES; s++) {
            outMasks[p][s] = 0ULL;
        }
    }
    if (nodeCount <= 1U) {
        outMasks[0][0] = ~0ULL;
        return;
    }
    if (nodeCount > HELIX_NUMA_MAX_NODES) {
        nodeCount = HELIX_NUMA_MAX_NODES;
    }
    if (blockShift < HELIX_NUMA_MIN_BLOCK_SHIFT) {
        blockShift = HELIX_NUMA_MIN_BLOCK_SHIFT;
    } else if (blockShift > HELIX_NUMA_MAX_BLOCK_SHIFT) {
        blockShift = HELIX_NUMA_MAX_BLOCK_SHIFT;
    }
    for (uint32_t p = 0U; p < nodeCount; p++) {
        uint32_t baseRegion = p << 6;
        for (uint32_t b = 0U; b < 64U; b++) {
            uint32_t slot = ((baseRegion + b) >> blockShift) % nodeCount;
            outMasks[p][slot] |= (1ULL << b);
        }
    }
}

uint32_t HelixPolicy_NumaSlotForStripe(uint32_t stripeIdx, uint32_t stripeCount,
                                       uint32_t nodeCount) {
    if (nodeCount <= 1U || stripeCount == 0U) {
        return 0U;
    }
    if (nodeCount > HELIX_NUMA_MAX_NODES) {
        nodeCount = HELIX_NUMA_MAX_NODES;
    }
    if (stripeCount > HELIX_ACTIVE_REGION_STRIPES) {
        stripeCount = HELIX_ACTIVE_REGION_STRIPES;
    }
    uint32_t s = stripeIdx % stripeCount;
    if (stripeCount >= nodeCount) {
        return ((s + 1U) * nodeCount - 1U) / stripeCount;
    }
    return (s * nodeCount) / stripeCount;
}

uint32_t HelixPolicy_SelectNumaStripe(int numaSlot, uint32_t localCpuRank,
                                      uint32_t probe, uint32_t stripeCount,
                                      uint32_t nodeCount) {
    if (stripeCount <= 1U) {
        return 0U;
    }
    if (stripeCount > HELIX_ACTIVE_REGION_STRIPES) {
        stripeCount = HELIX_ACTIVE_REGION_STRIPES;
    }
    if (nodeCount <= 1U || numaSlot < 0) {
        return UINT32_MAX;
    }
    if (nodeCount > HELIX_NUMA_MAX_NODES) {
        nodeCount = HELIX_NUMA_MAX_NODES;
    }
    uint32_t uSlot = (uint32_t)numaSlot % nodeCount;
    if (stripeCount >= nodeCount) {
        uint32_t lo = (uSlot * stripeCount) / nodeCount;
        uint32_t hi = ((uSlot + 1U) * stripeCount) / nodeCount;
        uint32_t subLen = hi - lo;
        if (subLen <= 1U) {
            return lo;
        }
        uint32_t mixed = localCpuRank ^ probe;
        if ((subLen & (subLen - 1U)) == 0U) {
            return lo + (mixed & (subLen - 1U));
        }
        return lo + (mixed % subLen);
    }
    uint32_t base = (uSlot * stripeCount) / nodeCount;
    if (probe == 0U) {
        return base;
    }
    return (base + probe) % stripeCount;
}

uint32_t HelixPolicy_MinimumActiveStripes(uint32_t maxAllowed,
                                          uint32_t nodeCount) {
    if (maxAllowed <= 1U || nodeCount <= 1U) {
        return 1U;
    }
    if (maxAllowed > HELIX_ACTIVE_REGION_STRIPES) {
        maxAllowed = HELIX_ACTIVE_REGION_STRIPES;
    }
    if (nodeCount > HELIX_NUMA_MAX_NODES) {
        nodeCount = HELIX_NUMA_MAX_NODES;
    }
    uint32_t target = 1U;
    while (target < nodeCount && target < HELIX_ACTIVE_REGION_STRIPES &&
           (target << 1) <= maxAllowed) {
        target <<= 1;
    }
    return target;
}

static bool helix_is_space(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

static bool helix_parse_u32_tok(const char **p, uint32_t *outVal) {
    const char *s = *p;
    if (*s < '0' || *s > '9') {
        return false;
    }
    uint64_t acc = 0ULL;
    while (*s >= '0' && *s <= '9') {
        acc = acc * 10ULL + (uint64_t)(uint32_t)(*s - '0');
        if (acc > 0xFFFFFFFFULL) {
            return false;
        }
        s++;
    }
    *p = s;
    *outVal = (uint32_t)acc;
    return true;
}

uint32_t HelixPolicy_ParseLinuxRangeList(const char *raw, uint32_t maxValExcl,
                                         uint16_t *outIds, uint32_t outCap) {
    if (raw == NULL || maxValExcl == 0U) {
        return 0U;
    }
    if (maxValExcl > 65536U) {
        maxValExcl = 65536U;
    }
    const char *s = raw;
    while (helix_is_space(*s)) {
        s++;
    }
    if (*s == '\0') {
        return 0U;
    }
    uint32_t count = 0U;
    for (;;) {
        while (helix_is_space(*s)) {
            s++;
        }
        uint32_t lo = 0U;
        if (!helix_parse_u32_tok(&s, &lo)) {
            return 0U;
        }
        uint32_t hi = lo;
        if (*s == '-') {
            s++;
            if (!helix_parse_u32_tok(&s, &hi) || hi < lo) {
                return 0U;
            }
        }
        if (outIds != NULL && outCap > 0U && lo < maxValExcl) {
            uint32_t effHi = (hi >= maxValExcl) ? (maxValExcl - 1U) : hi;
            for (uint32_t v = lo; v <= effHi; v++) {
                uint16_t v16 = (uint16_t)v;
                uint32_t pos = 0U;
                bool exists = false;
                while (pos < count) {
                    if (outIds[pos] == v16) {
                        exists = true;
                        break;
                    }
                    if (outIds[pos] > v16) {
                        break;
                    }
                    pos++;
                }
                if (!exists) {
                    if (count < outCap) {
                        for (uint32_t k = count; k > pos; k--) {
                            outIds[k] = outIds[k - 1U];
                        }
                        outIds[pos] = v16;
                        count++;
                    } else if (pos < outCap) {
                        for (uint32_t k = outCap - 1U; k > pos; k--) {
                            outIds[k] = outIds[k - 1U];
                        }
                        outIds[pos] = v16;
                    }
                }
                if (v == effHi) {
                    break;
                }
            }
        }
        while (helix_is_space(*s)) {
            s++;
        }
        if (*s == '\0') {
            break;
        }
        if (*s != ',') {
            return 0U;
        }
        s++;
    }
    return count;
}

uint32_t HelixPolicy_AssignLlcDomains(const uint16_t *cpuLlcRepIds,
                                      const uint8_t *cpuAllowedMask,
                                      uint32_t cpuCount, uint32_t maxDomains,
                                      int8_t *outCpuToSlot,
                                      uint8_t *outCpuLocalRank) {
    if (outCpuToSlot != NULL) {
        for (uint32_t c = 0U; c < cpuCount; c++) {
            outCpuToSlot[c] = -1;
        }
    }
    if (outCpuLocalRank != NULL) {
        for (uint32_t c = 0U; c < cpuCount; c++) {
            outCpuLocalRank[c] = 0U;
        }
    }
    if (cpuLlcRepIds == NULL || cpuCount == 0U || maxDomains < 2U ||
        outCpuToSlot == NULL || outCpuLocalRank == NULL) {
        return 1U;
    }
    if (maxDomains > HELIX_NUMA_MAX_NODES) {
        maxDomains = HELIX_NUMA_MAX_NODES;
    }
    uint16_t uniqueReps[HELIX_NUMA_MAX_NODES];
    uint8_t slotRanks[HELIX_NUMA_MAX_NODES];
    for (uint32_t i = 0U; i < HELIX_NUMA_MAX_NODES; i++) {
        uniqueReps[i] = 0U;
        slotRanks[i] = 0U;
    }
    uint32_t numDomains = 0U;

    for (uint32_t c = 0U; c < cpuCount; c++) {
        if (cpuAllowedMask != NULL && cpuAllowedMask[c] == 0U) {
            continue;
        }
        uint16_t rep = cpuLlcRepIds[c];
        if (rep == UINT16_MAX) {
            continue;
        }
        uint32_t slot = numDomains;
        for (uint32_t d = 0U; d < numDomains; d++) {
            if (uniqueReps[d] == rep) {
                slot = d;
                break;
            }
        }
        if (slot == numDomains) {
            if (numDomains < maxDomains) {
                uniqueReps[numDomains] = rep;
                slot = numDomains++;
            } else {
                // Fold overflow LLC domains deterministically across active
                // slots so hosts with > maxDomains CCDs stay balanced.
                slot = (uint32_t)rep % maxDomains;
            }
        }
        outCpuToSlot[c] = (int8_t)slot;
        outCpuLocalRank[c] = slotRanks[slot];
        if (slotRanks[slot] < 255U) {
            slotRanks[slot]++;
        }
    }

    if (numDomains <= 1U) {
        for (uint32_t c = 0U; c < cpuCount; c++) {
            outCpuToSlot[c] = -1;
            outCpuLocalRank[c] = 0U;
        }
        return 1U;
    }
    return numDomains;
}

static char helix_ascii_lower(char c) {
    return (c >= 'A' && c <= 'Z') ? (char)(c + ('a' - 'A')) : c;
}

static bool helix_span_eq_ci(const char *s, size_t len, const char *lit) {
    size_t i = 0U;
    while (i < len && lit[i] != '\0') {
        if (helix_ascii_lower(s[i]) != lit[i]) {
            return false;
        }
        i++;
    }
    return i == len && lit[i] == '\0';
}

static bool helix_parse_strict_cap_span(const char *s, const char *end,
                                        uint32_t *outCap) {
    if (s >= end) {
        return false;
    }
    const char *p = s;
    uint32_t val = 0U;
    if (!helix_parse_u32_tok(&p, &val) || p != end) {
        return false;
    }
    *outCap = val;
    return true;
}

HelixNumaResolvedConfig HelixPolicy_ResolveNumaConfig(const char *envVal,
                                                      int compileDefault) {
    uint8_t baseMode = (compileDefault >= (int)HELIX_NUMA_CONFIG_AUTO &&
                        compileDefault <= (int)HELIX_NUMA_CONFIG_OFF)
                           ? (uint8_t)compileDefault
                           : (uint8_t)HELIX_NUMA_CONFIG_AUTO;
    HelixNumaResolvedConfig out;
    out.mode = baseMode;
    out.maxNodesCap = 0U;
    out.simNodes = 0U;
    out.envValid = 1U;

    if (envVal == NULL) {
        return out;
    }
    const char *start = envVal;
    while (helix_is_space(*start)) {
        start++;
    }
    if (*start == '\0') {
        return out;
    }
    const char *end = start;
    while (*end != '\0') {
        end++;
    }
    while (end > start && helix_is_space(*(end - 1))) {
        end--;
    }
    size_t len = (size_t)(end - start);

    if (helix_span_eq_ci(start, len, "auto")) {
        out.mode = (uint8_t)HELIX_NUMA_CONFIG_AUTO;
        return out;
    }
    if (helix_span_eq_ci(start, len, "preferred") ||
        helix_span_eq_ci(start, len, "local") ||
        helix_span_eq_ci(start, len, "1") ||
        helix_span_eq_ci(start, len, "true")) {
        out.mode = (uint8_t)HELIX_NUMA_CONFIG_PREFERRED;
        return out;
    }
    if (helix_span_eq_ci(start, len, "interleave")) {
        out.mode = (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE;
        return out;
    }
    if (helix_span_eq_ci(start, len, "off") ||
        helix_span_eq_ci(start, len, "0") ||
        helix_span_eq_ci(start, len, "false") ||
        helix_span_eq_ci(start, len, "none")) {
        out.mode = (uint8_t)HELIX_NUMA_CONFIG_OFF;
        return out;
    }

    const char *colon = NULL;
    for (const char *p = start; p < end; p++) {
        if (*p == ':') {
            colon = p;
            break;
        }
    }
    if (colon != NULL) {
        size_t headLen = (size_t)(colon - start);
        uint32_t argN = 0U;
        if (helix_parse_strict_cap_span(colon + 1, end, &argN)) {
            if (helix_span_eq_ci(start, headLen, "sim")) {
                if (argN <= 1U) {
                    out.mode = (uint8_t)HELIX_NUMA_CONFIG_OFF;
                    out.simNodes = 0U;
                } else {
                    if (out.mode == (uint8_t)HELIX_NUMA_CONFIG_OFF) {
                        out.mode = (uint8_t)HELIX_NUMA_CONFIG_AUTO;
                    }
                    out.simNodes = (uint8_t)(argN > HELIX_NUMA_MAX_NODES
                                                 ? HELIX_NUMA_MAX_NODES
                                                 : argN);
                }
                return out;
            }
            bool knownHead = false;
            uint8_t chosenMode = out.mode;
            if (helix_span_eq_ci(start, headLen, "nodes")) {
                knownHead = true;
                if (chosenMode == (uint8_t)HELIX_NUMA_CONFIG_OFF) {
                    chosenMode = (uint8_t)HELIX_NUMA_CONFIG_AUTO;
                }
            } else if (helix_span_eq_ci(start, headLen, "auto")) {
                knownHead = true;
                chosenMode = (uint8_t)HELIX_NUMA_CONFIG_AUTO;
            } else if (helix_span_eq_ci(start, headLen, "preferred") ||
                       helix_span_eq_ci(start, headLen, "local")) {
                knownHead = true;
                chosenMode = (uint8_t)HELIX_NUMA_CONFIG_PREFERRED;
            } else if (helix_span_eq_ci(start, headLen, "interleave")) {
                knownHead = true;
                chosenMode = (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE;
            }
            if (knownHead) {
                if (argN == 1U) {
                    out.mode = (uint8_t)HELIX_NUMA_CONFIG_OFF;
                    out.maxNodesCap = 1U;
                } else if (argN == 0U) {
                    out.mode = chosenMode;
                    out.maxNodesCap = 0U;
                } else {
                    out.mode = chosenMode;
                    out.maxNodesCap = (uint8_t)(argN > HELIX_NUMA_MAX_NODES
                                                    ? HELIX_NUMA_MAX_NODES
                                                    : argN);
                }
                return out;
            }
        }
    }

    out.envValid = 0U;
    return out;
}

bool HelixPolicy_ShouldIncludeNumaNode(uint8_t resolvedMode,
                                       bool anySysfsCpulist,
                                       uint32_t nodeTotalCpus,
                                       uint32_t usableAffinityCpus,
                                       bool hasAffinity) {
    if (resolvedMode == (uint8_t)HELIX_NUMA_CONFIG_OFF) {
        return false;
    }
    if (!anySysfsCpulist) {
        return true;
    }
    if (resolvedMode == (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE) {
        // Explicit bandwidth-first interleave spreads pages across all allowed
        // memory controllers (including CPU-less CXL memory-expander nodes and
        // sibling sockets when container cpuset restricts execution to 1 node).
        return true;
    }
    // Latency-first socket-local modes (`auto` / `preferred`): exclude CPU-less
    // memory-only nodes (e.g. CXL tiers) and sockets with zero allowed CPUs in
    // the process affinity mask so TLAB stripes never bind to remote/CXL DRAM.
    if (nodeTotalCpus == 0U) {
        return false;
    }
    if (hasAffinity && usableAffinityCpus == 0U) {
        return false;
    }
    return true;
}

#ifndef HELIX_POLICY_NO_GROUPING
size_t HelixPolicy_EstimateGroupingFreeSpace(size_t regionSize,
                                             uint32_t freeRegionCount,
                                             double promotionRateBytesPerSec,
                                             double estimatedGcTimeSec,
                                             double youngRatio) {
    HelixGroupingInput gIn;
    memset(&gIn, 0, sizeof(gIn));
    gIn.regionSize = regionSize;
    gIn.freeRegionCount = freeRegionCount;
    gIn.promotionRateBytesPerSec = promotionRateBytesPerSec;
    gIn.estimatedGcTimeSec = estimatedGcTimeSec;
    gIn.youngRatio = youngRatio;
    return HelixGrouping_EstimateFreeSpace(&gIn);
}

uint32_t HelixPolicy_ConstructGroupsFlat(
    uint32_t totalCommittedRegions, size_t regionSize, uint32_t freeRegionCount,
    double promotionRateBytesPerSec, double estimatedGcTimeSec,
    double liveThreshold, double youngRatio, uint32_t maxGroups,
    const uint32_t *oldRegionIds, const size_t *oldLiveBytes,
    const uint8_t *oldPinned, uint32_t oldCount, uint32_t *outGroupOffsets,
    uint32_t outOffsetsCap, uint32_t *outGroupRegionIds, uint32_t outIdsCap,
    size_t *outEstimatedFreeBytes, uint32_t *outTotalSelected) {
    if (outEstimatedFreeBytes != NULL) {
        *outEstimatedFreeBytes = 0U;
    }
    if (outTotalSelected != NULL) {
        *outTotalSelected = 0U;
    }
    if (outGroupOffsets != NULL && outOffsetsCap > 0U) {
        outGroupOffsets[0] = 0U;
    }
    if (totalCommittedRegions == 0U || regionSize == 0U || oldCount == 0U ||
        oldCount > totalCommittedRegions || oldRegionIds == NULL ||
        oldLiveBytes == NULL || oldPinned == NULL) {
        return 0U;
    }
    if (maxGroups == 0U || maxGroups > HELIX_MAX_GROUPS) {
        maxGroups = HELIX_MAX_GROUPS;
    }
    if (outGroupOffsets != NULL && outOffsetsCap < maxGroups + 1U) {
        return 0U;
    }

    const size_t regAlign = _Alignof(HelixRegion);
    if ((size_t)totalCommittedRegions >
        (SIZE_MAX - regAlign) / sizeof(HelixRegion)) {
        return 0U;
    }
    const size_t regBytes = (size_t)totalCommittedRegions * sizeof(HelixRegion);
    void *regionsRaw = calloc(1U, regBytes + regAlign);
    if (regionsRaw == NULL) {
        return 0U;
    }
    HelixRegion *regions =
        (HelixRegion *)(((uintptr_t)regionsRaw + (uintptr_t)(regAlign - 1U)) &
                        ~(uintptr_t)(regAlign - 1U));
    for (uint32_t k = 0U; k < oldCount; k++) {
        HelixRegion *r = &regions[k];
        r->id = k;
        atomic_init(&r->state, HELIX_REGION_OLD);
        atomic_init(&r->groupId, -1);
        atomic_init(&r->liveBytes, oldLiveBytes[k]);
        atomic_init(&r->tams, 0U);
        atomic_init(&r->top, 0U);
        atomic_init(&r->permanentPinCount, oldPinned[k] != 0U ? 1U : 0U);
        atomic_init(&r->transientPinCount, 0U);
        atomic_init(&r->cyclePinned, 0U);
    }

    HelixGroupingInput gIn;
    memset(&gIn, 0, sizeof(gIn));
    gIn.regions = regions;
    gIn.regionCount = totalCommittedRegions;
    gIn.regionSize = regionSize;
    gIn.freeRegionCount = freeRegionCount;
    gIn.promotionRateBytesPerSec = promotionRateBytesPerSec;
    gIn.estimatedGcTimeSec = estimatedGcTimeSec;
    gIn.liveThreshold = liveThreshold;
    gIn.youngRatio = youngRatio;
    gIn.maxGroups = maxGroups;

    HelixGroupPlan plan;
    HelixGroupPlan_Init(&plan);
    HelixGrouping_ConstructGroups(&gIn, &plan);

    if (outEstimatedFreeBytes != NULL) {
        *outEstimatedFreeBytes = plan.estimatedFreeBytes;
    }
    if (outTotalSelected != NULL) {
        *outTotalSelected = plan.totalSelectedRegions;
    }
    uint32_t written = 0U;
    uint32_t groupCount = plan.groupCount;
    if (outGroupOffsets != NULL && groupCount >= outOffsetsCap) {
        groupCount = outOffsetsCap > 0U ? (outOffsetsCap - 1U) : 0U;
    }
    for (uint32_t g = 0U; g < groupCount; g++) {
        HelixGroup *grp = &plan.groups[g];
        for (uint32_t j = 0U; j < grp->count; j++) {
            uint32_t idx = grp->regionIds[j];
            if (idx < oldCount) {
                if (outGroupRegionIds == NULL) {
                    written++;
                } else if (written < outIdsCap) {
                    outGroupRegionIds[written++] = oldRegionIds[idx];
                }
            }
        }
        if (outGroupOffsets != NULL && g + 1U < outOffsetsCap) {
            outGroupOffsets[g + 1U] = written;
        }
    }
    HelixGroupPlan_Destroy(&plan);
    free(regionsRaw);
    return groupCount;
}
#endif // !HELIX_POLICY_NO_GROUPING

// =============================================================================
// Elastic Square-Wave Pacing, MemBalancer PI & Redline Backpressure Policy
// =============================================================================
uint64_t HelixPolicy_Isqrt64(uint64_t n) {
    uint64_t rem = n;
    uint64_t res = 0ULL;
    for (int shift = 62; shift >= 0; shift -= 2) {
        uint64_t bit = 1ULL << (uint32_t)shift;
        if (rem >= res + bit) {
            rem -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
    }
    return res;
}

uint64_t HelixPolicy_ActiveBurstElapsedNs(uint64_t nowNs, uint64_t lastGcEndNs,
                                          uint64_t burstStartNs,
                                          uint64_t minWindowNs) {
    uint64_t floorWin =
        minWindowNs > 0ULL ? minWindowNs : HELIX_ELASTIC_MIN_BURST_WINDOW_NS;
    uint64_t anchor = burstStartNs > lastGcEndNs ? burstStartNs : lastGcEndNs;
    if (nowNs <= anchor) {
        return floorWin;
    }
    uint64_t elapsed = nowNs - anchor;
    return elapsed < floorWin ? floorWin : elapsed;
}

void HelixPolicy_UpdatePulseEnvelope(HelixPulseEnvelope *env,
                                     uint64_t instRateBps,
                                     uint32_t holdWindowTicks,
                                     uint32_t freeHostMemPermille,
                                     uint32_t muzzyBypassFloorPm) {
    if (env == NULL) {
        return;
    }
    uint64_t prev = env->envRateBps;
    // Strictly rising edge (`instRateBps > prev`, matching `HelixElasticPacing`
    // formal spec): never re-arm `holdTicks` on flat/zero steady cycles
    // (`0 == 0`), which would otherwise pin post-burst headroom indefinitely.
    if (instRateBps > prev) {
        uint64_t diff = instRateBps - prev;
        // Exact ceiling 3/4 step (`instRateBps - (diff >> 2)`, matching
        // `HelixElasticPacing.{lean,tla}`): guarantees strict progress even
        // when `diff == 1` so `envRateBps` converges cleanly to `instRateBps`
        // instead of stalling at `instRateBps - 1` and re-arming `holdTicks`
        // indefinitely under flat steady traffic.
        env->envRateBps = instRateBps - (diff >> 2);
        env->holdTicks =
            (freeHostMemPermille >= muzzyBypassFloorPm) ? holdWindowTicks : 0U;
    } else if (freeHostMemPermille < muzzyBypassFloorPm) {
        env->holdTicks = 0U;
        uint64_t diff = prev - instRateBps;
        // Exact ceiling eighth-decay (`ceil(diff / 8)`, matching
        // `HelixElasticPacing.{lean,tla}` across all `uint64_t` with zero
        // overflow kink at `UINT64_MAX / 7`).
        uint64_t step = (diff == 0ULL) ? 0ULL : (((diff - 1ULL) >> 3) + 1ULL);
        env->envRateBps = prev - step;
    } else if (env->holdTicks > 0U) {
        env->holdTicks--;
    } else {
        uint64_t diff = prev - instRateBps;
        uint64_t step = (diff == 0ULL) ? 0ULL : (((diff - 1ULL) >> 3) + 1ULL);
        env->envRateBps = prev - step;
    }
}

static uint64_t helixMulDiv64ExactLtDenom(uint64_t a, uint64_t b, uint64_t d) {
    if (a == 0ULL || b == 0ULL) {
        return 0ULL;
    }
    if ((a | b) <= 0xFFFFFFFFULL) {
        return (a * b) / d;
    }
#if defined(__SIZEOF_INT128__)
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) / (__uint128_t)d);
#else
    if (a <= (UINT64_MAX / b)) {
        return (a * b) / d;
    }
    // Portable exact 64x64 -> 128-bit multiply followed by 128 / 64 restoring
    // binary division (precondition: `0 < b < d`, so `hi < d` and the exact
    // quotient fits in `uint64_t` with zero overflow on 32-bit ILP32 / MSVC).
    uint64_t aLo = a & 0xFFFFFFFFULL;
    uint64_t aHi = a >> 32;
    uint64_t bLo = b & 0xFFFFFFFFULL;
    uint64_t bHi = b >> 32;
    uint64_t p0 = aLo * bLo;
    uint64_t p1 = aLo * bHi;
    uint64_t p2 = aHi * bLo;
    uint64_t p3 = aHi * bHi;
    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    uint64_t lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    uint64_t hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
    uint64_t rem = hi;
    uint64_t quot = 0ULL;
    for (unsigned bit = 0U; bit < 64U; bit++) {
        uint64_t carry = rem >> 63;
        rem = (rem << 1) | (lo >> 63);
        lo <<= 1;
        quot <<= 1;
        if (carry != 0ULL || rem >= d) {
            rem -= d;
            quot |= 1ULL;
        }
    }
    return quot;
#endif
}

uint32_t HelixPolicy_RollingMax4U32(uint32_t s0, uint32_t s1, uint32_t s2,
                                    uint32_t s3) {
    uint32_t m01 = s0 >= s1 ? s0 : s1;
    uint32_t m23 = s2 >= s3 ? s2 : s3;
    return m01 >= m23 ? m01 : m23;
}

uint32_t HelixPolicy_ComputeMemBalancerBaseRegions(
    uint32_t liveOldR, uint64_t envPromoBps, uint64_t oldScanRateBps,
    uint32_t targetCpuPermille, uint32_t reserveR, uint32_t nurseryR) {
    uint64_t effLive = liveOldR > 4U ? (uint64_t)liveOldR : 4ULL;
    uint64_t safeScan =
        oldScanRateBps > 0ULL ? oldScanRateBps : ((uint64_t)256ULL << 20);
    uint64_t safeTarget =
        targetCpuPermille > 0U
            ? (targetCpuPermille <= 1000U ? (uint64_t)targetCpuPermille
                                          : 1000ULL)
            : 100ULL;
    uint64_t scaledPromo = (envPromoBps <= (UINT64_MAX / 1000ULL))
                               ? (envPromoBps * 1000ULL)
                               : UINT64_MAX;
    uint64_t denom = (safeScan <= (UINT64_MAX / safeTarget))
                         ? (safeScan * safeTarget)
                         : UINT64_MAX;
    if (denom == 0ULL) {
        denom = 1ULL;
    }
    uint64_t liveSq = effLive * effLive;
    uint64_t q = scaledPromo / denom;
    uint64_t r = scaledPromo % denom;
    uint64_t radicand;
    if (liveSq > 0ULL && q > (UINT64_MAX / liveSq)) {
        radicand = UINT64_MAX;
    } else {
        uint64_t term1 = liveSq * q;
        uint64_t term2 = helixMulDiv64ExactLtDenom(liveSq, r, denom);
        radicand = (UINT64_MAX - term1 < term2) ? UINT64_MAX : (term1 + term2);
    }
    uint64_t sqrtHeadroom = HelixPolicy_Isqrt64(radicand);
    uint64_t total = (uint64_t)liveOldR + sqrtHeadroom + (uint64_t)reserveR +
                     (uint64_t)nurseryR;
    return total > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)total;
}

uint32_t HelixPolicy_StepElasticSoftMaxPi(
    int32_t *ioIntegralPermille, uint32_t baseRegions, uint32_t minRegions,
    uint32_t ceilingRegions, uint32_t tcpPermille, uint32_t targetPermille) {
    uint32_t minR = minRegions > 0U ? minRegions : 1U;
    uint32_t ceilR = ceilingRegions >= minR ? ceilingRegions : minR;
    int64_t curI =
        (ioIntegralPermille != NULL) ? (int64_t)(*ioIntegralPermille) : 0LL;
    if (curI < (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MIN_PM) {
        curI = (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MIN_PM;
    } else if (curI > (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MAX_PM) {
        curI = (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MAX_PM;
    }
    uint32_t clampedTcp = tcpPermille > 10000U ? 10000U : tcpPermille;
    uint32_t clampedTgt =
        targetPermille == 0U
            ? 100U
            : (targetPermille > 1000U ? 1000U : targetPermille);
    int64_t err = (int64_t)clampedTcp - (int64_t)clampedTgt;
    int64_t propPm = err / 2LL;
    if (propPm < -250LL) {
        propPm = -250LL;
    } else if (propPm > 1000LL) {
        propPm = 1000LL;
    }
    int64_t candI = curI + (err / 8LL);
    if (candI < (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MIN_PM) {
        candI = (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MIN_PM;
    } else if (candI > (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MAX_PM) {
        candI = (int64_t)HELIX_ELASTIC_PI_INTEGRAL_MAX_PM;
    }
    int64_t gainPm = 1000LL + propPm + candI;
    if (gainPm < 500LL) {
        gainPm = 500LL;
    } else if (gainPm > 2500LL) {
        gainPm = 2500LL;
    }
    uint64_t rawTarget64 = ((uint64_t)baseRegions * (uint64_t)gainPm) / 1000ULL;
    int64_t nextI;
    if (minR == ceilR || (rawTarget64 >= (uint64_t)ceilR && err > 0LL) ||
        (rawTarget64 <= (uint64_t)minR && err < 0LL)) {
        nextI = curI;
    } else {
        nextI = candI;
    }
    if (ioIntegralPermille != NULL) {
        *ioIntegralPermille = (int32_t)nextI;
    }
    if (rawTarget64 < (uint64_t)minR) {
        return minR;
    }
    if (rawTarget64 > (uint64_t)ceilR) {
        return ceilR;
    }
    return (uint32_t)rawTarget64;
}

HelixPressureZone HelixPolicy_ClassifyPressureZone(uint32_t freeR,
                                                   uint32_t reserveR,
                                                   uint32_t runwayR,
                                                   uint32_t growableR) {
    uint64_t twoRes = (uint64_t)reserveR * 2ULL;
    if (growableR == 0U && (uint64_t)freeR <= twoRes) {
        return HELIX_PRESSURE_REDLINE;
    }
    uint64_t yellowThresh = (uint64_t)reserveR + (uint64_t)runwayR;
    if ((uint64_t)freeR <= yellowThresh) {
        return HELIX_PRESSURE_YELLOW;
    }
    return HELIX_PRESSURE_GREEN;
}

uint32_t HelixPolicy_ComputeMemoryPressurePermille(uint32_t committedR,
                                                   uint32_t maxEffectiveR,
                                                   uint32_t freeR,
                                                   uint32_t reserveR) {
    // Measure utilization against the active effective ceiling when set so
    // tightening `softMaxCeiling` below `committedR` reports true pressure up
    // to 1000 permille instead of diluting against oversized committed memory.
    uint32_t cap = maxEffectiveR > 0U ? maxEffectiveR : committedR;
    if (cap == 0U) {
        return 0U;
    }
    uint32_t clampedFree = freeR > committedR ? committedR : freeR;
    uint32_t usedR = committedR - clampedFree;
    uint32_t basePm =
        (usedR >= cap)
            ? 1000U
            : (uint32_t)(((uint64_t)usedR * 1000ULL) / (uint64_t)cap);
    if (basePm > 1000U) {
        basePm = 1000U;
    }
    uint32_t growableR =
        maxEffectiveR > committedR ? (maxEffectiveR - committedR) : 0U;
    if (growableR == 0U) {
        uint64_t twoRes = (uint64_t)reserveR * 2ULL;
        if ((uint64_t)clampedFree <= (uint64_t)reserveR) {
            return 1000U;
        }
        if ((uint64_t)clampedFree <= twoRes && reserveR > 0U) {
            uint64_t rem = twoRes - (uint64_t)clampedFree;
            uint32_t redPm =
                900U + (uint32_t)((rem * 100ULL) / (uint64_t)reserveR);
            if (redPm > 1000U) {
                redPm = 1000U;
            }
            if (redPm > basePm) {
                basePm = redPm;
            }
        }
    }
    return basePm;
}

uint32_t HelixPolicy_ComputeElasticYoungCSetCap(HelixPressureZone zone,
                                                uint32_t freeR,
                                                uint32_t reserveR,
                                                uint32_t estSurvPermille) {
    uint32_t usableToSpace = freeR > reserveR ? (freeR - reserveR) : 0U;
    if (usableToSpace == 0U) {
        return 0U;
    }
    if (zone == HELIX_PRESSURE_REDLINE) {
        return usableToSpace;
    }
    uint32_t surv = estSurvPermille < 100U
                        ? 100U
                        : (estSurvPermille > 1000U ? 1000U : estSurvPermille);
    uint64_t cap64 = ((uint64_t)usableToSpace * 1000ULL) / (uint64_t)surv;
    return cap64 > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)cap64;
}

HelixAllocEscalationAction
HelixPolicy_ChooseElasticAllocEscalation(const HelixAllocEscalationInput *in,
                                         uint64_t entryReclaimEpoch,
                                         uint64_t curReclaimEpoch) {
    if (in == NULL) {
        return HELIX_ESCALATE_FULL_STW;
    }
    HelixAllocEscalationAction baseAct = HelixPolicy_ChooseAllocEscalation(in);
    if (baseAct == HELIX_ESCALATE_FULL_STW &&
        curReclaimEpoch > entryReclaimEpoch) {
        return HELIX_ESCALATE_STALL_NORMAL;
    }
    return baseAct;
}

void HelixPolicy_UpdateYoungSurvivalMetricsElastic(
    uint64_t prevYoungCount, uint64_t prevEwma, uint64_t prevPeak,
    uint32_t *ioCleanLowStreak, uint32_t stalledMutators, uint32_t csetCount,
    size_t regionSize, uint64_t copiedBytes, uint32_t emergencyPinnedYoung,
    uint64_t emergencyPinnedUsedBytes, uint32_t *outInstPermille,
    uint64_t *outNextEwma, uint64_t *outNextPeak) {
    uint32_t instPm = 0U;
    uint64_t nextEwma = prevEwma;
    uint64_t nextPeak = prevPeak;
    HelixPolicy_UpdateYoungSurvivalMetrics(
        prevYoungCount, prevEwma, prevPeak, csetCount, regionSize, copiedBytes,
        emergencyPinnedYoung, emergencyPinnedUsedBytes, &instPm, &nextEwma,
        &nextPeak);

    uint32_t streak = (ioCleanLowStreak != NULL) ? (*ioCleanLowStreak) : 0U;
    // Allow 2-region micro-CSets (not just >= 4) so tight/small heaps whose
    // Redline micro-CSet shrinks to 2-3 regions still snap back in 2 clean
    // cycles once overload subsides.
    if (emergencyPinnedYoung == 0U && stalledMutators == 0U &&
        csetCount >= 2U && prevYoungCount > 0ULL &&
        ((uint64_t)instPm * 2ULL) < prevPeak) {
        streak = (streak < UINT32_MAX) ? (streak + 1U) : UINT32_MAX;
        if (streak >= 2U) {
            uint64_t healed = (prevPeak + (uint64_t)instPm) >> 1;
            if (healed < (uint64_t)instPm) {
                healed = (uint64_t)instPm;
            }
            if (healed < nextPeak) {
                nextPeak = healed;
            }
        }
    } else {
        streak = 0U;
    }
    if (ioCleanLowStreak != NULL) {
        *ioCleanLowStreak = streak;
    }
    if (outInstPermille != NULL) {
        *outInstPermille = instPm;
    }
    if (outNextEwma != NULL) {
        *outNextEwma = nextEwma;
    }
    if (outNextPeak != NULL) {
        *outNextPeak = nextPeak;
    }
}

uint64_t HelixPolicy_ComputeStallInclusiveTcpWorkNs(
    uint64_t deltaGcCpuNs, uint64_t deltaStallNs, size_t activeMutators,
    uint32_t effectiveCpuMilli) {
    // Dimensionally exact stall-to-CPU-work mapping for
    // `HelixPolicy_ComputeGcIntensityPermille`:
    //   denomNs = deltaWallNs * min(mutCount * 1000, effCapMilli) / 1000.
    // `deltaStallNs` is summed across all `mutCount` mutators, so its average
    // per-mutator stall fraction `deltaStallNs / (mutCount * deltaWallNs)` maps
    // into `denomNs` units via factor `min(mutMilli, effCapMilli) / mutMilli`
    // (`1` on multi-core `mutCount <= effCores`; `effCapMilli / mutMilli` on
    // fractional vCPU or oversubscribed hosts). Never double-divide by
    // `mutCount`.
    if (deltaStallNs == 0ULL) {
        return deltaGcCpuNs;
    }
    uint32_t effCapMilli = helixClampCpuMilli(effectiveCpuMilli);
    uint64_t mutCount = activeMutators > 0U ? (uint64_t)activeMutators : 1ULL;
    if (mutCount > (uint64_t)HELIX_MAX_GC_THREADS) {
        mutCount = (uint64_t)HELIX_MAX_GC_THREADS;
    }
    uint32_t mutMilli =
        (uint32_t)(mutCount * (uint64_t)HELIX_CPU_MILLI_PER_CORE);
    uint64_t scaledStallNs =
        (mutMilli <= effCapMilli)
            ? deltaStallNs
            : helixMulDivFloorU64(deltaStallNs, (uint64_t)effCapMilli,
                                  (uint64_t)mutMilli);
    return (UINT64_MAX - deltaGcCpuNs < scaledStallNs)
               ? UINT64_MAX
               : (deltaGcCpuNs + scaledStallNs);
}

uint32_t HelixPolicy_ComputeRedlinePaceSlices(size_t allocBytes, uint32_t freeR,
                                              uint32_t reserveR,
                                              uint32_t consMarkPermille) {
    // Byte-proportional Redline slow-path assist slice count in [1..128]:
    // - For <= 512 KiB (TLAB refills 16-256 KiB and sub-512 KiB allocations):
    //   exact 32 KiB work units in [1..16] (doubled to [2..32] in deep
    //   Redline or high consMark >= 750 permille).
    // - For > 512 KiB (Humongous allocations 1 MiB..24.5+ MiB):
    //   +1 base slice per 512 KiB above 512 KiB up to 64 base / 128 deep
    //   slices, so 1000% Humongous bursts cannot bypass Redline backpressure
    //   via early saturation at 512 KiB.
    // Runtime callers (`HelixAssist_PaceRedlineSlowPath`) additionally enforce
    // a hard 200 us per-call wall-time cap and TTSP/STW preemption checks so
    // multi-slice pacing stays strictly TTSP-safe.
    uint64_t bytes64 = (uint64_t)allocBytes;
    uint64_t units;
    if (bytes64 <= 524288ULL) {
        units = (bytes64 + 32767ULL) >> 15;
        if (units < 1ULL) {
            units = 1ULL;
        }
    } else {
        uint64_t excess = bytes64 - 524288ULL;
        uint64_t extra = (excess <= (UINT64_MAX - 524287ULL))
                             ? ((excess + 524287ULL) >> 19)
                             : 48ULL;
        if (extra > 48ULL) {
            extra = 48ULL;
        }
        units = 16ULL + extra;
    }
    uint64_t deepThresh = (uint64_t)reserveR + ((uint64_t)reserveR >> 1);
    bool deepOrHeavy =
        ((uint64_t)freeR <= deepThresh) || (consMarkPermille >= 750U);
    uint64_t slices = deepOrHeavy ? (units << 1) : units;
    if (slices > 128ULL) {
        slices = 128ULL;
    }
    return (uint32_t)slices;
}

uint32_t HelixPolicy_ComputeProactiveYoungGrowStep(uint32_t committed,
                                                   uint32_t nextSoftMax,
                                                   size_t regionSize) {
    // Post-Young proactive expansion step bounded to [4, 1024] regions:
    // preserves the 256 MiB burst floor on small/medium heaps while scaling as
    // `committed / 8` (+12.5% per Young GC, capped at 1024 regions to keep
    // `regionLock` hold time bounded) so 1 TiB..8 TiB heaps converge in <= 8
    // cycles under a 1000% square-wave burst instead of creeping at 4 regions.
    if (nextSoftMax <= committed || regionSize == 0U) {
        return 0U;
    }
    uint32_t want = nextSoftMax - committed;
    uint64_t burstFloor64 =
        HELIX_PROACTIVE_YOUNG_GROW_FLOOR_BYTES / (uint64_t)regionSize;
    uint64_t propStep64 = (uint64_t)committed >> 3;
    uint64_t step64 = burstFloor64 > propStep64 ? burstFloor64 : propStep64;
    if (step64 < (uint64_t)HELIX_PROACTIVE_YOUNG_GROW_MIN_REGIONS) {
        step64 = (uint64_t)HELIX_PROACTIVE_YOUNG_GROW_MIN_REGIONS;
    } else if (step64 > (uint64_t)HELIX_PROACTIVE_YOUNG_GROW_MAX_REGIONS) {
        step64 = (uint64_t)HELIX_PROACTIVE_YOUNG_GROW_MAX_REGIONS;
    }
    uint32_t maxStep = (uint32_t)step64;
    return want < maxStep ? want : maxStep;
}

bool HelixPolicy_ShouldReanchorAfterOldRelief(
    uint32_t committed, uint32_t reclaimedRegions, uint32_t liveOldRegions,
    uint32_t freePost, uint32_t reserveR, uint32_t oldTriggerRatioPermille,
    uint32_t activeStalls) {
    // Re-anchor stale uncommitted pre-Old-GC softMax / PI / EWMA backlog ONLY
    // when Old GC genuinely relieved pressure:
    //  1. Zero mutators currently stalling (`activeStalls == 0`),
    //  2. Meaningful Old reclamation (`reclaimedRegions >= max(2,
    //  committed/8)`),
    //  3. Comfortable free headroom (`freePost >= max(2 * reserveR,
    //  committed/8)`),
    //  4. Surviving Old occupancy strictly below the Old headroom growth
    //     threshold (`liveOldRegions < committed * oldTriggerRatio * 0.75`).
    if (committed == 0U || activeStalls > 0U || reclaimedRegions == 0U) {
        return false;
    }
    uint32_t triggerPm =
        oldTriggerRatioPermille == 0U
            ? 650U
            : (oldTriggerRatioPermille > 1000U ? 1000U
                                               : oldTriggerRatioPermille);
    uint64_t minReclaim = (uint64_t)committed >> 3;
    if (minReclaim < 2ULL) {
        minReclaim = 2ULL;
    }
    if ((uint64_t)reclaimedRegions < minReclaim) {
        return false;
    }
    uint64_t minFree = (uint64_t)reserveR * 2ULL;
    uint64_t fracFree = (uint64_t)committed >> 3;
    if (fracFree > minFree) {
        minFree = fracFree;
    }
    if ((uint64_t)freePost < minFree) {
        return false;
    }
    return (uint64_t)liveOldRegions * 4000ULL <
           (uint64_t)committed * (uint64_t)triggerPm * 3ULL;
}

bool HelixPolicy_ShouldProactiveYoungGrow(
    uint32_t curSoftMax, uint32_t nextSoftMax, uint32_t committed,
    uint32_t effCeiling, uint32_t instIntensityPermille,
    uint32_t targetIntensityPermille, bool updatedMetrics, bool meaningfulUtil,
    bool startupBurstActive, bool hadAllocStall) {
    // Proactively expand committed regions on Young GC ONLY when `nextSoftMax`
    // exceeds `committed`, either this cycle raised `softMaxRegions` OR
    // `softMaxRegions` is already pinned at `effCeiling` with meaningful heap
    // utilization (preventing catch-up deadlock when `softMax` reaches ceiling
    // faster than the per-cycle commit ramp), AND expansion is backed by an
    // active/recent allocation stall, a Rule-4 startup velocity burst, or a
    // fresh (>= 25 ms) observation window whose instantaneous GC CPU intensity
    // still exceeds target (blocking delayed expansion driven solely by a
    // decaying pre-Old-GC EWMA tail or sub-window aliasing).
    if (nextSoftMax <= committed) {
        return false;
    }
    bool raised = (nextSoftMax > curSoftMax);
    bool ceilingCatchup =
        (effCeiling > 0U && nextSoftMax >= effCeiling && meaningfulUtil);
    if (!raised && !ceilingCatchup) {
        return false;
    }
    if (hadAllocStall || startupBurstActive) {
        return true;
    }
    uint32_t targetPm =
        targetIntensityPermille == 0U
            ? 50U
            : (targetIntensityPermille > 1000U ? 1000U
                                               : targetIntensityPermille);
    return updatedMetrics && instIntensityPermille > targetPm;
}

uint32_t HelixPolicy_ComputeProgressBudget(uint32_t activeStripes,
                                           uint32_t effectiveProcs) {
    // Global `reclaimProgressEpoch` forward-progress stall budget in [64..512]:
    // preserves exact 64 on <= 32-core hosts while scaling smoothly to 512 on
    // 256-core servers so contended mutators never falsely escalate to Full STW
    // while concurrent GC is making steady reclaim progress, yet genuine OOM
    // remains strictly finitely bounded.
    uint64_t procBudget = (uint64_t)effectiveProcs * 2ULL;
    uint64_t stripeBudget = (uint64_t)activeStripes * 8ULL;
    uint64_t budget = procBudget > stripeBudget ? procBudget : stripeBudget;
    if (budget < 64ULL) {
        budget = 64ULL;
    } else if (budget > 512ULL) {
        budget = 512ULL;
    }
    return (uint32_t)budget;
}

uint32_t HelixPolicy_ComputeEffectiveOldLivePermille(
    uint32_t baseLivePm, uint32_t freeRegions, uint32_t reserveRegions,
    uint32_t growableRegions, uint32_t lowGainStreak,
    bool basePlanYieldsUnder2Regions) {
    uint32_t effPm =
        (baseLivePm == 0U) ? 850U : (baseLivePm > 1000U ? 1000U : baseLivePm);
    if (growableRegions > 0U) {
        return effPm;
    }
    uint64_t tightLimit = (uint64_t)reserveRegions * 2ULL;
    if ((uint64_t)freeRegions > tightLimit) {
        return effPm;
    }
    if (lowGainStreak >= 2U || basePlanYieldsUnder2Regions) {
        return (effPm < 960U) ? 960U : effPm;
    }
    if (lowGainStreak >= 1U) {
        return (effPm < 940U) ? 940U : effPm;
    }
    return effPm;
}

bool HelixPolicy_ShouldSkipZeroGainOldPlan(
    uint32_t freeRegions, uint32_t reserveRegions, uint32_t growableRegions,
    uint32_t lowGainStreak, uint64_t planDeadBytes, size_t regionSize) {
    if (growableRegions > 0U || lowGainStreak == 0U || regionSize == 0U) {
        return false;
    }
    uint64_t tightLimit = (uint64_t)reserveRegions * 2ULL;
    if ((uint64_t)freeRegions > tightLimit) {
        return false;
    }
    return planDeadBytes < (uint64_t)regionSize;
}

uint64_t HelixPolicy_AlignMonotonicDeadlineNs(uint64_t nowNs, uint64_t waitNs,
                                              uint32_t alignShift) {
    uint64_t rawDeadline =
        (waitNs > UINT64_MAX - nowNs) ? UINT64_MAX : (nowNs + waitNs);
    if (alignShift == 0U || waitNs < HELIX_CLOCK_ALIGN_MIN_WAIT_NS ||
        rawDeadline == UINT64_MAX) {
        return rawDeadline;
    }
    uint32_t effShift = alignShift;
    if (effShift < HELIX_CLOCK_ALIGN_MIN_SHIFT) {
        effShift = HELIX_CLOCK_ALIGN_MIN_SHIFT;
    } else if (effShift > HELIX_CLOCK_ALIGN_MAX_SHIFT) {
        effShift = HELIX_CLOCK_ALIGN_MAX_SHIFT;
    }
    uint64_t maxLeeway = waitNs >> 2;
    while (effShift > HELIX_CLOCK_ALIGN_MIN_SHIFT &&
           (1ULL << effShift) > maxLeeway) {
        effShift--;
    }
    if ((1ULL << effShift) > maxLeeway) {
        return rawDeadline;
    }
    uint64_t grid = 1ULL << effShift;
    uint64_t mask = grid - 1ULL;
    if (rawDeadline > UINT64_MAX - mask) {
        return rawDeadline;
    }
    return (rawDeadline + mask) & ~mask;
}

#endif // defined(SCALANATIVE_GC_HELIX)

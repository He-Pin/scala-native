#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixPlatformPolicy.h"

#ifdef __APPLE__
#include <TargetConditionals.h>
#endif

// =============================================================================
// Static Per-Platform Strategy Table (Pure Declarative Data)
//
// Each platform entry is independently tunable without touching core GC
// worker, collector, or decay algorithms.
// =============================================================================
static const HelixPlatformStrategy
    helixPlatformStrategies[HELIX_PLATFORM_COUNT] = {
        // [0] Apple Mobile: iOS / iPadOS / watchOS / tvOS / visionOS
        // Eco default, Apple QoS DEFAULT <-> USER_INITIATED hysteresis,
        // 1 P-core reserved for UI/Metal/Audio, conservative 25% E-core
        // chasing cap to avoid thermal throttling, jetsam-friendly 1.25x warm
        // floor.
        [HELIX_PLATFORM_APPLE_MOBILE] =
            {
                .kind = HELIX_PLATFORM_APPLE_MOBILE,
                .name = "apple-mobile",
                .defaultPowerMode = HELIX_POWER_MODE_ECO,
                .reservePerfCoreInNormalGc = true,
                .pinPerfClusterInPerfMode = false,
                .useAppleQos = true,
                .ecoMaxNormalThreads = 2,
                .chasingServerPct = 75,
                .chasingHeteroEClusterPct = 25,
                .workerSpinParkPerfNs = 25000ULL,
                .workerSpinParkEcoBoostNs = 25000ULL,
                .workerSpinParkEcoIdleNs = 0ULL,
                .stwJoinSpinPerfNs = 30000ULL,
                .stwJoinSpinEcoIdleNs = 10000ULL,
                .ecoInteractiveBurstThresholdNs = 50000000ULL,
                .ecoInteractiveHysteresisNs = 500000000ULL,
                .ecoDecayHeadroomShift = 2U,
                .ecoTailShrinkHeadroomShift = 1U,
            },
        // [1] Android: ARM64 Prime+Big+Little
        // Eco default, leaves Eco core selection to Android EAS & thermal HAL
        // (Performance mode may pin to Prime+Big via cpu_capacity/max_freq),
        // 1 Big/Prime core reserved for UI/RenderThread/Audio, LMKD-friendly
        // 1.25x warm floor, conservative 25% Little-core chasing cap.
        [HELIX_PLATFORM_ANDROID] =
            {
                .kind = HELIX_PLATFORM_ANDROID,
                .name = "android",
                .defaultPowerMode = HELIX_POWER_MODE_ECO,
                .reservePerfCoreInNormalGc = true,
                .pinPerfClusterInPerfMode = true,
                .useAppleQos = false,
                .ecoMaxNormalThreads = 2,
                .chasingServerPct = 75,
                .chasingHeteroEClusterPct = 25,
                .workerSpinParkPerfNs = 25000ULL,
                .workerSpinParkEcoBoostNs = 25000ULL,
                .workerSpinParkEcoIdleNs = 0ULL,
                .stwJoinSpinPerfNs = 30000ULL,
                .stwJoinSpinEcoIdleNs = 10000ULL,
                .ecoInteractiveBurstThresholdNs = 50000000ULL,
                .ecoInteractiveHysteresisNs = 500000000ULL,
                .ecoDecayHeadroomShift = 2U,
                .ecoTailShrinkHeadroomShift = 1U,
            },
        // [2] Apple Desktop: macOS Apple Silicon (P+E) / Intel
        // Performance default, Apple QoS USER_INITIATED, uses full P-core
        // budget for CLI/server throughput and dynamically reserves 1 P-core
        // during active game/UI frame loops (`HelixFramePacing_IsActive`),
        // borrowing up to 50% of E-cores on genuine multi-mutator chasing
        // stalls.
        [HELIX_PLATFORM_APPLE_DESKTOP] =
            {
                .kind = HELIX_PLATFORM_APPLE_DESKTOP,
                .name = "apple-desktop",
                .defaultPowerMode = HELIX_POWER_MODE_PERFORMANCE,
                .reservePerfCoreInNormalGc = false,
                .pinPerfClusterInPerfMode = false,
                .useAppleQos = true,
                .ecoMaxNormalThreads = 2,
                .chasingServerPct = 75,
                .chasingHeteroEClusterPct = 50,
                .workerSpinParkPerfNs = 50000ULL,
                .workerSpinParkEcoBoostNs = 25000ULL,
                .workerSpinParkEcoIdleNs = 0ULL,
                .stwJoinSpinPerfNs = 30000ULL,
                .stwJoinSpinEcoIdleNs = 10000ULL,
                .ecoInteractiveBurstThresholdNs = 50000000ULL,
                .ecoInteractiveHysteresisNs = 500000000ULL,
                .ecoDecayHeadroomShift = 2U,
                .ecoTailShrinkHeadroomShift = 1U,
            },
        // [3] Linux Desktop / Cloud / Bare-Metal Server (Intel Hybrid, EPYC,
        //     Xeon, Graviton)
        // Performance default, pins Performance-mode normal workers onto P-core
        // mask when hybrid topology is detected, dynamically reserves 1 P-core
        // during active game/UI frame loops, caps server chasing at 75% of
        // logical cores on >= 8c hosts.
        [HELIX_PLATFORM_LINUX_SERVER] =
            {
                .kind = HELIX_PLATFORM_LINUX_SERVER,
                .name = "linux-server",
                .defaultPowerMode = HELIX_POWER_MODE_PERFORMANCE,
                .reservePerfCoreInNormalGc = false,
                .pinPerfClusterInPerfMode = true,
                .useAppleQos = false,
                .ecoMaxNormalThreads = 2,
                .chasingServerPct = 75,
                .chasingHeteroEClusterPct = 50,
                .workerSpinParkPerfNs = 50000ULL,
                .workerSpinParkEcoBoostNs = 25000ULL,
                .workerSpinParkEcoIdleNs = 0ULL,
                .stwJoinSpinPerfNs = 30000ULL,
                .stwJoinSpinEcoIdleNs = 10000ULL,
                .ecoInteractiveBurstThresholdNs = 50000000ULL,
                .ecoInteractiveHysteresisNs = 500000000ULL,
                .ecoDecayHeadroomShift = 2U,
                .ecoTailShrinkHeadroomShift = 1U,
            },
        // [4] Windows Desktop / Handheld
        [HELIX_PLATFORM_WINDOWS] =
            {
                .kind = HELIX_PLATFORM_WINDOWS,
                .name = "windows",
                .defaultPowerMode = HELIX_POWER_MODE_PERFORMANCE,
                .reservePerfCoreInNormalGc = false,
                .pinPerfClusterInPerfMode = false,
                .useAppleQos = false,
                .ecoMaxNormalThreads = 2,
                .chasingServerPct = 75,
                .chasingHeteroEClusterPct = 50,
                .workerSpinParkPerfNs = 50000ULL,
                .workerSpinParkEcoBoostNs = 25000ULL,
                .workerSpinParkEcoIdleNs = 0ULL,
                .stwJoinSpinPerfNs = 30000ULL,
                .stwJoinSpinEcoIdleNs = 10000ULL,
                .ecoInteractiveBurstThresholdNs = 50000000ULL,
                .ecoInteractiveHysteresisNs = 500000000ULL,
                .ecoDecayHeadroomShift = 2U,
                .ecoTailShrinkHeadroomShift = 1U,
            },
        // [5] Single-Core Embedded / Playdate / MCU Handheld
        // Zero spin-park, single thread, Eco default, tightest memory decay.
        [HELIX_PLATFORM_EMBEDDED_HANDHELD] =
            {
                .kind = HELIX_PLATFORM_EMBEDDED_HANDHELD,
                .name = "embedded-handheld",
                .defaultPowerMode = HELIX_POWER_MODE_ECO,
                .reservePerfCoreInNormalGc = false,
                .pinPerfClusterInPerfMode = false,
                .useAppleQos = false,
                .ecoMaxNormalThreads = 1,
                .chasingServerPct = 100,
                .chasingHeteroEClusterPct = 0,
                .workerSpinParkPerfNs = 0ULL,
                .workerSpinParkEcoBoostNs = 0ULL,
                .workerSpinParkEcoIdleNs = 0ULL,
                .stwJoinSpinPerfNs = 0ULL,
                .stwJoinSpinEcoIdleNs = 0ULL,
                .ecoInteractiveBurstThresholdNs = 50000000ULL,
                .ecoInteractiveHysteresisNs = 500000000ULL,
                .ecoDecayHeadroomShift = 2U,
                .ecoTailShrinkHeadroomShift = 1U,
            },
};
_Static_assert(sizeof(helixPlatformStrategies) /
                       sizeof(helixPlatformStrategies[0]) ==
                   HELIX_PLATFORM_COUNT,
               "helixPlatformStrategies must cover every HelixPlatformKind");

static bool helixPlatformStrEqIgnoreCase(const char *a, const char *b) {
    if (a == NULL || b == NULL) {
        return false;
    }
    while (*a != '\0' && *b != '\0') {
        unsigned char ca = (unsigned char)*a++;
        unsigned char cb = (unsigned char)*b++;
        if (ca >= 'A' && ca <= 'Z') {
            ca = (unsigned char)(ca + ('a' - 'A'));
        }
        if (cb >= 'A' && cb <= 'Z') {
            cb = (unsigned char)(cb + ('a' - 'A'));
        }
        if (ca != cb) {
            return false;
        }
    }
    return *a == '\0' && *b == '\0';
}

HelixPlatformKind HelixPlatform_DetectHostKind(void) {
#if defined(SCALANATIVE_GC_HELIX_EMBEDDED) || defined(TARGET_PLAYDATE) ||      \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
    return HELIX_PLATFORM_EMBEDDED_HANDHELD;
#elif defined(__ANDROID__)
    return HELIX_PLATFORM_ANDROID;
#elif defined(__APPLE__) && defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    return HELIX_PLATFORM_APPLE_MOBILE;
#elif defined(__APPLE__)
    return HELIX_PLATFORM_APPLE_DESKTOP;
#elif defined(_WIN32)
    return HELIX_PLATFORM_WINDOWS;
#else
    return HELIX_PLATFORM_LINUX_SERVER;
#endif
}

const HelixPlatformStrategy *
HelixPlatform_StrategyForKind(HelixPlatformKind kind) {
    unsigned idx = (unsigned)kind;
    if (idx >= (unsigned)HELIX_PLATFORM_COUNT) {
        idx = (unsigned)HELIX_PLATFORM_LINUX_SERVER;
    }
    return &helixPlatformStrategies[idx];
}

const HelixPlatformStrategy *HelixPlatform_CurrentStrategy(void) {
    return HelixPlatform_StrategyForKind(HelixPlatform_DetectHostKind());
}

HelixPowerMode
HelixPlatform_ResolvePowerModeFor(const HelixPlatformStrategy *strategy,
                                  const char *envVal, int compileDefault) {
    if (strategy == NULL) {
        strategy = HelixPlatform_CurrentStrategy();
    }
    int chosen = compileDefault;
    if (chosen != HELIX_POWER_MODE_PERFORMANCE &&
        chosen != HELIX_POWER_MODE_ECO) {
        chosen = HELIX_POWER_MODE_AUTO;
    }
    if (envVal != NULL && envVal[0] != '\0') {
        if (helixPlatformStrEqIgnoreCase(envVal, "eco") ||
            helixPlatformStrEqIgnoreCase(envVal, "efficiency")) {
            chosen = HELIX_POWER_MODE_ECO;
        } else if (helixPlatformStrEqIgnoreCase(envVal, "performance") ||
                   helixPlatformStrEqIgnoreCase(envVal, "perf")) {
            chosen = HELIX_POWER_MODE_PERFORMANCE;
        } else if (helixPlatformStrEqIgnoreCase(envVal, "auto")) {
            chosen = HELIX_POWER_MODE_AUTO;
        }
    }
    if (chosen == HELIX_POWER_MODE_AUTO) {
        return strategy->defaultPowerMode;
    }
    return (HelixPowerMode)chosen;
}

int HelixPlatform_ComputeBaseNormalThreads(int nprocs) {
    if (nprocs <= 2) {
        return 1;
    }
    if (nprocs <= 8) {
        return nprocs / 2;
    }
    if (nprocs <= 16) {
        return 4;
    }
    // Scale smoothly on 24-64+ core servers at ~25% of cores capped at 16
    // (matching Roofline DRAM bandwidth saturation without starving mutators).
    int scaled = nprocs / 4;
    if (scaled < 4) {
        scaled = 4;
    }
    if (scaled > 16) {
        scaled = 16;
    }
    return scaled;
}

void HelixPlatform_ComputeThreadBudget(const HelixPlatformStrategy *strategy,
                                       int nprocs, int perfProcs, bool isEco,
                                       int envGcThreads, int compileGcThreads,
                                       int *outNormalThreads,
                                       int *outChasingThreads) {
    if (strategy == NULL) {
        strategy = HelixPlatform_CurrentStrategy();
    }
    if (nprocs < 1) {
        nprocs = 1;
    }
    if (nprocs > 64) {
        nprocs = 64;
    }
    if (perfProcs < 1) {
        perfProcs = 1;
    } else if (perfProcs > nprocs) {
        perfProcs = nprocs;
    }

    int defaultThreads = HelixPlatform_ComputeBaseNormalThreads(nprocs);
    int normalPerfCap = (strategy->reservePerfCoreInNormalGc &&
                         perfProcs >= 2 && perfProcs < nprocs)
                            ? (perfProcs - 1)
                            : perfProcs;
    if (defaultThreads > normalPerfCap) {
        defaultThreads = normalPerfCap;
    }
    if (isEco && strategy->ecoMaxNormalThreads > 0 &&
        defaultThreads > strategy->ecoMaxNormalThreads) {
        defaultThreads = strategy->ecoMaxNormalThreads;
    }
    if (defaultThreads < 1) {
        defaultThreads = 1;
    }
    if (compileGcThreads > 0) {
        defaultThreads = compileGcThreads;
    }
    int normal = envGcThreads > 0 ? envGcThreads : defaultThreads;
    if (normal < 1) {
        normal = 1;
    }
    if (normal > nprocs) {
        normal = nprocs;
    }

    int chasingCap = nprocs;
    int serverPct = strategy->chasingServerPct;
    if (serverPct < 25) {
        serverPct = 25;
    } else if (serverPct > 100) {
        serverPct = 100;
    }
    int ePct = strategy->chasingHeteroEClusterPct;
    if (ePct < 0) {
        ePct = 0;
    } else if (ePct > 100) {
        ePct = 100;
    }

    if (isEco) {
        int halfCap = (nprocs / 2) > 2 ? (nprocs / 2) : 2;
        chasingCap = perfProcs < halfCap ? perfProcs : halfCap;
    } else if (perfProcs < nprocs) {
        int eBonus = ((nprocs - perfProcs) * ePct) / 100;
        int heteroCap = perfProcs + eBonus;
        int pctCap = (nprocs >= 8) ? ((nprocs * serverPct) / 100) : nprocs;
        chasingCap = heteroCap < pctCap ? heteroCap : pctCap;
    } else if (nprocs >= 8) {
        chasingCap = (nprocs * serverPct) / 100;
    }
    // Explicit `GC_HELIX_THREADS` (envGcThreads > 0) governs both normal and
    // chasing thread ceilings (allowing downward caps on shared hosts as well
    // as upward overrides, clamped to [1, nprocs]).
    if (envGcThreads > 0) {
        chasingCap = envGcThreads;
    }
    if (chasingCap > nprocs) {
        chasingCap = nprocs;
    }
    if (chasingCap < normal) {
        chasingCap = normal;
    }
    if (outNormalThreads != NULL) {
        *outNormalThreads = normal;
    }
    if (outChasingThreads != NULL) {
        *outChasingThreads = chasingCap;
    }
}

void HelixPlatform_ComputeThreadBudgetForCpuMilli(
    const HelixPlatformStrategy *strategy, uint32_t cpuMilli, int perfProcs,
    bool isEco, int envGcThreads, int compileGcThreads, int *outNormalThreads,
    int *outChasingThreads) {
    uint32_t clamped = cpuMilli;
    if (clamped < 50U) {
        clamped = 50U;
    } else if (clamped > 64000U) {
        clamped = 64000U;
    }
    int nprocs = (int)((clamped + 999U) / 1000U);
    if (nprocs < 1) {
        nprocs = 1;
    } else if (nprocs > 64) {
        nprocs = 64;
    }
    HelixPlatform_ComputeThreadBudget(strategy, nprocs, perfProcs, isEco,
                                      envGcThreads, compileGcThreads,
                                      outNormalThreads, outChasingThreads);
}

uint64_t HelixPlatform_WorkerSpinParkNsForCpuMilli(
    const HelixPlatformStrategy *strategy, bool isEco, bool ecoBoostActive,
    int workerId, int normalGcThreads, int chasingGcThreads,
    uint32_t effectiveCpuMilli) {
    if (strategy == NULL) {
        strategy = HelixPlatform_CurrentStrategy();
    }
    if (workerId < 0 || workerId >= normalGcThreads - 1 ||
        chasingGcThreads <= 1 || effectiveCpuMilli <= 2000U) {
        return 0ULL;
    }
    uint64_t baseNs = isEco
                          ? (ecoBoostActive ? strategy->workerSpinParkEcoBoostNs
                                            : strategy->workerSpinParkEcoIdleNs)
                          : strategy->workerSpinParkPerfNs;
    if (baseNs == 0ULL || effectiveCpuMilli >= 4000U) {
        return baseNs;
    }
    uint64_t delta = (uint64_t)(effectiveCpuMilli - 2000U);
    return (baseNs / 2000ULL) * delta + ((baseNs % 2000ULL) * delta) / 2000ULL;
}

uint64_t HelixPlatform_WorkerSpinParkNs(const HelixPlatformStrategy *strategy,
                                        bool isEco, bool ecoBoostActive,
                                        int workerId, int normalGcThreads,
                                        int chasingGcThreads) {
    uint32_t synthMilli =
        chasingGcThreads <= 2
            ? 2000U
            : (chasingGcThreads >= 4 ? 4000U
                                     : (uint32_t)chasingGcThreads * 1000U);
    return HelixPlatform_WorkerSpinParkNsForCpuMilli(
        strategy, isEco, ecoBoostActive, workerId, normalGcThreads,
        chasingGcThreads, synthMilli);
}

uint64_t
HelixPlatform_StwJoinSpinNsForCpuMilli(const HelixPlatformStrategy *strategy,
                                       bool isEco, bool ecoBoostActive,
                                       uint32_t effectiveCpuMilli) {
    if (strategy == NULL) {
        strategy = HelixPlatform_CurrentStrategy();
    }
    // Law 1: Zero STW join spin on <= 1.0 effective core (no sibling core).
    if (effectiveCpuMilli <= 1000U) {
        return 0ULL;
    }
    uint64_t baseNs = (isEco && !ecoBoostActive)
                          ? strategy->stwJoinSpinEcoIdleNs
                          : strategy->stwJoinSpinPerfNs;
    if (baseNs == 0ULL || effectiveCpuMilli >= 2000U) {
        return baseNs;
    }
    uint64_t delta = (uint64_t)(effectiveCpuMilli - 1000U);
    return (baseNs / 1000ULL) * delta + ((baseNs % 1000ULL) * delta) / 1000ULL;
}

uint64_t HelixPlatform_StwJoinSpinNs(const HelixPlatformStrategy *strategy,
                                     bool isEco, bool ecoBoostActive) {
    return HelixPlatform_StwJoinSpinNsForCpuMilli(strategy, isEco,
                                                  ecoBoostActive, 4000U);
}

uint32_t HelixPlatform_ComputeDecayWarmFloor(
    const HelixPlatformStrategy *strategy, bool isEco, bool aggressive,
    bool isFixedCap, uint32_t committed, uint32_t minKeep, uint32_t usedR) {
    if (strategy == NULL) {
        strategy = HelixPlatform_CurrentStrategy();
    }
    if (aggressive) {
        uint32_t floor = (usedR >> 1) + 4U;
        if (floor < 4U) {
            floor = 4U;
        }
        if (floor > minKeep) {
            floor = minKeep;
        }
        return floor;
    }
    if (isEco) {
        uint8_t sh = strategy->ecoDecayHeadroomShift;
        if (sh == 0U || sh > 31U) {
            sh = 2U;
        }
        uint64_t sum = (uint64_t)usedR + (uint64_t)(usedR >> sh) + 4ULL;
        uint32_t floor =
            sum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)sum;
        if (floor < 4U) {
            floor = 4U;
        }
        if (!isFixedCap && floor < minKeep) {
            floor = minKeep;
        }
        return floor;
    }
    if (isFixedCap) {
        return committed;
    }
    uint64_t sum = (uint64_t)usedR + (uint64_t)(usedR >> 1) + 8ULL;
    uint32_t floor = sum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)sum;
    uint32_t halfMin = minKeep >> 1;
    if (halfMin < 8U) {
        halfMin = 8U;
    }
    if (floor < halfMin) {
        floor = halfMin;
    }
    if (committed > minKeep && floor > committed / 2U) {
        floor = committed / 2U;
    }
    return floor;
}

uint32_t HelixPlatform_ComputeTailShrinkTarget(
    const HelixPlatformStrategy *strategy, bool isEco, uint32_t usedR,
    uint32_t minKeep, uint32_t softCeiling, uint32_t curCommitted,
    uint32_t freeHostPermille, uint32_t goodNeighborPermille) {
    if (strategy == NULL) {
        strategy = HelixPlatform_CurrentStrategy();
    }
    uint32_t target;
    if (isEco) {
        uint8_t sh = strategy->ecoTailShrinkHeadroomShift;
        if (sh == 0U || sh > 31U) {
            sh = 1U;
        }
        uint64_t sum = (uint64_t)usedR + (uint64_t)(usedR >> sh) + 4ULL;
        target = sum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)sum;
    } else {
        uint64_t sum = (uint64_t)usedR * 2ULL + 8ULL;
        target = sum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)sum;
    }
    uint64_t midSum = (uint64_t)usedR + (uint64_t)(usedR >> 1) + 8ULL;
    uint32_t midTarget =
        midSum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)midSum;
    if (softCeiling > 0U && curCommitted > softCeiling) {
        uint64_t tightSum = (uint64_t)usedR + (uint64_t)(usedR >> 2) + 8ULL;
        uint32_t tightSoft =
            tightSum > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)tightSum;
        uint32_t softTarget = tightSoft > softCeiling ? tightSoft : softCeiling;
        target = softTarget < midTarget ? softTarget : midTarget;
    } else if (freeHostPermille < goodNeighborPermille) {
        target = midTarget;
    }
    if (target < minKeep) {
        target = minKeep;
    }
    return target;
}

#endif // defined(SCALANATIVE_GC_HELIX)

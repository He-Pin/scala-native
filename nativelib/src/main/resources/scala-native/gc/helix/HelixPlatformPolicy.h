#ifndef HELIX_PLATFORM_POLICY_H
#define HELIX_PLATFORM_POLICY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// =============================================================================
// Helix GC Multi-Platform & Mobile Power-Profile Strategy Table
//
// Encapsulates per-platform scheduling, QoS, spin-park, and physical-page decay
// policies behind an immutable C strategy struct (`HelixPlatformStrategy`).
// Read strictly on cold lifecycle/scheduling/decay paths (zero indirect-call or
// cache overhead on GC read/write barriers), allowing independent tuning for
// iOS/watchOS, Android, macOS, Linux Hybrid/Server, Windows, and single-core
// Playdate/MCU embedded handhelds while keeping all pure arithmetic testable
// and CBMC-verifiable across every platform on any host.
// =============================================================================

typedef enum {
    HELIX_POWER_MODE_AUTO = 0,
    HELIX_POWER_MODE_PERFORMANCE = 1,
    HELIX_POWER_MODE_ECO = 2
} HelixPowerMode;

typedef enum {
    HELIX_PLATFORM_APPLE_MOBILE = 0, // iOS / iPadOS / watchOS / tvOS / visionOS
    HELIX_PLATFORM_ANDROID = 1,      // Android ARM64 Prime+Big+Little / EAS
    HELIX_PLATFORM_APPLE_DESKTOP = 2, // macOS Apple Silicon P+E / Intel
    HELIX_PLATFORM_LINUX_SERVER = 3,  // Linux Intel Hybrid / EPYC / Xeon / ARM
    HELIX_PLATFORM_WINDOWS = 4,       // Windows Desktop / Handheld
    HELIX_PLATFORM_EMBEDDED_HANDHELD = 5, // Single-core Playdate / MCU
    HELIX_PLATFORM_COUNT = 6
} HelixPlatformKind;

typedef struct HelixPlatformStrategy {
    HelixPlatformKind kind;
    const char *name;
    HelixPowerMode defaultPowerMode;
    // Reserve >= 1 Performance core for the main UI/render/event-loop mutator
    // during normal concurrent GC on heterogeneous multi-cluster CPUs
    // (`perfProcs >= 2 && perfProcs < nprocs`).
    bool reservePerfCoreInNormalGc;
    // Pin normal GC workers to the detected Performance/Big cluster in
    // Performance mode (Linux hybrid desktop/server and Android Performance
    // mode); Eco mode leaves placement to OS EAS / QoS & thermal HAL.
    bool pinPerfClusterInPerfMode;
    // Use Apple pthread QoS classes (`QOS_CLASS_DEFAULT` <-> `USER_INITIATED`).
    bool useAppleQos;
    // Max normal concurrent GC threads when running in `PowerMode.Eco`.
    int ecoMaxNormalThreads;
    // Max chasing thread percentage on >= 8-core servers (preserves mutator
    // headroom for Cats-Effect / Ember / Pekko / game render threads).
    int chasingServerPct;
    // Fraction (percent) of Efficiency/Little cores borrowed during genuine
    // allocation-stall chasing bursts on heterogeneous Silicon (lower on
    // battery/mobile devices to avoid thermal throttling).
    int chasingHeteroEClusterPct;
    // Bounded OWST spin-park durations (ns) between consecutive GC tasks.
    uint64_t workerSpinParkPerfNs;
    uint64_t workerSpinParkEcoBoostNs;
    uint64_t workerSpinParkEcoIdleNs;
    // Bounded STW join spin windows (ns) before falling back to condvar wait.
    uint64_t stwJoinSpinPerfNs;
    uint64_t stwJoinSpinEcoIdleNs;
    // Eco <-> Interactive burst hysteresis thresholds (ns).
    uint64_t ecoInteractiveBurstThresholdNs;
    uint64_t ecoInteractiveHysteresisNs;
    // Decay warm-floor and tail-shrink multipliers in Eco vs Performance mode:
    //   Eco warm floor  = usedR + (usedR >> ecoDecayHeadroomShift) + 4
    //   Eco tail target = usedR + (usedR >> ecoTailShrinkHeadroomShift) + 4
    uint8_t ecoDecayHeadroomShift;
    uint8_t ecoTailShrinkHeadroomShift;
} HelixPlatformStrategy;

// Compile-time target strategy and explicit lookup by platform kind (for
// cross-platform unit tests and CBMC bit-precise verification).
HelixPlatformKind HelixPlatform_DetectHostKind(void);
const HelixPlatformStrategy *
HelixPlatform_StrategyForKind(HelixPlatformKind kind);
const HelixPlatformStrategy *HelixPlatform_CurrentStrategy(void);

// Pure policy resolution helpers (zero heap locks, zero OS calls).
HelixPowerMode
HelixPlatform_ResolvePowerModeFor(const HelixPlatformStrategy *strategy,
                                  const char *envVal, int compileDefault);

int HelixPlatform_ComputeBaseNormalThreads(int nprocs);

void HelixPlatform_ComputeThreadBudget(const HelixPlatformStrategy *strategy,
                                       int nprocs, int perfProcs, bool isEco,
                                       int envGcThreads, int compileGcThreads,
                                       int *outNormalThreads,
                                       int *outChasingThreads);

// Continuous millicore-parameterized thread budget (`cpuMilli in [50..64000]`).
// Guarantees `normal == chasing == 1` (zero helper spawns) whenever
// `cpuMilli <= 1000` (0.25c..1.0c) without explicit overrides.
void HelixPlatform_ComputeThreadBudgetForCpuMilli(
    const HelixPlatformStrategy *strategy, uint32_t cpuMilli, int perfProcs,
    bool isEco, int envGcThreads, int compileGcThreads, int *outNormalThreads,
    int *outChasingThreads);

uint64_t HelixPlatform_WorkerSpinParkNs(const HelixPlatformStrategy *strategy,
                                        bool isEco, bool ecoBoostActive,
                                        int workerId, int normalGcThreads,
                                        int chasingGcThreads);

// Continuous millicore worker spin-park budget: strictly 0 ns for
// `effectiveCpuMilli <= 2000` (<= 2.0 effective cores), ramping linearly across
// `(2000, 4000)` to full strategy budget at `>= 4000` so oversubscribed or
// fractional-core containers never burn CPU spinning between GC phases.
uint64_t HelixPlatform_WorkerSpinParkNsForCpuMilli(
    const HelixPlatformStrategy *strategy, bool isEco, bool ecoBoostActive,
    int workerId, int normalGcThreads, int chasingGcThreads,
    uint32_t effectiveCpuMilli);

uint64_t HelixPlatform_StwJoinSpinNs(const HelixPlatformStrategy *strategy,
                                     bool isEco, bool ecoBoostActive);

// Continuous millicore STW helper join spin budget: strictly 0 ns for
// `effectiveCpuMilli <= 1000` (Law of Busy-Spin Elimination), ramping linearly
// across `(1000, 2000)` to full strategy budget at `>= 2000`.
uint64_t
HelixPlatform_StwJoinSpinNsForCpuMilli(const HelixPlatformStrategy *strategy,
                                       bool isEco, bool ecoBoostActive,
                                       uint32_t effectiveCpuMilli);

uint32_t HelixPlatform_ComputeDecayWarmFloor(
    const HelixPlatformStrategy *strategy, bool isEco, bool aggressive,
    bool isFixedCap, uint32_t committed, uint32_t minKeep, uint32_t usedR);

uint32_t HelixPlatform_ComputeTailShrinkTarget(
    const HelixPlatformStrategy *strategy, bool isEco, uint32_t usedR,
    uint32_t minKeep, uint32_t softCeiling, uint32_t curCommitted,
    uint32_t freeHostPermille, uint32_t goodNeighborPermille);

#endif // HELIX_PLATFORM_POLICY_H

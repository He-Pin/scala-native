#ifndef HELIX_MEMORY_CONTROL_H
#define HELIX_MEMORY_CONTROL_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include "HelixConstants.h"

struct HelixHeap;

// =============================================================================
// Helix GC Adaptive Memory Control, Container Awareness & Epsilon Mode
// (Apache-2.0 Clean-Room modularization: HelixMemoryControl.c)
// =============================================================================
// Implements Wave 2B.1 closed-loop heap sizing & OS-friendly resource control:
//   1. Container-safe Linux cgroup v1/v2 memory & cached-FD `pread` CPU quota
//      (Go BSD-3-Clause `cgroup_linux.go` inspired; zero startup syscalls on
//      macOS/Windows or when explicit heap/thread limits are provided);
//   2. Explicit `GC_HELIX_SOFT_MAX_HEAP_SIZE`, `GC_HELIX_INTENSITY` (default
//      5% GC CPU intensity target), `GC_HELIX_MAX_YOUNG_SIZE`, and adaptive
//      `softMaxRegions` closed-loop controller (logarithmic startup burst
//      expansion, +25..33% steady-state growth, -10% idle decay, Good-Neighbor
//      <12% free host/cgroup RAM backoff, 2.56x -> 1.5x >=16 GiB Old headroom);
//   3. Lazy background pre-touch of a bounded lookahead window of FREE/CLEAN
//      regions (strictly post-bgCoordinator, yielding immediately on STW
//      `stopThreads` for sub-100 us TTSP) + bounded max-2-attempt Linux 6.1+
//      `MADV_COLLAPSE`;
//   4. Runtime `GC_HELIX_MODE=none` (MPLR '26 Epsilon bypass: zero GC triggers
//      or background threads; expands cleanly up to `maxHeapSize`).

// Default GC CPU intensity target: 50 permille = 5.0% (`GC_HELIX_INTENSITY=5`).
#define HELIX_DEFAULT_GC_INTENSITY_PCT 5U
#define HELIX_MIN_GC_INTENSITY_PCT 1U
#define HELIX_MAX_GC_INTENSITY_PCT 50U
// Minimum wall-clock observation window (25 ms) before updating the GC CPU
// intensity EWMA and PI integral when no mutator allocation stall occurred.
// Why 25 ms:
//   - Prevents back-to-back Young -> Old GC completions (~1–5 ms apart, zero
//     intervening mutator run time) from dividing Old GC worker CPU by a
//     degenerate sub-millisecond `deltaWallNs`, which otherwise synthesizes a
//     ~40x artificial intensity spike and triggers spurious 2x–4x heap
//     expand/shrink sawtooth oscillation.
//   - Zero lost GC CPU accounting: deferred cycles intentionally leave
//     `lastControlWallNs` / `lastControlGcCpuNs` unchanged, so their full
//     thread CPU time accumulates into the next >= 25 ms observation window.
//   - Zero added stall/burst latency: emergency allocation stalls
//     (`deltaStallNs > 0`) bypass this minimum window immediately, and
//     allocation-velocity fast-attack expansion (`youngAllocRateBps`) still
//     evaluates on every cycle. At 25 ms, small-heap PI convergence (4 EWMA
//     steps) completes in ~100 ms.
#define HELIX_CONTROL_MIN_WINDOW_NS 25000000ULL
// Good-Neighbor free host/cgroup memory backoff threshold: 120 permille = 12%.
#define HELIX_GOOD_NEIGHBOR_FREE_PERMILLE 120U
// Anonymous-RSS pressure direct-clean bypass thresholds (permille):
// bypass the deferred muzzy stage when free container memory falls below
// 35% (active cgroup memory limit) or free host RAM falls below 24%.
#define HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE 350U
#define HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE                                  \
    (HELIX_GOOD_NEIGHBOR_FREE_PERMILLE * 2U)
// Pulse headroom hold collapse floors (permille):
// PITFALL: Keep cgroup pulse-hold collapse decoupled from
// `HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE` (350 permille). Default container
// heap sizing reserves 15% (150 permille), so legitimate 66%-85% container heap
// occupancy yields `freeHostMemPermille` in 150..340 permille. Coupling hold
// collapse to 350 permille disables valley hold throughout high-occupancy
// container bursts and induces sawtooth expand/shrink thrashing. Aligning
// cgroup pulse-hold collapse to `HELIX_GOOD_NEIGHBOR_FREE_PERMILLE` (120
// permille < 150 permille reserve) preserves burst headroom up to the 85% heap
// budget while shedding immediately under genuine cgroup OOM pressure.
#define HELIX_PULSE_HOLD_CGROUP_FREE_PERMILLE HELIX_GOOD_NEIGHBOR_FREE_PERMILLE
#define HELIX_PULSE_HOLD_HOST_FREE_PERMILLE                                    \
    HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE
// Startup logarithmic burst thresholds (bytes and bytes/sec).
#define HELIX_STARTUP_BURST_VELOCITY_BPS ((uint64_t)512ULL << 20)
#define HELIX_STARTUP_BURST_FAST_BPS ((uint64_t)1024ULL << 20)
#define HELIX_STARTUP_BURST_CAP_BYTES ((size_t)256U << 20)
#define HELIX_STARTUP_BURST_DOUBLE_BYTES ((size_t)128U << 20)
// Scale-invariant runtime burst threshold clamp: fast-attack +50% fires when
// `youngAllocRateBps >= clamp(2 * committedBytes, 128 MiB/s, 2 GiB/s)`
// (i.e. committed heap turns over in <= 500 ms across 64M/0.25c .. 64G/64c).
#define HELIX_RUNTIME_BURST_FLOOR_BPS ((uint64_t)128ULL << 20)
#define HELIX_RUNTIME_BURST_CEIL_BPS ((uint64_t)2048ULL << 20)
// Evac-time-bounded nursery target wall duration on >= 4 GiB heaps (150 ms).
#define HELIX_NURSERY_TARGET_EVAC_NS ((uint64_t)150000000ULL)
// Bounded Linux MADV_COLLAPSE attempts per region.
#define HELIX_MADV_COLLAPSE_MAX_ATTEMPTS 2U
// Linux Pressure Stall Information (PSI) memory response thresholds (permille):
// - `some >= 50` (5%) or `full >= 10` (1%): suppress synchronous kernel
//   compaction (`MADV_COLLAPSE`) and speculative background pretouch.
// - `some >= 100` (10%): moderate page-cache/balloon pressure -> cap effective
//   free host memory to `200` (bypasses muzzy stage & sheds host pulse hold).
// - `some >= 250` (25%) or `full >= 20` (2%): high reclaim/swap pressure -> cap
//   effective free host memory to `80` (< Good-Neighbor 120, matching macOS
//   `kern.memorystatus_vm_pressure_level >= 2`).
// - `full >= 100` (10%): severe memory thrashing / direct-reclaim freeze -> cap
//   effective free host memory to `0` (matching macOS `pressureLevel >= 4`).
#define HELIX_MEM_PSI_THP_SUPPRESS_SOME_PERMILLE 50U
#define HELIX_MEM_PSI_THP_SUPPRESS_FULL_PERMILLE 10U
#define HELIX_MEM_PSI_WARN_SOME_PERMILLE 100U
#define HELIX_MEM_PSI_HIGH_SOME_PERMILLE 250U
#define HELIX_MEM_PSI_HIGH_FULL_PERMILLE 20U
#define HELIX_MEM_PSI_CRIT_FULL_PERMILLE 100U
#define HELIX_MEM_PSI_WARN_FREE_CAP_PERMILLE 200U
#define HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE 80U

typedef struct HelixLinuxPsiSample {
    uint32_t someAvg10Permille;
    uint32_t fullAvg10Permille;
    uint64_t someTotalUs;
    uint64_t fullTotalUs;
    bool hasSome;
    bool hasFull;
} HelixLinuxPsiSample;

typedef struct HelixMemoryController {
    // Configuration (atomic relaxed reads so runtime/test setters are 100%
    // TSan race-free alongside background coordinator threads).
    _Atomic(bool) epsilonMode;
    _Atomic(bool) softMaxExplicit;
    _Atomic(bool) pretouchEnabled;
    // Deferred muzzy-page stage policy (`GC_HELIX_MUZZY_DECAY`):
    // -1 = auto (default: bypass muzzy under cgroup/host memory pressure),
    //  0 = disabled (always release directly to CLEAN),
    //  1 = force enabled (retain muzzy intermediate stage).
    _Atomic(int8_t) muzzyDecayMode;
    _Atomic(uint32_t) softMaxCeilingRegions;
    _Atomic(uint32_t) targetIntensityPermille;
    _Atomic(size_t) explicitMaxYoungBytes;
    _Atomic(uint64_t) containerMemLimitBytes;

    // Closed-loop adaptive state (lock-free atomic reads from hot triggers).
    _Atomic(uint32_t) softMaxRegions;
    _Atomic(uint32_t) gcCpuIntensityPermille;
    _Atomic(uint32_t) freeHostMemPermille;
    _Atomic(uint64_t) lastHostMemProbeNs;
    _Atomic(uint64_t) lastMemLimitProbeNs;
    _Atomic(bool) memProbeBusy;
    _Atomic(bool) hasCgroupMemCurrent;
    _Atomic(uint64_t) gcCpuTimeNs;
    _Atomic(uint64_t) lastControlWallNs;
    _Atomic(uint64_t) lastControlGcCpuNs;
    _Atomic(uint64_t) lastControlStallNs;
    _Atomic(bool) controlMetricsBusy;
    // Elastic square-wave pulse envelope & anti-windup PI state.
    // `promoHoldTicks` and `allocHoldTicks` evolve independently so a quiet
    // promotion stream never resets or double-decrements allocation hold ticks;
    // `pulseHoldTicks` tracks their combined peak hold watermark.
    _Atomic(uint64_t) allocEnvRateBps;
    _Atomic(uint64_t) promoEnvRateBps;
    _Atomic(uint32_t) pulseHoldTicks;
    _Atomic(uint32_t) promoHoldTicks;
    _Atomic(uint32_t) allocHoldTicks;
    _Atomic(int32_t) piIntegralPermille;
    _Atomic(uint32_t) consMarkRingPm[4];
    _Atomic(uint32_t) consMarkRingIdx;
    _Atomic(uint32_t) memoryPressurePermille;
    // Per-Old-cycle latch + post-Old-GC retry watermark preventing
    // back-to-back soft-max overshoot Old GC storms when the live Old set
    // legitimately exceeds softMaxCeiling or sits below baseDyn (`oldMinR=0`).
    _Atomic(uint64_t) lastSoftMaxOldGcCount;
    _Atomic(uint32_t) softMaxOldRetryMinRegions;

    // Telemetry counters (observable by tests & diagnostics).
    _Atomic(uint64_t) pretouchedRegions;
    _Atomic(uint64_t) madvCollapseAttempts;
    _Atomic(uint64_t) madvCollapseSuccesses;
    _Atomic(uint64_t) oldThpCollapsedBlocks;
    _Atomic(uint32_t) oldThpCollapseCursor;
    _Atomic(uint64_t) goodNeighborBackoffs;

    // Packed newly-grown region range [start, end) queued strictly under
    // `heap->regionLock` for lazy idle background pre-touch:
    //   low 32 bits  = start region index,
    //   high 32 bits = end region index (exclusive).
    // Single 64-bit atomic prevents torn lock-free snapshot reads.
    _Atomic(uint64_t) pretouchPendingRange;

    // Continuous CPU capacity & oversubscription telemetry (lock-free hot
    // reads across STW synchronizer, assist leaky bucket, active pool stripe
    // caps, and GC-intensity closed-loop controller).
    _Atomic(uint32_t) quotaCpuMilli;
    _Atomic(uint32_t) oversubPenaltyPermille;
    _Atomic(uint32_t) effectiveCpuMilli;
    _Atomic(uint32_t) cfsThrottlePermille;
    _Atomic(uint32_t) stealPermille;
    _Atomic(uint32_t) starveEwmaPermille;
    _Atomic(uint32_t) cpuPsiSomePermille;
    _Atomic(uint32_t) memPsiSomePermille;
    _Atomic(uint32_t) memPsiFullPermille;
    _Atomic(bool) hasCfsBandwidthQuota;
    _Atomic(bool) cpuOversubBusy;
    _Atomic(uint64_t) lastCpuQuotaProbeNs;
    _Atomic(uint64_t) lastOversubProbeNs;
    _Atomic(uint64_t) lastProcStatProbeNs;
    _Atomic(uint64_t) lastCpuPsiProbeNs;
    _Atomic(uint64_t) lastMemPsiProbeNs;
    _Atomic(int) rawAffinityProcs;
    _Atomic(int) nprocsCapProcs;

    // Cached read-only Linux cgroup & /proc fds (-1 when closed/unused; lazily
    // opened off the 22 us startup path and closed in Shutdown &
    // AfterForkChild). CPU fds/fields are serialized by `cpuOversubBusy`;
    // memory fds/fields are serialized by `memProbeBusy`.
    // `cgroupMemInitState`: 0=uninit, 2=published, 3=shutdown.
    int cgroupCpuMaxFd;
    int cgroupCpuQuotaFd;
    int cgroupCpuPeriodFd;
    int cgroupCpuStatFd;
    int cgroupCpuPressureFd;
    int procStatFd;
    int procCpuPsiFd;
    int cgroupMemMaxFd;
    int cgroupMemHighFd;
    int cgroupMemCurFd;
    int cgroupMemStatFd;
    int cgroupMemPressureFd;
    int procMemPsiFd;
    bool cgroupCpuIsV2;
    bool cgroupCpuProbed;
    bool procStatProbed;
    bool procCpuPsiProbed;
    bool procMemPsiProbed;
    bool cgroupMemIsV2;
    _Atomic(int) cgroupMemInitState;
    double cachedCpuQuotaCores;
    bool hasCachedCpuQuota;
    uint32_t cpuScaleUpStreak;
    uint64_t prevCfsThrottledNs;
    uint64_t prevCfsWallNs;
    bool hasPrevCfsSample;
    uint64_t prevProcStealTicks;
    uint64_t prevProcTotalTicks;
    bool hasPrevProcStatSample;
    uint64_t prevCpuPsiSomeUs;
    uint64_t prevCpuPsiWallNs;
    bool hasPrevCpuPsiSample;
    uint64_t prevMemPsiSomeUs;
    uint64_t prevMemPsiFullUs;
    uint64_t prevMemPsiWallNs;
    bool hasPrevMemPsiSample;
} HelixMemoryController;

static inline uint32_t
HelixMemoryControl_EffectiveCpuMilli(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return HELIX_CPU_MILLI_PER_CORE;
    }
    uint32_t m =
        atomic_load_explicit(&mc->effectiveCpuMilli, memory_order_relaxed);
    return m >= HELIX_CPU_MILLI_MIN ? m : HELIX_CPU_MILLI_PER_CORE;
}

static inline uint32_t
HelixMemoryControl_QuotaCpuMilli(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return HELIX_CPU_MILLI_PER_CORE;
    }
    uint32_t m = atomic_load_explicit(&mc->quotaCpuMilli, memory_order_relaxed);
    return m >= HELIX_CPU_MILLI_MIN ? m : HELIX_CPU_MILLI_PER_CORE;
}

static inline uint32_t
HelixMemoryControl_OversubPenaltyPermille(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->oversubPenaltyPermille,
                                memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_MemoryPressurePermille(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->memoryPressurePermille,
                                memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_PulseHoldTicks(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->pulseHoldTicks, memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_CfsThrottlePermille(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->cfsThrottlePermille, memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_CpuPsiSomePermille(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->cpuPsiSomePermille, memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_MemPsiSomePermille(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->memPsiSomePermille, memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_MemPsiFullPermille(const HelixMemoryController *mc) {
    if (mc == NULL) {
        return 0U;
    }
    return atomic_load_explicit(&mc->memPsiFullPermille, memory_order_relaxed);
}

static inline uint64_t HelixMemoryControl_PackPretouchRange(uint32_t start,
                                                            uint32_t end) {
    return (uint64_t)start | ((uint64_t)end << 32);
}

static inline uint32_t HelixMemoryControl_PretouchRangeStart(uint64_t packed) {
    return (uint32_t)(packed & 0xFFFFFFFFULL);
}

static inline uint32_t HelixMemoryControl_PretouchRangeEnd(uint64_t packed) {
    return (uint32_t)(packed >> 32);
}

static inline bool
HelixMemoryControl_IsEpsilon(const HelixMemoryController *mc) {
    return atomic_load_explicit(&mc->epsilonMode, memory_order_relaxed);
}

static inline bool
HelixMemoryControl_IsSoftMaxExplicit(const HelixMemoryController *mc) {
    return atomic_load_explicit(&mc->softMaxExplicit, memory_order_relaxed);
}

static inline bool
HelixMemoryControl_IsPretouchEnabled(const HelixMemoryController *mc) {
    return atomic_load_explicit(&mc->pretouchEnabled, memory_order_relaxed);
}

static inline int
HelixMemoryControl_MuzzyDecayMode(const HelixMemoryController *mc) {
    return (int)atomic_load_explicit(&mc->muzzyDecayMode, memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_SoftMaxCeiling(const HelixMemoryController *mc) {
    return atomic_load_explicit(&mc->softMaxCeilingRegions,
                                memory_order_relaxed);
}

static inline uint32_t
HelixMemoryControl_TargetIntensityPermille(const HelixMemoryController *mc) {
    return atomic_load_explicit(&mc->targetIntensityPermille,
                                memory_order_relaxed);
}

static inline size_t
HelixMemoryControl_ExplicitMaxYoungBytes(const HelixMemoryController *mc) {
    return atomic_load_explicit(&mc->explicitMaxYoungBytes,
                                memory_order_relaxed);
}

static inline bool
HelixMemoryControl_HasPendingPretouch(const HelixMemoryController *mc) {
    if (!HelixMemoryControl_IsPretouchEnabled(mc) ||
        HelixMemoryControl_IsEpsilon(mc)) {
        return false;
    }
    uint64_t range =
        atomic_load_explicit(&mc->pretouchPendingRange, memory_order_acquire);
    return HelixMemoryControl_PretouchRangeStart(range) <
           HelixMemoryControl_PretouchRangeEnd(range);
}

typedef struct HelixSoftMaxInput {
    uint32_t committed;
    uint32_t curSoftMax;
    uint32_t minRegions;
    uint32_t softMaxCeiling;
    uint32_t maxRegions;
    uint32_t usedRegions;
    uint32_t peakUsedRegions;
    uint32_t gcIntensityPermille;
    uint32_t targetIntensityPermille;
    uint32_t youngSurvivalPermille;
    uint64_t youngAllocRateBps;
    size_t regionSize;
    uint32_t freeHostMemPermille;
    uint8_t isOldGc;
    uint8_t isIdleTick;
} HelixSoftMaxInput;

typedef struct HelixGrowInput {
    uint32_t curCommitted;
    uint32_t softMaxRegions;
    uint32_t softMaxCeiling;
    uint32_t maxRegions;
    size_t regionSize;
    uint64_t youngGcCount;
    uint64_t youngAllocRateBps;
    uint32_t freeHostMemPermille;
    uint8_t epsilonMode;
} HelixGrowInput;

// =============================================================================
// Pure Cross-Platform Functions (Unit-Tested on All OSes & CBMC-Verified)
// =============================================================================
bool HelixMemoryControl_ParseCgroupMemoryValue(const char *buf, size_t len,
                                               uint64_t *outBytes);
bool HelixMemoryControl_ParseCgroupV2InactiveFile(const char *buf, size_t len,
                                                  uint64_t *outBytes);
bool HelixMemoryControl_ParseCgroupV2CpuMax(const char *buf, size_t len,
                                            double *outCores);
bool HelixMemoryControl_ParseCgroupV2CpuMaxMilli(const char *buf, size_t len,
                                                 uint64_t *outQuotaUs,
                                                 uint64_t *outPeriodUs,
                                                 uint32_t *outCpuMilli);
bool HelixMemoryControl_ParseCgroupV1CpuQuota(const char *quotaBuf,
                                              size_t quotaLen,
                                              const char *periodBuf,
                                              size_t periodLen,
                                              double *outCores);
bool HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
    const char *quotaBuf, size_t quotaLen, const char *periodBuf,
    size_t periodLen, uint64_t *outQuotaUs, uint64_t *outPeriodUs,
    uint32_t *outCpuMilli);
bool HelixMemoryControl_ParseCgroupCpuStatThrottledNs(const char *buf,
                                                      size_t len, bool isV2,
                                                      uint64_t *outThrottledNs);
bool HelixMemoryControl_ParseLinuxProcStatSteal(const char *buf, size_t len,
                                                uint64_t *outStealTicks,
                                                uint64_t *outTotalTicks);
bool HelixMemoryControl_ParseLinuxPsi(const char *buf, size_t len,
                                      HelixLinuxPsiSample *outSample);
uint32_t
HelixMemoryControl_ComputeCpuPsiPenaltyPermille(uint32_t cpuPsiSomePermille);
uint32_t
HelixMemoryControl_ApplyMemoryPsiToFreePermille(uint32_t rawFreeMemPermille,
                                                uint32_t memPsiSomePermille,
                                                uint32_t memPsiFullPermille);
bool HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
    uint32_t memPsiSomePermille, uint32_t memPsiFullPermille);
uint32_t HelixMemoryControl_ComputeQuotaCpuMilli(int affinityProcs,
                                                 uint32_t quotaCpuMilli,
                                                 bool hasQuota);
uint32_t HelixMemoryControl_ComputeWindowsJobCpuMilli(uint32_t cpuRate,
                                                      uint64_t totalSystemProcs,
                                                      int affinityProcs);
uint64_t HelixMemoryControl_SelectTightestMemLimit(uint64_t maxLimitBytes,
                                                   bool hasMax,
                                                   uint64_t highLimitBytes,
                                                   bool hasHigh);
uint32_t HelixMemoryControl_ComputeDeltaPermille(uint64_t deltaNum,
                                                 uint64_t deltaDen,
                                                 uint32_t capPermille);
size_t HelixMemoryControl_ComputeContainerHeapLimit(
    size_t hostMemBytes, uint64_t cgroupMemLimitBytes, bool hasCgroupLimit);
uint32_t HelixMemoryControl_ComputeContainerHeapLimit32(
    uint32_t hostMemBytes32, uint64_t cgroupMemLimitBytes, bool hasCgroupLimit);
int HelixMemoryControl_ClampThreadsToCpuQuota(int affinityProcs,
                                              double cpuQuotaCores,
                                              bool hasQuota);
uint32_t
HelixMemoryControl_ComputeNextSoftMaxRegions(const HelixSoftMaxInput *in);
uint32_t HelixMemoryControl_ComputeGrowRegions(const HelixGrowInput *in);
uint32_t HelixMemoryControl_ComputeOldHeadroomTargetRegions(
    uint32_t survivingOldR, size_t regionSize, double oldTriggerRatio,
    uint32_t softMaxCeiling, uint32_t maxRegions);
uint32_t HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
    size_t heapMaxBytes, size_t regionSize, uint32_t regionShift,
    size_t explicitMaxYoungBytes, uint64_t estimatedYoungGcNs,
    uint32_t youngSurvivalPermille, uint32_t softMaxRegions);
bool HelixMemoryControl_ShouldBypassMuzzyPure(int muzzyDecayMode,
                                              bool hasActiveCgroupLimit,
                                              uint32_t freeMemPermille);
bool HelixMemoryControl_ShouldBypassMuzzyStage(uint32_t freeHostMemPermille,
                                               bool hasCgroupMemLimit);

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
// Root-parameterized Linux cgroup v2/v1 probers, streaming `memory.stat`
// reader, and Linux PSI fd reader shared between production probes and
// deterministic C unit tests.
bool HelixMemoryControl_ProbeLinuxCgroupMemAtRoots(
    const char *v2Root, const char *v2Rel, const char *v1MemRoot,
    const char *v1Rel, uint64_t *outLimitBytes, char *outDir, size_t outDirCap,
    bool *outIsV2);
bool HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
    struct HelixHeap *heap, const char *v2Root, const char *v2Rel,
    const char *v1MemRoot, const char *v1Rel, uint64_t nowNs);
HELIX_COLD uint32_t HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
    HelixMemoryController *mc, const char *v2Root, const char *v2Rel,
    const char *const *v1CpuRoots, size_t v1CpuRootCount, const char *v1Rel,
    int affinityProcs, bool *outHasBandwidthCap);
bool HelixMemoryControl_ReadCgroupV2InactiveFileFd(int fd, uint64_t *outBytes);
bool HelixMemoryControl_ReadLinuxPsiFd(int fd, HelixLinuxPsiSample *outSample);
#endif
void HelixMemoryControl_UpdateCpuPsiSampleLocked(
    HelixMemoryController *mc, const HelixLinuxPsiSample *sample,
    uint64_t nowNs);
void HelixMemoryControl_UpdateMemPsiSampleLocked(
    HelixMemoryController *mc, const HelixLinuxPsiSample *sample,
    uint64_t nowNs);

// =============================================================================
// Runtime Lifecycle & Control Hooks
// =============================================================================
// Probe Linux cgroup v1/v2 memory limit when maxHeapSize is auto-sized (no-op
// returning `hostMemBytes` on non-Linux hosts).
size_t HelixMemoryControl_ProbeContainerHeapLimit(size_t hostMemBytes);

// Zero-syscall environment & controller initialization called from
// HelixHeap_Init (preserves 22 us lazy CLI cold start).
void HelixMemoryControl_InitFromEnv(struct HelixHeap *heap);
void HelixMemoryControl_Shutdown(struct HelixHeap *heap);
// Async-signal-safe post-fork reset (closes inherited fds via raw close()).
void HelixMemoryControl_AfterForkChild(struct HelixHeap *heap);

// Lazily open cached Linux cgroup CPU quota & cpu.stat fd(s) (or query Windows
// Job Object CPU rate caps), publish exact continuous `quotaCpuMilli` and
// `effectiveCpuMilli`, and return `min(affinityProcs, ceil(quota / period))`.
// Called under `workerSpawnLock`.
int HelixMemoryControl_ResolveEffectiveProcsLocked(struct HelixHeap *heap,
                                                   int affinityProcs);

// Apply an explicit `GC_NPROCS` upper cap onto published `quotaCpuMilli` and
// `effectiveCpuMilli` during thread resolution.
void HelixMemoryControl_ApplyNprocsCapLocked(struct HelixHeap *heap,
                                             int nprocsCap);

// Refresh live container CPU quota (every 2s for in-place pod resize) and
// sample Linux cgroup `cpu.stat` throttling (50ms) + `/proc/stat` hypervisor
// steal (500ms) + Linux CPU PSI (500ms). Strictly non-blocking
// (`cpuOversubBusy` try-guard).
void HelixMemoryControl_RefreshCpuCapacity(struct HelixHeap *heap,
                                           bool isIdleTick);

// Feed a single-thread non-blocking GC compute phase's wall vs thread-CPU
// durations into the cross-OS execution-starvation EWMA (works on Linux,
// macOS, Windows, FreeBSD/OpenBSD/NetBSD; quiet personal devices stay at 0).
void HelixMemoryControl_ObservePhaseEfficiency(struct HelixHeap *heap,
                                               uint64_t wallNs, uint64_t cpuNs,
                                               int workerCount);

// Per-thread CPU time clock (CLOCK_THREAD_CPUTIME_ID / GetThreadTimes).
uint64_t HelixMemoryControl_ThreadCpuTimeNs(void);

// Accumulate GC worker CPU time atomically (1 relaxed RMW at phase exit).
static inline void HelixMemoryControl_AddGcCpuTimeNs(HelixMemoryController *mc,
                                                     uint64_t deltaNs) {
    if (deltaNs > 0ULL) {
        atomic_fetch_add_explicit(&mc->gcCpuTimeNs, deltaNs,
                                  memory_order_relaxed);
    }
}

// Query available host/cgroup memory fraction in permille [0..1000]
// (incorporating Linux memory PSI capping on a 500 ms cadence), cached for 50
// ms to avoid syscall storms.
uint32_t HelixMemoryControl_QueryFreeHostMemPermille(struct HelixHeap *heap);

// Return true iff a finite container cgroup memory limit below host RAM is
// active on Linux.
bool HelixMemoryControl_HasActiveCgroupMemLimit(struct HelixHeap *heap);

// Runtime policy query combining `GC_HELIX_MUZZY_DECAY` mode with active
// container cgroup / host memory pressure.
bool HelixMemoryControl_ShouldBypassMuzzyDecay(struct HelixHeap *heap);

// Minimum free host/cgroup memory fraction (permille) required to keep
// inter-pulse `pulseHoldTicks` valley headroom active (120 permille under an
// active Linux cgroup memory limit, 240 permille on bare host).
uint32_t HelixMemoryControl_PulseHoldFloorPermille(struct HelixHeap *heap);

// Closed-loop post-GC & idle-tick controller updates (outside STW).
void HelixMemoryControl_OnGcCycleEnd(struct HelixHeap *heap, bool isOldGc,
                                     uint64_t cycleStartNs, uint64_t cycleEndNs,
                                     uint32_t reclaimedRegions);
void HelixMemoryControl_OnIdleTick(struct HelixHeap *heap);

// Lazy background pre-touch of a bounded lookahead window of FREE/CLEAN
// regions + bounded Linux 6.1+ MADV_COLLAPSE (strictly outside STW &
// immediately yielding on stopThreads == true). Returns regions pre-touched.
uint32_t HelixMemoryControl_PretouchStep(struct HelixHeap *heap,
                                         uint32_t maxRegionsPerStep);

// Progressive Linux 6.1+ background `MADV_COLLAPSE` on long-lived settled OLD
// regions outside `gcCycleLock` (strictly off the mutator fault path, even when
// synchronous THP defrag auto-disabled `MADV_HUGEPAGE`, while honoring explicit
// `GC_HELIX_THP=0` and fast-disabling on EPERM/ENOSYS/EINVAL). Returns the
// number of 2 MiB-aligned blocks collapsed in this step.
uint32_t HelixMemoryControl_IdleCollapseOldStep(struct HelixHeap *heap,
                                                uint32_t maxBlocksPerStep);

// Runtime test/tuning setters (safe on single-threaded or quiescent heaps).
void HelixMemoryControl_SetSoftMaxBytes(struct HelixHeap *heap,
                                        size_t softMaxBytes);
void HelixMemoryControl_SetIntensityPct(struct HelixHeap *heap,
                                        uint32_t intensityPct);
void HelixMemoryControl_SetMaxYoungBytes(struct HelixHeap *heap,
                                         size_t maxYoungBytes);
void HelixMemoryControl_SetEpsilonMode(struct HelixHeap *heap, bool enabled);
void HelixMemoryControl_SetPretouchEnabled(struct HelixHeap *heap,
                                           bool enabled);
void HelixMemoryControl_SetMuzzyDecayMode(struct HelixHeap *heap, int mode);
void HelixMemoryControl_SetSyntheticCpuCapacity(struct HelixHeap *heap,
                                                uint32_t quotaCpuMilli,
                                                uint32_t oversubPenaltyPermille,
                                                uint32_t cfsThrottlePermille);

#endif // defined(SCALANATIVE_GC_HELIX)
#endif // HELIX_MEMORY_CONTROL_H

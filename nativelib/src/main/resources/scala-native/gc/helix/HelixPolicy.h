#ifndef HELIX_POLICY_H
#define HELIX_POLICY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"

// =============================================================================
// Helix GC Pure-Function Policy Engine (Zero Atomics / Zero Locks)
// =============================================================================
// Single source of truth for pacing, region sizing, Young CSet budgeting,
// dynamic tenuring, Old trigger/hysteresis, and Hand-Over-Hand grouping.
//
// Directly compiled and linked into:
//   1. Production Helix runtime (`HelixHeap`, `HelixYoungGC`, `HelixAssist`,
//      `HelixOldEvac`, `HelixGrouping`);
//   2. `scripts/check-helix-pacing.py` via `ctypes` (`libhelix_policy`),
//      eliminating hand-copied Python/C policy mirror drift;
//   3. `nativelib/src/test/formal/helix/cbmc/cbmc_policy_harness.c` for
//      bit-precise bounded model checking.

typedef struct HelixYoungTriggerInput {
    uint32_t committed;
    uint32_t maxRegions;
    uint32_t minRegions;
    uint32_t regionShift;
    size_t regionSize;
    size_t heapMaxBytes;
    uint32_t youngR;
    uint32_t freeR;
    uint32_t pinnedYoung;
    uint32_t consecutiveYoungSkips;
    uint64_t youngGcCount;
    uint32_t youngSurvivalPermille;
    uint32_t youngSurvivalPeakPermille;
    uint64_t estimatedYoungGcNs;
    uint64_t maxRecentYoungGcNs;
    uint64_t youngAllocRateBps;
    double youngTriggerRatio;
    double minYoungRatio;
    double maxYoungRatio;
    uint8_t youngTriggerExplicit;
    uint8_t maxYoungRatioExplicit;
    uint8_t oldGcActive;
    uint8_t hasUsableRecycledGaps;
    uint8_t stressEvacEnabled;
    uint32_t maxYoungCapRegions;
    uint32_t softMaxCeiling;
    // Bounded fixed-point climber offset in permille [-150, +150] applied to
    // automatic Young target/ceiling sizing when `maxYoungRatioExplicit == 0`
    // and `youngTriggerExplicit == 0` (0 = neutral).
    int32_t climberOffsetPermille;
} HelixYoungTriggerInput;

typedef struct HelixYoungBudgetInput {
    uint32_t committed;
    uint32_t freeNow;
    uint32_t growableR;
    uint32_t reserveR;
    uint32_t youngSurvivalPermille;
    uint32_t youngSurvivalPeakPermille;
    uint64_t youngGcCount;
    uint32_t normalWorkers;
    uint8_t maxPromotionAge;
} HelixYoungBudgetInput;

typedef struct HelixYoungBudgetOutput {
    uint32_t maxYoungCSet;
    double estSurv;
    uint32_t toSpaceBudgetCap;
} HelixYoungBudgetOutput;

typedef struct HelixYoungToSpaceReserveInput {
    uint32_t committed;
    uint32_t freeNow;
    uint32_t growableR;
    uint32_t reserveR;
    uint32_t csetCount;
    double estSurv;
    uint32_t toSpaceBudgetCap;
    uint32_t youngSurvivalPermille;
    uint32_t youngSurvivalPeakPermille;
    uint64_t youngGcCount;
    uint32_t normalWorkers;
    uint8_t maxPromotionAge;
} HelixYoungToSpaceReserveInput;

typedef struct HelixOldTriggerInput {
    uint32_t committed;
    uint32_t maxRegions;
    size_t regionSize;
    uint64_t completedOld;
    double oldTriggerRatio;
    uint64_t promotionRateBps;
    uint64_t youngAllocRateBps;
    uint32_t youngSurvivalPermille;
    uint64_t estimatedOldGcNs;
    uint32_t softMaxCeiling;
} HelixOldTriggerInput;

typedef struct HelixTenuringInput {
    uint32_t committedEnd;
    size_t regionSize;
    uint32_t nonOldRegions;
    uint8_t maxPromotionAge;
    uint8_t curThreshold;
    uint8_t partialYoungCSet;
    uint8_t hadFallbackPromo;
    uint32_t emergencyPinnedYoung;
    size_t csetSurvInputBytes;
    size_t promotedBytes;
    uint32_t youngSurvivalPermille;
    size_t survAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    size_t unpinnedSurvAgeBytes[HELIX_MAX_PROMOTION_AGE + 1];
    uint32_t survAgeRegions[HELIX_MAX_PROMOTION_AGE + 1];
} HelixTenuringInput;

// =============================================================================
// Caffeine WindowClimber-Inspired Fixed-Point Young-Ratio Climber
// =============================================================================
// Pure integer/permille (0..1000) adaptive hill-climber with probe, audit, and
// anchor rollback (zero floating-point non-determinism for bit-precise
// 32/64-bit CBMC verification).
#define HELIX_CLIMBER_MAX_OFFSET_PERMILLE 150
#define HELIX_CLIMBER_INIT_STEP_PERMILLE 30
#define HELIX_CLIMBER_MIN_STEP_PERMILLE 10
#define HELIX_CLIMBER_MAX_STEP_PERMILLE 50
#define HELIX_CLIMBER_PROBE_STEP_PERMILLE 15
#define HELIX_CLIMBER_DEADBAND_PERMILLE 15U
#define HELIX_CLIMBER_IMPROVE_EPSILON_PERMILLE 5U
#define HELIX_CLIMBER_SHIFT_THRESHOLD_PERMILLE 50U
#define HELIX_CLIMBER_EXTERNAL_JUMP_PERMILLE 120U
#define HELIX_CLIMBER_HIGH_SURV_PERMILLE 400U
#define HELIX_CLIMBER_LOW_SURV_PERMILLE 200U
#define HELIX_CLIMBER_GAIN_WIDE_PERMILLE 20U
#define HELIX_CLIMBER_GAIN_MILD_PERMILLE 10U
#define HELIX_CLIMBER_WIDEN_LARGE_PERMILLE 10
#define HELIX_CLIMBER_WIDEN_SMALL_PERMILLE 5
#define HELIX_CLIMBER_NEUTRAL_CONFIRM_SAMPLES 2U
#define HELIX_CLIMBER_PROBE_INTERVAL 8U
#define HELIX_CLIMBER_MAX_REGRESSIONS 2U

#define HELIX_CLIMBER_STATE_CLIMB ((uint8_t)0U)
#define HELIX_CLIMBER_STATE_PROBE ((uint8_t)1U)
#define HELIX_CLIMBER_STATE_AUDIT ((uint8_t)2U)

#define HELIX_CLIMBER_DIR_SHRINK ((uint8_t)0U)
#define HELIX_CLIMBER_DIR_GROW ((uint8_t)1U)

typedef struct HelixWindowClimber {
    int32_t offsetPermille;
    int32_t stepPermille;
    int32_t anchorOffsetPermille;
    uint32_t anchorScorePermille;
    uint32_t prevScorePermille;
    uint32_t sampleCount;
    uint32_t stableCount;
    uint8_t direction;
    uint8_t state;
    uint8_t regressedSteps;
    uint8_t pad;
} HelixWindowClimber;

_Static_assert(sizeof(HelixWindowClimber) == 32U,
               "HelixWindowClimber must remain compact 32B");
_Static_assert(HELIX_CLIMBER_MIN_STEP_PERMILLE > 0 &&
                   HELIX_CLIMBER_MIN_STEP_PERMILLE <=
                       HELIX_CLIMBER_INIT_STEP_PERMILLE &&
                   HELIX_CLIMBER_INIT_STEP_PERMILLE <=
                       HELIX_CLIMBER_MAX_STEP_PERMILLE,
               "Climber step bounds must be strictly ordered and positive");
_Static_assert(HELIX_CLIMBER_MAX_OFFSET_PERMILLE > 0 &&
                   HELIX_CLIMBER_MAX_OFFSET_PERMILLE <= 500 &&
                   HELIX_CLIMBER_PROBE_STEP_PERMILLE > 0 &&
                   HELIX_CLIMBER_PROBE_STEP_PERMILLE <=
                       HELIX_CLIMBER_MAX_OFFSET_PERMILLE,
               "Climber offset and probe bounds must be safe and symmetric");

// =============================================================================
// Scale-Invariant Stall Old-GC Preference & OOM Escalation Policy
// =============================================================================
// Pure integer decision inputs shared across production `HelixAlloc.c`, CBMC
// 32/64-bit symbolic harnesses, and Layer-5 Python `ctypes` Hypothesis tests.
typedef struct HelixStallOldPreferenceInput {
    uint32_t committed;
    uint32_t maxRegions;
    uint32_t oldR;
    uint32_t evacYoungR;
    uint32_t freeR;
    uint32_t baseReserveR;
    uint32_t activeStripes;
    uint32_t minRegionsNeeded;
    uint8_t forceOld;
    uint8_t triedFreshOldThisStall;
    uint8_t repeatedZeroReclaimOld;
    uint8_t pad;
} HelixStallOldPreferenceInput;

typedef enum HelixAllocEscalationAction {
    HELIX_ESCALATE_STALL_NORMAL = 0,
    HELIX_ESCALATE_STALL_FORCE_OLD = 1,
    HELIX_ESCALATE_FULL_STW = 2
} HelixAllocEscalationAction;

typedef struct HelixAllocEscalationInput {
    uint64_t entryOldTarget;
    uint64_t curOldGcCount;
    uint32_t stalls;
    uint32_t activeStripes;
    uint32_t oldR;
    uint8_t gcActiveOrPending;
    uint8_t forcedOldThisAlloc;
    uint8_t hasUsableRecycledGaps;
    uint8_t repeatedZeroReclaimOld;
} HelixAllocEscalationInput;

typedef struct HelixOldPreemptYoungInput {
    uint32_t committed;
    uint32_t oldR;
    uint32_t evacY;
    uint32_t freeR;
    uint32_t reserveR;
    uint32_t minRegionsNeeded;
    uint32_t skipsNow;
    uint8_t fixedCapOldGroup;
    uint8_t pad[3];
} HelixOldPreemptYoungInput;

typedef struct HelixOldPhase4YoungInput {
    uint32_t committed;
    uint32_t oldR;
    uint32_t evacY;
    uint32_t freeNow;
    uint32_t availFreeNow;
    uint32_t growableNow;
    uint32_t reserveR;
    uint32_t skipsNow;
    uint8_t mutatorStalledAtFloor;
    uint8_t pad[3];
} HelixOldPhase4YoungInput;

typedef struct HelixProactiveYoungGuardInput {
    uint32_t committed;
    uint32_t maxRegions;
    uint32_t oldR;
    uint32_t evacY;
    uint32_t freeR;
    uint32_t reserveR;
    uint8_t oldGcActive;
    uint8_t mediumSuperActive;
    uint8_t youngTriggerExplicit;
    uint8_t stressEvacEnabled;
    uint8_t hasYoungGcCompleted;
    uint8_t pad[3];
} HelixProactiveYoungGuardInput;

_Static_assert(sizeof(HelixStallOldPreferenceInput) == 36U,
               "HelixStallOldPreferenceInput must keep deterministic 36B ABI");
_Static_assert(sizeof(HelixAllocEscalationInput) == 32U,
               "HelixAllocEscalationInput must keep deterministic 32B ABI");
_Static_assert(sizeof(HelixOldPreemptYoungInput) == 32U,
               "HelixOldPreemptYoungInput must keep deterministic 32B ABI");
_Static_assert(sizeof(HelixOldPhase4YoungInput) == 36U,
               "HelixOldPhase4YoungInput must keep deterministic 36B ABI");
_Static_assert(sizeof(HelixProactiveYoungGuardInput) == 32U,
               "HelixProactiveYoungGuardInput must keep deterministic 32B ABI");

// ABI struct-size & constant probe for Python `ctypes` load-time validation:
// writes [sizeof(HelixYoungTriggerInput), sizeof(HelixYoungBudgetInput),
// sizeof(HelixYoungBudgetOutput), sizeof(HelixOldTriggerInput),
// sizeof(HelixTenuringInput), HELIX_MAX_PROMOTION_AGE, HELIX_MAX_GROUPS,
// sizeof(HelixWindowClimber), HELIX_CLIMBER_MAX_OFFSET_PERMILLE,
// HELIX_CLIMBER_DEADBAND_PERMILLE, HELIX_CLIMBER_PROBE_STEP_PERMILLE,
// HELIX_CLIMBER_PROBE_INTERVAL, sizeof(HelixStallOldPreferenceInput),
// sizeof(HelixAllocEscalationInput)].
size_t HelixPolicy_AbiStructSizes(size_t *outSizes, size_t count);

uint32_t HelixPolicy_MinFreeReserveForCommitted(uint32_t committed,
                                                uint32_t maxRegions);

uint32_t HelixPolicy_ChooseRegionShiftEx(size_t minHeapBytes,
                                         size_t maxHeapBytes,
                                         size_t configuredRegionSize,
                                         bool allowMicroRegions);

uint32_t HelixPolicy_ChooseRegionShift(size_t minHeapBytes, size_t maxHeapBytes,
                                       size_t configuredRegionSize);

bool HelixPolicy_HasUsableRecycledGapHeadroom(size_t recycledGapBytes,
                                              size_t tlabMinRefillSize,
                                              uint32_t recycledGapMisses);

#define HELIX_YOUNG_STORM_MIN_REGIONS 4U

bool HelixPolicy_ShouldTriggerYoungGC(const HelixYoungTriggerInput *in);

typedef struct HelixYoungWeightedBudget {
    uint32_t edenWeightPm;
    uint32_t survivorAge1WeightPm;
    uint32_t survivorAgedWeightPm;
    uint32_t resEdenWeightPm;
    uint32_t resSurvAge1WeightPm;
    uint32_t resSurvAgedWeightPm;
    uint32_t plabSlack;
    uint32_t plabSlackRaw;
    uint32_t usableToSpaceRegions;
    uint32_t minCSet;
    uint64_t usableToSpaceMilliR;
    uint8_t applyWeightedCap;
} HelixYoungWeightedBudget;

void HelixPolicy_ComputeYoungCSetBudget(const HelixYoungBudgetInput *in,
                                        HelixYoungBudgetOutput *out);

void HelixPolicy_ComputeYoungWeightedBudget(
    const HelixYoungBudgetInput *in, const HelixYoungBudgetOutput *baseOut,
    uint32_t survRetentionPermille, uint32_t survRetentionPeakPermille,
    HelixYoungWeightedBudget *out);

uint32_t HelixPolicy_RegionWeightedMilliR(size_t usedBytes, size_t regionSize,
                                          uint32_t weightPm);

void HelixPolicy_SplitYoungWeightedBudget(uint64_t usableToSpaceMilliR,
                                          uint64_t totalEdenDemandMilliR,
                                          uint64_t totalSurvDemandMilliR,
                                          uint64_t *outEdenBudgetMilliR,
                                          uint64_t *outSurvBudgetMilliR);

uint32_t
HelixPolicy_ComputeYoungToSpaceReserve(const HelixYoungToSpaceReserveInput *in);

uint32_t HelixPolicy_ComputeYoungToSpaceReserveWeighted(
    const HelixYoungToSpaceReserveInput *in, uint64_t csetResWeightedMilliR);

void HelixPolicy_UpdateYoungSurvivalMetrics(
    uint64_t prevYoungCount, uint64_t prevEwma, uint64_t prevPeak,
    uint32_t csetCount, size_t regionSize, uint64_t copiedBytes,
    uint32_t emergencyPinnedYoung, uint64_t emergencyPinnedUsedBytes,
    uint32_t *outInstPermille, uint64_t *outNextEwma, uint64_t *outNextPeak);

void HelixPolicy_UpdateSurvivorRetentionMetrics(
    uint64_t prevEwma, uint64_t prevPeak, size_t regionSize,
    uint64_t csetSurvInputBytes, uint64_t cohortSurvOutputBytes,
    uint32_t emergencyPinnedYoung, uint64_t *outNextEwma,
    uint64_t *outNextPeak);

uint32_t HelixPolicy_ComputeOldTriggerRegions(const HelixOldTriggerInput *in);

uint32_t HelixPolicy_ComputeOldHysteresisFloor(uint32_t postCommitted,
                                               uint32_t maxRegions,
                                               uint32_t survivingOldR,
                                               uint32_t baseDyn);

uint32_t HelixPolicy_ComputePermPinOldTriggerRegions(
    uint32_t committed, uint32_t effectiveOldTrigger,
    uint32_t consecutiveZeroReclaimOldGcs);

bool HelixPolicy_ShouldTriggerPermPinOldGC(
    uint32_t committed, uint32_t maxRegions, uint32_t oldR,
    uint32_t permPinOldNew, uint32_t baseDyn, uint32_t oldMinR,
    uint32_t consecutiveZeroReclaimOldGcs, bool oldGcActive);

// =============================================================================
// Off-Heap / Direct Buffer Pool External Memory Pressure Policy
// =============================================================================
// Pure overflow-free integer arithmetic (1:1 mirrored in Lean 4
// `HelixPinRescue.lean`, TLA+ `HelixPinRescue.tla`, and 32/64-bit CBMC).
// - Saturating delta accumulation over `[0, UINT64_MAX]` with UB-free handling
//   of `INT64_MIN`.
// - Anti-thrashing delta-watermark trigger (`externalBytes - baseline >=
//   trigger`) with exponential backoff `2^min(zeroExtGcs, 4)` (`1x..16x`) so
//   steady-state live direct buffer pools incur 0 extra Old GCs while leaking
//   cleaner-backed direct buffers trigger proactive concurrent Old GC.
#define HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES ((uint64_t)4ULL << 20)
#define HELIX_EXTERNAL_MEM_MAX_BACKOFF_SHIFT 4U

uint64_t HelixPolicy_UpdateExternalMemoryBytes(uint64_t current, int64_t delta);

uint64_t HelixPolicy_ComputeExternalMemoryTriggerBytes(
    uint64_t committedBytes, uint64_t maxHeapBytes,
    uint32_t consecutiveZeroExtOldGcs);

bool HelixPolicy_ShouldTriggerExternalMemoryOldGC(
    uint64_t externalBytes, uint64_t externalBaselineBytes,
    uint64_t committedBytes, uint64_t maxHeapBytes, uint32_t committed,
    uint32_t maxRegions, uint32_t oldMinR, uint32_t consecutiveZeroExtOldGcs,
    bool oldGcActive);

// Overflow-free direct buffer quota reservation check (`reserved + request <=
// limit`) and automatic page-alignment selection (for `io_uring` / `O_DIRECT`
// / chunk pools) verified bit-precisely in CBMC 32/64-bit and Lean 4.
bool HelixPolicy_CanReserveDirectMemory(uint64_t reservedBytes,
                                        uint64_t requestBytes,
                                        uint64_t limitBytes);

uint64_t HelixPolicy_SelectDirectBufferAlignment(uint64_t capacity,
                                                 uint64_t pageSize,
                                                 uint64_t requestedAlignment);

// Demand-activated Young `LEAF` pool segregation with tight-heap headroom
// guard: keeps pure-managed services with zero FFI pinning on a single unified
// `activeYoungPool` (eliminating dual-pool active-region/TLAB fragmentation and
// per-array `allocBitmap` release stores), and collapses back to the unified
// pool when `freeR <= reserveR + max(4, 2 * max(1, activeStripes))` so
// concurrent FFI + tight-heap RPC workloads never fragment their last free
// regions into micro-Young-GC storms.
bool HelixPolicy_ShouldUseYoungLeafPool(bool segregationActive, uint32_t freeR,
                                        uint32_t reserveR,
                                        uint32_t activeStripes);

// Pure closed-loop scale-adaptive policy for generational eager Young
// reclamation of large pointer-free spans (`4x Medium LEAF Super-Regions` and
// `Humongous LEAF` spans), spanning 2 MiB embedded MCUs through 1 TiB+ NUMA
// servers:
// - Allocated as `YOUNG_EAGER` strictly for mutator leaf allocations outside
//   any active Old GC (`!oldGcActive`, preserving mutual exclusion with Old
//   Mark/Phase 4), outside Epsilon no-GC mode, and outside adaptive cooldown
//   (`cooldownOldGcs == 0`).
// - Surviving spans carry zero outgoing pointers (`0` card scans) and do zero
//   evacuation copying (`0 B` copied per Young GC). Their tenuring horizon
//   steps down smoothly by 1 cycle per survival band (no 2x cliff) and caps at
//   `HELIX_PROMOTION_AGE` (`2`) on ultra-compact embedded heaps (`< 64`
//   committed regions) so tiny SRAM heaps never hold surviving spans 4 cycles:
//   - `< 250‰`: `4` cycles (`2` on `< 64`-region embedded heaps);
//   - `250..499‰`: `3` cycles (`2` on `< 64`-region embedded heaps);
//   - `500..699‰`: `2` cycles (moderate cache retention);
//   - `>= 700‰` or fill-mode (`curTenuring <= 1`): `1` cycle (immediate
//   tenure).
// - When empirical survival stays >= `750‰` (`>= minProbeR` probed regions,
//   scaling down to `1` region on `< 16`-region embedded heaps where 4x
//   super-regions are disabled, and `4` on `>= 32`-region heaps), gentle
//   bounded backoff (`1 -> 2 -> 4 -> 8` Old GCs, with a `10 s` wall-clock cap
//   so low-Old-GC-rate multi-TB servers re-probe promptly) routes large LEAF
//   spans directly to `OLD_LEAF`; bidirectional hysteresis steps backoff down
//   by `-1` on moderate survival (`250..649‰`) and exits cooldown in 1 Young
//   GC via `0.4/0.6` EWMA recovery when ephemeral streaming (`< 250‰`) resumes.
#define HELIX_YOUNG_EAGER_LEAF_TENURE_AGE 4U
#define HELIX_YOUNG_EAGER_LEAF_COMPACT_REGIONS 64U
#define HELIX_YOUNG_EAGER_LEAF_LOW_SURV_PM 250U
#define HELIX_YOUNG_EAGER_LEAF_MID_SURV_PM 500U
#define HELIX_YOUNG_EAGER_LEAF_STEPDOWN_SURV_PM 650U
#define HELIX_YOUNG_EAGER_LEAF_HIGH_SURV_PM 700U
#define HELIX_YOUNG_EAGER_LEAF_BYPASS_SURV_PM 750U
#define HELIX_YOUNG_EAGER_LEAF_COOLDOWN_BASE_OLD 1U
#define HELIX_YOUNG_EAGER_LEAF_MAX_BACKOFF 3U
#define HELIX_YOUNG_EAGER_LEAF_COOLDOWN_MAX_NS 10000000000ULL
bool HelixPolicy_ShouldAllocateYoungEagerLeaf(bool isLeaf, bool isMutatorAlloc,
                                              bool oldGcActive, bool isEpsilon,
                                              uint32_t cooldownOldGcs);
// Committed regions for the policies that treat a heap of fewer than 64
// regions as compact. A 32 MiB heap has 64 regions of 512 KiB but only 32
// regions of 1 MiB, and must not lose dynamic tenuring for that reason.
static inline uint32_t HelixPolicy_CompactScaleRegions(uint32_t committed,
                                                       size_t regionSize) {
    if (committed >= 32U && committed < 64U &&
        (uint64_t)committed * (uint64_t)regionSize >= (32ULL << 20)) {
        return 64U;
    }
    return committed;
}

uint8_t HelixPolicy_ComputeYoungEagerLeafTenureAge(uint8_t curTenuring,
                                                   uint32_t eagerSurvPermille,
                                                   uint32_t committedRegions);
bool HelixPolicy_ShouldTenureYoungEagerLeaf(uint8_t nextAge,
                                            uint8_t curTenuring,
                                            uint32_t eagerSurvPermille,
                                            uint32_t committedRegions);
void HelixPolicy_UpdateYoungEagerLeafFeedback(
    uint32_t prevSurvPm, uint32_t prevBackoff, uint32_t probedRegions,
    uint32_t reclaimedRegions, uint32_t committedRegions,
    uint32_t *outNextSurvPm, uint32_t *outNextBackoff,
    uint32_t *outCooldownOldGcs);

uint32_t HelixPolicy_ComputeStarvedNurseryCap(uint32_t committed,
                                              uint32_t activeStripes);

uint32_t HelixPolicy_ComputeMaxActiveStalls(uint32_t activeStripes);

bool HelixPolicy_ShouldPreferOldOnStall(const HelixStallOldPreferenceInput *in);

uint32_t
HelixPolicy_ComputeOldDominatedMultiRunYoungMin(uint32_t committed,
                                                uint32_t minRegionsNeeded);

bool HelixPolicy_ShouldPreferOldForMultiRunStall(
    const HelixStallOldPreferenceInput *in);

bool HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(
    const HelixStallOldPreferenceInput *in);

bool HelixPolicy_ShouldPreemptOldForYoungOnStall(
    const HelixOldPreemptYoungInput *in);

bool HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(
    const HelixOldPhase4YoungInput *in);

bool HelixPolicy_ShouldSuppressProactiveTinyYoung(
    const HelixProactiveYoungGuardInput *in);

#define HELIX_STW_SPECIAL_PREFIX_BATCH ((size_t)64U)
#define HELIX_STW_SPECIAL_SUFFIX_BATCH ((size_t)16U)
#define HELIX_STW_INCREMENTAL_HASH_MAX_SUFFIX ((size_t)512U)
#define HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS 2U

size_t HelixPolicy_ComputeStwSpecialBatch(size_t cursor,
                                          size_t specialOldPrefix,
                                          size_t specialCount);

bool HelixPolicy_CanUseIncrementalSpecialHash(size_t startIdx, size_t oldCount,
                                              size_t tombstones,
                                              size_t hashCap);

uint32_t HelixPolicy_MaxConcurrentCopyAssist(int resolvedNprocs,
                                             uint32_t activeWorkers,
                                             bool chasingMode);

// =============================================================================
// Continuous CPU-Capacity, Container-Quota & Oversubscription Scaling Engine
// =============================================================================
// Single pure-integer source of truth replacing scattered hardcoded core-count
// thresholds across Helix GC. Parameterized by effective CPU capacity in
// millicores `m in [HELIX_CPU_MILLI_MIN (50), HELIX_CPU_MILLI_MAX (64000)]`
// (1000 mCPU = 1.0 vCPU; e.g. 250 = 0.25 vCPU container, 1000 = 1 vCPU VM,
// 64000 = 64-core server), attenuated smoothly by live container CFS
// throttling, hypervisor steal time, and cross-OS execution starvation.
//
// All functions are pure integer arithmetic (zero floats, zero OS calls, zero
// locks), bit-precisely verified on 32-bit and 64-bit via CBMC and proved
// unboundedly in Lean 4 (`HelixCpuScaling.lean`).

// Law 0 (Effective Capacity Attenuation):
//   m_eff = max(HELIX_CPU_MILLI_MIN,
//               clamp(quotaMilli, 50, 64000) * (1000 - clamp(penaltyPm, 0,
//               750)) / 1000)
// Quiet personal devices observe `penaltyPm == 0` -> exact identity
// `m_eff == quotaMilli` (zero overhead, zero false throttling).
uint32_t HelixPolicy_ComputeEffectiveCpuMilli(uint32_t quotaCpuMilli,
                                              uint32_t oversubPenaltyPermille);

// Combines container CFS throttle, hypervisor steal, and execution-starvation
// EWMA into a single bounded oversubscription penalty in `[0, 750]`.
uint32_t HelixPolicy_ComputeOversubPenaltyPermille(uint32_t cfsThrottlePermille,
                                                   uint32_t stealPermille,
                                                   uint32_t starveEwmaPermille);

// Universal cross-OS execution-starvation sensor from a non-blocking
// single-thread phase's wall vs thread-CPU durations, with a 200 permille
// deadband so normal personal-device jitter yields strictly 0 penalty.
uint32_t HelixPolicy_ComputeExecutionStarvePermille(uint64_t wallNs,
                                                    uint64_t cpuNs);

// Law 1 (Busy-Spin Elimination Without Parallel Partner):
//   - m <= 1000 (<= 1.0 vCPU): strictly 0 (no second core exists to make
//     partner progress; spinning wastes CPU/CFS quota and inflates TTSP).
//   - 1000 < m <= 2000: linear ramp `0 -> twoCoreBudget`.
//   - 2000 < m < 4000: linear ramp `twoCoreBudget -> fullCoreBudget`.
//   - m >= 4000: `fullCoreBudget`.
uint64_t HelixPolicy_ComputeSpinBudgetNs(uint32_t effectiveCpuMilli,
                                         uint64_t twoCoreBudget,
                                         uint64_t fullCoreBudget);

// Law 2 (Continuous TTSP Event-Wait Safety-Net Timeout):
// Smoothly interpolates base/max timeout across `effectiveCpuMilli` (giving
// single/fractional-core mutators wider preemption headroom without hrtimer
// storms, and tightening smoothly above 2.0 vCPUs).
uint64_t
HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(uint32_t targetYields,
                                                uint32_t effectiveCpuMilli);

// Law 3 (Fractional-Core-Exact GC CPU Intensity Closed Loop):
// Computes `deltaGcCpuNs / (deltaWallNs * min(activeMutators, m_eff/1000))`
// in permille [0..1000] with overflow-safe 64-bit math, fixing the 4x
// denominator distortion on 0.25 vCPU containers.
uint32_t HelixPolicy_ComputeGcIntensityPermille(uint64_t deltaGcCpuNs,
                                                uint64_t deltaWallNs,
                                                size_t activeMutators,
                                                uint32_t effectiveCpuMilli);

// Law 4 (CPU-Proportional Mutator Assist Leaky-Bucket Window):
// Scales per-10ms assist CPU window linearly by `effectiveCpuMilli / 1000`
// with a bounded liveness floor (`minTicks`) so fractional containers never
// over-issue assist CPU past 50% of their real quota.
uint64_t HelixPolicy_ComputeAssistWindowBudgetTicks(uint32_t effectiveCpuMilli,
                                                    uint64_t ticksPerCore,
                                                    uint64_t minTicks);

// Law 5 (Core-Headroom-Conserving Concurrent Copy-Assist Cap):
//   - `activeWorkers == 0` -> 1 (liveness guarantee).
//   - `effectiveCpuMilli <= 1000` -> 0 (single GC thread already saturates
//     100% of available CPU/quota; extra copy-assisters amplify context
//     switches and CFS multi-thread burst-burn).
//   - `chasingMode` -> spare cores above `activeWorkers`, capped at 2.
//   - `!chasingMode` and `m > 1000` -> 1 on (1.0c, 1.5c), 2 on >= 1.5c.
uint32_t HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
    uint32_t effectiveCpuMilli, uint32_t activeWorkers, bool chasingMode);

// Law 6 (Active Region Pool Physical Concurrency Stripe Ceiling):
// Bounds contention-adaptive pool stripes to physical parallel CAS actors
// (`1` on `m <= 1000`, next-pow2(`ceil(m/1000)`) up to 16), eliminating
// multi-stripe tail fragmentation on 0.25c-1c containers.
uint32_t HelixPolicy_ComputeCpuStripeCap(uint32_t effectiveCpuMilli,
                                         bool isGcCopyPool);

// Law 7 (STW Helper Wakeup Gating Under Low Effective Capacity):
// Prevents STW phases from blocking in `cond_wait` on a CFS-preempted cold
// helper when effective capacity cannot sustain parallel STW dispatch.
bool HelixPolicy_ShouldRunStwParallelHelpers(uint32_t effectiveCpuMilli,
                                             int normalGcThreads,
                                             int envGcThreads,
                                             bool heavyStwWork);

// Law 8 (CFS-Throttle & Severe-Oversubscription Background Overhead Deferral):
// Defers speculative zero-page pre-touch and non-urgent idle decay while the
// container is actively CFS-throttled (`cfsThrottlePm > 0`) or severely
// oversubscribed (`oversubPm >= 350`) AND memory headroom is healthy.
bool HelixPolicy_ShouldDeferBackgroundOverhead(uint32_t cfsThrottlePermille,
                                               uint32_t oversubPenaltyPermille,
                                               uint32_t freeHostMemPermille,
                                               uint32_t memoryPressureFloorPm);

// Bidirectional live container CPU-budget hysteresis (Regime 5, K8s In-Place
// Pod Resize):
// - Downward changes apply immediately (0-sample latency) and clear streak.
// - Upward changes require `HELIX_CPU_SCALE_UP_HYSTERESIS` (2) consecutive
//   samples before raising live ceilings, filtering transient probe jitter.
// Returns `true` iff any live budget ceiling strictly increased.
#define HELIX_CPU_SCALE_UP_HYSTERESIS 2U

typedef struct HelixLiveThreadBudget {
    int resolvedNprocs;
    int normalGcThreads;
    int chasingGcThreads;
    int perfCoreCount;
} HelixLiveThreadBudget;

bool HelixPolicy_StepLiveThreadBudget(const HelixLiveThreadBudget *current,
                                      const HelixLiveThreadBudget *target,
                                      uint32_t *ioScaleUpStreak,
                                      HelixLiveThreadBudget *outNext);

bool HelixPolicy_IsAgedOrPromotingSurvivor(uint8_t regionAge,
                                           uint8_t tenuringThreshold,
                                           uint32_t edenWeightPm);

HelixAllocEscalationAction
HelixPolicy_ChooseAllocEscalation(const HelixAllocEscalationInput *in);

uint8_t HelixPolicy_ComputeNextTenuringThreshold(const HelixTenuringInput *in);

// Per-age-bucket Survivor retention guard (age 1 -> 2 and age 2+ -> 3+/Old):
// tracks decayed input/surviving bytes independently so high age-1 mortality
// cannot mask near-100% age-2+ retention, and caps tenuringThreshold to 2
// (age 2+ sticky) or 1 (age 1 -> 2 sticky) with exponential hold-and-reprobe
// backoff [8, 16, 32, 64, 128] cycles. Passed outside `HelixTenuringInput` so
// `sizeof(HelixTenuringInput)` stays ABI-identical for ctypes/CBMC mirrors.
#define HELIX_TENURING_HOLD_INIT_CYCLES 8U
#define HELIX_TENURING_HOLD_MAX_CYCLES 128U

typedef struct HelixTenuringAgeBucket {
    uint64_t inBytes;
    uint64_t survBytes;
    uint16_t holdCycles;
    uint16_t backoffCycles;
    uint32_t reserved;
} HelixTenuringAgeBucket;

typedef struct HelixTenuringAgeGuard {
    HelixTenuringAgeBucket age1;     // age 1 -> 2 (caps threshold to 1)
    HelixTenuringAgeBucket age2Plus; // age 2+ -> 3+/Old (caps threshold to 2)
    uint8_t age1CappedToOne;         // 1 when age1 guard forced threshold to 1
    uint8_t pad[7];
} HelixTenuringAgeGuard;

void HelixPolicy_TenuringAgeGuardInit(HelixTenuringAgeGuard *guard);

uint8_t HelixPolicy_ApplyTenuringAgeGuard(
    HelixTenuringAgeGuard *guard, const HelixTenuringInput *in,
    const size_t csetSurvInputAgeBytes[HELIX_MAX_PROMOTION_AGE + 1],
    uint8_t baseThreshold);

uint8_t
HelixPolicy_EffectiveYoungEagerLeafTenuring(uint8_t curTenuring,
                                            const HelixTenuringAgeGuard *guard);

// Conservatively cycle-pinned Young/Survivor regions pinned by dormant
// suspended coroutine stacks force full-stack STW re-scans until tenured to
// OLD; cap only suspended-stack-pinned regions at 3 cycles (leaving 1-2 cycle
// transient pins reclaimable in Young) while preserving full dynamic
// `tenuringThreshold` for live OS-thread stack pins so streaming buffers do not
// prematurely promote into OLD.
#define HELIX_PINNED_YOUNG_MAX_PROMOTION_AGE 3U

uint8_t HelixPolicy_ComputePinnedYoungPromoAge(uint8_t tenuringThreshold,
                                               uint8_t maxPromotionAge,
                                               bool hasSuspendedStackPin);

bool HelixPolicy_WillPinnedRegionTenureThisStw(bool oldActive, uint8_t curAge,
                                               uint8_t pinnedPromoAge,
                                               uint32_t permanentPinCount,
                                               bool isRawPtrRegion);

// Bounded final-probe tenuring decision at Finish-Young STW for a probed
// `HELIX_CSET_YOUNG_PINNED` `YOUNG_LEAF` region (`!vtPinned`). Init-Young STW
// always probes unblocked `YOUNG_LEAF` regions even at `curAge >= effPromoAge`
// so regions freed when a pinned parent region tenures to OLD are reclaimed on
// the very next cycle instead of tenuring dead into `permPinOld`. At
// Finish-Young STW, tenure strictly when `!oldActive` and either:
//  - `!conservativeKeep`: a permanently-pinned object was freshly proved live
//    (`livePinCount > 0`) at `curAge >= effPromoAge`; or
//  - `conservativeKeep`: a racing transient pin or evac abort prevented pruning
//    at `curAge >= effPromoAge + 1` (strictly bounded residency, zero leaks).
bool HelixPolicy_ShouldTenureProbedYoungLeafAtFinish(bool oldActive,
                                                     uint8_t curAge,
                                                     uint8_t effPromoAge,
                                                     uint32_t livePinCount,
                                                     bool conservativeKeep);

size_t HelixPolicy_ComputeStwRootWorkUnits(
    size_t actualStackBytes, size_t customBytes, size_t specialCount,
    size_t prevScanBytes, size_t prevSpecialCount, size_t maxStealable,
    bool scanSpecials, size_t wakeupBytes, size_t specialEstBytes);

// Discount O(1) cache-skipped and resumed virtual-thread specials when sizing
// Init-Young / Init-Group-g STW root-scan parallelism and chasing-thread burst,
// preventing multi-thread futex join tails when 95%+ of specials only touch
// a single metadata cache line (`~64B` vs `4 KiB` full stack scan).
size_t HelixPolicy_ComputeEffectiveStwSpecialCount(size_t specialCount,
                                                   uint64_t prevSkipped,
                                                   uint64_t prevResumed,
                                                   bool canSkipCache);

// Parallel STW Window-B / Final-Mark / Finish-Group drain & root-burst
// policies (1:1 mirrored in `HelixWorkSpan.lean` and CBMC):
// - Return `0` when all STW drain queues are empty (skip drain completely).
// - Return `1` for tiny micro-backlogs (`<= 1` chunk below item floor) to
//   avoid condvar wakeup latency on sub-50us quiet STW pauses.
// - Scale `>= 4..HELIX_MAX_GC_THREADS` on substantial Window-B / SATB / LVB
//   backlogs (eliminating single-thread serial cliffs under high concurrency).
size_t HelixPolicy_ComputeStwYoungDrainUnits(size_t chunkCount,
                                             bool hasAtLeast32Items,
                                             size_t arraySlices,
                                             bool hasDequeWork);

size_t HelixPolicy_ComputeStwMarkWorkUnits(size_t queueChunks,
                                           bool hasAtLeast32Items,
                                           size_t spanUnits,
                                           size_t arraySlices);

size_t HelixPolicy_ComputeStwOldLvbDrainUnits(size_t chunkCount,
                                              bool hasAtLeast64Items);

bool HelixPolicy_ShouldBurstStwRoots(bool explicitBurst, bool scanSpecials,
                                     size_t effSpecialCount,
                                     size_t mutatorCount,
                                     size_t actualStackBytes,
                                     size_t customBytes, size_t workUnits);

// Single-bit 64-entry multiplicative hash filter for active pool region IDs
// (zero false negatives when filtering batch STW pool clears).
static inline uint64_t HelixPolicy_RegionIdFilterBit(uint32_t regionId) {
    uint32_t hashed = (uint32_t)(regionId * 2654435761U);
    return 1ULL << (hashed >> 26);
}

// Roofline-calibrated STW worker-unit count for the Final-Mark region pass
// (`HELIX_TASK_STW_FINAL_MARK_REGIONS`):
// - Unpinned regions touch only one 64-byte `HelixRegion` descriptor (weight
//   1).
// - Permanently pinned regions additionally walk `pinBitmap` + `liveBitmap`
//   (+16 incremental weight via `clampedPinned << 4`, clamped to `committed`).
// - Stays single-threaded inline below 4096 weighted units (~15-35 us, far
//   cheaper than waking sleeping OS workers via condvar — avoiding false
//   4-worker wakeups when a few runtime objects pin 1-2 regions), then scales
//   at 2048 weighted units/worker.
uint32_t HelixPolicy_ComputeFinalMarkRegionUnits(uint32_t committed,
                                                 uint32_t pinnedRegions);

// Legacy boolean-parameter wrapper delegating to
// `HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli` (preserved for unit/CBMC
// compatibility; production callers MUST pass continuous `effectiveCpuMilli`).
uint64_t HelixPolicy_ComputeTtspWaitTimeoutNs(uint32_t targetYields,
                                              bool lowCore);

// Initializes a HelixWindowClimber to neutral offset 0 and initial step size.
// Safe no-op when `c == NULL`.
void HelixPolicy_ClimberInit(HelixWindowClimber *c);

// Observes one Young GC cycle's metrics in permille (any input > 1000 is
// clamped to 1000) and returns the updated bounded offset in
// `[-HELIX_CLIMBER_MAX_OFFSET_PERMILLE, +HELIX_CLIMBER_MAX_OFFSET_PERMILLE]`.
// Returns 0 safely when `c == NULL`; zero-initialized or out-of-range struct
// fields are defensively clamped prior to state transition.
int32_t HelixPolicy_ClimberObserve(HelixWindowClimber *c,
                                   uint32_t survivalPermille,
                                   uint32_t promotionPermille,
                                   uint32_t pauseOverheadPermille);

// Applies bounded percentage adjustment (`offsetPermille` clamped to
// `[-HELIX_CLIMBER_MAX_OFFSET_PERMILLE, +HELIX_CLIMBER_MAX_OFFSET_PERMILLE]`)
// using overflow-safe uint64 arithmetic with half-up rounding, then clamps to
// `[minYoungRegions, maxYoungRegions]`. If `minYoungRegions > maxYoungRegions`,
// the hard upper ceiling `maxYoungRegions` takes precedence so the returned
// target never exceeds `maxYoungRegions`.
uint32_t HelixPolicy_ApplyClimberYoungTarget(uint32_t baseTargetRegions,
                                             uint32_t minYoungRegions,
                                             uint32_t maxYoungRegions,
                                             int32_t offsetPermille);

// =============================================================================
// Clean-Room Multi-Socket NUMA Block-Cyclic Geometry & Socket-Stripe Partition
// =============================================================================
#define HELIX_NUMA_MAX_NODES 16U
#ifndef HELIX_NUMA_MAX_DOMAINS
#define HELIX_NUMA_MAX_DOMAINS 16U
#define HELIX_NUMA_DOMAIN_MASK (HELIX_NUMA_MAX_DOMAINS - 1U)
#endif
#define HELIX_NUMA_MAX_CPUS 512U
#define HELIX_NUMA_MIN_BLOCK_SHIFT 2U
#define HELIX_NUMA_MAX_BLOCK_SHIFT 6U
#define HELIX_NUMA_MAX_VMA_BLOCK_SHIFT 16U
#define HELIX_NUMA_MAX_VMA_BLOCKS 4096U
#define HELIX_NUMA_TARGET_BLOCK_BYTES ((size_t)16U << 20)

uint32_t HelixPolicy_ChooseNumaBlockShift(size_t regionSize);

uint32_t HelixPolicy_ChooseNumaBlockShiftForHeap(size_t regionSize,
                                                 uint32_t maxRegions);

uint8_t HelixPolicy_EncodeNumaDomain(uint32_t node, uint32_t subGroup,
                                     uint32_t nodeCount);

uint32_t HelixPolicy_NumaSlotForRegion(uint32_t regionId, uint32_t blockShift,
                                       uint32_t nodeCount);

void HelixPolicy_BuildNumaWordMasks(
    uint32_t nodeCount, uint32_t blockShift,
    uint64_t outMasks[HELIX_NUMA_MAX_NODES][HELIX_NUMA_MAX_NODES]);

uint32_t HelixPolicy_NumaSlotForStripe(uint32_t stripeIdx, uint32_t stripeCount,
                                       uint32_t nodeCount);

uint32_t HelixPolicy_SelectNumaStripe(int numaSlot, uint32_t localCpuRank,
                                      uint32_t probe, uint32_t stripeCount,
                                      uint32_t nodeCount);

uint32_t HelixPolicy_MinimumActiveStripes(uint32_t maxAllowed,
                                          uint32_t nodeCount);

uint32_t HelixPolicy_ParseLinuxRangeList(const char *raw, uint32_t maxValExcl,
                                         uint16_t *outIds, uint32_t outCap);

// Assign contiguous cache-domain slots `[0..domainCount)` for CPUs sharing an
// L3/LLC (`shared_cpu_list` canonical representative IDs) on single-NUMA
// multi-CCD / multi-cluster hosts. Returns 1 and resets `outCpuToSlot` to -1
// when fewer than 2 distinct allowed LLC domains exist; otherwise returns the
// distinct domain count in `[2..maxDomains]`. Pure helper (zero syscalls/heap).
uint32_t HelixPolicy_AssignLlcDomains(const uint16_t *cpuLlcRepIds,
                                      const uint8_t *cpuAllowedMask,
                                      uint32_t cpuCount, uint32_t maxDomains,
                                      int8_t *outCpuToSlot,
                                      uint8_t *outCpuLocalRank);

// Build-time (`SCALANATIVE_GC_CONFIG_NUMA_MODE`) and runtime (`GC_HELIX_NUMA`)
// configuration modes. Encoded integers 0..3 match `GarbageCollectorConfig`.
typedef enum HelixNumaConfigMode {
    HELIX_NUMA_CONFIG_AUTO = 0,
    HELIX_NUMA_CONFIG_PREFERRED = 1,
    HELIX_NUMA_CONFIG_INTERLEAVE = 2,
    HELIX_NUMA_CONFIG_OFF = 3
} HelixNumaConfigMode;

typedef struct HelixNumaResolvedConfig {
    uint8_t mode;
    uint8_t maxNodesCap;
    uint8_t simNodes;
    uint8_t envValid;
} HelixNumaResolvedConfig;

HelixNumaResolvedConfig HelixPolicy_ResolveNumaConfig(const char *envVal,
                                                      int compileDefault);

bool HelixPolicy_ShouldIncludeNumaNode(uint8_t resolvedMode,
                                       bool anySysfsCpulist,
                                       uint32_t nodeTotalCpus,
                                       uint32_t usableAffinityCpus,
                                       bool hasAffinity);

// =============================================================================
// Elastic Square-Wave Pacing, MemBalancer PI & Redline Backpressure Policy
// =============================================================================
// Clean-room Apache-2.0 pure policy layer combining:
//   - MMTk MemBalancer (MIT/Apache-2.0) integer square-root heap headroom law,
//   - Go GC Pacer (BSD-3-Clause) active-window burst rate & 4-cycle consMark
//     rolling maximum,
//   - .NET DATAS (MIT) stall-inclusive TCP feedback with conditional-clamping
//     anti-windup PI,
//   - Three-zone elastic backpressure (GREEN / YELLOW / REDLINE) with Redline
//     1000-permille worst-case Young CSet cap, global reclaimProgressEpoch
//     forward-progress escalation gate, and 2-cycle clean scar healing.

#define HELIX_PULSE_DEFAULT_HOLD_TICKS 3U
#define HELIX_ELASTIC_PI_INTEGRAL_MIN_PM (-250)
#define HELIX_ELASTIC_PI_INTEGRAL_MAX_PM 500
#define HELIX_ELASTIC_MIN_BURST_WINDOW_NS 100000ULL

typedef enum HelixPressureZone {
    HELIX_PRESSURE_GREEN = 0,
    HELIX_PRESSURE_YELLOW = 1,
    HELIX_PRESSURE_REDLINE = 2
} HelixPressureZone;

typedef struct HelixPulseEnvelope {
    uint64_t envRateBps;
    uint32_t holdTicks;
    uint32_t reserved0;
} HelixPulseEnvelope;

_Static_assert(sizeof(HelixPulseEnvelope) == 16U,
               "HelixPulseEnvelope ABI size drift");

uint64_t HelixPolicy_Isqrt64(uint64_t n);

uint64_t HelixPolicy_ActiveBurstElapsedNs(uint64_t nowNs, uint64_t lastGcEndNs,
                                          uint64_t burstStartNs,
                                          uint64_t minWindowNs);

void HelixPolicy_UpdatePulseEnvelope(HelixPulseEnvelope *env,
                                     uint64_t instRateBps,
                                     uint32_t holdWindowTicks,
                                     uint32_t freeHostMemPermille,
                                     uint32_t muzzyBypassFloorPm);

uint32_t HelixPolicy_RollingMax4U32(uint32_t s0, uint32_t s1, uint32_t s2,
                                    uint32_t s3);

uint32_t HelixPolicy_ComputeMemBalancerBaseRegions(
    uint32_t liveOldR, uint64_t envPromoBps, uint64_t oldScanRateBps,
    uint32_t targetCpuPermille, uint32_t reserveR, uint32_t nurseryR);

uint32_t HelixPolicy_StepElasticSoftMaxPi(
    int32_t *ioIntegralPermille, uint32_t baseRegions, uint32_t minRegions,
    uint32_t ceilingRegions, uint32_t tcpPermille, uint32_t targetPermille);

HelixPressureZone HelixPolicy_ClassifyPressureZone(uint32_t freeR,
                                                   uint32_t reserveR,
                                                   uint32_t runwayR,
                                                   uint32_t growableR);

uint32_t HelixPolicy_ComputeMemoryPressurePermille(uint32_t committedR,
                                                   uint32_t maxEffectiveR,
                                                   uint32_t freeR,
                                                   uint32_t reserveR);

uint32_t HelixPolicy_ComputeElasticYoungCSetCap(HelixPressureZone zone,
                                                uint32_t freeR,
                                                uint32_t reserveR,
                                                uint32_t estSurvPermille);

HelixAllocEscalationAction
HelixPolicy_ChooseElasticAllocEscalation(const HelixAllocEscalationInput *in,
                                         uint64_t entryReclaimEpoch,
                                         uint64_t curReclaimEpoch);

void HelixPolicy_UpdateYoungSurvivalMetricsElastic(
    uint64_t prevYoungCount, uint64_t prevEwma, uint64_t prevPeak,
    uint32_t *ioCleanLowStreak, uint32_t stalledMutators, uint32_t csetCount,
    size_t regionSize, uint64_t copiedBytes, uint32_t emergencyPinnedYoung,
    uint64_t emergencyPinnedUsedBytes, uint32_t *outInstPermille,
    uint64_t *outNextEwma, uint64_t *outNextPeak);

uint64_t HelixPolicy_ComputeStallInclusiveTcpWorkNs(uint64_t deltaGcCpuNs,
                                                    uint64_t deltaStallNs,
                                                    size_t activeMutators,
                                                    uint32_t effectiveCpuMilli);

uint32_t HelixPolicy_ComputeRedlinePaceSlices(size_t allocBytes, uint32_t freeR,
                                              uint32_t reserveR,
                                              uint32_t consMarkPermille);

#define HELIX_PROACTIVE_YOUNG_GROW_FLOOR_BYTES ((uint64_t)256ULL << 20)
#define HELIX_PROACTIVE_YOUNG_GROW_MIN_REGIONS 4U
#define HELIX_PROACTIVE_YOUNG_GROW_MAX_REGIONS 1024U

uint32_t HelixPolicy_ComputeProactiveYoungGrowStep(uint32_t committed,
                                                   uint32_t nextSoftMax,
                                                   size_t regionSize);

bool HelixPolicy_ShouldReanchorAfterOldRelief(
    uint32_t committed, uint32_t reclaimedRegions, uint32_t liveOldRegions,
    uint32_t freePost, uint32_t reserveR, uint32_t oldTriggerRatioPermille,
    uint32_t activeStalls);

bool HelixPolicy_ShouldProactiveYoungGrow(
    uint32_t curSoftMax, uint32_t nextSoftMax, uint32_t committed,
    uint32_t effCeiling, uint32_t instIntensityPermille,
    uint32_t targetIntensityPermille, bool updatedMetrics, bool meaningfulUtil,
    bool startupBurstActive, bool hadAllocStall);

uint32_t HelixPolicy_ComputeProgressBudget(uint32_t activeStripes,
                                           uint32_t effectiveProcs);

#define HELIX_CLOCK_ALIGN_MIN_SHIFT 20U
#define HELIX_CLOCK_ALIGN_PERF_SHIFT 26U
#define HELIX_CLOCK_ALIGN_ECO_SHIFT 28U
#define HELIX_CLOCK_ALIGN_MAX_SHIFT 30U
#define HELIX_CLOCK_ALIGN_MIN_WAIT_NS 10000000ULL

uint32_t HelixPolicy_ComputeEffectiveOldLivePermille(
    uint32_t baseLivePm, uint32_t freeRegions, uint32_t reserveRegions,
    uint32_t growableRegions, uint32_t lowGainStreak,
    bool basePlanYieldsUnder2Regions);

bool HelixPolicy_ShouldSkipZeroGainOldPlan(
    uint32_t freeRegions, uint32_t reserveRegions, uint32_t growableRegions,
    uint32_t lowGainStreak, uint64_t planDeadBytes, size_t regionSize);

uint64_t HelixPolicy_AlignMonotonicDeadlineNs(uint64_t nowNs, uint64_t waitNs,
                                              uint32_t alignShift);

#ifndef HELIX_POLICY_NO_GROUPING
// Flat C ABI wrappers directly invoking production `HelixGrouping.c` so Python
// `ctypes` tests execute the exact compiled grouping implementation.
size_t HelixPolicy_EstimateGroupingFreeSpace(size_t regionSize,
                                             uint32_t freeRegionCount,
                                             double promotionRateBytesPerSec,
                                             double estimatedGcTimeSec,
                                             double youngRatio);

uint32_t HelixPolicy_ConstructGroupsFlat(
    uint32_t totalCommittedRegions, size_t regionSize, uint32_t freeRegionCount,
    double promotionRateBytesPerSec, double estimatedGcTimeSec,
    double liveThreshold, double youngRatio, uint32_t maxGroups,
    const uint32_t *oldRegionIds, const size_t *oldLiveBytes,
    const uint8_t *oldPinned, uint32_t oldCount, uint32_t *outGroupOffsets,
    uint32_t outOffsetsCap, uint32_t *outGroupRegionIds, uint32_t outIdsCap,
    size_t *outEstimatedFreeBytes, uint32_t *outTotalSelected);
#endif

#endif // HELIX_POLICY_H

#ifndef HELIX_FRAME_PACING_H
#define HELIX_FRAME_PACING_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// =============================================================================
// Helix GC Real-Time Game-Engine & UI Frame-Loop Pacing Module
//
// Isolates frame-boundary VSync-slack hints (`scalanative_GC_frame_hint`),
// latency-bounded nursery soft caps, bounded dynamic tenuring caps, and
// single-core Playdate/MCU EWMA-gated VSync collection from core collector
// algorithms. All pure decision functions are zero-drift CBMC-verifiable.
// =============================================================================

struct HelixHeap;

// Smooth 2-second hysteresis window while an active game/UI frame loop calls
// `scalanative_GC_frame_hint` (bridges brief menu/load pauses without dropping
// frame-loop pacing, then reverts cleanly to throughput defaults once frames
// stop).
#define HELIX_FRAME_LOOP_HYSTERESIS_NS 2000000000ULL
#define HELIX_FRAME_HINT_MAX_BUDGET_US 25000ULL
#define HELIX_FRAME_HINT_MAX_ASSIST_US 2500ULL

typedef struct HelixFrameHintInput {
    uint64_t rawBudgetUs;
    bool youngActive;
    bool oldActive;
    bool youngBlocked;
    bool hasUsableRecycledGaps;
    bool isSingleCore;
    bool hasBgCoordinator;
    uint32_t committed;
    uint32_t youngR;
    uint32_t pinnedYoungR;
    uint32_t oldAndHumongousR;
    uint32_t freeR;
    uint32_t reserveR;
    uint32_t frameMaxYoungR;
    uint32_t explicitMaxYoungR; // 0 if unset
    uint32_t effectiveOldTriggerR;
    uint64_t estimatedYoungGcNs;
} HelixFrameHintInput;

typedef struct HelixFrameHintPlan {
    uint64_t effBudgetUs;
    bool shouldAssist;
    uint64_t assistBudgetUs;
    bool shouldRunSyncYoung;
    bool shouldRequestAsyncYoung;
    bool shouldRequestAsyncOld;
} HelixFrameHintPlan;

// Pure latency-bounded nursery soft cap (in regions) used strictly while an
// active real-time frame loop is signalling `scalanative_GC_frame_hint`.
uint32_t HelixFramePacing_ComputeMaxYoungRegions(size_t heapMaxBytes,
                                                 uint32_t committed,
                                                 size_t regionSize,
                                                 uint32_t regionShift);

// Pure dynamic tenuring cap during active frame loops (keeps persistent game
// entities/levels promoting cleanly instead of re-copying 8x across 120 FPS
// frames).
uint8_t HelixFramePacing_CapPromotionAge(uint8_t baseMaxAge,
                                         bool frameLoopActive);

// Pure dynamic P-core reservation during active desktop/console game loops:
// leaves >= 1 Performance core free for the main 60/120 FPS render/audio
// thread during non-chasing concurrent GC while preserving full P-core
// throughput for CLI/HTTP/gRPC servers when no frame loop is active.
int HelixFramePacing_ApplyRenderCoreReservation(int desiredThreads,
                                                int perfCoreCount,
                                                bool frameLoopActive,
                                                bool isChasing,
                                                bool hasExplicitThreadOverride);

// Pure VSync-slack hint action planner (unit-tested and CBMC-verified across
// single-core Playdate/MCU and multi-core 60/120 FPS profiles).
HelixFrameHintPlan
HelixFramePacing_PlanHintAction(const HelixFrameHintInput *in);

// Runtime frame-loop hysteresis and VSync-slack hint entrypoint.
void HelixFramePacing_NoteActivity(struct HelixHeap *heap, uint64_t nowNs);
bool HelixFramePacing_IsActive(const struct HelixHeap *heap, uint64_t nowNs);
// Zero-clock-read fast-path check: returns `false` in one relaxed atomic load
// whenever no frame hint has been issued (0 vDSO/syscall tax on CLI/servers).
bool HelixFramePacing_IsActiveNow(const struct HelixHeap *heap);
void HelixFramePacing_OnFrameHint(struct HelixHeap *heap, uint64_t rawBudgetUs);

#endif // HELIX_FRAME_PACING_H

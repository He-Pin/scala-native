#ifndef HELIX_DECAY_WHEEL_H
#define HELIX_DECAY_WHEEL_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <stdbool.h>
#include <stddef.h>
#include "HelixSimd.h"
#include "HelixSwar.h"

// =============================================================================
// Helix GC Wake Pacer & Hardware-Bitmask Hierarchical Decay Wheel (Zero-Malloc)
//
// Clean-room C11 adaptation of Caffeine's `Pacer.java` and `TimerWheel.java`
// (Apache License, Version 2.0), upgraded with multi-platform 64-bit cyclic
// hardware bit-scan primitives from `HelixSimd.h` (`ror` + `ctz64`):
//   1. `HelixPacer` (`sizeof == 24`, zero locks/malloc/OS symbols): coalesces
//      bursty background idle-decay wakeups within a configurable tolerance
//      window (1.07 s in `PowerMode.eco`, 268 ms in `PowerMode.performance`),
//      eliminating redundant `oldBgWakeCond` wakeups on mobile batteries while
//      keeping urgent Old GC / shutdown / periodic wakeups instantaneous.
//   2. `HelixDecayWheel` (3-level power-of-2 wheel: 64 x 268 ms = 17.2 s,
//      64 x 17.2 s = 18.3 min, 1 overflow bucket; caller-supplied node array,
//      zero `malloc` inside this header, zero `HelixRegion` ABI change):
//      - O(1) `Schedule` / `Deschedule` (idempotent on already-scheduled IDs);
//      - O(1) hardware-bitmask `NextExpirationDelayNs` with Caffeine cross-
//        level `peekAhead` (2 instructions per level, 0 empty-bucket scans);
//      - O(expired) `Advance` with `HelixSimd_CyclicRangeMask64` skipping all
//        empty buckets and Caffeine partial-batch backlog rewind when
//        `maxBatch` is reached.
//   3. Threading contract:
//      - `HelixPacer`: owned/protected strictly by `heap->bgLock`.
//      - `HelixDecayWheel`: owned/protected strictly by `heap->regionLock`.
// =============================================================================

// Default Caffeine power-of-2 tolerance windows (zero division):
//   - Eco mode:         2^30 ns (~1.0737 s), matching Caffeine
//   `Pacer.TOLERANCE`
//   - Performance mode: 2^28 ns (~268.4 ms), coalescing rapid Young bursts
#define HELIX_PACER_ECO_TOLERANCE_NS (1ULL << 30)
#define HELIX_PACER_PERF_TOLERANCE_NS (1ULL << 28)

typedef struct HelixPacer {
    uint64_t toleranceNs;
    uint64_t nextFireNs; // 0ULL == unscheduled sentinel (live fires >= 1ULL)
    uint64_t coalescedSkips;
} HelixPacer;

_Static_assert(sizeof(HelixPacer) == 24U, "HelixPacer must remain compact 24B");

static inline void HelixPacer_Init(HelixPacer *p, uint64_t toleranceNs) {
    if (p == NULL) {
        return;
    }
    p->toleranceNs =
        toleranceNs > 0ULL ? toleranceNs : HELIX_PACER_ECO_TOLERANCE_NS;
    p->nextFireNs = 0ULL;
    p->coalescedSkips = 0ULL;
}

static inline void HelixPacer_Cancel(HelixPacer *p) {
    if (p == NULL) {
        return;
    }
    p->nextFireNs = 0ULL;
}

static inline bool HelixPacer_IsScheduled(const HelixPacer *p, uint64_t nowNs) {
    return p != NULL && p->nextFireNs != 0ULL && p->nextFireNs > nowNs;
}

// Decide whether to signal/reschedule an idle maintenance wake at `nowNs +
// delayNs` (overflow-safe) under tolerance `toleranceNs` (if 0, uses
// `p->toleranceNs`). Returns false (skipping a redundant wake and incrementing
// `coalescedSkips`) whenever an already-scheduled future fire is sooner OR at
// most `tol` later than `scheduleAt` (Caffeine `Pacer.maySkip`). Otherwise
// updates `nextFireNs` (clamping short delays to `tol` and avoiding the 0ULL
// unscheduled sentinel via `1ULL`) and returns true.
static inline bool HelixPacer_ShouldSignal(HelixPacer *p, uint64_t nowNs,
                                           uint64_t delayNs,
                                           uint64_t toleranceOverrideNs,
                                           uint64_t *outActualDelayNs) {
    if (p == NULL) {
        if (outActualDelayNs != NULL) {
            *outActualDelayNs = delayNs;
        }
        return true;
    }
    uint64_t tol =
        toleranceOverrideNs > 0ULL ? toleranceOverrideNs : p->toleranceNs;
    if (tol == 0ULL) {
        tol = HELIX_PACER_ECO_TOLERANCE_NS;
    }
    uint64_t scheduleAt =
        (delayNs > UINT64_MAX - nowNs) ? UINT64_MAX : (nowNs + delayNs);

    if (p->nextFireNs != 0ULL && p->nextFireNs > nowNs) {
        // Unsigned-safe Caffeine `maySkip`: skip if existing fire is sooner
        // (`scheduleAt >= nextFireNs`) or within `tol` after `scheduleAt`.
        if (scheduleAt >= p->nextFireNs ||
            (p->nextFireNs - scheduleAt) <= tol) {
            p->coalescedSkips++;
            if (outActualDelayNs != NULL) {
                *outActualDelayNs = p->nextFireNs - nowNs;
            }
            return false;
        }
    }

    uint64_t actualDelay = (delayNs <= tol) ? tol : delayNs;
    uint64_t fireAt =
        (actualDelay > UINT64_MAX - nowNs) ? UINT64_MAX : (nowNs + actualDelay);
    if (fireAt == 0ULL) {
        fireAt = 1ULL;
    }
    p->nextFireNs = fireAt;
    if (outActualDelayNs != NULL) {
        *outActualDelayNs = actualDelay;
    }
    return true;
}

// =============================================================================
// Hierarchical 3-Level Hardware-Bitmask Decay Timing Wheel
// =============================================================================
// Level 0: 64 buckets x 2^28 ns (~268.4 ms) -> 2^34 ns (~17.18 s)
// Level 1: 64 buckets x 2^34 ns (~17.18 s)  -> 2^40 ns (~18.33 min)
// Level 2:  1 bucket  x 2^40 ns (overflow)
#define HELIX_DECAY_WHEEL_LEVELS 3U
#define HELIX_DECAY_WHEEL_L0_BUCKETS 64U
#define HELIX_DECAY_WHEEL_L1_BUCKETS 64U
#define HELIX_DECAY_WHEEL_L2_BUCKETS 1U
#define HELIX_DECAY_WHEEL_TOTAL_BUCKETS                                        \
    (HELIX_DECAY_WHEEL_L0_BUCKETS + HELIX_DECAY_WHEEL_L1_BUCKETS +             \
     HELIX_DECAY_WHEEL_L2_BUCKETS)

#define HELIX_DECAY_WHEEL_SHIFT0 28U
#define HELIX_DECAY_WHEEL_SHIFT1 34U
#define HELIX_DECAY_WHEEL_SHIFT2 40U
#define HELIX_DECAY_WHEEL_SPAN0_NS (1ULL << HELIX_DECAY_WHEEL_SHIFT0)
#define HELIX_DECAY_WHEEL_SPAN1_NS (1ULL << HELIX_DECAY_WHEEL_SHIFT1)
#define HELIX_DECAY_WHEEL_SPAN2_NS (1ULL << HELIX_DECAY_WHEEL_SHIFT2)

#define HELIX_DECAY_BUCKET_NONE ((uint16_t)0xFFFFU)
#define HELIX_DECAY_NODE_NONE UINT32_MAX
#define HELIX_DECAY_NODE_FLAG_HOT_PROTECTED ((uint8_t)1U)

typedef struct HelixDecayNode {
    uint64_t expireNs;
    uint32_t prev;
    uint32_t next;
    uint16_t bucket;
    uint8_t flags;
    uint8_t pad;
} HelixDecayNode;

_Static_assert(sizeof(HelixDecayNode) <= 24U,
               "HelixDecayNode must stay compact <= 24B");

typedef struct HelixDecayWheel {
    uint64_t currentNs;
    uint64_t occupiedMask[HELIX_DECAY_WHEEL_LEVELS];
    uint32_t heads[HELIX_DECAY_WHEEL_TOTAL_BUCKETS];
    uint32_t tails[HELIX_DECAY_WHEEL_TOTAL_BUCKETS];
    HelixDecayNode *nodes;
    uint32_t capacity;
    uint32_t scheduledCount;
    uint32_t hotProtectedCount;
    uint8_t advancing;
    uint8_t pad[3];
} HelixDecayWheel;

static inline uint32_t helixDecayWheelShift(uint32_t lvl) {
    return (lvl == 0U) ? HELIX_DECAY_WHEEL_SHIFT0
                       : ((lvl == 1U) ? HELIX_DECAY_WHEEL_SHIFT1
                                      : HELIX_DECAY_WHEEL_SHIFT2);
}

static inline uint32_t helixDecayWheelBucketCount(uint32_t lvl) {
    return (lvl == 0U) ? HELIX_DECAY_WHEEL_L0_BUCKETS
                       : ((lvl == 1U) ? HELIX_DECAY_WHEEL_L1_BUCKETS
                                      : HELIX_DECAY_WHEEL_L2_BUCKETS);
}

static inline uint32_t helixDecayWheelBucketBase(uint32_t lvl) {
    return (lvl == 0U) ? 0U
                       : ((lvl == 1U) ? HELIX_DECAY_WHEEL_L0_BUCKETS
                                      : (HELIX_DECAY_WHEEL_L0_BUCKETS +
                                         HELIX_DECAY_WHEEL_L1_BUCKETS));
}

static inline void helixDecayWheelSetBit(HelixDecayWheel *w, uint32_t b) {
    if (b < HELIX_DECAY_WHEEL_L0_BUCKETS) {
        w->occupiedMask[0] |= (1ULL << b);
    } else if (b <
               HELIX_DECAY_WHEEL_L0_BUCKETS + HELIX_DECAY_WHEEL_L1_BUCKETS) {
        w->occupiedMask[1] |= (1ULL << (b - HELIX_DECAY_WHEEL_L0_BUCKETS));
    } else {
        w->occupiedMask[2] |= 1ULL;
    }
}

static inline void helixDecayWheelClearBit(HelixDecayWheel *w, uint32_t b) {
    if (b < HELIX_DECAY_WHEEL_L0_BUCKETS) {
        w->occupiedMask[0] &= ~(1ULL << b);
    } else if (b <
               HELIX_DECAY_WHEEL_L0_BUCKETS + HELIX_DECAY_WHEEL_L1_BUCKETS) {
        w->occupiedMask[1] &= ~(1ULL << (b - HELIX_DECAY_WHEEL_L0_BUCKETS));
    } else {
        w->occupiedMask[2] &= ~1ULL;
    }
}

static inline void HelixDecayWheel_Init(HelixDecayWheel *w,
                                        HelixDecayNode *nodes,
                                        uint32_t capacity, uint64_t nowNs) {
    if (w == NULL) {
        return;
    }
    w->currentNs = nowNs;
    for (uint32_t l = 0U; l < HELIX_DECAY_WHEEL_LEVELS; l++) {
        w->occupiedMask[l] = 0ULL;
    }
    for (uint32_t b = 0U; b < HELIX_DECAY_WHEEL_TOTAL_BUCKETS; b++) {
        w->heads[b] = HELIX_DECAY_NODE_NONE;
        w->tails[b] = HELIX_DECAY_NODE_NONE;
    }
    w->nodes = nodes;
    w->capacity = (nodes != NULL) ? capacity : 0U;
    w->scheduledCount = 0U;
    w->hotProtectedCount = 0U;
    w->advancing = 0U;
    w->pad[0] = 0U;
    w->pad[1] = 0U;
    w->pad[2] = 0U;
    if (nodes != NULL) {
        for (uint32_t i = 0U; i < capacity; i++) {
            nodes[i].expireNs = 0ULL;
            nodes[i].prev = HELIX_DECAY_NODE_NONE;
            nodes[i].next = HELIX_DECAY_NODE_NONE;
            nodes[i].bucket = HELIX_DECAY_BUCKET_NONE;
            nodes[i].flags = 0U;
            nodes[i].pad = 0U;
        }
    }
}

static inline void HelixDecayWheel_Reset(HelixDecayWheel *w, uint64_t nowNs) {
    if (w == NULL) {
        return;
    }
    HelixDecayWheel_Init(w, w->nodes, w->capacity, nowNs);
}

static inline uint32_t helixDecayWheelFindBucket(const HelixDecayWheel *w,
                                                 uint64_t expireNs) {
    uint64_t t = expireNs;
    uint64_t duration = (t > w->currentNs) ? (t - w->currentNs) : 0ULL;
    if (duration == 0ULL) {
        t = w->currentNs;
    }
    if (duration < HELIX_DECAY_WHEEL_SPAN1_NS) {
        uint32_t slot = (uint32_t)((t >> HELIX_DECAY_WHEEL_SHIFT0) &
                                   (HELIX_DECAY_WHEEL_L0_BUCKETS - 1U));
        return slot;
    }
    if (duration < HELIX_DECAY_WHEEL_SPAN2_NS) {
        uint32_t slot = (uint32_t)((t >> HELIX_DECAY_WHEEL_SHIFT1) &
                                   (HELIX_DECAY_WHEEL_L1_BUCKETS - 1U));
        return HELIX_DECAY_WHEEL_L0_BUCKETS + slot;
    }
    return HELIX_DECAY_WHEEL_L0_BUCKETS + HELIX_DECAY_WHEEL_L1_BUCKETS;
}

static inline void helixDecayWheelLinkTail(HelixDecayWheel *w, uint32_t b,
                                           uint32_t id, uint64_t expireNs,
                                           bool hotProtected) {
    HelixDecayNode *node = &w->nodes[id];
    uint32_t oldTail = w->tails[b];
    node->expireNs = expireNs;
    node->prev = oldTail;
    node->next = HELIX_DECAY_NODE_NONE;
    node->bucket = (uint16_t)b;
    node->flags = hotProtected ? HELIX_DECAY_NODE_FLAG_HOT_PROTECTED : 0U;
    if (oldTail != HELIX_DECAY_NODE_NONE) {
        w->nodes[oldTail].next = id;
    } else {
        w->heads[b] = id;
        helixDecayWheelSetBit(w, b);
    }
    w->tails[b] = id;
    w->scheduledCount++;
    if (hotProtected) {
        w->hotProtectedCount++;
    }
}

static inline void HelixDecayWheel_Deschedule(HelixDecayWheel *w, uint32_t id) {
    if (w == NULL || w->nodes == NULL || id >= w->capacity) {
        return;
    }
    HelixDecayNode *node = &w->nodes[id];
    uint16_t b = node->bucket;
    if (b == HELIX_DECAY_BUCKET_NONE || b >= HELIX_DECAY_WHEEL_TOTAL_BUCKETS) {
        return;
    }
    uint32_t prev = node->prev;
    uint32_t next = node->next;
    if (prev != HELIX_DECAY_NODE_NONE) {
        w->nodes[prev].next = next;
    } else {
        w->heads[b] = next;
    }
    if (next != HELIX_DECAY_NODE_NONE) {
        w->nodes[next].prev = prev;
    } else {
        w->tails[b] = prev;
    }
    if (w->heads[b] == HELIX_DECAY_NODE_NONE) {
        helixDecayWheelClearBit(w, (uint32_t)b);
    }
    node->prev = HELIX_DECAY_NODE_NONE;
    node->next = HELIX_DECAY_NODE_NONE;
    node->bucket = HELIX_DECAY_BUCKET_NONE;
    if ((node->flags & HELIX_DECAY_NODE_FLAG_HOT_PROTECTED) != 0U) {
        if (w->hotProtectedCount > 0U) {
            w->hotProtectedCount--;
        }
        node->flags = 0U;
    }
    if (w->scheduledCount > 0U) {
        w->scheduledCount--;
    }
}

// Idempotent O(1) schedule/reschedule of region `id` at `expireNs`.
static inline void HelixDecayWheel_Schedule(HelixDecayWheel *w, uint32_t id,
                                            uint64_t expireNs,
                                            bool hotProtected) {
    if (w == NULL || w->nodes == NULL || id >= w->capacity) {
        return;
    }
    if (w->nodes[id].bucket != HELIX_DECAY_BUCKET_NONE) {
        HelixDecayWheel_Deschedule(w, id);
    }
    uint32_t b = helixDecayWheelFindBucket(w, expireNs);
    helixDecayWheelLinkTail(w, b, id, expireNs, hotProtected);
}

static inline bool HelixDecayWheel_IsScheduled(const HelixDecayWheel *w,
                                               uint32_t id) {
    if (w == NULL || w->nodes == NULL || id >= w->capacity) {
        return false;
    }
    return w->nodes[id].bucket != HELIX_DECAY_BUCKET_NONE;
}

static inline uint64_t helixDecayWheelPeekAhead(const HelixDecayWheel *w,
                                                uint32_t lvl) {
    uint64_t occ = w->occupiedMask[lvl];
    if (occ == 0ULL) {
        return UINT64_MAX;
    }
    uint32_t shift = helixDecayWheelShift(lvl);
    uint32_t mask = helixDecayWheelBucketCount(lvl) - 1U;
    uint64_t ticks = w->currentNs >> shift;
    uint32_t curSlot = (uint32_t)(ticks & (uint64_t)mask);
    uint32_t nextSlot = (uint32_t)((ticks + 1ULL) & (uint64_t)mask);
    uint64_t probeMask = (1ULL << curSlot) | (1ULL << nextSlot);
    if ((occ & probeMask) == 0ULL) {
        return UINT64_MAX;
    }
    uint64_t span = 1ULL << shift;
    return span - (w->currentNs & (span - 1ULL));
}

// O(1) hardware-bitmask next-expiration delay query (returns `UINT64_MAX` when
// empty so background coordinators sleep with 0% CPU). Mirrors Caffeine
// `TimerWheel.getExpirationDelay` + `peekAhead` without any bucket loop.
static inline uint64_t
HelixDecayWheel_NextExpirationDelayNs(const HelixDecayWheel *w,
                                      uint64_t nowNs) {
    if (w == NULL || w->nodes == NULL || w->scheduledCount == 0U) {
        return UINT64_MAX;
    }
    for (uint32_t lvl = 0U; lvl < HELIX_DECAY_WHEEL_LEVELS; lvl++) {
        uint64_t occ = w->occupiedMask[lvl];
        if (occ == 0ULL) {
            continue;
        }
        uint32_t shift = helixDecayWheelShift(lvl);
        uint32_t mask = helixDecayWheelBucketCount(lvl) - 1U;
        uint64_t ticks = w->currentNs >> shift;
        uint32_t startSlot = (uint32_t)(ticks & (uint64_t)mask);
        int off = HelixSimd_FindNextSetCyclic64(occ, startSlot);
        if (off < 0) {
            continue;
        }
        uint64_t buckets = (off == 0) ? 1ULL : (uint64_t)off;
        uint64_t span = 1ULL << shift;
        uint64_t delay = (buckets << shift) - (w->currentNs & (span - 1ULL));
        for (uint32_t k = lvl + 1U; k < HELIX_DECAY_WHEEL_LEVELS; k++) {
            uint64_t nextDelay = helixDecayWheelPeekAhead(w, k);
            if (nextDelay < delay) {
                delay = nextDelay;
            }
        }
        uint64_t lag = (nowNs > w->currentNs) ? (nowNs - w->currentNs) : 0ULL;
        return (delay > lag) ? (delay - lag) : 0ULL;
    }
    return UINT64_MAX;
}

// Advance the wheel to `nowNs`, cascading future entries to finer levels and
// writing up to `maxBatch` expired region IDs into `outExpiredIds`. Uses
// hardware 64-bit cyclic bitmasks to skip all empty buckets and rewinds
// `w->currentNs` to `previousNs` if `maxBatch` is hit mid-advance so zero
// backlog entries are ever dropped or skipped.
static inline uint32_t HelixDecayWheel_Advance(HelixDecayWheel *w,
                                               uint64_t nowNs,
                                               uint32_t *outExpiredIds,
                                               uint32_t maxBatch) {
    if (w == NULL || w->nodes == NULL || outExpiredIds == NULL ||
        maxBatch == 0U || w->advancing != 0U) {
        return 0U;
    }
    if (nowNs <= w->currentNs || w->scheduledCount == 0U) {
        if (nowNs > w->currentNs) {
            w->currentNs = nowNs;
        }
        return 0U;
    }

    w->advancing = 1U;
    uint64_t previousNs = w->currentNs;
    w->currentNs = nowNs;
    uint32_t expiredCount = 0U;
    bool hitLimit = false;

    for (uint32_t lvl = 0U; lvl < HELIX_DECAY_WHEEL_LEVELS; lvl++) {
        uint32_t shift = helixDecayWheelShift(lvl);
        uint64_t prevTicks = previousNs >> shift;
        uint64_t curTicks = nowNs >> shift;
        if (curTicks <= prevTicks) {
            break;
        }
        uint64_t delta = curTicks - prevTicks;
        uint32_t wheelLen = helixDecayWheelBucketCount(lvl);
        uint32_t mask = wheelLen - 1U;
        uint32_t steps = (delta + 1ULL >= (uint64_t)wheelLen)
                             ? wheelLen
                             : (uint32_t)(delta + 1ULL);
        uint32_t startSlot = (uint32_t)(prevTicks & (uint64_t)mask);
        uint64_t dueMask = w->occupiedMask[lvl] &
                           HelixSimd_CyclicRangeMask64(startSlot, steps);
        uint64_t rotDue = HelixSimd_Rotr64(dueMask, startSlot);
        uint32_t baseB = helixDecayWheelBucketBase(lvl);

        while (rotDue != 0ULL) {
            uint32_t off = (uint32_t)HelixSwar_Ctz64(rotDue);
            rotDue = HelixSwar_ClearLowestBit64(rotDue);
            uint32_t slot = (startSlot + off) & mask;
            uint32_t b = baseB + slot;

            // Detach entire bucket before draining so cascaded re-insertions
            // into the same bucket (e.g. Level 2 overflow) never loop, while
            // keeping `[cur .. origTail]` intact for O(1) splice-back if
            // `maxBatch` is hit (matching Caffeine `transfer(pending, sent)`).
            uint32_t cur = w->heads[b];
            uint32_t origTail = w->tails[b];
            w->heads[b] = HELIX_DECAY_NODE_NONE;
            w->tails[b] = HELIX_DECAY_NODE_NONE;
            helixDecayWheelClearBit(w, b);

            while (cur != HELIX_DECAY_NODE_NONE) {
                HelixDecayNode *node = &w->nodes[cur];
                uint64_t expNs = node->expireNs;
                if (expNs <= nowNs && expiredCount >= maxBatch) {
                    // O(1) splice remaining linked suffix `[cur .. origTail]`
                    // back onto bucket `b` and rewind `currentNs`.
                    uint32_t curTail = w->tails[b];
                    node->prev = curTail;
                    if (curTail != HELIX_DECAY_NODE_NONE) {
                        w->nodes[curTail].next = cur;
                    } else {
                        w->heads[b] = cur;
                        helixDecayWheelSetBit(w, b);
                    }
                    w->tails[b] = origTail;
                    hitLimit = true;
                    break;
                }
                uint32_t next = node->next;
                bool wasHot =
                    (node->flags & HELIX_DECAY_NODE_FLAG_HOT_PROTECTED) != 0U;
                node->prev = HELIX_DECAY_NODE_NONE;
                node->next = HELIX_DECAY_NODE_NONE;
                node->bucket = HELIX_DECAY_BUCKET_NONE;
                node->flags = 0U;
                if (w->scheduledCount > 0U) {
                    w->scheduledCount--;
                }
                if (wasHot && w->hotProtectedCount > 0U) {
                    w->hotProtectedCount--;
                }

                if (expNs > nowNs) {
                    uint32_t dstB = helixDecayWheelFindBucket(w, expNs);
                    helixDecayWheelLinkTail(w, dstB, cur, expNs, wasHot);
                } else {
                    outExpiredIds[expiredCount++] = cur;
                }
                cur = next;
            }
            if (hitLimit) {
                break;
            }
        }
        if (hitLimit) {
            w->currentNs = previousNs;
            break;
        }
    }

    w->advancing = 0U;
    return expiredCount;
}

#endif // SCALANATIVE_GC_HELIX
#endif // HELIX_DECAY_WHEEL_H

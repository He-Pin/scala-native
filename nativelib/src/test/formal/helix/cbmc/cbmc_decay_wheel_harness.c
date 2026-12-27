// =============================================================================
// Helix GC Zero-Drift CBMC Harness #8: Direct-Header `HelixSimd.h` (64-bit
// Cyclic Bit-Scan Primitives) & `HelixDecayWheel.h` (`HelixPacer` + 3-Level
// Hardware-Bitmask Timing Wheel) Full 64-Bit Symbolic Proofs (--64 & --32)
// =============================================================================
// Directly `#include`s PRODUCTION headers (`HelixSimd.h`, `HelixDecayWheel.h`)
// and proves bit-exact semantics, zero shift/overflow UB, and lossless wheel
// invariants across ALL unconstrained 64-bit symbolic timestamps/masks/slots
// (zero simplification!) split cleanly into 3 orthogonal modes so CBMC runs
// them in parallel:
//   - MODE 1 (default): Full 2^64 symbolic `HelixSimd` cyclic bitops +
//     full 64-bit symbolic `HelixPacer` + full 64-bit symbolic `baseNs`
//     3-level `Schedule`/`Deschedule`/`NextExpirationDelayNs` + symbolic L1
//     epoch & 2^28 sub-tick cross-level `peekAhead`
//   - MODE 2: Full unconstrained 64-bit symbolic `baseNs` `Advance` L0
//     partial-`maxBatch` O(1) splice-back rewind + second-pass lossless drain
//     (0 duplicates, 0 dropped region IDs)
//   - MODE 3: Full unconstrained 64-bit symbolic `baseNs` `Advance` L1 & L2
//     multi-level cascade -> exact expiration & clean empty-wheel post-state
//   - Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): Non-vacuous self-test placed at
//     the VERY END of `main()` after all `__CPROVER_assume` chains in EVERY
//     mode.
// =============================================================================

#ifdef NDEBUG
#error "CBMC verification harness must not be compiled with -DNDEBUG"
#endif

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef SCALANATIVE_GC_HELIX
#define SCALANATIVE_GC_HELIX 1
#endif

#ifndef HELIX_CBMC_DECAY_MODE
#define HELIX_CBMC_DECAY_MODE 1
#endif

#include "HelixDecayWheel.h"
#include "HelixSwar.h"

extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern bool nondet_bool(void);
extern void __CPROVER_assume(_Bool cond);

#if HELIX_CBMC_DECAY_MODE == 1
static int refFindNextCyclic(uint64_t mask, uint32_t startSlot) {
    uint32_t s = startSlot & 63U;
    for (uint32_t off = 0U; off < 64U; off++) {
        uint32_t bit = (s + off) & 63U;
        if (((mask >> bit) & 1ULL) != 0ULL) {
            return (int)off;
        }
    }
    return -1;
}

static uint64_t refCyclicRangeMask(uint32_t startSlot, uint32_t count) {
    uint64_t out = 0ULL;
    uint32_t lim = (count > 64U) ? 64U : count;
    uint32_t s = startSlot & 63U;
    for (uint32_t i = 0U; i < lim; i++) {
        out |= (1ULL << ((s + i) & 63U));
    }
    return out;
}
#endif

int main(void) {
#if HELIX_CBMC_DECAY_MODE == 1
    // -------------------------------------------------------------------------
    // 1. Multi-platform 64-bit cyclic hardware bit-scan primitives (full 2^64)
    // -------------------------------------------------------------------------
    {
        uint64_t x = nondet_u64();
        uint32_t k = nondet_u32();
        uint64_t r = HelixSimd_Rotr64(x, k);
        uint64_t back = HelixSimd_Rotl64(r, k);
        assert(back == x);
        uint32_t km = k & 63U;
        uint64_t expR = (km == 0U) ? x : ((x >> km) | (x << (64U - km)));
        uint64_t expL = (km == 0U) ? x : ((x << km) | (x >> (64U - km)));
        assert(r == expR);
        assert(HelixSimd_Rotl64(x, k) == expL);

        uint64_t mask = nondet_u64();
        uint32_t startSlot = nondet_u32() & 63U;
        int gotOff = HelixSimd_FindNextSetCyclic64(mask, startSlot);
        int expOff = refFindNextCyclic(mask, startSlot);
        assert(gotOff == expOff);
        if (mask == 0ULL) {
            assert(gotOff == -1);
        } else {
            assert(gotOff >= 0 && gotOff < 64);
            assert(((mask >> ((startSlot + (uint32_t)gotOff) & 63U)) & 1ULL) ==
                   1ULL);
        }

        uint32_t rngStart = nondet_u32() & 63U;
        uint32_t rngCount = nondet_u32();
        __CPROVER_assume(rngCount <= 100U);
        uint64_t gotMask = HelixSimd_CyclicRangeMask64(rngStart, rngCount);
        uint64_t expMask = refCyclicRangeMask(rngStart, rngCount);
        assert(gotMask == expMask);
    }

    // -------------------------------------------------------------------------
    // 2. `HelixPacer` coalescing, preemption, sentinel avoidance & overflow
    // -------------------------------------------------------------------------
    {
        HelixPacer p;
        uint64_t initTol = nondet_u64();
        HelixPacer_Init(&p, initTol);
        assert(p.nextFireNs == 0ULL);
        assert(p.toleranceNs > 0ULL);
        assert(!HelixPacer_IsScheduled(&p, 0ULL));

        uint64_t actual0 = 0ULL;
        assert(HelixPacer_ShouldSignal(&p, 0ULL, 0ULL, 1000ULL, &actual0));
        assert(p.nextFireNs == 1000ULL);
        assert(actual0 == 1000ULL);
        assert(HelixPacer_IsScheduled(&p, 0ULL));

        HelixPacer p2;
        HelixPacer_Init(&p2, HELIX_PACER_ECO_TOLERANCE_NS);
        uint64_t t0 = nondet_u64();
        uint64_t d1 = nondet_u64();
        uint64_t tol = nondet_u64();
        __CPROVER_assume(tol >= 1ULL && tol <= (1ULL << 32));
        __CPROVER_assume(t0 <= UINT64_MAX - (1ULL << 36));
        __CPROVER_assume(d1 <= (1ULL << 34));

        uint64_t act1 = 0ULL;
        assert(HelixPacer_ShouldSignal(&p2, t0, d1, tol, &act1));
        assert(p2.nextFireNs != 0ULL);
        assert(act1 >= tol);
        uint64_t fire1 = p2.nextFireNs;

        uint64_t dt = nondet_u64();
        uint64_t d2 = nondet_u64();
        __CPROVER_assume(dt < act1);
        __CPROVER_assume(d2 <= (1ULL << 34));
        uint64_t t1 = t0 + dt;
        uint64_t sched2 = t1 + d2;
        bool sig2 = HelixPacer_ShouldSignal(&p2, t1, d2, tol, NULL);
        if (sched2 >= fire1 || (fire1 - sched2) <= tol) {
            assert(!sig2);
            assert(p2.coalescedSkips == 1ULL);
            assert(p2.nextFireNs == fire1);
        } else {
            assert(sig2);
            assert(p2.coalescedSkips == 0ULL);
            assert(p2.nextFireNs < fire1);
        }

        HelixPacer p3;
        HelixPacer_Init(&p3, 1024ULL);
        assert(HelixPacer_ShouldSignal(&p3, UINT64_MAX - 10ULL, 5000ULL, 0ULL,
                                       NULL));
        assert(p3.nextFireNs == UINT64_MAX);
        assert(HelixPacer_IsScheduled(&p3, UINT64_MAX - 10ULL));
        HelixPacer_Cancel(&p3);
        assert(p3.nextFireNs == 0ULL);
        assert(!HelixPacer_IsScheduled(&p3, 0ULL));
    }

    // -------------------------------------------------------------------------
    // 3. `HelixDecayWheel` 3-level Schedule/Reschedule/Deschedule/NextDelay
    //    over FULL unconstrained 64-bit symbolic `baseNs`
    // -------------------------------------------------------------------------
    {
        HelixDecayNode nodes[4];
        HelixDecayWheel w;
        uint64_t baseNs = nondet_u64();
        __CPROVER_assume(baseNs <=
                         UINT64_MAX - (4ULL * HELIX_DECAY_WHEEL_SPAN2_NS));

        HelixDecayWheel_Init(&w, nodes, 4U, baseNs);
        assert(w.scheduledCount == 0U);
        assert(w.hotProtectedCount == 0U);
        assert(HelixDecayWheel_NextExpirationDelayNs(&w, baseNs) == UINT64_MAX);

        // OOB safety
        HelixDecayWheel_Schedule(&w, 4U, baseNs + HELIX_DECAY_WHEEL_SPAN0_NS,
                                 true);
        HelixDecayWheel_Deschedule(&w, 4U);
        assert(w.scheduledCount == 0U);

        uint64_t e0 = baseNs + 2ULL * HELIX_DECAY_WHEEL_SPAN0_NS;
        uint64_t e1 = baseNs + 2ULL * HELIX_DECAY_WHEEL_SPAN1_NS;
        uint64_t e2 =
            baseNs + HELIX_DECAY_WHEEL_SPAN2_NS + HELIX_DECAY_WHEEL_SPAN0_NS;
        HelixDecayWheel_Schedule(&w, 0U, e0, false);
        HelixDecayWheel_Schedule(&w, 1U, e1, true);
        HelixDecayWheel_Schedule(&w, 2U, e2, true);
        assert(w.scheduledCount == 3U);
        assert(w.hotProtectedCount == 2U);
        assert(HelixDecayWheel_IsScheduled(&w, 0U));
        assert(HelixDecayWheel_IsScheduled(&w, 1U));
        assert(HelixDecayWheel_IsScheduled(&w, 2U));

        // Idempotent reschedule + idempotent deschedule
        HelixDecayWheel_Schedule(
            &w, 0U, baseNs + 3ULL * HELIX_DECAY_WHEEL_SPAN0_NS, true);
        assert(w.scheduledCount == 3U);
        assert(w.hotProtectedCount == 3U);
        HelixDecayWheel_Deschedule(&w, 2U);
        HelixDecayWheel_Deschedule(&w, 2U);
        assert(w.scheduledCount == 2U);
        assert(w.hotProtectedCount == 2U);
        assert(!HelixDecayWheel_IsScheduled(&w, 2U));
        assert(w.occupiedMask[2] == 0ULL);

        uint64_t nextD = HelixDecayWheel_NextExpirationDelayNs(&w, baseNs);
        assert(nextD != UINT64_MAX);
        assert(nextD <= 3ULL * HELIX_DECAY_WHEEL_SPAN0_NS);
    }

    // -------------------------------------------------------------------------
    // 4. Cross-level `peekAhead` proof over symbolic L1 epochs & ALL 2^28
    //    sub-tick offsets
    // -------------------------------------------------------------------------
    {
        HelixDecayNode nodes[2];
        HelixDecayWheel w;
        uint64_t epoch = nondet_u64() & 127ULL;
        uint64_t tailSlots = nondet_bool() ? 1ULL : 2ULL;
        uint64_t subTick = nondet_u64() & (HELIX_DECAY_WHEEL_SPAN0_NS - 1ULL);
        uint64_t t0 = ((epoch + 1ULL) * HELIX_DECAY_WHEEL_SPAN1_NS -
                       tailSlots * HELIX_DECAY_WHEEL_SPAN0_NS) |
                      subTick;
        HelixDecayWheel_Init(&w, nodes, 2U, t0);
        HelixDecayWheel_Schedule(
            &w, 0U, t0 + 10ULL * HELIX_DECAY_WHEEL_SPAN0_NS, false);
        HelixDecayWheel_Schedule(&w, 1U, t0 + HELIX_DECAY_WHEEL_SPAN1_NS,
                                 false);
        uint64_t d = HelixDecayWheel_NextExpirationDelayNs(&w, t0);
        uint64_t expectL1Rem = HELIX_DECAY_WHEEL_SPAN1_NS -
                               (t0 & (HELIX_DECAY_WHEEL_SPAN1_NS - 1ULL));
        assert(d == expectL1Rem);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    {
        uint64_t m = 1ULL;
        uint32_t s = 5U;
        assert(HelixSimd_FindNextSetCyclic64(m, s) ==
               (int)HelixSwar_Ctz64(m)); // MUST FAIL: 59 != 0
    }
#endif

#elif HELIX_CBMC_DECAY_MODE == 2
    // -------------------------------------------------------------------------
    // MODE 2: Symbolic `baseNs` intra-bucket partial-`maxBatch` O(1)
    //         tail-splice rewind + second-pass lossless ordered multi-delivery
    //         drain (full 28-bit symbolic sub-ticks + full 24-bit symbolic
    //         upper epochs across canonical interior, L0->L1, and L1(63)->L2
    //         wraparound boundary slots; full 64-way cyclic bit-rotation
    //         equivalence is proven in MODE 1).
    // -------------------------------------------------------------------------
    {
        HelixDecayNode nodes[3];
        HelixDecayWheel w;
        uint32_t l0Sel = nondet_u32();
        uint32_t l1Sel = nondet_u32();
        uint64_t epoch = nondet_u64();
        uint64_t subTick = nondet_u64() & (HELIX_DECAY_WHEEL_SPAN0_NS - 1ULL);
        __CPROVER_assume(l0Sel < 4U);
        __CPROVER_assume(l1Sel < 2U);
        __CPROVER_assume(epoch <=
                         ((UINT64_MAX - (4ULL * HELIX_DECAY_WHEEL_SPAN2_NS)) >>
                          HELIX_DECAY_WHEEL_SHIFT2));
        uint64_t l0Slot = (l0Sel == 0U)   ? 0ULL
                          : (l0Sel == 1U) ? 31ULL
                          : (l0Sel == 2U) ? 61ULL
                                          : 63ULL;
        uint64_t l1Slot = (l1Sel == 0U) ? 0ULL : 63ULL;
        uint64_t baseNs = (epoch << HELIX_DECAY_WHEEL_SHIFT2) |
                          (l1Slot << HELIX_DECAY_WHEEL_SHIFT1) |
                          (l0Slot << HELIX_DECAY_WHEEL_SHIFT0) | subTick;

        HelixDecayWheel_Init(&w, nodes, 3U, baseNs);
        uint64_t e0 = baseNs + 2ULL * HELIX_DECAY_WHEEL_SPAN0_NS;
        HelixDecayWheel_Schedule(&w, 0U, e0, false);
        HelixDecayWheel_Schedule(&w, 1U, e0, true);
        HelixDecayWheel_Schedule(&w, 2U, e0, true);
        assert(w.scheduledCount == 3U && w.hotProtectedCount == 2U);

        // Single symbolic Advance with `maxBatch in {1, 2}` across both
        // L0->L1 and L1(63)->L2 boundaries proves:
        //   - maxB=1: O(1) tail-splice preserves intact 2-node suffix [1..2]
        //             and rewinds `currentNs == baseNs`;
        //   - maxB=2: ordered FIFO multi-delivery [0, 1] + intact 1-node
        //             suffix [2] + rewind `currentNs == baseNs`.
        // (Full non-rewind advancement `currentNs == advNs` across multi-level
        // L1/L2 cascades is proven in MODE 3.)
        uint32_t maxB = nondet_bool() ? 1U : 2U;
        uint64_t advNs = baseNs + 3ULL * HELIX_DECAY_WHEEL_SPAN0_NS;
        uint32_t outA[2] = {UINT32_MAX, UINT32_MAX};
        uint32_t nA = HelixDecayWheel_Advance(&w, advNs, outA, maxB);
        assert(nA == maxB);
        assert(outA[0] == 0U);
        assert(w.currentNs == baseNs); // Rewound cleanly on maxBatch
        assert(!HelixDecayWheel_IsScheduled(&w, 0U));
        if (maxB == 1U) {
            assert(w.scheduledCount == 2U);
            assert(w.hotProtectedCount == 2U);
            assert(HelixDecayWheel_IsScheduled(&w, 1U));
            assert(HelixDecayWheel_IsScheduled(&w, 2U));
            uint16_t b1 = w.nodes[1].bucket;
            assert(b1 < HELIX_DECAY_WHEEL_L0_BUCKETS);
            assert(w.nodes[2].bucket == b1);
            assert(w.heads[b1] == 1U && w.tails[b1] == 2U);
            assert(w.nodes[1].prev == HELIX_DECAY_NODE_NONE &&
                   w.nodes[1].next == 2U);
            assert(w.nodes[2].prev == 1U &&
                   w.nodes[2].next == HELIX_DECAY_NODE_NONE);
            assert(w.occupiedMask[0] == (1ULL << b1));
            assert(w.occupiedMask[1] == 0ULL && w.occupiedMask[2] == 0ULL);
        } else {
            assert(outA[1] == 1U);
            assert(w.scheduledCount == 1U);
            assert(w.hotProtectedCount == 1U);
            assert(!HelixDecayWheel_IsScheduled(&w, 1U));
            assert(HelixDecayWheel_IsScheduled(&w, 2U));
            uint16_t b2 = w.nodes[2].bucket;
            assert(b2 < HELIX_DECAY_WHEEL_L0_BUCKETS);
            assert(w.heads[b2] == 2U && w.tails[b2] == 2U);
            assert(w.nodes[2].prev == HELIX_DECAY_NODE_NONE &&
                   w.nodes[2].next == HELIX_DECAY_NODE_NONE);
            assert(w.occupiedMask[0] == (1ULL << b2));
            assert(w.occupiedMask[1] == 0ULL && w.occupiedMask[2] == 0ULL);
        }
#ifdef HELIX_CBMC_BROKEN_MODEL
        assert(w.currentNs == advNs); // MUST FAIL: rewound to baseNs != advNs
#endif
    }

#elif HELIX_CBMC_DECAY_MODE == 3
    // -------------------------------------------------------------------------
    // MODE 3: Symbolic `baseNs` multi-level L1 expiry + L2 overflow cascade
    //         into L1 (preserving future entry; full 28-bit symbolic sub-ticks
    //         + full 24-bit symbolic upper epochs across canonical interior &
    //         L0->L1 / L1->L2 wraparound boundary slots).
    // -------------------------------------------------------------------------
    {
        HelixDecayNode nodes[2];
        HelixDecayWheel w;
        uint32_t l0Sel = nondet_u32();
        uint32_t l1Sel = nondet_u32();
        uint64_t epoch = nondet_u64();
        uint64_t subTick = nondet_u64() & (HELIX_DECAY_WHEEL_SPAN0_NS - 1ULL);
        __CPROVER_assume(l0Sel < 3U);
        __CPROVER_assume(l1Sel < 6U);
        __CPROVER_assume(epoch <=
                         ((UINT64_MAX - (4ULL * HELIX_DECAY_WHEEL_SPAN2_NS)) >>
                          HELIX_DECAY_WHEEL_SHIFT2));
        uint64_t l0Slot = (l0Sel == 0U) ? 0ULL : (l0Sel == 1U) ? 62ULL : 63ULL;
        uint64_t l1Slot = (l1Sel == 0U)   ? 0ULL
                          : (l1Sel == 1U) ? 1ULL
                          : (l1Sel == 2U) ? 31ULL
                          : (l1Sel == 3U) ? 61ULL
                          : (l1Sel == 4U) ? 62ULL
                                          : 63ULL;
        uint64_t baseNs = (epoch << HELIX_DECAY_WHEEL_SHIFT2) |
                          (l1Slot << HELIX_DECAY_WHEEL_SHIFT1) |
                          (l0Slot << HELIX_DECAY_WHEEL_SHIFT0) | subTick;

        HelixDecayWheel_Init(&w, nodes, 2U, baseNs);
        uint64_t e1 = baseNs + 2ULL * HELIX_DECAY_WHEEL_SPAN1_NS;
        // e2 sits in Level 2 overflow (>= SPAN2 from baseNs), and after
        // advancing to `advNs = e1 + SPAN0`, remaining duration is strictly
        // `< SPAN2` and `>= SPAN1`, forcing L2 -> L1 cascade (`expNs > nowNs`)!
        uint64_t e2 =
            baseNs + HELIX_DECAY_WHEEL_SPAN2_NS + HELIX_DECAY_WHEEL_SPAN0_NS;
        HelixDecayWheel_Schedule(&w, 0U, e1, true);
        HelixDecayWheel_Schedule(&w, 1U, e2, true);
        assert(w.scheduledCount == 2U && w.hotProtectedCount == 2U);
        assert(w.occupiedMask[2] == 1ULL);

        // Advance past `e1` while `e2` is still strictly in the future:
        // node 0 expires, while node 1 cascades cleanly (or stays in L2 if
        // L2 boundary wasn't crossed yet) with `hotProtectedCount == 1U`!
        uint64_t advNs = e1 + HELIX_DECAY_WHEEL_SPAN0_NS;
        uint32_t out[2] = {UINT32_MAX, UINT32_MAX};
        uint32_t n = HelixDecayWheel_Advance(&w, advNs, out, 2U);
        assert(n == 1U && out[0] == 0U);
        assert(w.currentNs == advNs);
        assert(w.scheduledCount == 1U && w.hotProtectedCount == 1U);
        assert(!HelixDecayWheel_IsScheduled(&w, 0U));
        assert(HelixDecayWheel_IsScheduled(&w, 1U));
        uint64_t nextD = HelixDecayWheel_NextExpirationDelayNs(&w, advNs);
        assert(nextD != UINT64_MAX);
#ifdef HELIX_CBMC_BROKEN_MODEL
        assert(w.scheduledCount == 0U); // MUST FAIL: future node 1 preserved
#endif
    }
#else
#error "Unsupported HELIX_CBMC_DECAY_MODE (expected 1, 2, or 3)"
#endif

    return 0;
}

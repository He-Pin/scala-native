/*
 * Helix GC Layer-6 Formal Weak-Memory Microkernel #19 (GenMC RC11 / ARMv8):
 * Lock-Free Per-Worker SPMC Span Ring + Single-Word `spanWorkMask` Protocol
 * (`HelixSpanRing.h`)
 *
 * Models the exact production weak-memory protocol of `helixSpanSpmcPushBatch`,
 * `helixSpanSpmcPopBatch`, and `helixSpanSpmcMaybeClearMaskBit` under RC11 and
 * ARMv8 DPOR with bounded per-thread steps (zero RMW spin-loop explosion):
 *   - Producer (Owner) pushes span 1 into a 1-slot bounded power-of-2 SPMC
 *     ring (`RING_CAP = 1`), storing `tail` (`seq_cst`) then setting
 *     `spanWorkMask` bit 0 (`seq_cst`), and pushes span 2 whenever `t - h < 1`
 *     (forcing immediate wraparound reuse of `ringBuf[0]` concurrently with
 *     thieves!).
 *   - Two concurrent Consumers (Thief 1 + Thief 2) perform bounded pop attempts
 *     via `CAS(head: h -> h + 1, acq_rel)`, executing the Dekker
 *     `fetch_and(~1, seq_cst)` + post-clear `load(tail, seq_cst)` /
 *     `load(head, seq_cst)` + conditional restore whenever observing empty.
 *
 * Safety & Completeness Properties Proven:
 *   1. Zero lost `spanWorkMask` bit: after all threads join, if
 *      `spanWorkMask == 0`, then `ringHead == ringTail` MUST hold (no unpopped
 *      spans can ever be stranded behind a cleared mask bit).
 *   2. Exact-once & wraparound slot integrity: draining any remaining spans
 *      visible via `spanWorkMask != 0` delivers every pushed span
 *      `1..pushedCount` EXACTLY ONCE (`consumed[s] == 1`) with zero duplicates,
 *      zero drops, and zero torn/stale values across `ringBuf[0]` reuse.
 *
 * Negative Self-Test (`-DHELIX_GENMC_BROKEN_MODEL=1`):
 *   Drops the Dekker post-clear `tail`/`head` re-check on `spanWorkMask` (and
 *   weakens `tail`/`spanWorkMask` to `release`/`relaxed`), allowing a stealer
 *   clearing `~1` to erase a concurrent producer spill's bit so
 *   `spanWorkMask == 0 && ringHead < ringTail` -> GenMC MUST fail with
 *   Assertion violation under BOTH RC11 and ARMv8!
 */

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define RING_CAP 1U
#define RING_MASK (RING_CAP - 1U)
#define MAX_SPANS 2U

static _Atomic(uint64_t) spanWorkMask;
static _Atomic(uint64_t) ringHead;
static _Atomic(uint64_t) ringTail;
static _Atomic(uint32_t) ringBuf[RING_CAP];
static _Atomic(uint32_t) pushedCount;
static _Atomic(int) consumedCount[MAX_SPANS + 1U];

static bool spmcTryPushOne(uint32_t spanId) {
    uint64_t t = atomic_load_explicit(&ringTail, memory_order_relaxed);
    uint64_t h = atomic_load_explicit(&ringHead, memory_order_acquire);
    if (t - h >= (uint64_t)RING_CAP) {
        return false;
    }
    atomic_store_explicit(&ringBuf[t & RING_MASK], spanId,
                          memory_order_relaxed);
#ifdef HELIX_GENMC_BROKEN_MODEL
    atomic_store_explicit(&ringTail, t + 1ULL, memory_order_release);
    atomic_fetch_or_explicit(&spanWorkMask, 1ULL, memory_order_relaxed);
#else
    atomic_store_explicit(&ringTail, t + 1ULL, memory_order_seq_cst);
    atomic_fetch_or_explicit(&spanWorkMask, 1ULL, memory_order_seq_cst);
#endif
    return true;
}

static void spmcMaybeClearMask(void) {
    if ((atomic_load_explicit(&spanWorkMask, memory_order_relaxed) & 1ULL) ==
        0ULL) {
        return;
    }
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken: unconditionally clears bit without Dekker post-clear recheck.
    atomic_fetch_and_explicit(&spanWorkMask, ~1ULL, memory_order_relaxed);
#else
    atomic_fetch_and_explicit(&spanWorkMask, ~1ULL, memory_order_seq_cst);
    uint64_t t2 = atomic_load_explicit(&ringTail, memory_order_seq_cst);
    uint64_t h2 = atomic_load_explicit(&ringHead, memory_order_seq_cst);
    if (h2 < t2) {
        atomic_fetch_or_explicit(&spanWorkMask, 1ULL, memory_order_release);
    }
#endif
}

static bool spmcTryPop(uint32_t *outSpan) {
    uint64_t h = atomic_load_explicit(&ringHead, memory_order_acquire);
    uint64_t t = atomic_load_explicit(&ringTail, memory_order_acquire);
    if (h >= t) {
        spmcMaybeClearMask();
        return false;
    }
    uint32_t v =
        atomic_load_explicit(&ringBuf[h & RING_MASK], memory_order_relaxed);
    if (atomic_compare_exchange_strong_explicit(&ringHead, &h, h + 1ULL,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        if (h + 1ULL >= t) {
            spmcMaybeClearMask();
        }
        *outSpan = v;
        return true;
    }
    return false;
}

static void *producerThread(void *arg) {
    (void)arg;
    uint32_t pushed = 0U;
    if (spmcTryPushOne(1U)) {
        pushed = 1U;
    }
    // Wraparound push (`RING_CAP = 1`): reuses `ringBuf[0]` concurrently as
    // soon as either stealer pops span 1!
    if (pushed == 1U && spmcTryPushOne(2U)) {
        pushed = 2U;
    }
    atomic_store_explicit(&pushedCount, pushed, memory_order_release);
    return NULL;
}

static void *stealerThread(void *arg) {
    (void)arg;
    uint32_t span = 0U;
    if (spmcTryPop(&span)) {
        assert(span >= 1U && span <= MAX_SPANS);
        atomic_fetch_add_explicit(&consumedCount[span], 1,
                                  memory_order_relaxed);
    }
    return NULL;
}

int main(void) {
    atomic_init(&spanWorkMask, 0ULL);
    atomic_init(&ringHead, 0ULL);
    atomic_init(&ringTail, 0ULL);
    atomic_init(&pushedCount, 0U);
    for (uint32_t i = 0U; i < RING_CAP; i++) {
        atomic_init(&ringBuf[i], 0U);
    }
    for (uint32_t i = 0U; i <= MAX_SPANS; i++) {
        atomic_init(&consumedCount[i], 0);
    }

    pthread_t tProd, tSteal1, tSteal2;
    pthread_create(&tProd, NULL, producerThread, NULL);
    pthread_create(&tSteal1, NULL, stealerThread, NULL);
    pthread_create(&tSteal2, NULL, stealerThread, NULL);
    pthread_join(tProd, NULL);
    pthread_join(tSteal1, NULL);
    pthread_join(tSteal2, NULL);

    uint32_t totalPushed =
        atomic_load_explicit(&pushedCount, memory_order_acquire);
    uint64_t hAfter = atomic_load_explicit(&ringHead, memory_order_acquire);
    uint64_t tAfter = atomic_load_explicit(&ringTail, memory_order_acquire);
    uint64_t maskAfter =
        atomic_load_explicit(&spanWorkMask, memory_order_acquire);

    // Core Dekker completeness invariant: a cleared `spanWorkMask` MUST NEVER
    // hide unconsumed spans (`h < t`).
    assert(maskAfter != 0ULL || hAfter == tAfter);

    // Drain any remaining spans announced by `spanWorkMask != 0` and verify
    // exact-once delivery of every pushed span `1..totalPushed`.
    if (maskAfter != 0ULL) {
        uint32_t span = 0U;
        while (spmcTryPop(&span)) {
            assert(span >= 1U && span <= totalPushed);
            atomic_fetch_add_explicit(&consumedCount[span], 1,
                                      memory_order_relaxed);
        }
        assert(atomic_load_explicit(&spanWorkMask, memory_order_acquire) ==
               0ULL);
    }

    assert(atomic_load_explicit(&ringHead, memory_order_acquire) ==
           (uint64_t)totalPushed);
    assert(atomic_load_explicit(&ringTail, memory_order_acquire) ==
           (uint64_t)totalPushed);
    for (uint32_t s = 1U; s <= totalPushed; s++) {
        int cnt = atomic_load_explicit(&consumedCount[s], memory_order_relaxed);
        assert(cnt == 1);
    }
    return 0;
}

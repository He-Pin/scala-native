/*
 * Helix GC Layer-6 Zero-Drift Weak-Memory Microkernel #19 (GenMC RC11 / ARMv8):
 * Direct-Header Lock-Free `HelixSpanRing.h` SPMC Delayed Spill, Dual-Consumer
 * Owner-vs-Thief `CAS(head)` Race, Wraparound Reuse & `spanWorkMask` Protocol
 *
 * Directly `#include`s the PRODUCTION header `HelixSpanRing.h` (zero hand-copy
 * drift!) with DPOR-scaled power-of-2 ring parameters:
 *   - `HELIX_SPAN_LOCAL_CAP = 4U` (production: 256)
 *   - `HELIX_SPAN_SPMC_CAP = 2U`  (production: 128)
 *   - `HELIX_SPAN_SPILL_PERIOD = 2U`, `HELIX_SPAN_SPILL_MAX = 2U`
 *     (production: 64 -> 16 delayed batch spill)
 *   - `HELIX_SPAN_STEAL_BATCH_MAX = 2U` (production: 8)
 *   - `HELIX_SPAN_OVERFLOW_CHUNK_SIZE = 4U` (production: 60)
 *
 * Exercises ALL four real production paths concurrently under RC11 & ARMv8:
 *   1. `HelixSpanLocal_Push` delayed batch spill (`2 -> 2` into SPMC `CAP=2`,
 *      setting `spanWorkMask` bit 0 via `seq_cst`) + subsequent wraparound
 *      spill reusing `buf[0..1]` as soon as consumers advance `head`.
 *   2. Owner `HelixSpanLocal_Pop` draining local ring and then racing directly
 *      against an external Thief inside `helixSpanSpmcPopBatch(slot 0)` on
 *      `CAS(&s->head)` (`stealHalf = false` for Owner vs `stealHalf = true`
 *      for Thief).
 *   3. `helixSpanSpmcMaybeClearMaskBit` Dekker `fetch_and(~bit, seq_cst)` ->
 *      `load(tail, seq_cst)` / `load(head, seq_cst)` -> conditional `fetch_or`
 *      restore racing Owner's concurrent delayed/flush spill.
 *   4. Post-join drain via `HelixSpanRingPool_HasWork` + `HelixSpanLocal_Pop`
 *      confirming zero spans stranded behind a cleared `spanWorkMask` bit.
 *
 * Safety & Completeness Properties Proven:
 *   1. Zero lost `spanWorkMask` bit: after all threads join, if
 *      `spanWorkMask == 0`, then `slots[0].head == slots[0].tail` MUST hold
 *      (no unconsumed SPMC span can ever be stranded behind a cleared bit).
 *   2. Exact-once & wraparound slot integrity: draining any remaining spans
 *      via `HelixSpanLocal_Pop` delivers every pushed span `1..TOTAL_SPANS`
 *      EXACTLY ONCE (`consumed[s] == 1`) with zero duplicates, zero drops, and
 *      zero torn/stale values across `buf[0..1]` wraparound reuse.
 *
 * Negative Self-Test (`-DHELIX_GENMC_BROKEN_MODEL=1`):
 *   Thief performs a non-Dekker `relaxed` clear of `spanWorkMask` bit 0
 *   without post-clear `tail`/`head` re-check when observing the SPMC slot
 *   empty/drained, stranding Owner's concurrent wraparound spill behind
 *   `spanWorkMask == 0 && head < tail` -> GenMC MUST fail with Assertion
 *   violation under BOTH RC11 and ARMv8!
 */

#ifdef NDEBUG
#error "GenMC verification kernel must not be compiled with -DNDEBUG"
#endif

#define SCALANATIVE_GC_HELIX 1
#define HELIX_FORMAL_TEST 1
#define HELIX_SPAN_RING_TEST_OVERRIDES 1
#define HELIX_SPAN_LOCAL_CAP 4U
#define HELIX_SPAN_SPMC_CAP 2U
#define HELIX_SPAN_SPILL_PERIOD 2U
#define HELIX_SPAN_SPILL_MAX 2U
#define HELIX_SPAN_STEAL_BATCH_MAX 2U
#define HELIX_SPAN_OVERFLOW_CHUNK_SIZE 4U
#define HELIX_SPAN_OVERFLOW_FREE_CAP 2U

#include <assert.h>
#include "HelixSpanRing.h"
#include <pthread.h>

_Static_assert(HELIX_SPAN_SPMC_CAP == 2U && HELIX_SPAN_SPILL_PERIOD == 2U,
               "GenMC test overrides must be active");

#define TOTAL_SPANS 4U

uint8_t HelixNuma_CurrentDomain(int slotIdx) {
    (void)slotIdx;
    return 0U;
}

bool mutex_init(mutex_t *ref) { return pthread_mutex_init(ref, NULL) == 0; }
bool mutex_lock(mutex_t *ref) { return pthread_mutex_lock(ref) == 0; }
bool mutex_unlock(mutex_t *ref) { return pthread_mutex_unlock(ref) == 0; }

static HelixSpanRingPool g_pool;
static _Atomic(int) g_consumed[TOTAL_SPANS + 1U];

static void recordConsumed(uint32_t spanId) {
    assert(spanId >= 1U && spanId <= TOTAL_SPANS);
    atomic_fetch_add_explicit(&g_consumed[spanId], 1, memory_order_relaxed);
}

#ifdef HELIX_GENMC_BROKEN_MODEL
// Broken non-Dekker pop: omits post-clear `tail`/`head` re-check and clears
// `spanWorkMask` bit 0 with `relaxed`, allowing a thief clearing bit 0 to
// erase a concurrent owner spill's publication.
static uint32_t
brokenThiefPopBatch(HelixSpanRingPool *pool, int victimSlot,
                    uint32_t outBuf[HELIX_SPAN_STEAL_BATCH_MAX]) {
    HelixSpanSpmcSlot *s = &pool->slots[victimSlot];
    uint64_t h = atomic_load_explicit(&s->head, memory_order_acquire);
    uint64_t t = atomic_load_explicit(&s->tail, memory_order_acquire);
    if (h >= t) {
        atomic_fetch_and_explicit(&pool->spanWorkMask,
                                  ~(1ULL << (unsigned)victimSlot),
                                  memory_order_relaxed);
        return 0U;
    }
    outBuf[0] = atomic_load_explicit(&s->buf[h & HELIX_SPAN_SPMC_MASK],
                                     memory_order_relaxed);
    if (atomic_compare_exchange_strong_explicit(&s->head, &h, h + 1ULL,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        if (h + 1ULL >= t) {
            atomic_fetch_and_explicit(&pool->spanWorkMask,
                                      ~(1ULL << (unsigned)victimSlot),
                                      memory_order_relaxed);
        }
        return 1U;
    }
    return 0U;
}
#endif

static void *ownerThread(void *arg) {
    (void)arg;
    HelixSpanLocal local;
    // `HELIX_MAX_GC_THREADS` is `HELIX_WORKER_ID_COORDINATOR`, which
    // `HelixFj_SlotIndex` deterministically maps to SPMC slot 0.
    HelixSpanLocal_InitAttached(&local, &g_pool, HELIX_MAX_GC_THREADS);

    // Pushes 1 & 2 hit `HELIX_SPAN_SPILL_PERIOD == 2` -> production delayed
    // batch spill (`helixSpanSpmcPushBatch`, count=2 into `SPMC_CAP=2`,
    // writing `buf[0]` and `buf[1]`, advancing `tail: 0 -> 2`).
    HelixSpanLocal_Push(&local, 1U);
    HelixSpanLocal_Push(&local, 2U);

    // Push 3 stays in local ring, then Owner pops 3 (local fast path) and
    // calls `HelixSpanLocal_Pop` again to compete directly against Thief in
    // `helixSpanSpmcPopBatch` on slot 0 (`CAS(&s->head)`). When Owner wins
    // both spans (`batch=[1,2]`), `HelixSpanLocal_Pop` returns `1` and refills
    // `batch[1]` (`2`) into `local.ring`, so the subsequent `Push(4) + Flush`
    // spills `[2, 4]` (`tail: 2 -> 4`), wrapping BOTH `buf[0]` and `buf[1]`!
    HelixSpanLocal_Push(&local, 3U);
    uint32_t popped = 0U;
    if (HelixSpanLocal_Pop(&local, &popped)) {
        recordConsumed(popped);
    }
    if (HelixSpanLocal_Pop(&local, &popped)) {
        recordConsumed(popped);
    }

    // Push 4 + Flush exercises wraparound reuse of `s->buf[0..1]` concurrently
    // with Thief (or lossless overflow spill if SPMC is still full).
    HelixSpanLocal_Push(&local, 4U);
    HelixSpanLocal_Flush(&local);
    return NULL;
}

static void *thiefThread(void *arg) {
    (void)arg;
    uint32_t batch[HELIX_SPAN_STEAL_BATCH_MAX];
#ifdef HELIX_GENMC_BROKEN_MODEL
    uint32_t got = brokenThiefPopBatch(&g_pool, 0, batch);
#else
    uint32_t got = helixSpanSpmcPopBatch(&g_pool, 0, true, batch);
#endif
    for (uint32_t i = 0U; i < got; i++) {
        recordConsumed(batch[i]);
    }
    return NULL;
}

int main(void) {
    assert(mutex_init(&g_pool.overflowLock));
    atomic_init(&g_pool.spanWorkMask, 0ULL);
    atomic_init(&g_pool.overflowCount, 0U);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_init(&g_pool.domainMasks[d], 0ULL);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_init(&g_pool.slots[i].head, 0ULL);
        atomic_init(&g_pool.slots[i].tail, 0ULL);
    }
    for (uint32_t s = 0U; s <= TOTAL_SPANS; s++) {
        atomic_init(&g_consumed[s], 0);
    }

    pthread_t tOwner, tThief;
    pthread_create(&tOwner, NULL, ownerThread, NULL);
    pthread_create(&tThief, NULL, thiefThread, NULL);
    pthread_join(tOwner, NULL);
    pthread_join(tThief, NULL);

    uint64_t hAfter =
        atomic_load_explicit(&g_pool.slots[0].head, memory_order_acquire);
    uint64_t tAfter =
        atomic_load_explicit(&g_pool.slots[0].tail, memory_order_acquire);
    uint64_t maskAfter =
        atomic_load_explicit(&g_pool.spanWorkMask, memory_order_acquire);

    // Core Dekker completeness invariant: a cleared `spanWorkMask` bit 0 MUST
    // NEVER hide unconsumed spans in `slots[0]` (`h < t`).
    assert(((maskAfter & 1ULL) != 0ULL) || (hAfter == tAfter));

    // Drain any remaining spans announced by `HelixSpanRingPool_HasWork`
    // (either via `spanWorkMask` or overflow) using production
    // `HelixSpanLocal_Pop` and verify exact-once delivery of `1..TOTAL_SPANS`.
    HelixSpanLocal drainer;
    HelixSpanLocal_Init(&drainer, &g_pool);
    if (HelixSpanRingPool_HasWork(&g_pool)) {
        uint32_t span = 0U;
        while (HelixSpanLocal_Pop(&drainer, &span)) {
            recordConsumed(span);
        }
    }

    assert(HelixSpanRingPool_IsEmpty(&g_pool));
    assert(atomic_load_explicit(&g_pool.spanWorkMask, memory_order_acquire) ==
           0ULL);
    for (uint32_t s = 1U; s <= TOTAL_SPANS; s++) {
        int cnt = atomic_load_explicit(&g_consumed[s], memory_order_relaxed);
        assert(cnt == 1);
    }
    return 0;
}

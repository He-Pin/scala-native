// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Dynamic Busy-Region ForkJoin Split
// =============================================================================
// Mirrors the exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixForkJoin.h
//     - HelixFj_Publish()      (release range store + activeMask bit OR)
//     - HelixFj_ClaimOwn()     (acq_rel CAS cur -> cur + 1)
//     - HelixFj_TryStealHalf() (activeMask acquire + acq_rel CAS end -> mid +
//                               recursive thief re-publish)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 1 Victim +
// 2 recursive Thieves over N = 4 work quanta:
//   1. Exact-once partitioning: every quantum `0..N-1` is claimed and executed
//      EXACTLY ONCE (`visitCount[u] == 1`) with ZERO duplicates and ZERO skips.
//   2. Recursive logarithmic splitting (`Victim -> Thief1 -> Thief2`) preserves
//      disjoint ownership intervals `[cur, mid)` and `[mid, end)` under weak
//      memory reordering.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) weakens `ClaimOwn` from a
//      CAS to a non-atomic load + release store of `fjPack(cur + 1, end)`
//      (clobbering a concurrent Thief's `end -> mid` bisection); GenMC
//      RC11/ARMv8 MUST catch the duplicate-processing safety violation!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define FJ_SLOTS 3
#define FJ_UNITS 4

static _Atomic(uint64_t) fjActiveMask = 0ULL;
static _Atomic(uint64_t) fjRange[FJ_SLOTS];
// Deliberately NON-ATOMIC so any overlapping unit claim is caught immediately
// by GenMC's RC11 data-race detector as well as exact-once count assertions.
static uint32_t visitCount[FJ_UNITS];

static inline uint64_t fjPack(uint32_t cur, uint32_t end) {
    return ((uint64_t)end << 32) | (uint64_t)cur;
}

static inline uint32_t fjCur(uint64_t p) {
    return (uint32_t)(p & 0xFFFFFFFFULL);
}

static inline uint32_t fjEnd(uint64_t p) { return (uint32_t)(p >> 32); }

static void fjPublish(int slot, uint32_t cur, uint32_t end) {
    atomic_store_explicit(&fjRange[slot], fjPack(cur, end),
                          memory_order_release);
    uint64_t bit = 1ULL << (unsigned)slot;
    if (end > cur && (end - cur) >= 2U) {
        atomic_fetch_or_explicit(&fjActiveMask, bit, memory_order_release);
    } else {
        atomic_fetch_and_explicit(&fjActiveMask, ~bit, memory_order_release);
    }
}

static inline void fjClearActiveBit(int slot) {
    uint64_t bit = 1ULL << (unsigned)slot;
    if ((atomic_load_explicit(&fjActiveMask, memory_order_relaxed) & bit) !=
        0ULL) {
        atomic_fetch_and_explicit(&fjActiveMask, ~bit, memory_order_release);
    }
}

static bool fjClaimOwn(int slot, uint32_t *outUnit) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken model: non-CAS store `fjPack(cur + 1, end)` clobbers a concurrent
    // thief's `end -> mid` bisection, causing Victim to claim units in
    // `[mid, end)` that Thief already stole!
    uint64_t p = atomic_load_explicit(&fjRange[slot], memory_order_relaxed);
    uint32_t cur = fjCur(p);
    uint32_t end = fjEnd(p);
    if (cur >= end) {
        return false;
    }
    atomic_store_explicit(&fjRange[slot], fjPack(cur + 1U, end),
                          memory_order_release);
    *outUnit = cur;
    return true;
#else
    uint64_t p = atomic_load_explicit(&fjRange[slot], memory_order_relaxed);
    for (;;) {
        uint32_t cur = fjCur(p);
        uint32_t end = fjEnd(p);
        if (cur >= end) {
            fjClearActiveBit(slot);
            return false;
        }
        uint64_t next = fjPack(cur + 1U, end);
        if (atomic_compare_exchange_strong_explicit(&fjRange[slot], &p, next,
                                                    memory_order_acq_rel,
                                                    memory_order_relaxed)) {
            if (end - (cur + 1U) < 2U) {
                fjClearActiveBit(slot);
            }
            *outUnit = cur;
            return true;
        }
    }
#endif
}

static bool fjTryStealHalf(int selfSlot) {
    uint64_t selfBit = 1ULL << (unsigned)selfSlot;
    uint64_t mask =
        atomic_load_explicit(&fjActiveMask, memory_order_acquire) & ~selfBit;
    for (int v = 0; v < FJ_SLOTS; v++) {
        if ((mask & (1ULL << (unsigned)v)) == 0ULL) {
            continue;
        }
        uint64_t p = atomic_load_explicit(&fjRange[v], memory_order_acquire);
        for (;;) {
            uint32_t cur = fjCur(p);
            uint32_t end = fjEnd(p);
            if (end <= cur || (end - cur) < 2U) {
                break;
            }
            uint32_t mid = cur + ((end - cur) >> 1);
            uint64_t victimNext = fjPack(cur, mid);
            if (atomic_compare_exchange_strong_explicit(
                    &fjRange[v], &p, victimNext, memory_order_acq_rel,
                    memory_order_acquire)) {
                fjPublish(selfSlot, mid, end);
                return true;
            }
        }
    }
    return false;
}

static void *victimThread(void *arg) {
    (void)arg;
    uint32_t u = 0U;
    while (fjClaimOwn(0, &u)) {
        assert(u < FJ_UNITS);
        visitCount[u]++;
    }
    return NULL;
}

static void *thiefThread(void *arg) {
    int slot = *(int *)arg;
    if (fjTryStealHalf(slot)) {
        uint32_t u = 0U;
        while (fjClaimOwn(slot, &u)) {
            assert(u < FJ_UNITS);
            visitCount[u]++;
        }
    }
    return NULL;
}

int main(void) {
    for (int i = 0; i < FJ_SLOTS; i++) {
        atomic_init(&fjRange[i], 0ULL);
    }
    for (int i = 0; i < FJ_UNITS; i++) {
        visitCount[i] = 0U;
    }
    // Victim claims coarse range [0, FJ_UNITS) and publishes it BEFORE thieves
    // probe (modeling single-CAS coarse cursor acquisition + Publish).
    fjPublish(0, 0U, FJ_UNITS);

    int slot1 = 1;
    int slot2 = 2;
    pthread_t t0, t1, t2;
    assert(pthread_create(&t0, NULL, victimThread, NULL) == 0);
    assert(pthread_create(&t1, NULL, thiefThread, &slot1) == 0);
    assert(pthread_create(&t2, NULL, thiefThread, &slot2) == 0);

    assert(pthread_join(t0, NULL) == 0);
    assert(pthread_join(t1, NULL) == 0);
    assert(pthread_join(t2, NULL) == 0);

    for (int i = 0; i < FJ_UNITS; i++) {
        assert(visitCount[i] == 1U);
    }
    return 0;
}

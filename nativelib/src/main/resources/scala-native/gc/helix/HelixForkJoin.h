#ifndef HELIX_FORK_JOIN_H
#define HELIX_FORK_JOIN_H

#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"
#include "HelixSwar.h"

// =============================================================================
// NUMA / L3 Locality Domain Detection + Lock-Free Busy-Region ForkJoin Splitter
// (NUMA-Local-First Bitmap-Guided P2C + Single-Word 64-Bit Range Bisection)
// =============================================================================
// Shared NUMA/L3 locality primitive (`HelixNuma_CurrentDomain`, implemented in
// `HelixHeap.c` with Linux `_GNU_SOURCE` vDSO `getcpu`/`sched_getcpu`) +
// lock-free range splitter used by `HelixForkJoin.h` and `HelixChunkDeque.h`:
//   1. NUMA / L3 locality domain (0..15):
//      - Linux: fast vDSO `getcpu(&cpu, &node)` combines socket `node` and
//        8-core L3 CCX/CCD group `((node << 2) | ((cpu >> 3) & 3)) & 15` so
//        multi-socket nodes never collide with Socket 0 CCXs and thieves drain
//        local L3/NUMA before crossing UPI/Infinity Fabric interconnects.
//      - macOS / Windows / other: 4-worker cluster (`slotIdx >> 2`) matching
//        Apple Silicon P-core clusters & Windows processor groups.
//   2. Single-word 64-bit packed `(cur32 | end32)` per-worker slots on
//      isolated cache lines: owner advancement (`HelixFj_ClaimOwn`) stays in
//      private L1 while thief bisection (`end -> mid`) is a single atomic CAS
//      (covers up to 128 TiB at 64-card 32 KiB quanta).
//   3. 64-bit `activeMask` + per-domain `domainMasks[16]`:
//      - `activeMask == 0` -> O(1) 1-cycle exit (0 remote cache-line reads).
//      - Same-NUMA/L3 peers (`activeMask & domainMasks[d]`) probed FIRST via
//        direct `ctzll` or Power-of-Two-Choices (P2C), falling back to remote
//        NUMA domains ONLY when the local domain has zero stealable work.
//   4. Drain-before-steal & exclusive `ClaimOwn` consumption contract:
//      `HelixFj_TryStealHalfNuma` fails closed if `selfSlot < 0` or if the
//      thief's own slot still has unclaimed units, and publishes `[mid, end)`
//      directly into `selfSlot` for exclusive consumption via
//      `HelixFj_ClaimOwn`.
//
// Formally verified for exact-once partitioning (zero duplicates, zero skips)
// under RC11 & ARMv8 DPOR in:
//   `nativelib/src/test/formal/helix/genmc/forkjoin_split_dpor.c`.

#define HELIX_FJ_MAX_SLOTS 64
#ifndef HELIX_NUMA_MAX_DOMAINS
#define HELIX_NUMA_MAX_DOMAINS 16U
#define HELIX_NUMA_DOMAIN_MASK (HELIX_NUMA_MAX_DOMAINS - 1U)
#endif

_Static_assert(HELIX_MAX_GC_THREADS <= HELIX_FJ_MAX_SLOTS,
               "HELIX_FJ_MAX_SLOTS (64) must cover 1 coordinator + "
               "(HELIX_MAX_GC_THREADS - "
               "1) background helpers");

// Defined out-of-line in `HelixHeap.c` so headers stay strict ISO C11 across
// all translation units without requiring `_GNU_SOURCE` everywhere.
uint8_t HelixNuma_CurrentDomain(int slotIdx);

// Fast splitmix64 PRNG step backed by an owner-private per-slot state word
// (zero TLS/MSVC `_Thread_local` dependency, zero false sharing).
static inline uint64_t HelixP2c_NextRand(uint64_t *rngState, int selfSlot,
                                         uint64_t mix) {
    uint64_t s = *rngState;
    if (UNLIKELY(s == 0ULL)) {
        s = ((uint64_t)(uint32_t)(selfSlot + 1) * 0x9E3779B97F4A7C15ULL) ^
            0xD1B54A32D192ED03ULL;
    }
    s += 0x9E3779B97F4A7C15ULL;
    *rngState = s;
    s ^= mix;
    s = (s ^ (s >> 30)) * 0xBF58476D1CE4E5B9ULL;
    s = (s ^ (s >> 27)) * 0x94D049BB133111EBULL;
    return s ^ (s >> 31);
}

// Pick the k-th set bit index (0..63) in non-zero `mask` (`0 <= k < popcount`).
static inline int HelixBitmask_NthSetBit(uint64_t mask, uint32_t k) {
    while (k > 0U) {
        mask &= mask - 1ULL;
        k--;
    }
    return (int)HelixSwar_Ctz64(mask);
}

typedef struct HelixFjSlot {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t range;
    // Owner-private P2C PRNG state stored in existing cache-line tail padding
    // (0 extra bytes, 0 TLS; isolated from all other workers' slots).
    uint64_t p2cRng;
} HelixFjSlot;

_Static_assert(
    (sizeof(HelixFjSlot) % HELIX_CACHE_LINE_SIZE) == 0U,
    "HelixFjSlot must be cache-line padded to eliminate cross-worker false "
    "sharing");

typedef struct HelixFjPool {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t activeMask;
    _Alignas(HELIX_CACHE_LINE_SIZE)
        atomic_uint_fast64_t domainMasks[HELIX_NUMA_MAX_DOMAINS];
    HelixFjSlot slots[HELIX_FJ_MAX_SLOTS];
} HelixFjPool;

// Map `workerId` (`HELIX_WORKER_ID_COORDINATOR == 64` -> slot 0, background
// helper `0..62` -> slot `1..63`) into `[0, 64)`. Returns -1 for fallback or
// out-of-range IDs.
static inline int HelixFj_SlotIndex(int workerId) {
    if (workerId == HELIX_MAX_GC_THREADS) {
        return 0;
    }
    if (workerId >= 0 && workerId < (HELIX_FJ_MAX_SLOTS - 1)) {
        return workerId + 1;
    }
    return -1;
}

static inline uint64_t HelixFj_Pack(uint32_t cur, uint32_t end) {
    return ((uint64_t)end << 32) | (uint64_t)cur;
}

static inline uint32_t HelixFj_UnpackCur(uint64_t packed) {
    return (uint32_t)(packed & 0xFFFFFFFFULL);
}

static inline uint32_t HelixFj_UnpackEnd(uint64_t packed) {
    return (uint32_t)(packed >> 32);
}

static inline void HelixFjPool_Init(HelixFjPool *pool) {
    atomic_init(&pool->activeMask, 0ULL);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_init(&pool->domainMasks[d], 0ULL);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_init(&pool->slots[i].range, 0ULL);
        pool->slots[i].p2cRng = 0ULL;
    }
}

// Precondition: caller MUST invoke Reset only while all workers for this pool
// are fully quiesced/joined (e.g. before dispatching a new parallel phase).
static inline void HelixFjPool_Reset(HelixFjPool *pool) {
    atomic_store_explicit(&pool->activeMask, 0ULL, memory_order_release);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_store_explicit(&pool->domainMasks[d], 0ULL,
                              memory_order_release);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_store_explicit(&pool->slots[i].range, 0ULL,
                              memory_order_release);
    }
}

// Register this worker's NUMA/L3 locality domain once on phase entry so
// same-NUMA thieves find it in one bitwise AND (`activeMask & domainMasks[d]`).
static inline uint8_t HelixFj_RegisterWorkerDomain(HelixFjPool *pool,
                                                   int workerId) {
    int slotIdx = HelixFj_SlotIndex(workerId);
    if (slotIdx < 0) {
        return 0U;
    }
    uint8_t dom = HelixNuma_CurrentDomain(slotIdx) & HELIX_NUMA_DOMAIN_MASK;
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    atomic_fetch_or_explicit(&pool->domainMasks[dom], bit,
                             memory_order_release);
    return dom;
}

static inline void HelixFj_SetActiveBit(HelixFjPool *pool, int slotIdx) {
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    if ((atomic_load_explicit(&pool->activeMask, memory_order_relaxed) & bit) ==
        0ULL) {
        atomic_fetch_or_explicit(&pool->activeMask, bit, memory_order_release);
    }
}

static inline void HelixFj_ClearActiveBit(HelixFjPool *pool, int slotIdx) {
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    if ((atomic_load_explicit(&pool->activeMask, memory_order_relaxed) & bit) !=
        0ULL) {
        atomic_fetch_and_explicit(&pool->activeMask, ~bit,
                                  memory_order_release);
    }
}

// Publish a fresh `[cur, end)` range into `workerId`'s own slot.
// Hard precondition: the caller MUST only publish into its own drained/inactive
// slot (`cur >= end`), guaranteeing no concurrent thief can bisect stale units.
static inline void HelixFj_Publish(HelixFjPool *pool, int workerId,
                                   uint32_t cur, uint32_t end) {
    int slotIdx = HelixFj_SlotIndex(workerId);
    if (slotIdx < 0) {
        return;
    }
    uint64_t prev =
        atomic_load_explicit(&pool->slots[slotIdx].range, memory_order_relaxed);
    assert(HelixFj_UnpackCur(prev) >= HelixFj_UnpackEnd(prev));
    (void)prev;
    atomic_store_explicit(&pool->slots[slotIdx].range, HelixFj_Pack(cur, end),
                          memory_order_release);
    if (end > cur && (end - cur) >= 2U) {
        HelixFj_SetActiveBit(pool, slotIdx);
    } else {
        HelixFj_ClearActiveBit(pool, slotIdx);
    }
}

static inline void HelixFj_Clear(HelixFjPool *pool, int workerId) {
    int slotIdx = HelixFj_SlotIndex(workerId);
    if (slotIdx < 0) {
        return;
    }
    atomic_store_explicit(&pool->slots[slotIdx].range, 0ULL,
                          memory_order_release);
    HelixFj_ClearActiveBit(pool, slotIdx);
}

// Atomically claim the next unit `cur` from `slots[slotIdx]`.
// Returns true and writes `*outUnit = cur` iff `cur < end`.
static inline bool HelixFj_ClaimOwn(HelixFjPool *pool, int workerId,
                                    uint32_t *outUnit) {
    int slotIdx = HelixFj_SlotIndex(workerId);
    if (slotIdx < 0) {
        return false;
    }
    atomic_uint_fast64_t *slot = &pool->slots[slotIdx].range;
    uint64_t packed = atomic_load_explicit(slot, memory_order_relaxed);
    for (;;) {
        uint32_t cur = HelixFj_UnpackCur(packed);
        uint32_t end = HelixFj_UnpackEnd(packed);
        if (cur >= end) {
            HelixFj_ClearActiveBit(pool, slotIdx);
            return false;
        }
        uint64_t next = HelixFj_Pack(cur + 1U, end);
        if (LIKELY(atomic_compare_exchange_weak_explicit(
                slot, &packed, next, memory_order_acq_rel,
                memory_order_relaxed))) {
            if (end - (cur + 1U) < 2U) {
                HelixFj_ClearActiveBit(pool, slotIdx);
            }
            *outUnit = cur;
            return true;
        }
    }
}

static inline bool helixFjAttemptBisect(HelixFjPool *pool, int victimSlot,
                                        int selfSlot, uint64_t initialPacked) {
    if (UNLIKELY(victimSlot == selfSlot)) {
        return false;
    }
    atomic_uint_fast64_t *vSlot = &pool->slots[victimSlot].range;
    uint64_t packed = initialPacked;
    for (;;) {
        uint32_t cur = HelixFj_UnpackCur(packed);
        uint32_t end = HelixFj_UnpackEnd(packed);
        if (end <= cur || (end - cur) < 2U) {
            return false;
        }
        uint32_t mid = cur + ((end - cur) >> 1);
        uint64_t victimNext = HelixFj_Pack(cur, mid);
        if (atomic_compare_exchange_weak_explicit(vSlot, &packed, victimNext,
                                                  memory_order_acq_rel,
                                                  memory_order_acquire)) {
            atomic_store_explicit(&pool->slots[selfSlot].range,
                                  HelixFj_Pack(mid, end), memory_order_release);
            if (end - mid >= 2U) {
                HelixFj_SetActiveBit(pool, selfSlot);
            }
            return true;
        }
    }
}

static inline bool helixFjStealFromMask(HelixFjPool *pool, int selfSlot,
                                        uint64_t mask) {
    if (mask == 0ULL) {
        return false;
    }
    uint32_t nActive = HelixSwar_Popcount64(mask);
    if (nActive == 1U) {
        int v = (int)HelixSwar_Ctz64(mask);
        uint64_t p =
            atomic_load_explicit(&pool->slots[v].range, memory_order_acquire);
        return helixFjAttemptBisect(pool, v, selfSlot, p);
    }

    uint64_t s =
        HelixP2c_NextRand(&pool->slots[selfSlot].p2cRng, selfSlot, mask);

    for (int round = 0; round < 2 && nActive >= 2U; round++) {
        uint32_t k0 = (uint32_t)(s % (uint64_t)nActive);
        s ^= s >> 13;
        s *= 0x94D049BB133111EBULL;
        uint32_t k1 = (uint32_t)(s % (uint64_t)(nActive - 1U));
        if (k1 >= k0) {
            k1++;
        }
        int v0 = HelixBitmask_NthSetBit(mask, k0);
        int v1 = HelixBitmask_NthSetBit(mask, k1);
        uint64_t p0 =
            atomic_load_explicit(&pool->slots[v0].range, memory_order_acquire);
        uint64_t p1 =
            atomic_load_explicit(&pool->slots[v1].range, memory_order_acquire);
        uint32_t c0 = HelixFj_UnpackCur(p0), e0 = HelixFj_UnpackEnd(p0);
        uint32_t c1 = HelixFj_UnpackCur(p1), e1 = HelixFj_UnpackEnd(p1);
        uint32_t r0 = (e0 > c0) ? (e0 - c0) : 0U;
        uint32_t r1 = (e1 > c1) ? (e1 - c1) : 0U;
        int chosen = (r1 > r0) ? v1 : v0;
        uint64_t chosenP = (r1 > r0) ? p1 : p0;
        uint32_t chosenR = (r1 > r0) ? r1 : r0;
        if (chosenR >= 2U &&
            helixFjAttemptBisect(pool, chosen, selfSlot, chosenP)) {
            return true;
        }
        if (r0 < 2U) {
            mask &= ~(1ULL << (unsigned)v0);
        }
        if (r1 < 2U) {
            mask &= ~(1ULL << (unsigned)v1);
        }
        nActive = HelixSwar_Popcount64(mask);
    }

    while (mask != 0ULL) {
        int v = (int)HelixSwar_Ctz64(mask);
        mask &= mask - 1ULL;
        uint64_t p =
            atomic_load_explicit(&pool->slots[v].range, memory_order_acquire);
        uint32_t c = HelixFj_UnpackCur(p), e = HelixFj_UnpackEnd(p);
        if (e > c && (e - c) >= 2U &&
            helixFjAttemptBisect(pool, v, selfSlot, p)) {
            return true;
        }
    }
    return false;
}

// NUMA-local-first Bitmap-Guided P2C half-steal:
// 1. Fails closed if `selfWorkerId` has no slot or still holds unclaimed units.
// 2. O(1) 1-cycle exit when `activeMask == 0`.
// 3. Steals strictly from same-NUMA/L3 peers (`activeMask & domainMasks[dom]`)
//    FIRST so multi-socket & multi-CCX servers keep memory bandwidth local,
//    publishing the stolen half directly into `selfSlot` for
//    `HelixFj_ClaimOwn`.
// 4. Falls back to remote domains ONLY when the local domain is exhausted.
static inline bool HelixFj_TryStealHalfNuma(HelixFjPool *pool, int selfWorkerId,
                                            uint8_t selfDomain) {
    int selfSlot = HelixFj_SlotIndex(selfWorkerId);
    if (UNLIKELY(selfSlot < 0)) {
        return false;
    }
    uint64_t ownRange = atomic_load_explicit(&pool->slots[selfSlot].range,
                                             memory_order_relaxed);
    if (UNLIKELY(HelixFj_UnpackCur(ownRange) < HelixFj_UnpackEnd(ownRange))) {
        return false;
    }
    uint64_t selfBit = 1ULL << (unsigned)selfSlot;
    uint64_t active =
        atomic_load_explicit(&pool->activeMask, memory_order_acquire) &
        ~selfBit;
    if (active == 0ULL) {
        return false;
    }
    uint64_t domMask = atomic_load_explicit(
        &pool->domainMasks[selfDomain & HELIX_NUMA_DOMAIN_MASK],
        memory_order_relaxed);
    uint64_t localMask = active & domMask;
    if (localMask != 0ULL && helixFjStealFromMask(pool, selfSlot, localMask)) {
        return true;
    }
    uint64_t remoteMask = active & ~localMask;
    return helixFjStealFromMask(pool, selfSlot, remoteMask);
}

static inline bool HelixFj_TryStealHalf(HelixFjPool *pool, int selfWorkerId) {
    int selfSlot = HelixFj_SlotIndex(selfWorkerId);
    if (UNLIKELY(selfSlot < 0)) {
        return false;
    }
    uint8_t dom = HelixNuma_CurrentDomain(selfSlot);
    return HelixFj_TryStealHalfNuma(pool, selfWorkerId, dom);
}

#endif // HELIX_FORK_JOIN_H

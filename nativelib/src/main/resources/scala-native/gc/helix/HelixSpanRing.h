#ifndef HELIX_SPAN_RING_H
#define HELIX_SPAN_RING_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "HelixConstants.h"
#include "HelixFootprint.h"
#include "HelixForkJoin.h"
#include "HelixSwar.h"
#include "shared/ThreadUtil.h"

// =============================================================================
// Lock-Free Per-Worker [256] Local Span Ring + Delayed SPMC Spill (64 -> 16)
// + Single-Word `atomic_uint64_t spanWorkMask` (Go BSD-3-Clause Green Tea SOTA)
// =============================================================================
// Completely replaces the legacy mutex-guarded `HelixSpanQueue` (One-In-One-Out
// Invariant #12) to eliminate global span-queue lock contention across 16-64
// cores during Phase 1 / Full-STW Green Tea 8 KiB page-centric marking:
//   1. Zero-atomic thread-private `[256]` FIFO ring (`HelixSpanLocal`) in L1
//      for steady-state owner pushes & pops (0 atomics, 0 locks).
//   2. Delayed batch spill (`HELIX_SPAN_SPILL_PERIOD = 64 >
//      HELIX_SPAN_SPILL_MAX = 16`): every 64 local pushes, if the owner's
//      lock-free SPMC ring is empty, export up to 16 OLDEST spans into the SPMC
//      ring and set its bit in `spanWorkMask` — preserving FIFO aging for
//      `liveBitmap` coalescing while keeping sibling thieves fed lock-free.
//   3. Single-word 64-bit `spanWorkMask` + NUMA/L3 `domainMasks[16]` with P2C
//      FIFO batch stealing (up to 8 oldest spans per CAS), falling back to a
//      lossless overflow FIFO chunk list only for external producers
//      (co-running Young GC, mutator assist, STW roots) or extreme >384-span
//      bursts.
//   4. Lazily allocated in `HelixHeap_EnsureOldMetadata` (0 bytes for 0-GC
//      short-lived CLIs; async-signal-safe post-fork reset).
//
// Formally verified under RC11 & ARMv8 DPOR in:
//   `nativelib/src/test/formal/helix/genmc/span_ring_spmc_dpor.c`.

// Test/formal-only capacity overrides (e.g. GenMC RC11/ARMv8 DPOR shrinking
// ring sizes for bounded state-space exploration). Production builds MUST NOT
// define `HELIX_SPAN_RING_TEST_OVERRIDES`, keeping the exact 256B overflow
// chunk size class and fixed production ring capacities unconditionally locked.
#ifdef HELIX_SPAN_RING_TEST_OVERRIDES
#ifndef HELIX_FORMAL_TEST
#error                                                                         \
    "HELIX_SPAN_RING_TEST_OVERRIDES is restricted to formal tests (-DHELIX_FORMAL_TEST=1)"
#endif
#ifndef HELIX_SPAN_LOCAL_CAP
#define HELIX_SPAN_LOCAL_CAP 256U
#endif
#ifndef HELIX_SPAN_SPMC_CAP
#define HELIX_SPAN_SPMC_CAP 128U
#endif
#ifndef HELIX_SPAN_SPILL_PERIOD
#define HELIX_SPAN_SPILL_PERIOD 64U
#endif
#ifndef HELIX_SPAN_SPILL_MAX
#define HELIX_SPAN_SPILL_MAX 16U
#endif
#ifndef HELIX_SPAN_STEAL_BATCH_MAX
#define HELIX_SPAN_STEAL_BATCH_MAX 8U
#endif
#ifndef HELIX_SPAN_OVERFLOW_CHUNK_SIZE
#if UINTPTR_MAX == UINT64_MAX
#define HELIX_SPAN_OVERFLOW_CHUNK_SIZE 60U
#else
#define HELIX_SPAN_OVERFLOW_CHUNK_SIZE 62U
#endif
#endif
#ifndef HELIX_SPAN_OVERFLOW_FREE_CAP
#define HELIX_SPAN_OVERFLOW_FREE_CAP 256U
#endif
#else
#define HELIX_SPAN_LOCAL_CAP 256U
#define HELIX_SPAN_SPMC_CAP 128U
#define HELIX_SPAN_SPILL_PERIOD 64U
#define HELIX_SPAN_SPILL_MAX 16U
#define HELIX_SPAN_STEAL_BATCH_MAX 8U
#if UINTPTR_MAX == UINT64_MAX
#define HELIX_SPAN_OVERFLOW_CHUNK_SIZE 60U
#else
#define HELIX_SPAN_OVERFLOW_CHUNK_SIZE 62U
#endif
#define HELIX_SPAN_OVERFLOW_FREE_CAP 256U
#endif
#define HELIX_SPAN_LOCAL_MASK (HELIX_SPAN_LOCAL_CAP - 1U)
#define HELIX_SPAN_SPMC_MASK (HELIX_SPAN_SPMC_CAP - 1U)

_Static_assert((int64_t)(HELIX_SPAN_LOCAL_CAP) >= 2 &&
                   (HELIX_SPAN_LOCAL_CAP & (HELIX_SPAN_LOCAL_CAP - 1U)) == 0U,
               "HELIX_SPAN_LOCAL_CAP must be a power of 2 >= 2");
_Static_assert((int64_t)(HELIX_SPAN_SPMC_CAP) >= 2 &&
                   (HELIX_SPAN_SPMC_CAP & (HELIX_SPAN_SPMC_CAP - 1U)) == 0U,
               "HELIX_SPAN_SPMC_CAP must be a power of 2 >= 2");
_Static_assert((int64_t)(HELIX_SPAN_SPILL_PERIOD) >= 1 &&
                   (int64_t)(HELIX_SPAN_SPILL_MAX) >= 1 &&
                   (int64_t)(HELIX_SPAN_STEAL_BATCH_MAX) >= 1 &&
                   (int64_t)(HELIX_SPAN_OVERFLOW_CHUNK_SIZE) >= 1 &&
                   (int64_t)(HELIX_SPAN_OVERFLOW_FREE_CAP) >= 1,
               "HelixSpanRing spill/steal/chunk parameters must be >= 1");
_Static_assert(HELIX_SPAN_STEAL_BATCH_MAX <= HELIX_SPAN_SPMC_CAP &&
                   HELIX_SPAN_STEAL_BATCH_MAX <=
                       HELIX_SPAN_OVERFLOW_CHUNK_SIZE &&
                   HELIX_SPAN_SPILL_MAX <= HELIX_SPAN_SPMC_CAP &&
                   HELIX_SPAN_SPILL_PERIOD <= HELIX_SPAN_LOCAL_CAP &&
                   HELIX_SPAN_SPILL_MAX <= HELIX_SPAN_LOCAL_CAP &&
                   HELIX_SPAN_SPILL_MAX <= HELIX_SPAN_OVERFLOW_CHUNK_SIZE &&
                   (uint64_t)HELIX_SPAN_OVERFLOW_CHUNK_SIZE <=
                       (uint64_t)UINT16_MAX,
               "HelixSpanRing spill/steal bounds must stay homomorphic to "
               "production ring capacities and fit uint16_t head/tail cursors");

// Single-pass monotonic half-open cursor `[head, tail)` (`0 <= head <= tail <=
// HELIX_SPAN_OVERFLOW_CHUNK_SIZE`): `TryPopOne` advances `head` in O(1) without
// wrapping or shifting, and the chunk returns to `overflowFreeList` once
// `head == tail`.
typedef struct HelixSpanOverflowChunk {
    uint32_t spans[HELIX_SPAN_OVERFLOW_CHUNK_SIZE];
    uint16_t head;
    uint16_t tail;
    struct HelixSpanOverflowChunk *next;
} HelixSpanOverflowChunk;

static inline uint32_t
HelixSpanOverflowChunk_Count(const HelixSpanOverflowChunk *c) {
    assert(c != NULL && c->tail >= c->head);
    return (uint32_t)(c->tail - c->head);
}

#ifndef HELIX_SPAN_RING_TEST_OVERRIDES
_Static_assert(sizeof(HelixSpanOverflowChunk) == 256U,
               "HelixSpanOverflowChunk must fit exact 256-byte size class");
#endif
_Static_assert(
    HELIX_FJ_MAX_SLOTS <= 64U,
    "64-bit spanWorkMask/domainMasks require HELIX_FJ_MAX_SLOTS <= 64");
_Static_assert(
    HELIX_SPAN_STEAL_BATCH_MAX <= HELIX_SPAN_LOCAL_CAP &&
        HELIX_SPAN_OVERFLOW_CHUNK_SIZE <= HELIX_SPAN_LOCAL_CAP,
    "local span ring must absorb full steal/overflow refill batches");

typedef struct HelixSpanSpmcSlot {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t head;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t tail;
    // Owner-private P2C PRNG state and shadow-cached `head` isolated on their
    // own 64B cache line so owner updates never dirty `tail`'s line polled by
    // concurrent thieves (0 extra cache lines; reloads `head` with `acquire`
    // before any wraparound overwrite).
    _Alignas(HELIX_CACHE_LINE_SIZE) uint64_t p2cRng;
    uint64_t cachedHead;
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) buf[HELIX_SPAN_SPMC_CAP];
} HelixSpanSpmcSlot;

typedef struct HelixSpanRingPool {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t spanWorkMask;
    _Alignas(HELIX_CACHE_LINE_SIZE)
        atomic_uint_fast64_t domainMasks[HELIX_NUMA_MAX_DOMAINS];
    _Alignas(HELIX_CACHE_LINE_SIZE) mutex_t overflowLock;
    HelixSpanOverflowChunk *overflowHead;
    HelixSpanOverflowChunk *overflowTail;
    HelixSpanOverflowChunk *overflowFreeList;
    atomic_size_t overflowCount;
    size_t overflowFreeChunks;
    HelixSpanSpmcSlot slots[HELIX_FJ_MAX_SLOTS];
} HelixSpanRingPool;

// Out-of-line creation/destruction in `HelixHeap.c` (strict ISO C11 headers).
HelixSpanRingPool *HelixSpanRingPool_Create(void);
void HelixSpanRingPool_Destroy(HelixSpanRingPool *pool);

static inline void HelixSpanRingPool_ResetDomains(HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return;
    }
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_store_explicit(&pool->domainMasks[d], 0ULL,
                              memory_order_release);
    }
}

static inline uint8_t HelixSpanRingPool_RegisterDomain(HelixSpanRingPool *pool,
                                                       int workerId) {
    if (pool == NULL) {
        return 0U;
    }
    int slotIdx = HelixFj_SlotIndex(workerId);
    if (slotIdx < 0 || slotIdx >= (int)HELIX_FJ_MAX_SLOTS) {
        return 0U;
    }
    uint8_t dom = HelixNuma_CurrentDomain(slotIdx) & HELIX_NUMA_DOMAIN_MASK;
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    atomic_fetch_or_explicit(&pool->domainMasks[dom], bit,
                             memory_order_release);
    return dom;
}

static inline HelixSpanOverflowChunk *
helixSpanOverflowAllocChunk(HelixSpanRingPool *pool) {
    HelixSpanOverflowChunk *c = NULL;
    mutex_lock(&pool->overflowLock);
    if (pool->overflowFreeList != NULL) {
        c = pool->overflowFreeList;
        pool->overflowFreeList = c->next;
        pool->overflowFreeChunks--;
    }
    mutex_unlock(&pool->overflowLock);
    if (c == NULL) {
        c = (HelixSpanOverflowChunk *)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixSpanOverflowChunk));
        if (c == NULL) {
            abort();
        }
    }
    c->head = 0U;
    c->tail = 0U;
    c->next = NULL;
    return c;
}

static inline void helixSpanOverflowRecycleChunk(HelixSpanRingPool *pool,
                                                 HelixSpanOverflowChunk *c) {
    mutex_lock(&pool->overflowLock);
    c->head = 0U;
    c->tail = 0U;
    c->next = NULL;
    if (pool->overflowFreeChunks < HELIX_SPAN_OVERFLOW_FREE_CAP) {
        c->next = pool->overflowFreeList;
        pool->overflowFreeList = c;
        pool->overflowFreeChunks++;
        mutex_unlock(&pool->overflowLock);
    } else {
        mutex_unlock(&pool->overflowLock);
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                            sizeof(HelixSpanOverflowChunk));
    }
}

static inline void helixSpanOverflowPushArray(HelixSpanRingPool *pool,
                                              const uint32_t *spans,
                                              uint32_t count) {
    if (pool == NULL || count == 0U) {
        return;
    }
    uint32_t off = 0U;
    mutex_lock(&pool->overflowLock);
    while (off < count) {
        HelixSpanOverflowChunk *tail = pool->overflowTail;
        if (tail != NULL &&
            (uint32_t)tail->tail < HELIX_SPAN_OVERFLOW_CHUNK_SIZE) {
            uint32_t room =
                HELIX_SPAN_OVERFLOW_CHUNK_SIZE - (uint32_t)tail->tail;
            uint32_t rem = count - off;
            uint32_t fill = rem < room ? rem : room;
            uint32_t base = (uint32_t)tail->tail;
            for (uint32_t i = 0U; i < fill; i++) {
                tail->spans[base + i] = spans[off + i];
            }
            tail->tail = (uint16_t)(base + fill);
            atomic_fetch_add_explicit(&pool->overflowCount, fill,
                                      memory_order_release);
            off += fill;
            if (off >= count) {
                break;
            }
        }
        uint32_t batch = count - off;
        if (batch > HELIX_SPAN_OVERFLOW_CHUNK_SIZE) {
            batch = HELIX_SPAN_OVERFLOW_CHUNK_SIZE;
        }
        HelixSpanOverflowChunk *c = pool->overflowFreeList;
        if (c != NULL) {
            pool->overflowFreeList = c->next;
            pool->overflowFreeChunks--;
        } else {
            mutex_unlock(&pool->overflowLock);
            c = (HelixSpanOverflowChunk *)HelixFootprint_Malloc(
                HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                sizeof(HelixSpanOverflowChunk));
            if (c == NULL) {
                abort();
            }
            mutex_lock(&pool->overflowLock);
            // Re-check tail room in case a sibling appended a fresh chunk
            // while we allocated outside overflowLock.
            if (pool->overflowTail != NULL &&
                (uint32_t)pool->overflowTail->tail <
                    HELIX_SPAN_OVERFLOW_CHUNK_SIZE) {
                if (pool->overflowFreeChunks < HELIX_SPAN_OVERFLOW_FREE_CAP) {
                    c->head = 0U;
                    c->tail = 0U;
                    c->next = pool->overflowFreeList;
                    pool->overflowFreeList = c;
                    pool->overflowFreeChunks++;
                } else {
                    mutex_unlock(&pool->overflowLock);
                    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                                        sizeof(HelixSpanOverflowChunk));
                    mutex_lock(&pool->overflowLock);
                }
                continue;
            }
        }
        for (uint32_t i = 0U; i < batch; i++) {
            c->spans[i] = spans[off + i];
        }
        c->head = 0U;
        c->tail = (uint16_t)batch;
        c->next = NULL;
        if (pool->overflowTail != NULL) {
            pool->overflowTail->next = c;
        } else {
            pool->overflowHead = c;
        }
        pool->overflowTail = c;
        atomic_fetch_add_explicit(&pool->overflowCount, batch,
                                  memory_order_release);
        off += batch;
    }
    mutex_unlock(&pool->overflowLock);
}

static inline void HelixSpanRingPool_PushOne(HelixSpanRingPool *pool,
                                             uint32_t spanId) {
    helixSpanOverflowPushArray(pool, &spanId, 1U);
}

static inline HelixSpanOverflowChunk *
helixSpanOverflowPopChunk(HelixSpanRingPool *pool) {
    if (atomic_load_explicit(&pool->overflowCount, memory_order_acquire) ==
        0U) {
        return NULL;
    }
    mutex_lock(&pool->overflowLock);
    HelixSpanOverflowChunk *c = pool->overflowHead;
    if (c != NULL) {
        pool->overflowHead = c->next;
        if (pool->overflowHead == NULL) {
            pool->overflowTail = NULL;
        }
        c->next = NULL;
        assert(c->tail >= c->head);
        size_t rem = (size_t)(c->tail - c->head);
        atomic_fetch_sub_explicit(&pool->overflowCount, rem,
                                  memory_order_release);
    }
    mutex_unlock(&pool->overflowLock);
    return c;
}

static inline bool HelixSpanRingPool_HasWork(const HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return false;
    }
    if (atomic_load_explicit(&pool->overflowCount, memory_order_acquire) > 0U) {
        return true;
    }
    return atomic_load_explicit(&pool->spanWorkMask, memory_order_acquire) !=
           0ULL;
}

static inline size_t
HelixSpanRingPool_EstimateWorkUnits(const HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return 0U;
    }
    size_t ov =
        atomic_load_explicit(&pool->overflowCount, memory_order_acquire);
    size_t units = (ov + HELIX_SPAN_OVERFLOW_CHUNK_SIZE - 1U) /
                   HELIX_SPAN_OVERFLOW_CHUNK_SIZE;
    uint64_t mask =
        atomic_load_explicit(&pool->spanWorkMask, memory_order_acquire);
    units += (size_t)HelixSwar_Popcount64(mask);
    return units;
}

// Quiesced emptiness check (phase boundaries & unit tests): inspects overflow
// and every SPMC slot defensively.
static inline bool HelixSpanRingPool_IsEmpty(HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return true;
    }
    if (atomic_load_explicit(&pool->overflowCount, memory_order_acquire) > 0U) {
        return false;
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        uint64_t h =
            atomic_load_explicit(&pool->slots[i].head, memory_order_acquire);
        uint64_t t =
            atomic_load_explicit(&pool->slots[i].tail, memory_order_acquire);
        if (h < t) {
            return false;
        }
    }
    return true;
}

// Quiesced full clear (Init-Old-Mark, Full STW, unit tests).
static inline void HelixSpanRingPool_Clear(HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return;
    }
    HelixSpanOverflowChunk *c;
    while ((c = helixSpanOverflowPopChunk(pool)) != NULL) {
        helixSpanOverflowRecycleChunk(pool, c);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_store_explicit(&pool->slots[i].head, 0ULL, memory_order_relaxed);
        atomic_store_explicit(&pool->slots[i].tail, 0ULL, memory_order_relaxed);
        pool->slots[i].cachedHead = 0ULL;
    }
    atomic_store_explicit(&pool->spanWorkMask, 0ULL, memory_order_release);
    HelixSpanRingPool_ResetDomains(pool);
}

// Async-signal-safe post-fork reset (zero malloc / zero free).
static inline void HelixSpanRingPool_ResetAfterFork(HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return;
    }
    mutex_init(&pool->overflowLock);
    pool->overflowHead = NULL;
    pool->overflowTail = NULL;
    pool->overflowFreeList = NULL;
    atomic_store_explicit(&pool->overflowCount, 0U, memory_order_relaxed);
    pool->overflowFreeChunks = 0U;
    atomic_store_explicit(&pool->spanWorkMask, 0ULL, memory_order_relaxed);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_store_explicit(&pool->domainMasks[d], 0ULL,
                              memory_order_relaxed);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_store_explicit(&pool->slots[i].head, 0ULL, memory_order_relaxed);
        atomic_store_explicit(&pool->slots[i].tail, 0ULL, memory_order_relaxed);
        pool->slots[i].p2cRng = 0ULL;
        pool->slots[i].cachedHead = 0ULL;
    }
}

// =============================================================================
// Lock-Free SPMC Ring Operations (Owner Push Batch + FIFO Steal/Pop Batch)
// =============================================================================
static inline uint32_t helixSpanSpmcPushBatch(HelixSpanRingPool *pool,
                                              int slotIdx, const uint32_t *ring,
                                              uint32_t ringHead,
                                              uint32_t ringMask,
                                              uint32_t count) {
    HelixSpanSpmcSlot *s = &pool->slots[slotIdx];
    uint64_t t = atomic_load_explicit(&s->tail, memory_order_relaxed);
    uint64_t h = s->cachedHead;
    uint64_t used = (t >= h) ? (t - h) : (uint64_t)HELIX_SPAN_SPMC_CAP;
    if (UNLIKELY(used + (uint64_t)count > (uint64_t)HELIX_SPAN_SPMC_CAP)) {
        h = atomic_load_explicit(&s->head, memory_order_acquire);
        s->cachedHead = h;
        used = (t >= h) ? (t - h) : (uint64_t)HELIX_SPAN_SPMC_CAP;
        if (used >= (uint64_t)HELIX_SPAN_SPMC_CAP) {
            return 0U;
        }
    }
    uint32_t freeSlots = (uint32_t)((uint64_t)HELIX_SPAN_SPMC_CAP - used);
    uint32_t n = count < freeSlots ? count : freeSlots;
    for (uint32_t i = 0U; i < n; i++) {
        uint32_t val = ring[(ringHead + i) & ringMask];
        atomic_store_explicit(&s->buf[(t + i) & HELIX_SPAN_SPMC_MASK], val,
                              memory_order_relaxed);
    }
    // `seq_cst` pair with stealer's `fetch_and(~bit, seq_cst)` -> `load(tail,
    // seq_cst)` Dekker recheck guarantees `spanWorkMask` never loses a spill.
    atomic_store_explicit(&s->tail, t + (uint64_t)n, memory_order_seq_cst);
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    atomic_fetch_or_explicit(&pool->spanWorkMask, bit, memory_order_seq_cst);
    return n;
}

static inline void helixSpanSpmcMaybeClearMaskBit(HelixSpanRingPool *pool,
                                                  int victimSlot) {
    HelixSpanSpmcSlot *s = &pool->slots[victimSlot];
    uint64_t bit = 1ULL << (unsigned)victimSlot;
    if ((atomic_load_explicit(&pool->spanWorkMask, memory_order_relaxed) &
         bit) == 0ULL) {
        return;
    }
    atomic_fetch_and_explicit(&pool->spanWorkMask, ~bit, memory_order_seq_cst);
    uint64_t t2 = atomic_load_explicit(&s->tail, memory_order_seq_cst);
    uint64_t h2 = atomic_load_explicit(&s->head, memory_order_seq_cst);
    if (h2 < t2) {
        atomic_fetch_or_explicit(&pool->spanWorkMask, bit,
                                 memory_order_seq_cst);
    }
}

static inline uint32_t
helixSpanSpmcPopBatchEx(HelixSpanRingPool *pool, int victimSlot, bool stealHalf,
                        uint32_t maxBatch, uint32_t *outBuf, bool *outEmptied) {
    HelixSpanSpmcSlot *s = &pool->slots[victimSlot];
    uint64_t h = atomic_load_explicit(&s->head, memory_order_acquire);
    for (;;) {
        uint64_t t = atomic_load_explicit(&s->tail, memory_order_acquire);
        if (h >= t) {
            helixSpanSpmcMaybeClearMaskBit(pool, victimSlot);
            if (outEmptied != NULL) {
                *outEmptied = true;
            }
            return 0U;
        }
        uint64_t avail = t - h;
        uint64_t want = avail;
        if (stealHalf) {
            want = avail >> 1;
            if (want == 0ULL) {
                want = 1ULL;
            }
        }
        uint32_t n = want > (uint64_t)maxBatch ? maxBatch : (uint32_t)want;
        for (uint32_t i = 0U; i < n; i++) {
            outBuf[i] = atomic_load_explicit(
                &s->buf[(h + (uint64_t)i) & HELIX_SPAN_SPMC_MASK],
                memory_order_relaxed);
        }
        if (atomic_compare_exchange_weak_explicit(&s->head, &h, h + (uint64_t)n,
                                                  memory_order_acq_rel,
                                                  memory_order_acquire)) {
            bool emptied = (h + (uint64_t)n >= t);
            if (emptied) {
                helixSpanSpmcMaybeClearMaskBit(pool, victimSlot);
            }
            if (outEmptied != NULL) {
                *outEmptied = emptied;
            }
            return n;
        }
    }
}

static inline uint32_t
helixSpanSpmcPopBatch(HelixSpanRingPool *pool, int victimSlot, bool stealHalf,
                      uint32_t outBuf[HELIX_SPAN_STEAL_BATCH_MAX]) {
    return helixSpanSpmcPopBatchEx(pool, victimSlot, stealHalf,
                                   HELIX_SPAN_STEAL_BATCH_MAX, outBuf, NULL);
}

// Bounded single-span pop for unattached proportional mutator assist: claims at
// most 1 oldest 8 KiB span from an active SPMC slot lock-free (1 CAS), or falls
// back to popping 1 element in O(1) via `c->head++` from `overflowHead` without
// over-stealing a full overflow chunk or shifting remaining elements.
static inline bool HelixSpanRingPool_TryPopOne(HelixSpanRingPool *pool,
                                               uint32_t *outSpanId) {
    if (pool == NULL || outSpanId == NULL) {
        return false;
    }
    uint64_t mask =
        atomic_load_explicit(&pool->spanWorkMask, memory_order_acquire);
    while (mask != 0ULL) {
        int v = (int)HelixSwar_Ctz64(mask);
        mask &= mask - 1ULL;
        if (helixSpanSpmcPopBatchEx(pool, v, false, 1U, outSpanId, NULL) > 0U) {
            return true;
        }
    }
    if (atomic_load_explicit(&pool->overflowCount, memory_order_acquire) ==
        0U) {
        return false;
    }
    HelixSpanOverflowChunk *freeChunk = NULL;
    bool got = false;
    mutex_lock(&pool->overflowLock);
    HelixSpanOverflowChunk *c = pool->overflowHead;
    if (c != NULL && c->head < c->tail) {
        *outSpanId = c->spans[c->head++];
        got = true;
        atomic_fetch_sub_explicit(&pool->overflowCount, 1U,
                                  memory_order_release);
        if (c->head == c->tail) {
            pool->overflowHead = c->next;
            if (pool->overflowHead == NULL) {
                pool->overflowTail = NULL;
            }
            c->head = 0U;
            c->tail = 0U;
            c->next = NULL;
            if (pool->overflowFreeChunks < HELIX_SPAN_OVERFLOW_FREE_CAP) {
                c->next = pool->overflowFreeList;
                pool->overflowFreeList = c;
                pool->overflowFreeChunks++;
            } else {
                freeChunk = c;
            }
        }
    }
    mutex_unlock(&pool->overflowLock);
    if (freeChunk != NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, freeChunk,
                            sizeof(HelixSpanOverflowChunk));
    }
    return got;
}

static inline uint64_t helixSpanSpmcDepth(const HelixSpanRingPool *pool,
                                          int slotIdx) {
    const HelixSpanSpmcSlot *s = &pool->slots[slotIdx];
    uint64_t t = atomic_load_explicit(&s->tail, memory_order_relaxed);
    uint64_t h = atomic_load_explicit(&s->head, memory_order_relaxed);
    return t > h ? (t - h) : 0ULL;
}

static inline uint32_t
helixSpanStealFromMask(HelixSpanRingPool *pool, int selfSlot, uint64_t mask,
                       uint32_t outBuf[HELIX_SPAN_STEAL_BATCH_MAX]) {
    if (mask == 0ULL) {
        return 0U;
    }
    uint32_t nActive = HelixSwar_Popcount64(mask);
    if (nActive == 1U) {
        int v = (int)HelixSwar_Ctz64(mask);
        return helixSpanSpmcPopBatch(pool, v, true, outBuf);
    }

    uint64_t localFallbackRng = 0ULL;
    uint64_t *rngPtr =
        (selfSlot >= 0) ? &pool->slots[selfSlot].p2cRng : &localFallbackRng;
    uint64_t s = HelixP2c_NextRand(rngPtr, selfSlot, mask);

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
        uint64_t d0 = helixSpanSpmcDepth(pool, v0);
        uint64_t d1 = helixSpanSpmcDepth(pool, v1);
        int chosen = (d1 > d0) ? v1 : v0;
        if (d0 > 0ULL || d1 > 0ULL) {
            uint32_t got = helixSpanSpmcPopBatch(pool, chosen, true, outBuf);
            if (got > 0U) {
                return got;
            }
        } else {
            helixSpanSpmcMaybeClearMaskBit(pool, v0);
            helixSpanSpmcMaybeClearMaskBit(pool, v1);
        }
        if (d0 == 0ULL) {
            mask &= ~(1ULL << (unsigned)v0);
        }
        if (d1 == 0ULL) {
            mask &= ~(1ULL << (unsigned)v1);
        }
        nActive = HelixSwar_Popcount64(mask);
    }

    while (mask != 0ULL) {
        int v = (int)HelixSwar_Ctz64(mask);
        mask &= mask - 1ULL;
        uint32_t got = helixSpanSpmcPopBatch(pool, v, true, outBuf);
        if (got > 0U) {
            return got;
        }
    }
    return 0U;
}

static inline uint32_t
helixSpanTryStealNuma(HelixSpanRingPool *pool, int selfSlot, uint8_t selfDomain,
                      uint32_t outBuf[HELIX_SPAN_STEAL_BATCH_MAX]) {
    if (pool == NULL) {
        return 0U;
    }
    uint64_t selfBit = (selfSlot >= 0 && selfSlot < (int)HELIX_FJ_MAX_SLOTS)
                           ? (1ULL << (unsigned)selfSlot)
                           : 0ULL;
    uint64_t active =
        atomic_load_explicit(&pool->spanWorkMask, memory_order_acquire) &
        ~selfBit;
    if (active == 0ULL) {
        return 0U;
    }
    uint64_t domMask = atomic_load_explicit(
        &pool->domainMasks[selfDomain & HELIX_NUMA_DOMAIN_MASK],
        memory_order_acquire);
    uint64_t localMask = active & domMask;
    if (localMask != 0ULL) {
        uint32_t got =
            helixSpanStealFromMask(pool, selfSlot, localMask, outBuf);
        if (got > 0U) {
            return got;
        }
    }
    uint64_t remoteMask = active & ~localMask;
    return helixSpanStealFromMask(pool, selfSlot, remoteMask, outBuf);
}

// =============================================================================
// Worker-Private [256] Zero-Atomic Local Span Ring (`HelixSpanLocal`)
// =============================================================================
typedef struct HelixSpanLocal {
    HelixSpanRingPool *pool;
    int slotIdx;
    uint8_t domain;
    bool mayHaveOwnSpill;
    bool mayHaveOwnOverflow;
    uint32_t frontPos;
    uint32_t frontLen;
    uint32_t head;
    uint32_t tail;
    uint32_t pushesSinceSpill;
    uint32_t frontBuf[HELIX_SPAN_OVERFLOW_CHUNK_SIZE];
    uint32_t ring[HELIX_SPAN_LOCAL_CAP];
} HelixSpanLocal;

static inline void HelixSpanLocal_Init(HelixSpanLocal *ls,
                                       HelixSpanRingPool *pool) {
    ls->pool = pool;
    ls->slotIdx = -1;
    ls->domain = 0U;
    ls->mayHaveOwnSpill = false;
    ls->mayHaveOwnOverflow = false;
    ls->frontPos = 0U;
    ls->frontLen = 0U;
    ls->head = 0U;
    ls->tail = 0U;
    ls->pushesSinceSpill = 0U;
}

// Attach to the worker's exclusive SPMC slot (`workerId` in parallel Old/Full
// Mark ONLY — external producers such as co-running Young GC, mutator assist,
// and STW roots stay unattached via `HelixSpanLocal_Init`).
static inline void HelixSpanLocal_InitAttached(HelixSpanLocal *ls,
                                               HelixSpanRingPool *pool,
                                               int workerId) {
    HelixSpanLocal_Init(ls, pool);
    if (pool == NULL) {
        return;
    }
    int slot = HelixFj_SlotIndex(workerId);
    if (slot >= 0) {
        ls->slotIdx = slot;
        ls->domain = HelixSpanRingPool_RegisterDomain(pool, workerId);
    }
}

static inline uint32_t HelixSpanLocal_Count(const HelixSpanLocal *ls) {
    return (ls->frontLen - ls->frontPos) + (ls->tail - ls->head);
}

static inline void helixSpanLocalSpillOldestToOverflow(HelixSpanLocal *ls,
                                                       uint32_t count) {
    if (ls->pool == NULL || count == 0U) {
        return;
    }
    uint32_t avail = ls->tail - ls->head;
    if (count > avail) {
        count = avail;
    }
    if (count == 0U) {
        return;
    }
    uint32_t start = ls->head & HELIX_SPAN_LOCAL_MASK;
    uint32_t first = HELIX_SPAN_LOCAL_CAP - start;
    if (first >= count) {
        helixSpanOverflowPushArray(ls->pool, &ls->ring[start], count);
    } else {
        helixSpanOverflowPushArray(ls->pool, &ls->ring[start], first);
        helixSpanOverflowPushArray(ls->pool, &ls->ring[0], count - first);
    }
    ls->head += count;
    ls->mayHaveOwnOverflow = true;
}

static inline void helixSpanLocalSpillOldest(HelixSpanLocal *ls,
                                             uint32_t count) {
    if (ls->pool == NULL || count == 0U) {
        return;
    }
    uint32_t avail = ls->tail - ls->head;
    if (count > avail) {
        count = avail;
    }
    // Preserve strict total FIFO order `frontBuf < ownSpmc < overflow < ring`:
    // while older overflow chunks remain unpopped (`mayHaveOwnOverflow`), new
    // spills append behind `overflowTail` instead of jumping ahead in
    // `ownSpmc`.
    if (ls->slotIdx >= 0 && !ls->mayHaveOwnOverflow) {
        uint32_t pushed =
            helixSpanSpmcPushBatch(ls->pool, ls->slotIdx, ls->ring, ls->head,
                                   HELIX_SPAN_LOCAL_MASK, count);
        if (pushed > 0U) {
            ls->head += pushed;
            count -= pushed;
            ls->mayHaveOwnSpill = true;
        }
    }
    if (count > 0U) {
        helixSpanLocalSpillOldestToOverflow(ls, count);
    }
}

// Zero-atomic local push with Go Green Tea delayed spill (`64 -> 16`):
// Every 64 local pushes, if our SPMC ring is empty (and no older overflow wave
// is pending), export up to 16 oldest spans to SPMC (preserving FIFO aging
// while keeping idle thieves supplied). If the 256-slot local ring fills, spill
// half (128 oldest spans) to SPMC / overflow without dropping any span.
static inline void HelixSpanLocal_Push(HelixSpanLocal *ls, uint32_t spanId) {
    uint32_t count = ls->tail - ls->head;
    if (UNLIKELY(count == HELIX_SPAN_LOCAL_CAP)) {
        assert(ls->pool != NULL);
        helixSpanLocalSpillOldest(ls, HELIX_SPAN_LOCAL_CAP / 2U);
    }
    ls->ring[ls->tail & HELIX_SPAN_LOCAL_MASK] = spanId;
    ls->tail++;
    ls->pushesSinceSpill++;
    if (UNLIKELY(ls->pushesSinceSpill >= HELIX_SPAN_SPILL_PERIOD)) {
        ls->pushesSinceSpill = 0U;
        if (ls->pool != NULL) {
            uint32_t curCount = ls->tail - ls->head;
            if (ls->slotIdx >= 0 && !ls->mayHaveOwnOverflow) {
                if (helixSpanSpmcDepth(ls->pool, ls->slotIdx) == 0ULL &&
                    curCount >= 2U) {
                    uint32_t spill = curCount < HELIX_SPAN_SPILL_MAX
                                         ? curCount
                                         : HELIX_SPAN_SPILL_MAX;
                    uint32_t pushed = helixSpanSpmcPushBatch(
                        ls->pool, ls->slotIdx, ls->ring, ls->head,
                        HELIX_SPAN_LOCAL_MASK, spill);
                    if (pushed > 0U) {
                        ls->head += pushed;
                        ls->mayHaveOwnSpill = true;
                    }
                }
            } else if (curCount >= 2U) {
                uint32_t spill = curCount < HELIX_SPAN_SPILL_MAX
                                     ? curCount
                                     : HELIX_SPAN_SPILL_MAX;
                helixSpanLocalSpillOldestToOverflow(ls, spill);
            }
        }
    }
}

// Early startup fan-out pulse (zero shared cache-line reads when < 4 local
// spans): if sibling workers have no stealable work (`spanWorkMask == 0 &&
// overflowCount == 0`), expose up to 16 oldest local spans lock-free so multi-
// core workers scale immediately from t = 0.
static inline void HelixSpanLocal_ShareIfIdle(HelixSpanLocal *ls) {
    uint32_t count = ls->tail - ls->head;
    if (count < 4U || ls->pool == NULL) {
        return;
    }
    if (HelixSpanRingPool_HasWork(ls->pool)) {
        return;
    }
    uint32_t share = count >> 1;
    if (share > HELIX_SPAN_SPILL_MAX) {
        share = HELIX_SPAN_SPILL_MAX;
    }
    helixSpanLocalSpillOldest(ls, share);
}

// Strict chronological FIFO oldest-first pop (`frontBuf < ownSpmc < overflow <
// ring`):
//   1. Prefetched `frontBuf` fast path (0 atomics, 0 locks).
//   2. Reclaim oldest self-spilled batches from `ownSpmc` / `overflow` BEFORE
//      draining younger `ls->ring` entries so newly arrived `SINGLE` spans keep
//      their FIFO aging cushion and older spills never starve behind
//      `ls->ring`.
//   3. Owner-private `[256]` ring fast path (0 atomics, 0 shared reads when
//      `!mayHaveOwnSpill && !mayHaveOwnOverflow`).
//   4. Shared SPMC / overflow / NUMA-local P2C steal fallback when local empty.
// Pure read-only chronological FIFO lookahead (0 atomics, 0 compiler prefetch
// intrinsics, 0 shared reads, 0 state mutation — 100% Layer-6 GenMC Direct-
// Header safe). Returns true and writes the exact spanId that the very next
// local `HelixSpanLocal_Pop` will return when either `frontBuf` is non-empty
// or no older self-spilled/overflow batch sits ahead of `ls->ring`.
static inline bool HelixSpanLocal_PeekNext(const HelixSpanLocal *ls,
                                           uint32_t *outSpanId) {
    if (UNLIKELY(ls->frontPos < ls->frontLen)) {
        *outSpanId = ls->frontBuf[ls->frontPos];
        return true;
    }
    if (LIKELY(!ls->mayHaveOwnSpill && !ls->mayHaveOwnOverflow &&
               ls->head != ls->tail)) {
        *outSpanId = ls->ring[ls->head & HELIX_SPAN_LOCAL_MASK];
        return true;
    }
    return false;
}

static inline bool HelixSpanLocal_Pop(HelixSpanLocal *ls, uint32_t *outSpanId) {
    if (UNLIKELY(ls->frontPos < ls->frontLen)) {
        *outSpanId = ls->frontBuf[ls->frontPos++];
        return true;
    }

    uint32_t batch[HELIX_SPAN_STEAL_BATCH_MAX];
    if (UNLIKELY(ls->mayHaveOwnSpill)) {
        if (ls->pool != NULL && ls->slotIdx >= 0) {
            uint32_t ownBatch[HELIX_SPAN_SPILL_MAX];
            bool emptied = false;
            uint32_t n = helixSpanSpmcPopBatchEx(ls->pool, ls->slotIdx, false,
                                                 HELIX_SPAN_SPILL_MAX, ownBatch,
                                                 &emptied);
            if (emptied) {
                ls->mayHaveOwnSpill = false;
            }
            if (n > 0U) {
                *outSpanId = ownBatch[0];
                if (n > 1U) {
                    for (uint32_t i = 1U; i < n; i++) {
                        ls->frontBuf[i - 1U] = ownBatch[i];
                    }
                    ls->frontPos = 0U;
                    ls->frontLen = n - 1U;
                }
                return true;
            }
        }
        ls->mayHaveOwnSpill = false;
    }

    if (UNLIKELY(ls->mayHaveOwnOverflow)) {
        if (ls->pool != NULL) {
            HelixSpanOverflowChunk *ov = helixSpanOverflowPopChunk(ls->pool);
            if (ov != NULL) {
                assert(ov->head < ov->tail);
                uint32_t h = (uint32_t)ov->head;
                uint32_t t = (uint32_t)ov->tail;
                *outSpanId = ov->spans[h++];
                if (h < t) {
                    uint32_t rem = t - h;
                    for (uint32_t i = 0U; i < rem; i++) {
                        ls->frontBuf[i] = ov->spans[h + i];
                    }
                    ls->frontPos = 0U;
                    ls->frontLen = rem;
                }
                helixSpanOverflowRecycleChunk(ls->pool, ov);
                return true;
            }
        }
        ls->mayHaveOwnOverflow = false;
    }

    if (LIKELY(ls->head != ls->tail)) {
        *outSpanId = ls->ring[ls->head & HELIX_SPAN_LOCAL_MASK];
        ls->head++;
        return true;
    }
    if (ls->pool == NULL) {
        return false;
    }

    if (ls->slotIdx >= 0) {
        uint32_t n = helixSpanSpmcPopBatch(ls->pool, ls->slotIdx, false, batch);
        if (n > 0U) {
            *outSpanId = batch[0];
            for (uint32_t i = 1U; i < n; i++) {
                ls->ring[ls->tail & HELIX_SPAN_LOCAL_MASK] = batch[i];
                ls->tail++;
            }
            return true;
        }
    }

    HelixSpanOverflowChunk *ov = helixSpanOverflowPopChunk(ls->pool);
    if (ov != NULL) {
        assert(ov->head < ov->tail);
        uint32_t h = (uint32_t)ov->head;
        uint32_t t = (uint32_t)ov->tail;
        *outSpanId = ov->spans[h++];
        for (uint32_t i = h; i < t; i++) {
            ls->ring[ls->tail & HELIX_SPAN_LOCAL_MASK] = ov->spans[i];
            ls->tail++;
        }
        helixSpanOverflowRecycleChunk(ls->pool, ov);
        return true;
    }

    uint32_t stolen =
        helixSpanTryStealNuma(ls->pool, ls->slotIdx, ls->domain, batch);
    if (stolen > 0U) {
        *outSpanId = batch[0];
        for (uint32_t i = 1U; i < stolen; i++) {
            ls->ring[ls->tail & HELIX_SPAN_LOCAL_MASK] = batch[i];
            ls->tail++;
        }
        return true;
    }

    ov = helixSpanOverflowPopChunk(ls->pool);
    if (ov != NULL) {
        assert(ov->head < ov->tail);
        uint32_t h = (uint32_t)ov->head;
        uint32_t t = (uint32_t)ov->tail;
        *outSpanId = ov->spans[h++];
        for (uint32_t i = h; i < t; i++) {
            ls->ring[ls->tail & HELIX_SPAN_LOCAL_MASK] = ov->spans[i];
            ls->tail++;
        }
        helixSpanOverflowRecycleChunk(ls->pool, ov);
        return true;
    }

    return false;
}

// Flush remaining thread-private spans to the shared pool on pause, preemption,
// or worker exit. Unattached producers flush to `overflow`; attached workers
// push lock-free into own SPMC first and spill any excess to `overflow`.
static inline void HelixSpanLocal_Flush(HelixSpanLocal *ls) {
    uint32_t frontRem = ls->frontLen - ls->frontPos;
    uint32_t rem = ls->tail - ls->head;
    if ((frontRem == 0U && rem == 0U) || ls->pool == NULL) {
        ls->frontPos = 0U;
        ls->frontLen = 0U;
        ls->head = 0U;
        ls->tail = 0U;
        ls->pushesSinceSpill = 0U;
        ls->mayHaveOwnSpill = false;
        ls->mayHaveOwnOverflow = false;
        return;
    }
    if (frontRem > 0U) {
        if (ls->slotIdx >= 0 && !ls->mayHaveOwnOverflow) {
            uint32_t pushed =
                helixSpanSpmcPushBatch(ls->pool, ls->slotIdx, ls->frontBuf,
                                       ls->frontPos, ~0U, frontRem);
            ls->frontPos += pushed;
            frontRem -= pushed;
        }
        if (frontRem > 0U) {
            helixSpanOverflowPushArray(ls->pool, &ls->frontBuf[ls->frontPos],
                                       frontRem);
            ls->mayHaveOwnOverflow = true;
        }
        ls->frontPos = 0U;
        ls->frontLen = 0U;
    }
    if (rem > 0U) {
        if (ls->slotIdx >= 0) {
            helixSpanLocalSpillOldest(ls, rem);
        } else {
            helixSpanLocalSpillOldestToOverflow(ls, rem);
        }
    }
    ls->head = 0U;
    ls->tail = 0U;
    ls->pushesSinceSpill = 0U;
    ls->mayHaveOwnSpill = false;
    ls->mayHaveOwnOverflow = false;
}

#endif // defined(SCALANATIVE_GC_HELIX)

#endif // HELIX_SPAN_RING_H

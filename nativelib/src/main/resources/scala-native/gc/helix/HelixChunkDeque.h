#ifndef HELIX_CHUNK_DEQUE_H
#define HELIX_CHUNK_DEQUE_H

#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "HelixConstants.h"
#include "HelixSwar.h"
#include "HelixForkJoin.h"
#include "HelixWorkQueue.h"

// =============================================================================
// NUMA-Aware Chunk-Level Chase-Lev Lock-Free Work-Stealing Deque
// =============================================================================
// Implements the weak-memory-verified Chase-Lev deque (Le, Pop, Cohen,
// Nardelli — PPoPP '13, hardened for C++20/RC11 P0982R1 with
// `memory_order_release` on both Push and Pop `bottom` updates) at
// `HelixWorkChunk*` granularity
// (`HELIX_WORK_CHUNK_SIZE` = 254 objects per slot x 128 slots = 32,512 objects
// per worker, >2.0M across 64 slots):
//   - Owner Push/Pop: ZERO mutex locks, ZERO CAS on push and non-last pop;
//     `top` and `bottom` occupy disjoint hardware cache lines to prevent
//     thief/owner false sharing.
//   - Fixed power-of-2 ring buffer (128 chunk pointers): zero dynamic ring
//     resizing or hazard-pointer reclamation; rare >32k single-worker bursts
//     spill cleanly to the backing `HelixWorkQueue`.
//   - NUMA-Local-First P2C Stealing: 64-bit `activeMask` + `domainMasks[16]`
//     steals FIFO oldest chunks from same-NUMA/L3 peers FIRST (choosing the
//     deeper deque among 2 random local peers via P2C) before crossing NUMA
//     domains, and exits in 1 cycle when `activeMask == 0`.
//   - Lazy allocation: allocated out-of-line in `HelixHeap.c` only on first
//     Young/Old GC (0 bytes for 0-GC short-lived CLIs).
//
// Formally verified under RC11 & ARMv8 DPOR in:
//   `nativelib/src/test/formal/helix/genmc/chase_lev_chunk_dpor.c`.

#define HELIX_CL_CAP 128U
#define HELIX_CL_MASK (HELIX_CL_CAP - 1U)

typedef struct HelixChunkDequeSlot {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int_fast64_t top;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_int_fast64_t bottom;
    // Owner-private P2C PRNG state and shadow-cached `top` on `bottom`'s cache
    // line (0 extra cache lines; avoids cross-core `top` acquire loads on
    // non-full owner pushes while preserving RC11 acquire happens-before on
    // wraparound).
    uint64_t p2cRng;
    int64_t cachedTop;
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(HelixWorkChunk *) buf[HELIX_CL_CAP];
} HelixChunkDequeSlot;

typedef struct HelixChunkDequePool {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_uint_fast64_t activeMask;
    _Alignas(HELIX_CACHE_LINE_SIZE)
        atomic_uint_fast64_t domainMasks[HELIX_NUMA_MAX_DOMAINS];
    HelixChunkDequeSlot slots[HELIX_FJ_MAX_SLOTS];
} HelixChunkDequePool;

// Implemented out-of-line in `HelixHeap.c` to keep headers strict ISO C11
// (no `posix_memalign`/`_aligned_malloc` inside shared headers).
HelixChunkDequePool *HelixChunkDequePool_Create(void);
void HelixChunkDequePool_Destroy(HelixChunkDequePool *pool);

static inline void
HelixChunkDequePool_ResetMetadata(HelixChunkDequePool *pool) {
    if (pool == NULL) {
        return;
    }
    atomic_store_explicit(&pool->activeMask, 0ULL, memory_order_release);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_store_explicit(&pool->domainMasks[d], 0ULL,
                              memory_order_release);
    }
}

static inline void HelixChunkDequePool_ResetAll(HelixChunkDequePool *pool,
                                                HelixWorkQueue *recycleTo) {
    if (pool == NULL) {
        return;
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        HelixChunkDequeSlot *s = &pool->slots[i];
        int64_t t = atomic_load_explicit(&s->top, memory_order_relaxed);
        int64_t b = atomic_load_explicit(&s->bottom, memory_order_relaxed);
        while (t < b) {
            HelixWorkChunk *c = atomic_load_explicit(&s->buf[t & HELIX_CL_MASK],
                                                     memory_order_relaxed);
            if (c != NULL && recycleTo != NULL) {
                HelixWorkQueue_RecycleChunk(recycleTo, c);
            }
            atomic_store_explicit(&s->buf[t & HELIX_CL_MASK], NULL,
                                  memory_order_relaxed);
            t++;
        }
        atomic_store_explicit(&s->top, 0, memory_order_relaxed);
        atomic_store_explicit(&s->bottom, 0, memory_order_relaxed);
        s->cachedTop = 0;
    }
    HelixChunkDequePool_ResetMetadata(pool);
}

static inline uint8_t
HelixChunkDequePool_RegisterDomain(HelixChunkDequePool *pool, int workerId) {
    if (pool == NULL) {
        return 0U;
    }
    int slotIdx = HelixFj_SlotIndex(workerId);
    if (slotIdx < 0) {
        return 0U;
    }
    uint8_t dom = HelixNuma_CurrentDomain(slotIdx);
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    atomic_fetch_or_explicit(&pool->domainMasks[dom], bit,
                             memory_order_release);
    return dom;
}

static inline int64_t
helixChunkDequeDepthAcquire(const HelixChunkDequePool *pool, int slotIdx) {
    const HelixChunkDequeSlot *s = &pool->slots[slotIdx];
    int64_t t = atomic_load_explicit(&s->top, memory_order_acquire);
    int64_t b = atomic_load_explicit(&s->bottom, memory_order_acquire);
    return b > t ? (b - t) : 0;
}

static inline bool
HelixChunkDequePool_HasWork(const HelixChunkDequePool *pool) {
    if (pool == NULL) {
        return false;
    }
    uint64_t mask =
        atomic_load_explicit(&pool->activeMask, memory_order_acquire);
    while (mask != 0ULL) {
        int slot = (int)HelixSwar_Ctz64(mask);
        mask &= mask - 1ULL;
        if (helixChunkDequeDepthAcquire(pool, slot) > 0) {
            return true;
        }
    }
    return false;
}

static inline bool HelixChunkDeque_OwnerIsEmpty(const HelixChunkDequePool *pool,
                                                int slotIdx) {
    if (pool == NULL || slotIdx < 0) {
        return true;
    }
    const HelixChunkDequeSlot *s = &pool->slots[slotIdx];
    int64_t b = atomic_load_explicit(&s->bottom, memory_order_relaxed);
    int64_t t = atomic_load_explicit(&s->top, memory_order_relaxed);
    return b <= t;
}

// Owner-only lock-free push (PPoPP '13). Spills cleanly to `overflowQueue`
// (required non-NULL) if this worker already holds 128 queued chunks (32,512
// objects).
static inline void HelixChunkDeque_Push(HelixChunkDequePool *pool, int slotIdx,
                                        HelixWorkChunk *chunk,
                                        HelixWorkQueue *overflowQueue) {
    assert(overflowQueue != NULL);
    if (chunk == NULL || chunk->count == 0U) {
        if (chunk != NULL) {
            HelixWorkQueue_RecycleChunk(overflowQueue, chunk);
        }
        return;
    }
    if (pool == NULL || slotIdx < 0) {
        HelixWorkQueue_PushChunk(overflowQueue, chunk);
        return;
    }
    HelixChunkDequeSlot *s = &pool->slots[slotIdx];
    int64_t b = atomic_load_explicit(&s->bottom, memory_order_relaxed);
    if (UNLIKELY(b - s->cachedTop >= (int64_t)HELIX_CL_CAP)) {
        int64_t t = atomic_load_explicit(&s->top, memory_order_acquire);
        s->cachedTop = t;
        if (UNLIKELY(b - t >= (int64_t)HELIX_CL_CAP)) {
            HelixWorkQueue_PushChunk(overflowQueue, chunk);
            return;
        }
    }
    atomic_store_explicit(&s->buf[b & HELIX_CL_MASK], chunk,
                          memory_order_relaxed);
    // Release-store on `bottom` compiles to a single ARM64 `stlr` (faster than
    // `dmb ish + str`), zero extra barrier on x86_64, and gives TSan a direct
    // release->acquire happens-before edge into `helixChunkDequeStealOne`.
    atomic_store_explicit(&s->bottom, b + 1, memory_order_release);
    uint64_t bit = 1ULL << (unsigned)slotIdx;
    if ((atomic_load_explicit(&pool->activeMask, memory_order_relaxed) & bit) ==
        0ULL) {
        atomic_fetch_or_explicit(&pool->activeMask, bit, memory_order_release);
    }
}

// Owner-only lock-free LIFO pop (PPoPP '13). Clears owner's `activeMask` bit
// whenever the deque reaches empty so termination rendezvous never spins.
static inline HelixWorkChunk *HelixChunkDeque_Pop(HelixChunkDequePool *pool,
                                                  int slotIdx) {
    if (pool == NULL || slotIdx < 0) {
        return NULL;
    }
    HelixChunkDequeSlot *s = &pool->slots[slotIdx];
    int64_t b = atomic_load_explicit(&s->bottom, memory_order_relaxed) - 1;
    // Release store preserves C++20/RC11 happens-before for a thief whose
    // `load(bottom, acquire)` observes Pop's decremented `bottom` (P0982R1
    // removed same-thread relaxed stores from release sequences), verified by
    // GenMC RC11+ARMv8 DPOR and TSan.
    atomic_store_explicit(&s->bottom, b, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t t = atomic_load_explicit(&s->top, memory_order_relaxed);
    HelixWorkChunk *x = NULL;
    if (t <= b) {
        x = atomic_load_explicit(&s->buf[b & HELIX_CL_MASK],
                                 memory_order_relaxed);
        if (UNLIKELY(t == b)) {
            if (!atomic_compare_exchange_strong_explicit(
                    &s->top, &t, t + 1, memory_order_seq_cst,
                    memory_order_relaxed)) {
                x = NULL;
            }
            atomic_store_explicit(&s->bottom, b + 1, memory_order_relaxed);
            uint64_t bit = 1ULL << (unsigned)slotIdx;
            if ((atomic_load_explicit(&pool->activeMask, memory_order_relaxed) &
                 bit) != 0ULL) {
                atomic_fetch_and_explicit(&pool->activeMask, ~bit,
                                          memory_order_release);
            }
        }
    } else {
        atomic_store_explicit(&s->bottom, b + 1, memory_order_relaxed);
        uint64_t bit = 1ULL << (unsigned)slotIdx;
        if ((atomic_load_explicit(&pool->activeMask, memory_order_relaxed) &
             bit) != 0ULL) {
            atomic_fetch_and_explicit(&pool->activeMask, ~bit,
                                      memory_order_release);
        }
    }
    return x;
}

// Drain owner's remaining chunks back into `dstQueue` cleanly on pause,
// preemption yield, or task exit (100% thread-safe with concurrent thieves).
static inline void HelixChunkDeque_FlushOwner(HelixChunkDequePool *pool,
                                              int slotIdx,
                                              HelixWorkQueue *dstQueue) {
    if (pool == NULL || slotIdx < 0) {
        return;
    }
    HelixWorkChunk *c;
    while ((c = HelixChunkDeque_Pop(pool, slotIdx)) != NULL) {
        HelixWorkQueue_PushChunk(dstQueue, c);
    }
}

// Single-victim FIFO thief steal (PPoPP '13). Returns stolen chunk, or NULL if
// empty or CAS raced (caller retries another victim).
static inline HelixWorkChunk *helixChunkDequeStealOne(HelixChunkDequePool *pool,
                                                      int victimSlot) {
    HelixChunkDequeSlot *s = &pool->slots[victimSlot];
    int64_t t = atomic_load_explicit(&s->top, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&s->bottom, memory_order_acquire);
    if (t < b) {
        HelixWorkChunk *x = atomic_load_explicit(&s->buf[t & HELIX_CL_MASK],
                                                 memory_order_relaxed);
        if (atomic_compare_exchange_strong_explicit(&s->top, &t, t + 1,
                                                    memory_order_seq_cst,
                                                    memory_order_relaxed)) {
            return x;
        }
    }
    return NULL;
}

static inline int64_t helixChunkDequeDepth(const HelixChunkDequePool *pool,
                                           int slotIdx) {
    const HelixChunkDequeSlot *s = &pool->slots[slotIdx];
    int64_t b = atomic_load_explicit(&s->bottom, memory_order_relaxed);
    int64_t t = atomic_load_explicit(&s->top, memory_order_relaxed);
    return b > t ? (b - t) : 0;
}

static inline HelixWorkChunk *
helixChunkDequeStealFromMask(HelixChunkDequePool *pool, int selfSlot,
                             uint64_t mask) {
    if (mask == 0ULL) {
        return NULL;
    }
    uint32_t nActive = HelixSwar_Popcount64(mask);
    if (nActive == 1U) {
        int v = (int)HelixSwar_Ctz64(mask);
        return helixChunkDequeStealOne(pool, v);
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
        int64_t d0 = helixChunkDequeDepth(pool, v0);
        int64_t d1 = helixChunkDequeDepth(pool, v1);
        int chosen = (d1 > d0) ? v1 : v0;
        if ((d0 > 0 || d1 > 0)) {
            HelixWorkChunk *got = helixChunkDequeStealOne(pool, chosen);
            if (got != NULL) {
                return got;
            }
        }
        if (d0 <= 0) {
            mask &= ~(1ULL << (unsigned)v0);
        }
        if (d1 <= 0) {
            mask &= ~(1ULL << (unsigned)v1);
        }
        nActive = HelixSwar_Popcount64(mask);
    }

    while (mask != 0ULL) {
        int v = (int)HelixSwar_Ctz64(mask);
        mask &= mask - 1ULL;
        HelixWorkChunk *got = helixChunkDequeStealOne(pool, v);
        if (got != NULL) {
            return got;
        }
    }
    return NULL;
}

// NUMA-local-first P2C Chase-Lev chunk steal:
// 1. O(1) 1-cycle exit when `activeMask == 0`.
// 2. Steal strictly from same-NUMA/L3 peers FIRST (`activeMask & domainMasks`).
// 3. Fall back to remote domains ONLY when local NUMA peers are empty.
static inline HelixWorkChunk *
HelixChunkDeque_TryStealNuma(HelixChunkDequePool *pool, int selfSlot,
                             uint8_t selfDomain) {
    if (pool == NULL) {
        return NULL;
    }
    uint64_t selfBit = (selfSlot >= 0) ? (1ULL << (unsigned)selfSlot) : 0ULL;
    uint64_t active =
        atomic_load_explicit(&pool->activeMask, memory_order_acquire) &
        ~selfBit;
    if (active == 0ULL) {
        return NULL;
    }
    uint64_t domMask = atomic_load_explicit(
        &pool->domainMasks[selfDomain & HELIX_NUMA_DOMAIN_MASK],
        memory_order_relaxed);
    uint64_t localMask = active & domMask;
    if (localMask != 0ULL) {
        HelixWorkChunk *got =
            helixChunkDequeStealFromMask(pool, selfSlot, localMask);
        if (got != NULL) {
            return got;
        }
    }
    uint64_t remoteMask = active & ~localMask;
    return helixChunkDequeStealFromMask(pool, selfSlot, remoteMask);
}

// =============================================================================
// Local Thread-Private Work Stack with Optional Chase-Lev Deque Backing
// =============================================================================
// Uses a 1-chunk empty cache and half-chunk (127-item) overflow splitting.
// When attached to a `HelixChunkDequePool` (parallel Young Evac & Old/Full
// Mark), steady-state overflow pushes, early half-splits, owner LIFO pops, and
// NUMA-local-first P2C thief steals are lock-free; the backing `shared`
// `HelixWorkQueue` handles initial STW root chunks, phase-end `Flush`, and
// rare single-worker bursts exceeding 128 chunks (>32,512 objects).
typedef struct HelixLocalStack {
    HelixWorkQueue *shared;
    HelixWorkChunk *cur;
    HelixWorkChunk *emptyCache;
    HelixChunkDequePool *clPool;
    int clSlot;
    uint8_t clDomain;
} HelixLocalStack;

static inline void HelixLocalStack_Init(HelixLocalStack *ls,
                                        HelixWorkQueue *shared) {
    ls->shared = shared;
    ls->cur = NULL;
    ls->emptyCache = NULL;
    ls->clPool = NULL;
    ls->clSlot = -1;
    ls->clDomain = 0U;
}

static inline void HelixLocalStack_AttachDeque(HelixLocalStack *ls,
                                               HelixChunkDequePool *pool,
                                               int workerId) {
    assert(ls->clPool == NULL);
    if (pool == NULL || ls->clPool != NULL) {
        return;
    }
    int slot = HelixFj_SlotIndex(workerId);
    if (slot < 0) {
        return;
    }
    ls->clPool = pool;
    ls->clSlot = slot;
    ls->clDomain = HelixChunkDequePool_RegisterDomain(pool, workerId);
}

static inline HelixWorkChunk *
HelixLocalStack_TakeEmptyChunk(HelixLocalStack *ls) {
    if (ls->emptyCache != NULL) {
        HelixWorkChunk *chunk = ls->emptyCache;
        ls->emptyCache = NULL;
        chunk->count = 0;
        chunk->next = NULL;
        return chunk;
    }
    return HelixWorkQueue_AllocChunk(ls->shared);
}

static inline void HelixLocalStack_Push(HelixLocalStack *ls, void *item) {
    if (UNLIKELY(ls->cur == NULL)) {
        ls->cur = HelixLocalStack_TakeEmptyChunk(ls);
    }
    ls->cur->items[ls->cur->count++] = item;
    if (UNLIKELY(ls->cur->count == HELIX_WORK_CHUNK_SIZE)) {
        HelixWorkChunk *half = HelixLocalStack_TakeEmptyChunk(ls);
        const size_t split = HELIX_WORK_CHUNK_SIZE / 2;
        memcpy(half->items, ls->cur->items + split, split * sizeof(void *));
        half->count = split;
        ls->cur->count = split;
        if (ls->clPool != NULL) {
            HelixChunkDeque_Push(ls->clPool, ls->clSlot, half, ls->shared);
        } else {
            HelixWorkQueue_PushChunk(ls->shared, half);
        }
    }
}

static inline void *HelixLocalStack_Pop(HelixLocalStack *ls) {
    if (LIKELY(ls->cur != NULL && ls->cur->count > 0)) {
        return ls->cur->items[--ls->cur->count];
    }
    if (ls->cur != NULL) {
        if (ls->emptyCache == NULL) {
            ls->cur->next = NULL;
            ls->emptyCache = ls->cur;
        } else {
            HelixWorkQueue_RecycleChunk(ls->shared, ls->cur);
        }
        ls->cur = NULL;
    }
    if (ls->clPool != NULL) {
        // 1. Owner LIFO pop (L1/L2 warm, zero mutex locks).
        ls->cur = HelixChunkDeque_Pop(ls->clPool, ls->clSlot);
        // 2. Drain initial STW roots / overflow chunks from shared queue if
        //    non-empty (1 atomic load when empty).
        if (ls->cur == NULL && HelixWorkQueue_ChunkCount(ls->shared) > 0U) {
            ls->cur = HelixWorkQueue_PopChunk(ls->shared);
        }
        // 3. NUMA-local-first P2C FIFO steal from sibling Chase-Lev deques
        //    (zero mutex locks).
        if (ls->cur == NULL) {
            ls->cur = HelixChunkDeque_TryStealNuma(ls->clPool, ls->clSlot,
                                                   ls->clDomain);
        }
        // 4. Final re-check of shared queue for concurrent overflow publishes.
        if (ls->cur == NULL && HelixWorkQueue_ChunkCount(ls->shared) > 0U) {
            ls->cur = HelixWorkQueue_PopChunk(ls->shared);
        }
    } else {
        ls->cur = HelixWorkQueue_PopChunk(ls->shared);
    }
    if (ls->cur == NULL) {
        return NULL;
    }
    return ls->cur->items[--ls->cur->count];
}

static inline void HelixLocalStack_Flush(HelixLocalStack *ls) {
    if (ls->cur != NULL) {
        if (ls->cur->count > 0) {
            HelixWorkQueue_PushChunk(ls->shared, ls->cur);
        } else {
            HelixWorkQueue_RecycleChunk(ls->shared, ls->cur);
        }
        ls->cur = NULL;
    }
    if (ls->clPool != NULL) {
        HelixChunkDeque_FlushOwner(ls->clPool, ls->clSlot, ls->shared);
    }
    if (ls->emptyCache != NULL) {
        HelixWorkQueue_RecycleChunk(ls->shared, ls->emptyCache);
        ls->emptyCache = NULL;
    }
}

// Work-stealing half-split for multi-core object-stack tracing:
// Checks thread-local shareability first (zero shared cache-line traffic when
// <8 items or when our own Chase-Lev deque already exposes stealable chunks),
// then exposes the upper half lock-free into our Chase-Lev deque (or shared
// queue when unattached) so idle same-NUMA sibling workers steal in O(log P).
static inline void HelixLocalStack_ShareHalf(HelixLocalStack *ls) {
    if (ls->cur == NULL || ls->cur->count < 8U) {
        return;
    }
    if (ls->clPool != NULL) {
        if (!HelixChunkDeque_OwnerIsEmpty(ls->clPool, ls->clSlot)) {
            return;
        }
        if (HelixWorkQueue_ChunkCount(ls->shared) != 0U) {
            return;
        }
        size_t share = ls->cur->count / 2U;
        size_t keep = ls->cur->count - share;
        HelixWorkChunk *half = HelixLocalStack_TakeEmptyChunk(ls);
        memcpy(half->items, ls->cur->items + keep, share * sizeof(void *));
        half->count = share;
        ls->cur->count = keep;
        HelixChunkDeque_Push(ls->clPool, ls->clSlot, half, ls->shared);
        return;
    }
    if (HelixWorkQueue_ChunkCount(ls->shared) != 0U) {
        return;
    }
    size_t share = ls->cur->count / 2U;
    size_t keep = ls->cur->count - share;
    HelixWorkChunk *half = HelixLocalStack_TakeEmptyChunk(ls);
    memcpy(half->items, ls->cur->items + keep, share * sizeof(void *));
    half->count = share;
    ls->cur->count = keep;
    HelixWorkQueue_PushChunk(ls->shared, half);
}

#endif // HELIX_CHUNK_DEQUE_H

#ifndef HELIX_WORK_QUEUE_H
#define HELIX_WORK_QUEUE_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "HelixFootprint.h"
#ifdef HELIX_WORK_QUEUE_TEST_OVERRIDES
#ifndef HELIX_FORMAL_TEST
#error "HELIX_WORK_QUEUE_TEST_OVERRIDES is restricted to formal test kernels"
#endif
#include <pthread.h>
#include "HelixCacheLine.h"
#ifndef HELIX_REQUIRES
#define HELIX_REQUIRES(...)
#endif
#ifndef HELIX_CALLS_CHECKED
#define HELIX_CALLS_CHECKED
#endif
#ifndef NOINLINE
#if defined(__GNUC__) || defined(__clang__)
#define NOINLINE __attribute__((noinline))
#else
#define NOINLINE
#endif
#endif
typedef pthread_mutex_t helix_mutex_t;
static inline void helix_mutex_init(helix_mutex_t *m) {
    pthread_mutex_init(m, NULL);
}
static inline void helix_mutex_destroy(helix_mutex_t *m) {
    pthread_mutex_destroy(m);
}
static inline void helix_mutex_lock(helix_mutex_t *m) { pthread_mutex_lock(m); }
static inline bool helix_mutex_tryLock(helix_mutex_t *m) {
    return pthread_mutex_trylock(m) == 0;
}
static inline void helix_mutex_unlock(helix_mutex_t *m) {
    pthread_mutex_unlock(m);
}
#else
#include "HelixConstants.h"
#include "HelixSyncPrimitives.h"
#endif

// Striped lock-free MPSC chunked work queue (Caffeine StripedBuffer-inspired)
// for concurrent marking, young mark-and-copy, SATB overflow buffers, Old-LVB
// copy tracking, and weak reference discovery.
//
// Wave C2 architecture (zero global lock, zero global atomic counter):
//   - `HELIX_WORK_STRIPES` (4) cache-line-isolated MPSC stripes (`lanes[s]`):
//     each stripe owns its own lock-free Treiber `mpscHead` + `count` (one
//     producer-hot cache line), its own consumer `lock` + `head` (separate
//     consumer cache line), and its own lock-free ABA-free `freeCache` +
//     overflow `freeLock`/`freeList` (64 chunks/stripe = 256 total).
//   - Producer `PushChunk` is 100% lock-free and touches ONLY its stripe's
//     cache line (`lanes[s].count++` `seq_cst` before `lanes[s].mpscHead`
//     `release` CAS).
//   - Consumers `PopChunk` across disjoint stripes in parallel with zero
//     cross-stripe lock contention, stealing whole `mpscHead` chains in O(1)
//     via ABA-free `atomic_exchange(NULL, acquire)`.
//   - `HelixWorkQueue_ChunkCount` / `IsEmpty` sum the per-stripe counts with
//     zero locks and zero per-stripe underflow (verified by GenMC #22).

#ifdef HELIX_WORK_QUEUE_TEST_OVERRIDES
#ifndef HELIX_WORK_CHUNK_SIZE
#define HELIX_WORK_CHUNK_SIZE 4
#endif
#ifndef HELIX_WORK_STRIPES
#define HELIX_WORK_STRIPES 2U
#endif
#ifndef HELIX_WORK_FREE_CACHE_SLOTS
#define HELIX_WORK_FREE_CACHE_SLOTS 2U
#endif
#ifndef HELIX_WORK_FREE_LIST_CAP_PER_STRIPE
#define HELIX_WORK_FREE_LIST_CAP_PER_STRIPE 4U
#endif
#else
#define HELIX_WORK_CHUNK_SIZE 254
#define HELIX_WORK_STRIPES 4U
#define HELIX_WORK_FREE_CACHE_SLOTS 4U
#define HELIX_WORK_FREE_LIST_CAP_PER_STRIPE 32U
#endif

#define HELIX_WORK_STRIPE_MASK (HELIX_WORK_STRIPES - 1U)
_Static_assert((int64_t)(HELIX_WORK_STRIPES) >= 1,
               "HELIX_WORK_STRIPES must be >= 1");
_Static_assert((HELIX_WORK_STRIPES & HELIX_WORK_STRIPE_MASK) == 0U,
               "HELIX_WORK_STRIPES must be a power of two");
_Static_assert((int64_t)(HELIX_WORK_CHUNK_SIZE) >= 2 &&
                   ((HELIX_WORK_CHUNK_SIZE % 2) == 0),
               "HELIX_WORK_CHUNK_SIZE must be even and >= 2");
_Static_assert((int64_t)(HELIX_WORK_FREE_CACHE_SLOTS) >= 1,
               "HELIX_WORK_FREE_CACHE_SLOTS must be >= 1");
_Static_assert((int64_t)(HELIX_WORK_FREE_LIST_CAP_PER_STRIPE) >= 1,
               "HELIX_WORK_FREE_LIST_CAP_PER_STRIPE must be >= 1");

typedef struct HelixWorkChunk {
    void *items[HELIX_WORK_CHUNK_SIZE];
    size_t count;
    struct HelixWorkChunk *next;
} HelixWorkChunk;

#ifndef HELIX_WORK_QUEUE_TEST_OVERRIDES
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(HelixWorkChunk) == 2048,
               "HelixWorkChunk must fit exact 2048-byte power-of-2 size class");
#else
_Static_assert(sizeof(HelixWorkChunk) == 1024,
               "HelixWorkChunk must fit exact 1024-byte power-of-2 size class");
#endif
#endif
_Static_assert((HELIX_WORK_CHUNK_SIZE % 2) == 0,
               "HELIX_WORK_CHUNK_SIZE must be even for half-chunk splitting");

typedef struct HelixWorkStripe {
    // Producer-hot cache line: lock-free MPSC Treiber stack + exact stripe
    // chunk count + monotonic published-batch epoch + lock-free ABA-free chunk
    // recycling slots (56B on 64-bit, 32B on 32-bit — fits in 1 cache line).
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(HelixWorkChunk *) mpscHead;
    atomic_size_t count;
    atomic_uint_fast64_t pushEpochs;
    _Atomic(HelixWorkChunk *) freeCache[HELIX_WORK_FREE_CACHE_SLOTS];
    // Consumer / overflow cache line: completely isolated from producer pushes.
    _Alignas(HELIX_CACHE_LINE_SIZE) helix_mutex_t lock;
    HelixWorkChunk *head;
    helix_mutex_t freeLock;
    HelixWorkChunk *freeList;
    atomic_size_t freeChunkCount;
} HelixWorkStripe;

#ifndef HELIX_WORK_QUEUE_TEST_OVERRIDES
_Static_assert(offsetof(HelixWorkStripe, lock) == HELIX_CACHE_LINE_SIZE,
               "HelixWorkStripe producer-hot fields must fit in a single "
               "hardware cache line");
#endif

typedef struct HelixWorkQueue {
    HelixWorkStripe lanes[HELIX_WORK_STRIPES];
    // Open chunk used to batch single-item pushes (`HelixWorkQueue_PushItem`)
    // so one-element publishes (e.g. Window A/B Old copies) do not allocate a
    // full 254-entry chunk per item. Sealed into a stripe via `PushChunk` when
    // full, or drained by `PopChunk` once stripes are empty.
    _Alignas(HELIX_CACHE_LINE_SIZE) helix_mutex_t pushLock;
    HelixWorkChunk *pushChunk;
    atomic_size_t pushChunkCount;
    atomic_uint_fast64_t pushItemEpochs;
} HelixWorkQueue;

static inline uint32_t helixWorkStripeFromPtr(uintptr_t ptr,
                                              unsigned shiftBits) {
    uint32_t x =
        (uint32_t)(ptr >> shiftBits) ^ (uint32_t)(ptr >> (shiftBits + 7U));
    x ^= x >> 16;
    x *= 0x85ebca6bU;
    x ^= x >> 13;
    return x & HELIX_WORK_STRIPE_MASK;
}

static inline void HelixWorkQueue_Init(HelixWorkQueue *q) {
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
        HelixWorkStripe *lane = &q->lanes[s];
        atomic_init(&lane->mpscHead, NULL);
        atomic_init(&lane->count, 0U);
        atomic_init(&lane->pushEpochs, 0ULL);
        for (uint32_t i = 0U; i < HELIX_WORK_FREE_CACHE_SLOTS; i++) {
            atomic_init(&lane->freeCache[i], NULL);
        }
        helix_mutex_init(&lane->lock);
        lane->head = NULL;
        helix_mutex_init(&lane->freeLock);
        lane->freeList = NULL;
        atomic_init(&lane->freeChunkCount, 0U);
    }
    helix_mutex_init(&q->pushLock);
    q->pushChunk = NULL;
    atomic_init(&q->pushChunkCount, 0U);
    atomic_init(&q->pushItemEpochs, 0ULL);
}

// Async-signal-safe post-fork reset: reinitializes locks and discards parent-
// owned chunk pointers without invoking `free()` after multi-threaded `fork()`.
static inline void HelixWorkQueue_ResetAfterFork(HelixWorkQueue *q) {
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
        HelixWorkStripe *lane = &q->lanes[s];
        atomic_store_explicit(&lane->mpscHead, NULL, memory_order_relaxed);
        atomic_store_explicit(&lane->count, 0U, memory_order_relaxed);
        atomic_store_explicit(&lane->pushEpochs, 0ULL, memory_order_relaxed);
        for (uint32_t i = 0U; i < HELIX_WORK_FREE_CACHE_SLOTS; i++) {
            atomic_store_explicit(&lane->freeCache[i], NULL,
                                  memory_order_relaxed);
        }
        helix_mutex_init(&lane->lock);
        lane->head = NULL;
        helix_mutex_init(&lane->freeLock);
        lane->freeList = NULL;
        atomic_store_explicit(&lane->freeChunkCount, 0U, memory_order_relaxed);
    }
    helix_mutex_init(&q->pushLock);
    q->pushChunk = NULL;
    atomic_store_explicit(&q->pushChunkCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->pushItemEpochs, 0ULL, memory_order_relaxed);
}

static inline void HelixWorkQueue_Destroy(HelixWorkQueue *q) {
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
        HelixWorkStripe *lane = &q->lanes[s];
        HelixWorkChunk *c = atomic_exchange_explicit(&lane->mpscHead, NULL,
                                                     memory_order_relaxed);
        while (c != NULL) {
            HelixWorkChunk *next = c->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                                sizeof(HelixWorkChunk));
            c = next;
        }
        c = lane->head;
        while (c != NULL) {
            HelixWorkChunk *next = c->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                                sizeof(HelixWorkChunk));
            c = next;
        }
        c = lane->freeList;
        while (c != NULL) {
            HelixWorkChunk *next = c->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                                sizeof(HelixWorkChunk));
            c = next;
        }
        for (uint32_t i = 0U; i < HELIX_WORK_FREE_CACHE_SLOTS; i++) {
            HelixWorkChunk *cached = atomic_exchange_explicit(
                &lane->freeCache[i], NULL, memory_order_relaxed);
            if (cached != NULL) {
                HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, cached,
                                    sizeof(HelixWorkChunk));
            }
        }
        lane->head = NULL;
        lane->freeList = NULL;
        atomic_store_explicit(&lane->count, 0U, memory_order_relaxed);
        atomic_store_explicit(&lane->pushEpochs, 0ULL, memory_order_relaxed);
        atomic_store_explicit(&lane->freeChunkCount, 0U, memory_order_relaxed);
        helix_mutex_destroy(&lane->lock);
        helix_mutex_destroy(&lane->freeLock);
    }
    if (q->pushChunk != NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, q->pushChunk,
                            sizeof(HelixWorkChunk));
        q->pushChunk = NULL;
    }
    atomic_store_explicit(&q->pushChunkCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->pushItemEpochs, 0ULL, memory_order_relaxed);
    helix_mutex_destroy(&q->pushLock);
}

static NOINLINE HELIX_CALLS_CHECKED HelixWorkChunk *
helixWorkQueueAllocChunkCold(void) {
    HelixWorkChunk *chunk = (HelixWorkChunk *)HelixFootprint_Malloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixWorkChunk));
    if (chunk == NULL) {
        abort();
    }
    chunk->count = 0;
    chunk->next = NULL;
    return chunk;
}

static NOINLINE HELIX_CALLS_CHECKED void
helixWorkQueueFreeChunkCold(HelixWorkChunk *chunk) {
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, chunk,
                        sizeof(HelixWorkChunk));
}

static inline HelixWorkChunk *HelixWorkQueue_AllocChunk(HelixWorkQueue *q) {
    HelixWorkChunk *chunk = NULL;
    uint32_t start = helixWorkStripeFromPtr((uintptr_t)&chunk, 12U);
    // 1. Lock-free fast path: check caller's preferred stripe first, then
    //    siblings. Relaxed pre-check avoids write invalidations on empty slots.
    for (uint32_t k = 0U; k < HELIX_WORK_STRIPES; k++) {
        HelixWorkStripe *lane = &q->lanes[(start + k) & HELIX_WORK_STRIPE_MASK];
        for (uint32_t i = 0U; i < HELIX_WORK_FREE_CACHE_SLOTS; i++) {
            if (atomic_load_explicit(&lane->freeCache[i],
                                     memory_order_relaxed) != NULL) {
                chunk = atomic_exchange_explicit(&lane->freeCache[i], NULL,
                                                 memory_order_acquire);
                if (chunk != NULL) {
                    chunk->count = 0;
                    chunk->next = NULL;
                    return chunk;
                }
            }
        }
    }
    // 2. Overflow freeList path (per-stripe `freeLock`, never contends with
    //    consumer `PopChunk` `lane->lock`!).
    for (uint32_t k = 0U; k < HELIX_WORK_STRIPES; k++) {
        HelixWorkStripe *lane = &q->lanes[(start + k) & HELIX_WORK_STRIPE_MASK];
        if (atomic_load_explicit(&lane->freeChunkCount, memory_order_relaxed) ==
            0U) {
            continue;
        }
        helix_mutex_lock(&lane->freeLock);
        if (lane->freeList != NULL) {
            chunk = lane->freeList;
            lane->freeList = chunk->next;
            atomic_fetch_sub_explicit(&lane->freeChunkCount, 1U,
                                      memory_order_relaxed);
        }
        helix_mutex_unlock(&lane->freeLock);
        if (chunk != NULL) {
            chunk->count = 0;
            chunk->next = NULL;
            return chunk;
        }
    }
    return helixWorkQueueAllocChunkCold();
}

static inline void HelixWorkQueue_RecycleChunk(HelixWorkQueue *q,
                                               HelixWorkChunk *chunk) {
    chunk->count = 0;
    chunk->next = NULL;
    // Distribute recycled chunks by chunk address across all stripes so a
    // consumer worker feeds every producer stripe's lock-free `freeCache`.
    uint32_t s = helixWorkStripeFromPtr((uintptr_t)chunk, 10U);
    HelixWorkStripe *lane = &q->lanes[s];
    for (uint32_t i = 0U; i < HELIX_WORK_FREE_CACHE_SLOTS; i++) {
        if (atomic_load_explicit(&lane->freeCache[i], memory_order_relaxed) ==
            NULL) {
            HelixWorkChunk *expected = NULL;
            if (atomic_compare_exchange_strong_explicit(
                    &lane->freeCache[i], &expected, chunk, memory_order_release,
                    memory_order_relaxed)) {
                return;
            }
        }
    }
    if (atomic_load_explicit(&lane->freeChunkCount, memory_order_relaxed) >=
        HELIX_WORK_FREE_LIST_CAP_PER_STRIPE) {
        helixWorkQueueFreeChunkCold(chunk);
        return;
    }
    helix_mutex_lock(&lane->freeLock);
    if (atomic_load_explicit(&lane->freeChunkCount, memory_order_relaxed) <
        HELIX_WORK_FREE_LIST_CAP_PER_STRIPE) {
        chunk->next = lane->freeList;
        lane->freeList = chunk;
        atomic_fetch_add_explicit(&lane->freeChunkCount, 1U,
                                  memory_order_relaxed);
        helix_mutex_unlock(&lane->freeLock);
    } else {
        helix_mutex_unlock(&lane->freeLock);
        helixWorkQueueFreeChunkCold(chunk);
    }
}

// Release overflow free-list chunks back to libc outside STW (preserving the
// lock-free `freeCache` slots for hot steady-state reuse) so post-burst 2 KiB
// chunks do not pin multi-megabyte libc per-thread magazines / arenas in RSS.
static inline void HelixWorkQueue_TrimFreeLists(HelixWorkQueue *q) {
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
        HelixWorkStripe *lane = &q->lanes[s];
        if (atomic_load_explicit(&lane->freeChunkCount, memory_order_relaxed) ==
            0U) {
            continue;
        }
        helix_mutex_lock(&lane->freeLock);
        HelixWorkChunk *head = lane->freeList;
        lane->freeList = NULL;
        atomic_store_explicit(&lane->freeChunkCount, 0U, memory_order_relaxed);
        helix_mutex_unlock(&lane->freeLock);
        while (head != NULL) {
            HelixWorkChunk *next = head->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, head,
                                sizeof(HelixWorkChunk));
            head = next;
        }
    }
}

static inline void HelixWorkQueue_PushChunk(HelixWorkQueue *q,
                                            HelixWorkChunk *chunk) {
    if (chunk == NULL || chunk->count == 0) {
        if (chunk != NULL)
            HelixWorkQueue_RecycleChunk(q, chunk);
        return;
    }
    uint32_t s = helixWorkStripeFromPtr((uintptr_t)&chunk, 12U);
    HelixWorkStripe *lane = &q->lanes[s];
    // Increment stripe `count` BEFORE publishing `chunk` onto `mpscHead`:
    //   1. Guarantees `lane->count` never underflows when a consumer steals
    //      `chunk` via `atomic_exchange(&lane->mpscHead, NULL)` and decrements
    //      `lane->count` (`release` CAS synchronizes-with `acquire` exchange).
    //   2. `seq_cst` pairs with multi-core Dekker termination rendezvous.
    atomic_fetch_add_explicit(&lane->count, 1U, memory_order_seq_cst);
    atomic_fetch_add_explicit(&lane->pushEpochs, 1ULL, memory_order_release);
    HelixWorkChunk *oldHead =
        atomic_load_explicit(&lane->mpscHead, memory_order_relaxed);
    do {
        chunk->next = oldHead;
    } while (!atomic_compare_exchange_strong_explicit(
        &lane->mpscHead, &oldHead, chunk, memory_order_release,
        memory_order_relaxed));
}

static inline void helixWorkStripeSpliceMpscLocked(HelixWorkStripe *lane)
    HELIX_REQUIRES(&lane->lock) {
    HelixWorkChunk *stolen =
        atomic_exchange_explicit(&lane->mpscHead, NULL, memory_order_acquire);
    if (stolen == NULL) {
        return;
    }
    if (lane->head == NULL) {
        lane->head = stolen;
        return;
    }
    HelixWorkChunk *tail = stolen;
    while (tail->next != NULL) {
        tail = tail->next;
    }
    tail->next = lane->head;
    lane->head = stolen;
}

static inline HelixWorkChunk *helixWorkStripePopLocked(HelixWorkStripe *lane)
    HELIX_REQUIRES(&lane->lock) {
    HelixWorkChunk *chunk = lane->head;
    if (chunk == NULL) {
        HelixWorkChunk *stolen = atomic_exchange_explicit(&lane->mpscHead, NULL,
                                                          memory_order_acquire);
        if (stolen != NULL) {
            lane->head = stolen;
            chunk = stolen;
        }
    }
    if (chunk != NULL) {
        lane->head = chunk->next;
        chunk->next = NULL;
        atomic_fetch_sub_explicit(&lane->count, 1U, memory_order_release);
    }
    return chunk;
}

static inline HelixWorkChunk *HelixWorkQueue_PopChunk(HelixWorkQueue *q) {
    uint32_t start = helixWorkStripeFromPtr((uintptr_t)&start, 12U);
    // Pass 1 (Caffeine tryLock-first): scan non-empty stripes without blocking
    // behind another consumer so parallel GC workers spread onto free stripes.
    bool sawContended = false;
    for (uint32_t k = 0U; k < HELIX_WORK_STRIPES; k++) {
        HelixWorkStripe *lane = &q->lanes[(start + k) & HELIX_WORK_STRIPE_MASK];
        if (atomic_load_explicit(&lane->count, memory_order_acquire) == 0U) {
            continue;
        }
        if (!helix_mutex_tryLock(&lane->lock)) {
            sawContended = true;
            continue;
        }
        HelixWorkChunk *chunk = helixWorkStripePopLocked(lane);
        helix_mutex_unlock(&lane->lock);
        if (chunk != NULL) {
            return chunk;
        }
    }
    // Pass 2 (blocking fallback): only when all non-empty stripes were
    // momentarily held by sibling consumers, guaranteeing lossless draining.
    if (sawContended) {
        for (uint32_t k = 0U; k < HELIX_WORK_STRIPES; k++) {
            HelixWorkStripe *lane =
                &q->lanes[(start + k) & HELIX_WORK_STRIPE_MASK];
            if (atomic_load_explicit(&lane->count, memory_order_acquire) ==
                0U) {
                continue;
            }
            helix_mutex_lock(&lane->lock);
            HelixWorkChunk *chunk = helixWorkStripePopLocked(lane);
            helix_mutex_unlock(&lane->lock);
            if (chunk != NULL) {
                return chunk;
            }
        }
    }
    if (atomic_load_explicit(&q->pushChunkCount, memory_order_acquire) > 0U) {
        helix_mutex_lock(&q->pushLock);
        HelixWorkChunk *chunk = q->pushChunk;
        if (chunk != NULL) {
            q->pushChunk = NULL;
            chunk->next = NULL;
            atomic_store_explicit(&q->pushChunkCount, 0U, memory_order_release);
        }
        helix_mutex_unlock(&q->pushLock);
        return chunk;
    }
    return NULL;
}

static inline void HelixWorkQueue_PushItem(HelixWorkQueue *q, void *item) {
    HelixWorkChunk *discard = NULL;
    helix_mutex_lock(&q->pushLock);
    HelixWorkChunk *pc = q->pushChunk;
    bool newPushChunk = false;
    if (pc == NULL) {
        helix_mutex_unlock(&q->pushLock);
        HelixWorkChunk *fresh = HelixWorkQueue_AllocChunk(q);
        helix_mutex_lock(&q->pushLock);
        pc = q->pushChunk;
        if (pc == NULL) {
            fresh->count = 0;
            fresh->next = NULL;
            q->pushChunk = fresh;
            newPushChunk = true;
            pc = fresh;
        } else {
            discard = fresh;
        }
    }
    pc->items[pc->count++] = item;
    atomic_fetch_add_explicit(&q->pushItemEpochs, 1ULL, memory_order_release);
    if (pc->count == HELIX_WORK_CHUNK_SIZE) {
        // Publish full chunk to a lock-free stripe BEFORE clearing
        // `pushChunkCount` so `HelixWorkQueue_ChunkCount` never dips to 0.
        q->pushChunk = NULL;
        HelixWorkQueue_PushChunk(q, pc);
        atomic_store_explicit(&q->pushChunkCount, 0U, memory_order_release);
    } else if (newPushChunk) {
        atomic_store_explicit(&q->pushChunkCount, 1U, memory_order_seq_cst);
    }
    helix_mutex_unlock(&q->pushLock);
    if (discard != NULL) {
        HelixWorkQueue_RecycleChunk(q, discard);
    }
}

static inline void HelixWorkQueue_PushItems(HelixWorkQueue *q, void **items,
                                            size_t count) {
    if (items == NULL || count == 0U) {
        return;
    }
    if (count == 1U) {
        HelixWorkQueue_PushItem(q, items[0]);
        return;
    }
    size_t offset = 0;
    while (offset < count) {
        HelixWorkChunk *chunk = HelixWorkQueue_AllocChunk(q);
        size_t take = count - offset;
        if (take > HELIX_WORK_CHUNK_SIZE)
            take = HELIX_WORK_CHUNK_SIZE;
        memcpy(chunk->items, &items[offset], take * sizeof(void *));
        chunk->count = take;
        HelixWorkQueue_PushChunk(q, chunk);
        offset += take;
    }
}

static inline size_t HelixWorkQueue_ChunkCount(const HelixWorkQueue *q) {
    // `seq_cst` loads pair strictly with `seq_cst` `lane->count++` /
    // `pushChunkCount = 1` and worker Dekker termination rendezvous under RC11.
    size_t total =
        atomic_load_explicit(&q->pushChunkCount, memory_order_seq_cst);
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
        total += atomic_load_explicit(&q->lanes[s].count, memory_order_seq_cst);
    }
    return total;
}

// Monotonic published-batch counter summed across all lock-free producer
// stripes + `pushItemEpochs` (zero ABA, zero global RMW contention). Used by
// ragged SATB handshake convergence checks to verify zero new shared batches
// were published across a handshake epoch even if another consumer drained
// them concurrently.
static inline uint64_t
HelixWorkQueue_PublishedBatches(const HelixWorkQueue *q) {
    uint64_t total =
        atomic_load_explicit(&q->pushItemEpochs, memory_order_acquire);
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
        total +=
            atomic_load_explicit(&q->lanes[s].pushEpochs, memory_order_acquire);
    }
    return total;
}

static inline bool HelixWorkQueue_IsEmpty(const HelixWorkQueue *q) {
    return HelixWorkQueue_ChunkCount(q) == 0U;
}

static inline bool HelixWorkQueue_CountAtLeast(HelixWorkQueue *q,
                                               size_t threshold) {
    if (threshold == 0U)
        return true;
    if (HelixWorkQueue_ChunkCount(q) == 0U)
        return false;
    size_t total = 0U;
    if (atomic_load_explicit(&q->pushChunkCount, memory_order_acquire) > 0U) {
        helix_mutex_lock(&q->pushLock);
        if (q->pushChunk != NULL) {
            total += q->pushChunk->count;
        }
        helix_mutex_unlock(&q->pushLock);
        if (total >= threshold)
            return true;
    }
    for (uint32_t s = 0U; s < HELIX_WORK_STRIPES && total < threshold; s++) {
        HelixWorkStripe *lane = &q->lanes[s];
        if (atomic_load_explicit(&lane->count, memory_order_acquire) == 0U) {
            continue;
        }
        helix_mutex_lock(&lane->lock);
        helixWorkStripeSpliceMpscLocked(lane);
        for (HelixWorkChunk *c = lane->head; c != NULL && total < threshold;
             c = c->next) {
            total += c->count;
        }
        helix_mutex_unlock(&lane->lock);
    }
    return total >= threshold;
}

static inline void HelixWorkQueue_Clear(HelixWorkQueue *q) {
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(q)) != NULL) {
        HelixWorkQueue_RecycleChunk(q, chunk);
    }
}

// Local thread-private work stack (`HelixLocalStack`) with optional NUMA-aware
// chunk-level Chase-Lev lock-free work-stealing deque backing is defined in
// `HelixChunkDeque.h`, and lock-free Green Tea per-worker span rings
// (`HelixSpanRingPool` / `HelixSpanLocal`, retiring legacy `HelixSpanQueue`)
// are defined in `HelixSpanRing.h` (both included at the bottom of this
// header).

// =============================================================================
// Card-Aligned Huge Reference Array Slice Queue (Binary ForkJoin Strip-Mining)
// =============================================================================
// Splits huge `Object[]` arrays (> HELIX_ARRAY_SLICE_THRESHOLD elements) into
// card-aligned `[startIdx, endIdx)` slices so a single 2..512 MB array fans
// out across all GC workers in O(log N) halving steps with zero 512B card
// overlap between workers (zero CRDT CAS false sharing).

#define HELIX_ARRAY_SLICE_FLAG_VERIFIED ((uint8_t)(1U << 0))
#define HELIX_ARRAY_SLICE_FLAG_CRDT ((uint8_t)(1U << 1))

typedef struct HelixArraySlice {
    void *array;
    uint32_t startIdx;
    uint32_t endIdx;
    uint32_t srcRegion;
    uint8_t flags;
} HelixArraySlice;

#define HELIX_ARRAY_SLICE_CHUNK_SIZE 64U
#define HELIX_ARRAY_SLICE_FREE_CHUNK_CAP 64U

#ifdef HELIX_WORK_QUEUE_TEST_OVERRIDES
#ifndef HELIX_ARRAY_SLICE_RING_CAP
#define HELIX_ARRAY_SLICE_RING_CAP 4U
#endif
#elif defined(SCALANATIVE_GC_HELIX_NO_MMU) || (UINTPTR_MAX == UINT32_MAX)
#define HELIX_ARRAY_SLICE_RING_CAP 8U
#else
#define HELIX_ARRAY_SLICE_RING_CAP 64U
#endif
#define HELIX_ARRAY_SLICE_RING_MASK (HELIX_ARRAY_SLICE_RING_CAP - 1U)
_Static_assert((HELIX_ARRAY_SLICE_RING_CAP & HELIX_ARRAY_SLICE_RING_MASK) == 0U,
               "HELIX_ARRAY_SLICE_RING_CAP must be a power of two");

typedef struct HelixArraySliceRingSlot {
    atomic_size_t seq;
    HelixArraySlice item;
} HelixArraySliceRingSlot;

typedef struct HelixArraySliceChunk {
    HelixArraySlice items[HELIX_ARRAY_SLICE_CHUNK_SIZE];
    size_t count;
    struct HelixArraySliceChunk *next;
} HelixArraySliceChunk;

// Lock-free bounded MPMC sequence ring (Vyukov / io_uring head/tail cache-line
// isolation) with lossless mutex-guarded overflow chunks for rare >64-slice
// bursts. Steady-state multi-core huge `Object[]` bisection runs 100% lock-free
// and allocation-free with explicit field copies (GenMC-safe, zero memcpy).
typedef struct HelixArraySliceQueue {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t ringTail;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t ringHead;
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_size_t sliceCount;
    atomic_size_t overflowCount;
    _Alignas(HELIX_CACHE_LINE_SIZE)
        HelixArraySliceRingSlot ring[HELIX_ARRAY_SLICE_RING_CAP];
    _Alignas(HELIX_CACHE_LINE_SIZE) helix_mutex_t lock;
    HelixArraySliceChunk *head;
    HelixArraySliceChunk *freeList;
    size_t freeChunkCount;
} HelixArraySliceQueue;

static inline void helixArraySliceCopy(HelixArraySlice *dst,
                                       const HelixArraySlice *src) {
    dst->array = src->array;
    dst->startIdx = src->startIdx;
    dst->endIdx = src->endIdx;
    dst->srcRegion = src->srcRegion;
    dst->flags = src->flags;
}

static inline void HelixArraySliceQueue_Init(HelixArraySliceQueue *q) {
    atomic_init(&q->ringTail, 0U);
    atomic_init(&q->ringHead, 0U);
    atomic_init(&q->sliceCount, 0U);
    atomic_init(&q->overflowCount, 0U);
    for (size_t i = 0U; i < HELIX_ARRAY_SLICE_RING_CAP; i++) {
        atomic_init(&q->ring[i].seq, i);
        q->ring[i].item.array = NULL;
        q->ring[i].item.startIdx = 0U;
        q->ring[i].item.endIdx = 0U;
        q->ring[i].item.srcRegion = 0U;
        q->ring[i].item.flags = 0U;
    }
    helix_mutex_init(&q->lock);
    q->head = NULL;
    q->freeList = NULL;
    q->freeChunkCount = 0U;
}

static inline size_t HelixArraySliceQueue_Count(const HelixArraySliceQueue *q) {
    return atomic_load_explicit(&q->sliceCount, memory_order_seq_cst);
}

static inline bool HelixArraySliceQueue_IsEmpty(const HelixArraySliceQueue *q) {
    return HelixArraySliceQueue_Count(q) == 0U;
}

static inline bool helixArraySliceRingTryPush(HelixArraySliceQueue *q,
                                              const HelixArraySlice *slice) {
    size_t pos = atomic_load_explicit(&q->ringTail, memory_order_relaxed);
    for (;;) {
        HelixArraySliceRingSlot *s =
            &q->ring[pos & HELIX_ARRAY_SLICE_RING_MASK];
        size_t seq = atomic_load_explicit(&s->seq, memory_order_acquire);
        intptr_t diff = (intptr_t)seq - (intptr_t)pos;
        if (diff == 0) {
            if (atomic_compare_exchange_strong_explicit(
                    &q->ringTail, &pos, pos + 1U, memory_order_relaxed,
                    memory_order_relaxed)) {
                helixArraySliceCopy(&s->item, slice);
                // Publish `sliceCount++` (`seq_cst`) strictly BEFORE opening
                // `s->seq = pos + 1` (`release`) so consumers observing the
                // slot never underflow `sliceCount` and Dekker termination
                // rendezvous stays lossless under RC11/ARMv8.
                atomic_fetch_add_explicit(&q->sliceCount, 1U,
                                          memory_order_seq_cst);
                atomic_store_explicit(&s->seq, pos + 1U, memory_order_release);
                return true;
            }
        } else if (diff < 0) {
            return false;
        } else {
            pos = atomic_load_explicit(&q->ringTail, memory_order_relaxed);
        }
    }
}

static inline bool helixArraySliceRingTryPop(HelixArraySliceQueue *q,
                                             HelixArraySlice *outSlice) {
    size_t pos = atomic_load_explicit(&q->ringHead, memory_order_relaxed);
    for (;;) {
        HelixArraySliceRingSlot *s =
            &q->ring[pos & HELIX_ARRAY_SLICE_RING_MASK];
        size_t seq = atomic_load_explicit(&s->seq, memory_order_acquire);
        intptr_t diff = (intptr_t)seq - (intptr_t)(pos + 1U);
        if (diff == 0) {
            if (atomic_compare_exchange_strong_explicit(
                    &q->ringHead, &pos, pos + 1U, memory_order_relaxed,
                    memory_order_relaxed)) {
                helixArraySliceCopy(outSlice, &s->item);
                atomic_fetch_sub_explicit(&q->sliceCount, 1U,
                                          memory_order_acq_rel);
                atomic_store_explicit(&s->seq, pos + HELIX_ARRAY_SLICE_RING_CAP,
                                      memory_order_release);
                return true;
            }
        } else if (diff < 0) {
            return false;
        } else {
            pos = atomic_load_explicit(&q->ringHead, memory_order_relaxed);
        }
    }
}

static inline void HelixArraySliceQueue_Push(HelixArraySliceQueue *q,
                                             HelixArraySlice slice) {
    if (slice.array == NULL || slice.startIdx >= slice.endIdx) {
        return;
    }
    if (helixArraySliceRingTryPush(q, &slice)) {
        return;
    }
    HelixArraySliceChunk *discard = NULL;
    helix_mutex_lock(&q->lock);
    HelixArraySliceChunk *c = q->head;
    if (c == NULL || c->count == HELIX_ARRAY_SLICE_CHUNK_SIZE) {
        if (q->freeList != NULL) {
            c = q->freeList;
            q->freeList = c->next;
            q->freeChunkCount--;
            c->count = 0U;
            c->next = q->head;
            q->head = c;
        } else {
            helix_mutex_unlock(&q->lock);
            HelixArraySliceChunk *fresh =
                (HelixArraySliceChunk *)HelixFootprint_Malloc(
                    HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                    sizeof(HelixArraySliceChunk));
            if (fresh == NULL) {
                abort();
            }
            helix_mutex_lock(&q->lock);
            c = q->head;
            if (c == NULL || c->count == HELIX_ARRAY_SLICE_CHUNK_SIZE) {
                fresh->count = 0U;
                fresh->next = q->head;
                q->head = fresh;
                c = fresh;
            } else {
                discard = fresh;
            }
        }
    }
    helixArraySliceCopy(&c->items[c->count++], &slice);
    // Publish `overflowCount++` (`release`) strictly BEFORE `sliceCount++`
    // (`seq_cst`) so any concurrent `Pop` seeing `sliceCount > 0` on an empty
    // ring is guaranteed to observe `overflowCount > 0` (no spurious
    // false-negative pop) and RC11/ARMv8 Dekker termination stays lossless.
    atomic_fetch_add_explicit(&q->overflowCount, 1U, memory_order_release);
    atomic_fetch_add_explicit(&q->sliceCount, 1U, memory_order_seq_cst);
    helix_mutex_unlock(&q->lock);
    if (discard != NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, discard,
                            sizeof(HelixArraySliceChunk));
    }
}

static inline bool HelixArraySliceQueue_Pop(HelixArraySliceQueue *q,
                                            HelixArraySlice *outSlice) {
    if (HelixArraySliceQueue_Count(q) == 0U) {
        return false;
    }
    if (helixArraySliceRingTryPop(q, outSlice)) {
        return true;
    }
    if (atomic_load_explicit(&q->overflowCount, memory_order_acquire) == 0U) {
        return false;
    }
    HelixArraySliceChunk *toFree = NULL;
    bool got = false;
    helix_mutex_lock(&q->lock);
    HelixArraySliceChunk *c = q->head;
    if (c != NULL && c->count > 0U) {
        helixArraySliceCopy(outSlice, &c->items[--c->count]);
        got = true;
        // Decrement `sliceCount` (`acq_rel`) strictly BEFORE `overflowCount`
        // (`release`) — exact mirror of Push — preserving `overflowCount > 0`
        // whenever another overflow item remains visible via `sliceCount`.
        atomic_fetch_sub_explicit(&q->sliceCount, 1U, memory_order_acq_rel);
        atomic_fetch_sub_explicit(&q->overflowCount, 1U, memory_order_release);
        if (c->count == 0U) {
            q->head = c->next;
            c->next = NULL;
            if (q->freeChunkCount < HELIX_ARRAY_SLICE_FREE_CHUNK_CAP) {
                c->next = q->freeList;
                q->freeList = c;
                q->freeChunkCount++;
            } else {
                toFree = c;
            }
        }
    }
    helix_mutex_unlock(&q->lock);
    if (toFree != NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, toFree,
                            sizeof(HelixArraySliceChunk));
    }
    return got;
}

static inline void HelixArraySliceQueue_Clear(HelixArraySliceQueue *q) {
    HelixArraySlice dummy;
    while (HelixArraySliceQueue_Pop(q, &dummy)) {
    }
}

// Async-signal-safe post-fork reset: discards parent-owned heap chunks without
// invoking `free()` after multi-threaded `fork()`.
static inline void
HelixArraySliceQueue_ResetAfterFork(HelixArraySliceQueue *q) {
    atomic_store_explicit(&q->ringTail, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->ringHead, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->sliceCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->overflowCount, 0U, memory_order_relaxed);
    for (size_t i = 0U; i < HELIX_ARRAY_SLICE_RING_CAP; i++) {
        atomic_store_explicit(&q->ring[i].seq, i, memory_order_relaxed);
    }
    helix_mutex_init(&q->lock);
    q->head = NULL;
    q->freeList = NULL;
    q->freeChunkCount = 0U;
}

static inline void HelixArraySliceQueue_Destroy(HelixArraySliceQueue *q) {
    HelixArraySliceChunk *c = q->head;
    while (c != NULL) {
        HelixArraySliceChunk *next = c->next;
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                            sizeof(HelixArraySliceChunk));
        c = next;
    }
    c = q->freeList;
    while (c != NULL) {
        HelixArraySliceChunk *next = c->next;
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                            sizeof(HelixArraySliceChunk));
        c = next;
    }
    q->head = NULL;
    q->freeList = NULL;
    atomic_store_explicit(&q->ringTail, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->ringHead, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->sliceCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&q->overflowCount, 0U, memory_order_relaxed);
    q->freeChunkCount = 0U;
    helix_mutex_destroy(&q->lock);
}

#ifdef HELIX_WORK_QUEUE_HEADER_ONLY
#ifndef HELIX_FORMAL_TEST
#error "HELIX_WORK_QUEUE_HEADER_ONLY is restricted to formal test kernels"
#endif
#else
#include "HelixChunkDeque.h"
#include "HelixSpanRing.h"
#endif

#endif // HELIX_WORK_QUEUE_H

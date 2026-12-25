#ifndef HELIX_WORK_QUEUE_H
#define HELIX_WORK_QUEUE_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "HelixConstants.h"
#include "HelixSyncPrimitives.h"

// Chunked thread-safe work queue for concurrent marking, young mark-and-copy,
// SATB overflow buffers, and weak reference discovery.
// Chunking amortizes lock acquisition over HELIX_WORK_CHUNK_SIZE items.

#define HELIX_WORK_CHUNK_SIZE 254

typedef struct HelixWorkChunk {
    void *items[HELIX_WORK_CHUNK_SIZE];
    size_t count;
    struct HelixWorkChunk *next;
} HelixWorkChunk;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(HelixWorkChunk) == 2048,
               "HelixWorkChunk must fit exact 2048-byte power-of-2 size class");
#else
_Static_assert(sizeof(HelixWorkChunk) == 1024,
               "HelixWorkChunk must fit exact 1024-byte power-of-2 size class");
#endif
_Static_assert((HELIX_WORK_CHUNK_SIZE % 2) == 0,
               "HELIX_WORK_CHUNK_SIZE must be even for half-chunk splitting");

typedef struct HelixWorkQueue {
    helix_mutex_t lock;
    HelixWorkChunk *head;
    // Open chunk used to batch single-item pushes so one-element publishes
    // (e.g. Window A/B Old copies) do not allocate a full 256-entry chunk per
    // item. Sealed and moved to `head` when full, or returned by PopChunk.
    HelixWorkChunk *pushChunk;
    HelixWorkChunk *freeList;
    atomic_size_t chunkCount;
    size_t freeChunkCount;
} HelixWorkQueue;

static inline void HelixWorkQueue_Init(HelixWorkQueue *q) {
    helix_mutex_init(&q->lock);
    q->head = NULL;
    q->pushChunk = NULL;
    q->freeList = NULL;
    atomic_init(&q->chunkCount, 0);
    q->freeChunkCount = 0;
}

static inline void HelixWorkQueue_Destroy(HelixWorkQueue *q) {
    HelixWorkChunk *c = q->head;
    while (c != NULL) {
        HelixWorkChunk *next = c->next;
        free(c);
        c = next;
    }
    if (q->pushChunk != NULL) {
        free(q->pushChunk);
    }
    c = q->freeList;
    while (c != NULL) {
        HelixWorkChunk *next = c->next;
        free(c);
        c = next;
    }
    q->head = NULL;
    q->pushChunk = NULL;
    q->freeList = NULL;
    atomic_store_explicit(&q->chunkCount, 0U, memory_order_relaxed);
    q->freeChunkCount = 0U;
    helix_mutex_destroy(&q->lock);
}

static inline HelixWorkChunk *HelixWorkQueue_AllocChunk(HelixWorkQueue *q) {
    HelixWorkChunk *chunk = NULL;
    helix_mutex_lock(&q->lock);
    if (q->freeList != NULL) {
        chunk = q->freeList;
        q->freeList = chunk->next;
        q->freeChunkCount--;
    }
    helix_mutex_unlock(&q->lock);
    if (chunk == NULL) {
        chunk = (HelixWorkChunk *)malloc(sizeof(HelixWorkChunk));
        if (chunk == NULL) {
            abort();
        }
    }
    chunk->count = 0;
    chunk->next = NULL;
    return chunk;
}

static inline void HelixWorkQueue_RecycleChunk(HelixWorkQueue *q,
                                               HelixWorkChunk *chunk) {
    chunk->count = 0;
    helix_mutex_lock(&q->lock);
    if (q->freeChunkCount < 256) {
        chunk->next = q->freeList;
        q->freeList = chunk;
        q->freeChunkCount++;
        helix_mutex_unlock(&q->lock);
    } else {
        helix_mutex_unlock(&q->lock);
        free(chunk);
    }
}

static inline void HelixWorkQueue_PushChunk(HelixWorkQueue *q,
                                            HelixWorkChunk *chunk) {
    if (chunk == NULL || chunk->count == 0) {
        if (chunk != NULL)
            HelixWorkQueue_RecycleChunk(q, chunk);
        return;
    }
    helix_mutex_lock(&q->lock);
    chunk->next = q->head;
    q->head = chunk;
    atomic_fetch_add_explicit(&q->chunkCount, 1, memory_order_release);
    helix_mutex_unlock(&q->lock);
}

static inline HelixWorkChunk *HelixWorkQueue_PopChunk(HelixWorkQueue *q) {
    helix_mutex_lock(&q->lock);
    HelixWorkChunk *chunk = q->head;
    if (chunk != NULL) {
        q->head = chunk->next;
        chunk->next = NULL;
        atomic_fetch_sub_explicit(&q->chunkCount, 1, memory_order_release);
    } else {
        chunk = q->pushChunk;
        if (chunk != NULL) {
            q->pushChunk = NULL;
            chunk->next = NULL;
            atomic_fetch_sub_explicit(&q->chunkCount, 1, memory_order_release);
        }
    }
    helix_mutex_unlock(&q->lock);
    return chunk;
}

static inline void HelixWorkQueue_PushItem(HelixWorkQueue *q, void *item) {
    HelixWorkChunk *discard = NULL;
    helix_mutex_lock(&q->lock);
    HelixWorkChunk *pc = q->pushChunk;
    if (pc == NULL) {
        if (q->freeList != NULL) {
            pc = q->freeList;
            q->freeList = pc->next;
            q->freeChunkCount--;
            pc->count = 0;
            pc->next = NULL;
            q->pushChunk = pc;
            atomic_fetch_add_explicit(&q->chunkCount, 1, memory_order_release);
        } else {
            helix_mutex_unlock(&q->lock);
            HelixWorkChunk *fresh =
                (HelixWorkChunk *)malloc(sizeof(HelixWorkChunk));
            if (fresh == NULL)
                abort();
            helix_mutex_lock(&q->lock);
            pc = q->pushChunk;
            if (pc == NULL) {
                fresh->count = 0;
                fresh->next = NULL;
                q->pushChunk = fresh;
                atomic_fetch_add_explicit(&q->chunkCount, 1,
                                          memory_order_release);
                pc = fresh;
            } else {
                discard = fresh;
            }
        }
    }
    pc->items[pc->count++] = item;
    if (pc->count == HELIX_WORK_CHUNK_SIZE) {
        pc->next = q->head;
        q->head = pc;
        q->pushChunk = NULL;
    }
    helix_mutex_unlock(&q->lock);
    if (discard != NULL)
        free(discard);
}

static inline void HelixWorkQueue_PushItems(HelixWorkQueue *q, void **items,
                                            size_t count) {
    if (count == 1 && items != NULL) {
        HelixWorkQueue_PushItem(q, items[0]);
        return;
    }
    size_t offset = 0;
    while (offset < count) {
        HelixWorkChunk *chunk = HelixWorkQueue_AllocChunk(q);
        size_t take = count - offset;
        if (take > HELIX_WORK_CHUNK_SIZE)
            take = HELIX_WORK_CHUNK_SIZE;
        for (size_t i = 0; i < take; i++) {
            chunk->items[i] = items[offset + i];
        }
        chunk->count = take;
        HelixWorkQueue_PushChunk(q, chunk);
        offset += take;
    }
}

static inline bool HelixWorkQueue_IsEmpty(HelixWorkQueue *q) {
    helix_mutex_lock(&q->lock);
    bool empty = (q->head == NULL && q->pushChunk == NULL);
    helix_mutex_unlock(&q->lock);
    return empty;
}

static inline size_t HelixWorkQueue_ChunkCount(const HelixWorkQueue *q) {
    return atomic_load_explicit(&q->chunkCount, memory_order_acquire);
}

static inline bool HelixWorkQueue_CountAtLeast(HelixWorkQueue *q,
                                               size_t threshold) {
    if (threshold == 0U)
        return true;
    size_t total = 0U;
    helix_mutex_lock(&q->lock);
    if (q->pushChunk != NULL) {
        total += q->pushChunk->count;
    }
    for (HelixWorkChunk *c = q->head; c != NULL && total < threshold;
         c = c->next) {
        total += c->count;
    }
    helix_mutex_unlock(&q->lock);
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

typedef struct HelixArraySliceChunk {
    HelixArraySlice items[HELIX_ARRAY_SLICE_CHUNK_SIZE];
    size_t count;
    struct HelixArraySliceChunk *next;
} HelixArraySliceChunk;

typedef struct HelixArraySliceQueue {
    helix_mutex_t lock;
    HelixArraySliceChunk *head;
    HelixArraySliceChunk *freeList;
    atomic_size_t sliceCount;
    size_t freeChunkCount;
} HelixArraySliceQueue;

static inline void HelixArraySliceQueue_Init(HelixArraySliceQueue *q) {
    helix_mutex_init(&q->lock);
    q->head = NULL;
    q->freeList = NULL;
    atomic_init(&q->sliceCount, 0U);
    q->freeChunkCount = 0U;
}

static inline size_t HelixArraySliceQueue_Count(const HelixArraySliceQueue *q) {
    return atomic_load_explicit(&q->sliceCount, memory_order_acquire);
}

static inline bool HelixArraySliceQueue_IsEmpty(const HelixArraySliceQueue *q) {
    return HelixArraySliceQueue_Count(q) == 0U;
}

static inline void HelixArraySliceQueue_Push(HelixArraySliceQueue *q,
                                             HelixArraySlice slice) {
    if (slice.array == NULL || slice.startIdx >= slice.endIdx) {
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
                (HelixArraySliceChunk *)malloc(sizeof(HelixArraySliceChunk));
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
    c->items[c->count++] = slice;
    atomic_fetch_add_explicit(&q->sliceCount, 1U, memory_order_release);
    helix_mutex_unlock(&q->lock);
    if (discard != NULL) {
        free(discard);
    }
}

static inline bool HelixArraySliceQueue_Pop(HelixArraySliceQueue *q,
                                            HelixArraySlice *outSlice) {
    if (HelixArraySliceQueue_Count(q) == 0U) {
        return false;
    }
    HelixArraySliceChunk *toFree = NULL;
    bool got = false;
    helix_mutex_lock(&q->lock);
    HelixArraySliceChunk *c = q->head;
    if (c != NULL && c->count > 0U) {
        *outSlice = c->items[--c->count];
        got = true;
        atomic_fetch_sub_explicit(&q->sliceCount, 1U, memory_order_release);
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
        free(toFree);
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
    helix_mutex_init(&q->lock);
    q->head = NULL;
    q->freeList = NULL;
    atomic_store_explicit(&q->sliceCount, 0U, memory_order_relaxed);
    q->freeChunkCount = 0U;
}

static inline void HelixArraySliceQueue_Destroy(HelixArraySliceQueue *q) {
    HelixArraySliceChunk *c = q->head;
    while (c != NULL) {
        HelixArraySliceChunk *next = c->next;
        free(c);
        c = next;
    }
    c = q->freeList;
    while (c != NULL) {
        HelixArraySliceChunk *next = c->next;
        free(c);
        c = next;
    }
    q->head = NULL;
    q->freeList = NULL;
    atomic_store_explicit(&q->sliceCount, 0U, memory_order_relaxed);
    q->freeChunkCount = 0U;
    helix_mutex_destroy(&q->lock);
}

#include "HelixChunkDeque.h"
#include "HelixSpanRing.h"

#endif // HELIX_WORK_QUEUE_H

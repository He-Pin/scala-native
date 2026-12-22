#ifndef HELIX_WORK_QUEUE_H
#define HELIX_WORK_QUEUE_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "shared/ThreadUtil.h"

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
_Static_assert((HELIX_WORK_CHUNK_SIZE % 2) == 0,
               "HELIX_WORK_CHUNK_SIZE must be even for half-chunk splitting");
#endif

typedef struct HelixWorkQueue {
    mutex_t lock;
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
    mutex_init(&q->lock);
    q->head = NULL;
    q->pushChunk = NULL;
    q->freeList = NULL;
    atomic_init(&q->chunkCount, 0);
    q->freeChunkCount = 0;
}

static inline HelixWorkChunk *HelixWorkQueue_AllocChunk(HelixWorkQueue *q) {
    HelixWorkChunk *chunk = NULL;
    mutex_lock(&q->lock);
    if (q->freeList != NULL) {
        chunk = q->freeList;
        q->freeList = chunk->next;
        q->freeChunkCount--;
    }
    mutex_unlock(&q->lock);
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
    mutex_lock(&q->lock);
    if (q->freeChunkCount < 256) {
        chunk->next = q->freeList;
        q->freeList = chunk;
        q->freeChunkCount++;
        mutex_unlock(&q->lock);
    } else {
        mutex_unlock(&q->lock);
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
    mutex_lock(&q->lock);
    chunk->next = q->head;
    q->head = chunk;
    atomic_fetch_add_explicit(&q->chunkCount, 1, memory_order_release);
    mutex_unlock(&q->lock);
}

static inline HelixWorkChunk *HelixWorkQueue_PopChunk(HelixWorkQueue *q) {
    mutex_lock(&q->lock);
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
    mutex_unlock(&q->lock);
    return chunk;
}

static inline void HelixWorkQueue_PushItem(HelixWorkQueue *q, void *item) {
    HelixWorkChunk *discard = NULL;
    mutex_lock(&q->lock);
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
            mutex_unlock(&q->lock);
            HelixWorkChunk *fresh =
                (HelixWorkChunk *)malloc(sizeof(HelixWorkChunk));
            if (fresh == NULL)
                abort();
            mutex_lock(&q->lock);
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
    mutex_unlock(&q->lock);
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
    mutex_lock(&q->lock);
    bool empty = (q->head == NULL && q->pushChunk == NULL);
    mutex_unlock(&q->lock);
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
    mutex_lock(&q->lock);
    if (q->pushChunk != NULL) {
        total += q->pushChunk->count;
    }
    for (HelixWorkChunk *c = q->head; c != NULL && total < threshold;
         c = c->next) {
        total += c->count;
    }
    mutex_unlock(&q->lock);
    return total >= threshold;
}

static inline void HelixWorkQueue_Clear(HelixWorkQueue *q) {
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(q)) != NULL) {
        HelixWorkQueue_RecycleChunk(q, chunk);
    }
}

// Local thread-private work stack backed by a shared HelixWorkQueue.
// Uses a 1-chunk empty cache and half-chunk (127-item) overflow splitting
// so workers avoid boundary lock thrashing while eagerly exposing work to
// parallel sibling workers.
typedef struct HelixLocalStack {
    HelixWorkQueue *shared;
    HelixWorkChunk *cur;
    HelixWorkChunk *emptyCache;
} HelixLocalStack;

static inline void HelixLocalStack_Init(HelixLocalStack *ls,
                                        HelixWorkQueue *shared) {
    ls->shared = shared;
    ls->cur = NULL;
    ls->emptyCache = NULL;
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
        HelixWorkQueue_PushChunk(ls->shared, half);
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
    ls->cur = HelixWorkQueue_PopChunk(ls->shared);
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
    if (ls->emptyCache != NULL) {
        HelixWorkQueue_RecycleChunk(ls->shared, ls->emptyCache);
        ls->emptyCache = NULL;
    }
}

// Work-stealing half-split for multi-core object-stack tracing:
// Checks thread-local shareability first (zero shared cache-line traffic in
// the common <8-item case), then checks if the shared work queue is empty and
// splits the upper half into a shared chunk so idle sibling workers steal work
// in O(log P) rounds while the caller continues on its lower half.
static inline void HelixLocalStack_ShareHalf(HelixLocalStack *ls) {
    if (ls->cur == NULL || ls->cur->count < 8U) {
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

// =============================================================================
// FIFO Chunked Span Queue for Page-Centric Old Marking (8 KiB spans)
// =============================================================================
// FIFO ordering lets newly discovered 8 KiB spans age in the queue so multiple
// live small objects in the same span coalesce their liveBitmap bits before
// a worker pops and linearly sweeps the span.

#define HELIX_SPAN_CHUNK_SIZE 60

typedef struct HelixSpanChunk {
    uint32_t spans[HELIX_SPAN_CHUNK_SIZE];
    size_t count;
    struct HelixSpanChunk *next;
} HelixSpanChunk;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(HelixSpanChunk) == 256,
               "HelixSpanChunk must fit exact 256-byte power-of-2 size class");
#endif

typedef struct HelixSpanQueue {
    mutex_t lock;
    HelixSpanChunk *head;
    HelixSpanChunk *tail;
    HelixSpanChunk *freeList;
    atomic_size_t chunkCount;
    size_t freeChunkCount;
} HelixSpanQueue;

static inline void HelixSpanQueue_Init(HelixSpanQueue *q) {
    mutex_init(&q->lock);
    q->head = NULL;
    q->tail = NULL;
    q->freeList = NULL;
    atomic_init(&q->chunkCount, 0);
    q->freeChunkCount = 0;
}

static inline HelixSpanChunk *HelixSpanQueue_AllocChunk(HelixSpanQueue *q) {
    HelixSpanChunk *chunk = NULL;
    mutex_lock(&q->lock);
    if (q->freeList != NULL) {
        chunk = q->freeList;
        q->freeList = chunk->next;
        q->freeChunkCount--;
    }
    mutex_unlock(&q->lock);
    if (chunk == NULL) {
        chunk = (HelixSpanChunk *)malloc(sizeof(HelixSpanChunk));
        if (chunk == NULL) {
            abort();
        }
    }
    chunk->count = 0;
    chunk->next = NULL;
    return chunk;
}

static inline void HelixSpanQueue_RecycleChunk(HelixSpanQueue *q,
                                               HelixSpanChunk *chunk) {
    chunk->count = 0;
    chunk->next = NULL;
    mutex_lock(&q->lock);
    if (q->freeChunkCount < 256) {
        chunk->next = q->freeList;
        q->freeList = chunk;
        q->freeChunkCount++;
        mutex_unlock(&q->lock);
    } else {
        mutex_unlock(&q->lock);
        free(chunk);
    }
}

static inline void HelixSpanQueue_PushChunk(HelixSpanQueue *q,
                                            HelixSpanChunk *chunk) {
    if (chunk == NULL || chunk->count == 0) {
        if (chunk != NULL)
            HelixSpanQueue_RecycleChunk(q, chunk);
        return;
    }
    chunk->next = NULL;
    mutex_lock(&q->lock);
    if (q->tail != NULL) {
        q->tail->next = chunk;
    } else {
        q->head = chunk;
    }
    q->tail = chunk;
    atomic_fetch_add_explicit(&q->chunkCount, 1, memory_order_release);
    mutex_unlock(&q->lock);
}

static inline void HelixSpanQueue_PushOne(HelixSpanQueue *q, uint32_t spanId) {
    HelixSpanChunk *chunk = HelixSpanQueue_AllocChunk(q);
    chunk->spans[0] = spanId;
    chunk->count = 1;
    HelixSpanQueue_PushChunk(q, chunk);
}

static inline HelixSpanChunk *HelixSpanQueue_PopChunk(HelixSpanQueue *q) {
    mutex_lock(&q->lock);
    HelixSpanChunk *chunk = q->head;
    if (chunk != NULL) {
        q->head = chunk->next;
        if (q->head == NULL) {
            q->tail = NULL;
        }
        chunk->next = NULL;
        atomic_fetch_sub_explicit(&q->chunkCount, 1, memory_order_release);
    }
    mutex_unlock(&q->lock);
    return chunk;
}

static inline size_t HelixSpanQueue_ChunkCount(const HelixSpanQueue *q) {
    return atomic_load_explicit(&q->chunkCount, memory_order_acquire);
}

static inline bool HelixSpanQueue_IsEmpty(HelixSpanQueue *q) {
    mutex_lock(&q->lock);
    bool empty = (q->head == NULL);
    mutex_unlock(&q->lock);
    return empty;
}

static inline void HelixSpanQueue_Clear(HelixSpanQueue *q) {
    HelixSpanChunk *chunk;
    while ((chunk = HelixSpanQueue_PopChunk(q)) != NULL) {
        HelixSpanQueue_RecycleChunk(q, chunk);
    }
}

typedef struct HelixLocalSpanQueue {
    HelixSpanQueue *shared;
    HelixSpanChunk *pushChunk;
    HelixSpanChunk *popChunk;
    size_t popPos;
    HelixSpanChunk *emptyCache;
} HelixLocalSpanQueue;

static inline void HelixLocalSpanQueue_Init(HelixLocalSpanQueue *lq,
                                            HelixSpanQueue *shared) {
    lq->shared = shared;
    lq->pushChunk = NULL;
    lq->popChunk = NULL;
    lq->popPos = 0;
    lq->emptyCache = NULL;
}

static inline HelixSpanChunk *
HelixLocalSpanQueue_TakeEmpty(HelixLocalSpanQueue *lq) {
    if (lq->emptyCache != NULL) {
        HelixSpanChunk *c = lq->emptyCache;
        lq->emptyCache = NULL;
        c->count = 0;
        c->next = NULL;
        return c;
    }
    return HelixSpanQueue_AllocChunk(lq->shared);
}

static inline void HelixLocalSpanQueue_ReleaseEmpty(HelixLocalSpanQueue *lq,
                                                    HelixSpanChunk *c) {
    if (lq->emptyCache == NULL) {
        c->count = 0;
        c->next = NULL;
        lq->emptyCache = c;
    } else {
        HelixSpanQueue_RecycleChunk(lq->shared, c);
    }
}

static inline void HelixLocalSpanQueue_Push(HelixLocalSpanQueue *lq,
                                            uint32_t spanId) {
    if (UNLIKELY(lq->pushChunk == NULL)) {
        lq->pushChunk = HelixLocalSpanQueue_TakeEmpty(lq);
    }
    lq->pushChunk->spans[lq->pushChunk->count++] = spanId;
    if (UNLIKELY(lq->pushChunk->count == HELIX_SPAN_CHUNK_SIZE)) {
        HelixSpanQueue_PushChunk(lq->shared, lq->pushChunk);
        lq->pushChunk = NULL;
    }
}

// Publish buffered pushChunk early (e.g. when sibling workers are idle or
// when finishing a root object) so multi-core workers scale immediately.
static inline void HelixLocalSpanQueue_Publish(HelixLocalSpanQueue *lq) {
    if (lq->pushChunk != NULL && lq->pushChunk->count > 0) {
        HelixSpanQueue_PushChunk(lq->shared, lq->pushChunk);
        lq->pushChunk = NULL;
    }
}

// Work-stealing half-split for multi-core Green Tea Old marking:
// Checks thread-local shareability first (zero shared cache-line polling when
// <4 spans are buffered), then exposes the OLDEST half of locally buffered
// spans (preserving FIFO aging & liveBitmap coalescing) to idle sibling
// workers while keeping the remaining spans in `popChunk` so the caller does
// not immediately pop back the chunk it just published.
static inline void HelixLocalSpanQueue_ShareHalf(HelixLocalSpanQueue *lq) {
    size_t popRem = (lq->popChunk != NULL && lq->popChunk->count > lq->popPos)
                        ? (lq->popChunk->count - lq->popPos)
                        : 0U;
    size_t pushCnt = (lq->pushChunk != NULL) ? lq->pushChunk->count : 0U;
    if (popRem < 4U && pushCnt < 4U) {
        return;
    }
    if (HelixSpanQueue_ChunkCount(lq->shared) != 0U) {
        return;
    }
    if (lq->popChunk != NULL && popRem == 0U) {
        HelixLocalSpanQueue_ReleaseEmpty(lq, lq->popChunk);
        lq->popChunk = NULL;
        lq->popPos = 0;
    }
    if (lq->popChunk == NULL && pushCnt > 0U) {
        lq->popChunk = lq->pushChunk;
        lq->pushChunk = NULL;
        lq->popPos = 0;
        popRem = pushCnt;
        pushCnt = 0U;
    }
    // Prefer splitting the oldest half of `popChunk` first (FIFO aging).
    if (popRem >= 4U) {
        size_t share = popRem / 2U;
        HelixSpanChunk *half = HelixLocalSpanQueue_TakeEmpty(lq);
        memcpy(half->spans, lq->popChunk->spans + lq->popPos,
               share * sizeof(uint32_t));
        half->count = share;
        lq->popPos += share;
        HelixSpanQueue_PushChunk(lq->shared, half);
        return;
    }
    if (lq->popChunk != NULL && pushCnt >= 4U) {
        HelixSpanQueue_PushChunk(lq->shared, lq->pushChunk);
        lq->pushChunk = NULL;
    }
}

static inline bool HelixLocalSpanQueue_Pop(HelixLocalSpanQueue *lq,
                                           uint32_t *outSpanId) {
    if (LIKELY(lq->popChunk != NULL && lq->popPos < lq->popChunk->count)) {
        *outSpanId = lq->popChunk->spans[lq->popPos++];
        return true;
    }
    if (lq->popChunk != NULL) {
        HelixLocalSpanQueue_ReleaseEmpty(lq, lq->popChunk);
        lq->popChunk = NULL;
        lq->popPos = 0;
    }
    // Always prefer the oldest chunk from the shared FIFO queue first so local
    // newly discovered spans have time to accumulate hits.
    lq->popChunk = HelixSpanQueue_PopChunk(lq->shared);
    if (lq->popChunk != NULL) {
        lq->popPos = 1;
        *outSpanId = lq->popChunk->spans[0];
        return true;
    }
    // Shared FIFO is empty: promote our own buffered pushChunk to popChunk.
    if (lq->pushChunk != NULL && lq->pushChunk->count > 0) {
        lq->popChunk = lq->pushChunk;
        lq->pushChunk = NULL;
        lq->popPos = 1;
        *outSpanId = lq->popChunk->spans[0];
        return true;
    }
    return false;
}

static inline void HelixLocalSpanQueue_Flush(HelixLocalSpanQueue *lq) {
    if (lq->popChunk != NULL) {
        if (lq->popPos < lq->popChunk->count) {
            size_t rem = lq->popChunk->count - lq->popPos;
            memmove(lq->popChunk->spans, lq->popChunk->spans + lq->popPos,
                    rem * sizeof(uint32_t));
            lq->popChunk->count = rem;
            HelixSpanQueue_PushChunk(lq->shared, lq->popChunk);
        } else {
            HelixSpanQueue_RecycleChunk(lq->shared, lq->popChunk);
        }
        lq->popChunk = NULL;
        lq->popPos = 0;
    }
    if (lq->pushChunk != NULL) {
        if (lq->pushChunk->count > 0) {
            HelixSpanQueue_PushChunk(lq->shared, lq->pushChunk);
        } else {
            HelixSpanQueue_RecycleChunk(lq->shared, lq->pushChunk);
        }
        lq->pushChunk = NULL;
    }
    if (lq->emptyCache != NULL) {
        HelixSpanQueue_RecycleChunk(lq->shared, lq->emptyCache);
        lq->emptyCache = NULL;
    }
}

#endif // HELIX_WORK_QUEUE_H

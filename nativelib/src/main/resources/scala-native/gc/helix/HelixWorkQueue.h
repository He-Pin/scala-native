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

#define HELIX_WORK_CHUNK_SIZE 256

typedef struct HelixWorkChunk {
    void *items[HELIX_WORK_CHUNK_SIZE];
    size_t count;
    struct HelixWorkChunk *next;
} HelixWorkChunk;

typedef struct HelixWorkQueue {
    mutex_t lock;
    HelixWorkChunk *head;
    HelixWorkChunk *freeList;
    atomic_size_t chunkCount;
    size_t freeChunkCount;
} HelixWorkQueue;

static inline void HelixWorkQueue_Init(HelixWorkQueue *q) {
    mutex_init(&q->lock);
    q->head = NULL;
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
    }
    mutex_unlock(&q->lock);
    return chunk;
}

static inline void HelixWorkQueue_PushItems(HelixWorkQueue *q, void **items,
                                            size_t count) {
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
    bool empty = (q->head == NULL);
    mutex_unlock(&q->lock);
    return empty;
}

static inline size_t HelixWorkQueue_ChunkCount(const HelixWorkQueue *q) {
    return atomic_load_explicit(&q->chunkCount, memory_order_acquire);
}

static inline void HelixWorkQueue_Clear(HelixWorkQueue *q) {
    HelixWorkChunk *chunk;
    while ((chunk = HelixWorkQueue_PopChunk(q)) != NULL) {
        HelixWorkQueue_RecycleChunk(q, chunk);
    }
}

// Local thread-private work stack backed by a shared HelixWorkQueue.
// Uses a 1-chunk empty cache and half-chunk (128-item) overflow splitting
// (PR #5792) so workers avoid boundary lock thrashing while eagerly exposing
// work to parallel sibling workers.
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

#endif // HELIX_WORK_QUEUE_H

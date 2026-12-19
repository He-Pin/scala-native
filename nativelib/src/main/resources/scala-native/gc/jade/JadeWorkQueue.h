#ifndef JADE_WORK_QUEUE_H
#define JADE_WORK_QUEUE_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "shared/ThreadUtil.h"

// Chunked thread-safe work queue for concurrent marking, young mark-and-copy,
// SATB overflow buffers, and weak reference discovery.
// Chunking amortizes lock acquisition over JADE_WORK_CHUNK_SIZE items.

#define JADE_WORK_CHUNK_SIZE 256

typedef struct JadeWorkChunk {
    void *items[JADE_WORK_CHUNK_SIZE];
    size_t count;
    struct JadeWorkChunk *next;
} JadeWorkChunk;

typedef struct JadeWorkQueue {
    mutex_t lock;
    JadeWorkChunk *head;
    JadeWorkChunk *freeList;
    atomic_size_t chunkCount;
    size_t freeChunkCount;
} JadeWorkQueue;

static inline void JadeWorkQueue_Init(JadeWorkQueue *q) {
    mutex_init(&q->lock);
    q->head = NULL;
    q->freeList = NULL;
    atomic_init(&q->chunkCount, 0);
    q->freeChunkCount = 0;
}

static inline JadeWorkChunk *JadeWorkQueue_AllocChunk(JadeWorkQueue *q) {
    JadeWorkChunk *chunk = NULL;
    mutex_lock(&q->lock);
    if (q->freeList != NULL) {
        chunk = q->freeList;
        q->freeList = chunk->next;
        q->freeChunkCount--;
    }
    mutex_unlock(&q->lock);
    if (chunk == NULL) {
        chunk = (JadeWorkChunk *)malloc(sizeof(JadeWorkChunk));
        if (chunk == NULL) {
            abort();
        }
    }
    chunk->count = 0;
    chunk->next = NULL;
    return chunk;
}

static inline void JadeWorkQueue_RecycleChunk(JadeWorkQueue *q,
                                              JadeWorkChunk *chunk) {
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

static inline void JadeWorkQueue_PushChunk(JadeWorkQueue *q,
                                           JadeWorkChunk *chunk) {
    if (chunk == NULL || chunk->count == 0) {
        if (chunk != NULL)
            JadeWorkQueue_RecycleChunk(q, chunk);
        return;
    }
    mutex_lock(&q->lock);
    chunk->next = q->head;
    q->head = chunk;
    atomic_fetch_add_explicit(&q->chunkCount, 1, memory_order_release);
    mutex_unlock(&q->lock);
}

static inline JadeWorkChunk *JadeWorkQueue_PopChunk(JadeWorkQueue *q) {
    mutex_lock(&q->lock);
    JadeWorkChunk *chunk = q->head;
    if (chunk != NULL) {
        q->head = chunk->next;
        chunk->next = NULL;
        atomic_fetch_sub_explicit(&q->chunkCount, 1, memory_order_release);
    }
    mutex_unlock(&q->lock);
    return chunk;
}

static inline void JadeWorkQueue_PushItems(JadeWorkQueue *q, void **items,
                                           size_t count) {
    size_t offset = 0;
    while (offset < count) {
        JadeWorkChunk *chunk = JadeWorkQueue_AllocChunk(q);
        size_t take = count - offset;
        if (take > JADE_WORK_CHUNK_SIZE)
            take = JADE_WORK_CHUNK_SIZE;
        for (size_t i = 0; i < take; i++) {
            chunk->items[i] = items[offset + i];
        }
        chunk->count = take;
        JadeWorkQueue_PushChunk(q, chunk);
        offset += take;
    }
}

static inline bool JadeWorkQueue_IsEmpty(JadeWorkQueue *q) {
    mutex_lock(&q->lock);
    bool empty = (q->head == NULL);
    mutex_unlock(&q->lock);
    return empty;
}

static inline size_t JadeWorkQueue_ChunkCount(const JadeWorkQueue *q) {
    return atomic_load_explicit(&q->chunkCount, memory_order_acquire);
}

static inline void JadeWorkQueue_Clear(JadeWorkQueue *q) {
    JadeWorkChunk *chunk;
    while ((chunk = JadeWorkQueue_PopChunk(q)) != NULL) {
        JadeWorkQueue_RecycleChunk(q, chunk);
    }
}

// Local thread-private work stack backed by a shared JadeWorkQueue.
// Uses a 1-chunk empty cache and half-chunk (128-item) overflow splitting
// (PR #5792) so workers avoid boundary lock thrashing while eagerly exposing
// work to parallel sibling workers.
typedef struct JadeLocalStack {
    JadeWorkQueue *shared;
    JadeWorkChunk *cur;
    JadeWorkChunk *emptyCache;
} JadeLocalStack;

static inline void JadeLocalStack_Init(JadeLocalStack *ls,
                                       JadeWorkQueue *shared) {
    ls->shared = shared;
    ls->cur = NULL;
    ls->emptyCache = NULL;
}

static inline JadeWorkChunk *JadeLocalStack_TakeEmptyChunk(JadeLocalStack *ls) {
    if (ls->emptyCache != NULL) {
        JadeWorkChunk *chunk = ls->emptyCache;
        ls->emptyCache = NULL;
        chunk->count = 0;
        chunk->next = NULL;
        return chunk;
    }
    return JadeWorkQueue_AllocChunk(ls->shared);
}

static inline void JadeLocalStack_Push(JadeLocalStack *ls, void *item) {
    if (UNLIKELY(ls->cur == NULL)) {
        ls->cur = JadeLocalStack_TakeEmptyChunk(ls);
    }
    ls->cur->items[ls->cur->count++] = item;
    if (UNLIKELY(ls->cur->count == JADE_WORK_CHUNK_SIZE)) {
        JadeWorkChunk *half = JadeLocalStack_TakeEmptyChunk(ls);
        const size_t split = JADE_WORK_CHUNK_SIZE / 2;
        memcpy(half->items, ls->cur->items + split, split * sizeof(void *));
        half->count = split;
        ls->cur->count = split;
        JadeWorkQueue_PushChunk(ls->shared, half);
    }
}

static inline void *JadeLocalStack_Pop(JadeLocalStack *ls) {
    if (LIKELY(ls->cur != NULL && ls->cur->count > 0)) {
        return ls->cur->items[--ls->cur->count];
    }
    if (ls->cur != NULL) {
        if (ls->emptyCache == NULL) {
            ls->cur->next = NULL;
            ls->emptyCache = ls->cur;
        } else {
            JadeWorkQueue_RecycleChunk(ls->shared, ls->cur);
        }
        ls->cur = NULL;
    }
    ls->cur = JadeWorkQueue_PopChunk(ls->shared);
    if (ls->cur == NULL) {
        return NULL;
    }
    return ls->cur->items[--ls->cur->count];
}

static inline void JadeLocalStack_Flush(JadeLocalStack *ls) {
    if (ls->cur != NULL) {
        if (ls->cur->count > 0) {
            JadeWorkQueue_PushChunk(ls->shared, ls->cur);
        } else {
            JadeWorkQueue_RecycleChunk(ls->shared, ls->cur);
        }
        ls->cur = NULL;
    }
    if (ls->emptyCache != NULL) {
        JadeWorkQueue_RecycleChunk(ls->shared, ls->emptyCache);
        ls->emptyCache = NULL;
    }
}

#endif // JADE_WORK_QUEUE_H

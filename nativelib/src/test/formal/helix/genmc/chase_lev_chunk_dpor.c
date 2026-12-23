// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Chunk-Level Chase-Lev Deque
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixChunkDeque.h
//     - HelixChunkDeque_Push()   (relaxed buf store + release bottom store)
//     - HelixChunkDeque_Pop()    (release bottom-1 + seq_cst fence + seq_cst
//                                 CAS; P0982R1-hardened for RC11/ARMv8 + TSan)
//     - helixChunkDequeStealOne() (acquire top + seq_cst fence + acquire bottom
//                                  + seq_cst CAS)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 1 Owner
// pushing/popping 3 distinct chunks and 2 concurrent Thieves stealing:
//   1. Exact-once chunk ownership: every chunk `1..N` is consumed by Owner or
//      a Thief EXACTLY ONCE (`visitCount[id] == 1`) with ZERO duplicates, ZERO
//      lost chunks, and ZERO RC11 data races on non-atomic chunk payload.
//   2. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) omits the PPoPP '13 `seq_cst`
//      Dekker fence in `Pop()` (leaving only relaxed `bottom` store before
//      relaxed `top` load); GenMC RC11/ARMv8 MUST catch the double-pop /
//      duplicate-consumption violation!
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define CL_CAP 4U
#define CL_MASK (CL_CAP - 1U)
#define NUM_ITEMS 3

typedef struct MockChunk {
    int id;
    int payload;
} MockChunk;

static MockChunk chunks[NUM_ITEMS];
static atomic_int consumed[NUM_ITEMS];

static atomic_int_fast64_t dqTop = 0;
static atomic_int_fast64_t dqBottom = 0;
static _Atomic(MockChunk *) dqBuf[CL_CAP];

static void dqPush(MockChunk *c) {
    int64_t b = atomic_load_explicit(&dqBottom, memory_order_relaxed);
    atomic_store_explicit(&dqBuf[b & CL_MASK], c, memory_order_relaxed);
    atomic_store_explicit(&dqBottom, b + 1, memory_order_release);
}

static MockChunk *dqPop(void) {
    int64_t b = atomic_load_explicit(&dqBottom, memory_order_relaxed) - 1;
    // Release store preserves C++20/RC11 release-acquire synchronization for a
    // thief whose `load(bottom, acquire)` observes Pop's decremented `bottom`
    // (C++20 P0982R1 removed same-thread relaxed stores from release
    // sequences).
    atomic_store_explicit(&dqBottom, b, memory_order_release);
#ifndef HELIX_GENMC_BROKEN_MODEL
    atomic_thread_fence(memory_order_seq_cst);
#endif
    int64_t t = atomic_load_explicit(&dqTop, memory_order_relaxed);
    MockChunk *x = NULL;
    if (t <= b) {
        x = atomic_load_explicit(&dqBuf[b & CL_MASK], memory_order_relaxed);
        if (t == b) {
            if (!atomic_compare_exchange_strong_explicit(
                    &dqTop, &t, t + 1, memory_order_seq_cst,
                    memory_order_relaxed)) {
                x = NULL;
            }
            atomic_store_explicit(&dqBottom, b + 1, memory_order_relaxed);
        }
    } else {
        atomic_store_explicit(&dqBottom, b + 1, memory_order_relaxed);
    }
    return x;
}

static MockChunk *dqSteal(void) {
    int64_t t = atomic_load_explicit(&dqTop, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&dqBottom, memory_order_acquire);
    if (t < b) {
        MockChunk *x =
            atomic_load_explicit(&dqBuf[t & CL_MASK], memory_order_relaxed);
        if (atomic_compare_exchange_strong_explicit(&dqTop, &t, t + 1,
                                                    memory_order_seq_cst,
                                                    memory_order_relaxed)) {
            return x;
        }
    }
    return NULL;
}

static void recordConsume(MockChunk *c) {
    assert(c != NULL);
    assert(c->payload == (c->id + 1) * 111);
    int prev =
        atomic_fetch_add_explicit(&consumed[c->id], 1, memory_order_relaxed);
    assert(prev == 0);
}

static void *ownerThread(void *arg) {
    (void)arg;
    // Push chunk 0 & chunk 1, pop one, push chunk 2, drain remaining.
    chunks[0].id = 0;
    chunks[0].payload = 111;
    dqPush(&chunks[0]);

    chunks[1].id = 1;
    chunks[1].payload = 222;
    dqPush(&chunks[1]);

    MockChunk *c = dqPop();
    if (c != NULL) {
        recordConsume(c);
    }

    chunks[2].id = 2;
    chunks[2].payload = 333;
    dqPush(&chunks[2]);

    while ((c = dqPop()) != NULL) {
        recordConsume(c);
    }
    return NULL;
}

static void *thiefThread(void *arg) {
    (void)arg;
    MockChunk *c = dqSteal();
    if (c != NULL) {
        recordConsume(c);
    }
    return NULL;
}

int main(void) {
    atomic_init(&dqTop, 0);
    atomic_init(&dqBottom, 0);
    for (int i = 0; i < NUM_ITEMS; i++) {
        atomic_init(&consumed[i], 0);
    }
    for (unsigned i = 0; i < CL_CAP; i++) {
        atomic_init(&dqBuf[i], NULL);
    }

    pthread_t tOwner, tThief1, tThief2;
    assert(pthread_create(&tOwner, NULL, ownerThread, NULL) == 0);
    assert(pthread_create(&tThief1, NULL, thiefThread, NULL) == 0);
    assert(pthread_create(&tThief2, NULL, thiefThread, NULL) == 0);

    assert(pthread_join(tOwner, NULL) == 0);
    assert(pthread_join(tThief1, NULL) == 0);
    assert(pthread_join(tThief2, NULL) == 0);

    for (int i = 0; i < NUM_ITEMS; i++) {
        assert(atomic_load_explicit(&consumed[i], memory_order_relaxed) == 1);
    }
    return 0;
}

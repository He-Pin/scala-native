/*
 * Helix GC Layer-6 Weak-Memory Microkernel #21 (GenMC RC11 / ARMv8):
 * Caffeine-Style Lock-Free MPSC Staging + 3-State Drain-Owner Election
 * Flat-Combining (`HelixHeap.c`: `helixSubmitSpecialChunkAsync`)
 *
 * Verifies the exact lock-free MPSC Treiber push (`specialPendingHead`,
 * ABA-free whole-list `atomic_exchange(NULL)` steal) paired with Caffeine's
 * Drain-by-Winner state machine adapted to C11 RC11/ARMv8 (`IDLE (0) ->
 * PROCESSING (1) <-> PROCESSING_MORE (2) -> IDLE (0)`).
 *
 * Why 3-state atomic owner election beats blocking mutex contention:
 *   Instead of relying on `pthread_mutex_trylock` for winner election (which
 *   creates subtle C11 release/relaxed interaction hazards with post-unlock
 *   re-checks and suffers mutex-word cache-line bouncing), moving winner
 *   election onto a single `seq_cst` 3-state atomic (`g_drainStatus`, matching
 *   `HELIX_SPECIAL_DRAIN_{IDLE,PROCESSING,PROCESSING_MORE}` = 0, 1, 2)
 * guarantees:
 *     - At most ONE async thread acquires `g_lock` at any time (zero convoy);
 *     - Non-winning producers are wait-free and return immediately after
 *       setting/observing `PROCESSING_MORE`;
 *     - By SC transitivity (`P_push <S P_obs_MORE <S W_reset_PROC <S W_steal`),
 *       ZERO chunks can ever be stranded under RC11 or ARMv8!
 *
 * Safety & Completeness Properties Proven (RC11 & ARMv8):
 *   1. 100% lossless & zero stranded chunks across 3 concurrent producers
 *      (without any external STW drain): `g_pendingHead == NULL`,
 *      `g_drainStatus == DRAIN_IDLE`, and all 3 payloads consumed exactly once.
 *   2. Zero data races on non-atomic chunk payload fields transferred from
 *      non-winning producers to the elected winner.
 *   3. Strict mutual exclusion on `g_consumed[]` (single elected winner).
 *
 * Negative Self-Test (`-DHELIX_GENMC_BROKEN_MODEL=1`):
 *   Drops the `PROCESSING -> PROCESSING_MORE` handoff (exiting after a single
 *   steal without signaling/re-checking new arrivals) -> GenMC MUST reject with
 *   Assertion violation under BOTH `--rc11` and `--arm8`.
 */

#ifdef NDEBUG
#error "GenMC verification kernel must not be compiled with -DNDEBUG"
#endif

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define DRAIN_IDLE 0
#define DRAIN_PROCESSING 1
#define DRAIN_PROCESSING_MORE 2

typedef struct Chunk {
    int itemId;
    int payload;
    struct Chunk *next;
} Chunk;

static Chunk g_chunks[3];
static _Atomic(Chunk *) g_pendingHead = NULL;
static atomic_int g_drainStatus = DRAIN_IDLE;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;

// Guarded exclusively by `g_lock` (verified race-free by GenMC).
static int g_consumed[4] = {0, 0, 0, 0};
static int g_totalConsumed = 0;

static void consumeListLocked(Chunk *list) {
    while (list != NULL) {
        Chunk *next = list->next;
        int id = list->itemId;
        int pay = list->payload;
        assert(id >= 1 && id <= 3);
        assert(pay == id * 100 + 7);
        g_consumed[id]++;
        g_totalConsumed++;
        list = next;
    }
}

static void submitChunkAsync(Chunk *c) {
    Chunk *oldHead = atomic_load_explicit(&g_pendingHead, memory_order_relaxed);
    do {
        c->next = oldHead;
    } while (!atomic_compare_exchange_strong_explicit(&g_pendingHead, &oldHead,
                                                      c, memory_order_seq_cst,
                                                      memory_order_relaxed));

#ifdef HELIX_GENMC_BROKEN_MODEL
    int expected = DRAIN_IDLE;
    if (!atomic_compare_exchange_strong_explicit(
            &g_drainStatus, &expected, DRAIN_PROCESSING, memory_order_seq_cst,
            memory_order_seq_cst)) {
        // Broken: drops PROCESSING_MORE notification so winner can exit before
        // draining this chunk!
        return;
    }
    pthread_mutex_lock(&g_lock);
    Chunk *stolen =
        atomic_exchange_explicit(&g_pendingHead, NULL, memory_order_seq_cst);
    if (stolen != NULL) {
        consumeListLocked(stolen);
    }
    atomic_store_explicit(&g_drainStatus, DRAIN_IDLE, memory_order_seq_cst);
    pthread_mutex_unlock(&g_lock);
#else
    bool becameWinner = false;
    int st = atomic_load_explicit(&g_drainStatus, memory_order_seq_cst);
    for (;;) {
        if (st == DRAIN_IDLE) {
            if (atomic_compare_exchange_strong_explicit(
                    &g_drainStatus, &st, DRAIN_PROCESSING, memory_order_seq_cst,
                    memory_order_seq_cst)) {
                becameWinner = true;
                break;
            }
        } else if (st == DRAIN_PROCESSING) {
            if (atomic_compare_exchange_strong_explicit(
                    &g_drainStatus, &st, DRAIN_PROCESSING_MORE,
                    memory_order_seq_cst, memory_order_seq_cst)) {
                break;
            }
        } else {
            break;
        }
    }
    if (!becameWinner) {
        return;
    }

    pthread_mutex_lock(&g_lock);
    for (;;) {
        Chunk *stolen = atomic_exchange_explicit(&g_pendingHead, NULL,
                                                 memory_order_seq_cst);
        if (stolen != NULL) {
            consumeListLocked(stolen);
        }
        int expected = DRAIN_PROCESSING;
        if (atomic_compare_exchange_strong_explicit(
                &g_drainStatus, &expected, DRAIN_IDLE, memory_order_seq_cst,
                memory_order_seq_cst)) {
            break;
        }
        atomic_store_explicit(&g_drainStatus, DRAIN_PROCESSING,
                              memory_order_seq_cst);
    }
    pthread_mutex_unlock(&g_lock);
#endif
}

static void *producerThread(void *arg) {
    int idx = (int)(intptr_t)arg;
    Chunk *c = &g_chunks[idx];
    int id = idx + 1;
    // Non-atomic payload writes must be visible to whichever thread wins
    // `DRAIN_IDLE -> DRAIN_PROCESSING` without any data race.
    c->itemId = id;
    c->payload = id * 100 + 7;
    c->next = NULL;
    submitChunkAsync(c);
    return NULL;
}

int main(void) {
    pthread_t t0, t1, t2;
    pthread_create(&t0, NULL, producerThread, (void *)(intptr_t)0);
    pthread_create(&t1, NULL, producerThread, (void *)(intptr_t)1);
    pthread_create(&t2, NULL, producerThread, (void *)(intptr_t)2);
    pthread_join(t0, NULL);
    pthread_join(t1, NULL);
    pthread_join(t2, NULL);

    // Zero stranded chunks & exact-once consumption across all 3 producers:
    assert(atomic_load_explicit(&g_pendingHead, memory_order_acquire) == NULL);
    assert(atomic_load_explicit(&g_drainStatus, memory_order_acquire) ==
           DRAIN_IDLE);
    assert(g_consumed[1] == 1);
    assert(g_consumed[2] == 1);
    assert(g_consumed[3] == 1);
    assert(g_totalConsumed == 3);
    return 0;
}

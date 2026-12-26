/*
 * Helix GC Layer-6 Zero-Drift Weak-Memory Microkernel #22 (GenMC RC11 / ARMv8):
 * Direct-Header Striped Lock-Free MPSC `HelixWorkQueue.h` Chunk Submission,
 * Whole-List `atomic_exchange(NULL)` Consumer Splice, `lane->count`
 * Non-Underflow Ordering & Lock-Free ABA-Free `freeCache` Chunk Recycling
 *
 * Directly `#include`s the PRODUCTION header `HelixWorkQueue.h` (zero hand-copy
 * drift!) with DPOR-scaled parameters:
 *   - `HELIX_WORK_CHUNK_SIZE = 4` (production: 254)
 *   - `HELIX_WORK_STRIPES = 1U` (production: 4 independent identical stripes)
 *   - `HELIX_WORK_FREE_CACHE_SLOTS = 1U` (production: 4 per stripe)
 *
 * Exercises the core lock-free MPSC + freeCache paths concurrently under RC11 &
 * ARMv8 (`AllocChunk`, `PushChunk`, `PopChunk`, `RecycleChunk`, `ChunkCount`,
 * `IsEmpty`):
 *   1. Two concurrent producers calling `HelixWorkQueue_AllocChunk` (pulling
 *      recycled chunk from `freeCache` via `atomic_exchange(NULL, acquire)`),
 *      writing non-atomic chunk payloads, and calling
 *      `HelixWorkQueue_PushChunk` (`seq_cst` `lane->count++` + `relaxed`
 *      initial `mpscHead` load + lock-free Treiber `release`/`relaxed` strong
 *      CAS onto `lane->mpscHead`, whose RMW chain forms an RC11/ARMv8 release
 *      sequence).
 *   2. Concurrent consumer draining all available chunks in a `while` loop via
 *      `HelixWorkQueue_PopChunk` (`acquire` `lane->count` check + `tryLock` +
 *      whole-list `acquire` `atomic_exchange(NULL)` splice + `lane->count--`),
 *      verifying payload integrity across BOTH head and chained `c2->next`
 *      chunks concurrently BEFORE `pthread_join`, and recycling each chunk
 *      back into lock-free `freeCache` via `HelixWorkQueue_RecycleChunk`
 *      (`release`/`relaxed` CAS).
 *   3. Post-join drain proving 100% exact-once delivery of every pushed item,
 *      zero `lane->count` underflow (`<= 2` at every consumer/drain check,
 *      `== 0` at end), zero stranded chunks on `mpscHead`, and zero data races
 *      across chunk reuse through `freeCache`.
 *
 * Negative Self-Test (`-DHELIX_GENMC_BROKEN_MODEL=1`):
 *   Drops `memory_order_release` on `lane->mpscHead` Treiber push (using
 *   `memory_order_relaxed`), leaving non-atomic payload writes unordered with
 *   consumer's `atomic_exchange(NULL, acquire)` -> GenMC MUST reject with a
 *   non-atomic data race under BOTH `--rc11` and `--arm8`.
 */

#ifdef NDEBUG
#error "GenMC verification kernel must not be compiled with -DNDEBUG"
#endif

#define SCALANATIVE_GC_HELIX 1
#define HELIX_FORMAL_TEST 1
#define HELIX_WORK_QUEUE_TEST_OVERRIDES 1
#define HELIX_WORK_QUEUE_HEADER_ONLY 1
#define HELIX_WORK_CHUNK_SIZE 4
#define HELIX_WORK_STRIPES 1U
#define HELIX_WORK_FREE_CACHE_SLOTS 1U
#define HELIX_WORK_FREE_LIST_CAP_PER_STRIPE 2U

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include "HelixWorkQueue.h"

_Static_assert(HELIX_WORK_CHUNK_SIZE == 4 && HELIX_WORK_STRIPES == 1U &&
                   HELIX_WORK_FREE_CACHE_SLOTS == 1U,
               "GenMC DPOR test overrides must remain active");

static HelixWorkQueue g_q;
static int g_seen[5]; // item IDs 1..4 (2 chunks x 2 items)

static void recordChunk(HelixWorkChunk *c) {
    assert(c->count == 2U);
    for (size_t i = 0; i < c->count; i++) {
        uintptr_t id = (uintptr_t)c->items[i];
        assert(id >= 1U && id <= 4U);
        g_seen[id]++;
    }
}

static void pushChunkUnderTest(HelixWorkQueue *q, HelixWorkChunk *c) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken: relaxed CAS on mpscHead fails to publish non-atomic chunk
    // payload writes to the consumer stealing mpscHead.
    HelixWorkStripe *lane = &q->lanes[0];
    atomic_fetch_add_explicit(&lane->count, 1U, memory_order_seq_cst);
    atomic_fetch_add_explicit(&lane->pushEpochs, 1ULL, memory_order_release);
    HelixWorkChunk *oldHead =
        atomic_load_explicit(&lane->mpscHead, memory_order_relaxed);
    do {
        c->next = oldHead;
    } while (!atomic_compare_exchange_strong_explicit(&lane->mpscHead, &oldHead,
                                                      c, memory_order_relaxed,
                                                      memory_order_relaxed));
#else
    HelixWorkQueue_PushChunk(q, c);
#endif
}

static void *producer0(void *arg) {
    (void)arg;
    HelixWorkChunk *c1 = HelixWorkQueue_AllocChunk(&g_q);
    c1->items[0] = (void *)(uintptr_t)1U;
    c1->items[1] = (void *)(uintptr_t)2U;
    c1->count = 2U;
    pushChunkUnderTest(&g_q, c1);
    return NULL;
}

static void *producer1(void *arg) {
    (void)arg;
    HelixWorkChunk *c2 = HelixWorkQueue_AllocChunk(&g_q);
    c2->items[0] = (void *)(uintptr_t)3U;
    c2->items[1] = (void *)(uintptr_t)4U;
    c2->count = 2U;
    pushChunkUnderTest(&g_q, c2);
    return NULL;
}

static void *consumer(void *arg) {
    (void)arg;
    // Drain all currently available chunks concurrently (not just 1) so GenMC
    // verifies transitive payload publication across chained `c2->next == c1`
    // nodes BEFORE `pthread_join`, rather than behind post-join HB.
    uint64_t prevPub = 0ULL;
    HelixWorkChunk *c;
    while ((c = HelixWorkQueue_PopChunk(&g_q)) != NULL) {
        size_t cnt = HelixWorkQueue_ChunkCount(&g_q);
        assert(cnt <= 2U);
        uint64_t pub = HelixWorkQueue_PublishedBatches(&g_q);
        assert(pub >= prevPub && pub >= 1ULL && pub <= 2ULL);
        prevPub = pub;
        recordChunk(c);
        HelixWorkQueue_RecycleChunk(&g_q, c);
    }
    assert(HelixWorkQueue_ChunkCount(&g_q) <= 2U);
    assert(HelixWorkQueue_PublishedBatches(&g_q) >= prevPub);
    return NULL;
}

int main(void) {
    HelixWorkQueue_Init(&g_q);

    // Pre-seed one recycled chunk into `freeCache[0]` so `AllocChunk` exercises
    // the lock-free `freeCache` acquire/release handoff concurrently.
    HelixWorkChunk *seed = HelixWorkQueue_AllocChunk(&g_q);
    HelixWorkQueue_RecycleChunk(&g_q, seed);

    pthread_t p0, p1, c0;
    assert(pthread_create(&p0, NULL, producer0, NULL) == 0);
    assert(pthread_create(&p1, NULL, producer1, NULL) == 0);
    assert(pthread_create(&c0, NULL, consumer, NULL) == 0);
    assert(pthread_join(p0, NULL) == 0);
    assert(pthread_join(p1, NULL) == 0);
    assert(pthread_join(c0, NULL) == 0);

    // Drain any remaining chunks post-join and verify exact-once completeness.
    HelixWorkChunk *rem;
    while ((rem = HelixWorkQueue_PopChunk(&g_q)) != NULL) {
        assert(HelixWorkQueue_ChunkCount(&g_q) <= 2U);
        recordChunk(rem);
        HelixWorkQueue_RecycleChunk(&g_q, rem);
    }

    assert(HelixWorkQueue_IsEmpty(&g_q));
    assert(HelixWorkQueue_ChunkCount(&g_q) == 0U);
    assert(HelixWorkQueue_PublishedBatches(&g_q) == 2ULL);
    assert(atomic_load_explicit(&g_q.lanes[0].mpscHead, memory_order_acquire) ==
           NULL);
    assert(atomic_load_explicit(&g_q.lanes[0].count, memory_order_acquire) ==
           0U);
    for (int id = 1; id <= 4; id++) {
        assert(g_seen[id] == 1);
    }

    HelixWorkQueue_Destroy(&g_q);
    return 0;
}

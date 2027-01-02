/*
 * Helix GC Layer-6 Zero-Drift Weak-Memory Microkernel #47 (GenMC RC11 / ARMv8):
 * Direct-Header `HelixArraySliceQueue` Overflow Count Publication Ordering &
 * RC11/ARMv8 `seq_cst` Dekker Termination Rendezvous with Mutator Assist
 *
 * Directly `#include`s the PRODUCTION header `HelixWorkQueue.h` (zero hand-copy
 * drift!) with DPOR-scaled `HELIX_ARRAY_SLICE_RING_CAP = 2U`:
 *
 *   1. Overflow publication ordering (`overflowCount++ (release)` strictly
 *      BEFORE `sliceCount++ (seq_cst)` in `HelixArraySliceQueue_Push`, and
 *      `sliceCount-- (acq_rel)` strictly BEFORE `overflowCount-- (release)` in
 *      `HelixArraySliceQueue_Pop`):
 *      - Pre-fills the 2-slot MPMC ring (`slices 1, 2`). Producer confirms the
 *        ring is full, signals `g_enteredOverflow = 1`, and pushes `slice 3`
 *        via the overflow path.
 *      - Consumer waits until `g_enteredOverflow == 1`, drains the 2 ring
 *        slots so the ring is empty, then checks `Count(&q) > 0`: once
 *        `sliceCount > 0` observes overflow `slice 3`, `Pop` MUST observe
 *        `overflowCount > 0` and succeed on the very first call (zero spurious
 *        false-negative).
 *      - Under `-DHELIX_GENMC_BROKEN_OVERFLOW_ORDER=1` (reversing overflow
 *        Push to `sliceCount++` before `overflowCount++`), consumer observes
 *        `Count > 0` on the empty ring and then reads `overflowCount == 0`,
 *        returning `false` -> GenMC rejects under BOTH `--rc11` and `--arm8`!
 *
 *   2. RC11 / ARMv8 Dekker termination rendezvous (`HelixYoungGC.c` /
 *      `HelixOldMark.c` / `HelixAssist.c`):
 *      - `assistInFlight` starts at `1` (active concurrent assist).
 *      - `assistMutator` pushes `slice 1` via `HelixArraySliceQueue_Push`
 *        (`sliceCount++ (seq_cst)` -> `s->seq = pos + 1 (release)`) and then
 *        decrements `assistInFlight` (`seq_cst`).
 *      - `evacWorker` executes `workingWorkers-- (seq_cst)` -> waits until
 *        `Count(&q) > 0U || (workingWorkers == 0 && assistInFlight == 0)`
 *        (`seq_cst`), then resumes and pops `slice 1` once `s->seq` opens.
 *      - Under Gate B (production), `evacWorker` MUST observe and pop `slice 1`
 *        across every RC11 & ARMv8 interleaving (`g_termPopped == 1`).
 *      - Under `-DHELIX_GENMC_BROKEN_MODEL=1` (omitting `assistInFlight == 0`
 *        and weakening `workingWorkers--` / `Count` to `acq_rel` / `acquire`),
 *        `evacWorker` exits early with `g_termPopped == 0` -> GenMC rejects!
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
#define HELIX_ARRAY_SLICE_RING_CAP 2U

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include "HelixWorkQueue.h"

_Static_assert(HELIX_ARRAY_SLICE_RING_CAP == 2U,
               "GenMC DPOR array-slice ring override must remain active");

static HelixArraySliceQueue g_ovfQ;
static atomic_int g_enteredOverflow;
static _Atomic(int) g_ovfFalseNegative;
static _Atomic(int) g_ovfPopped[4];

static HelixArraySlice makeSlice(uint32_t id) {
    HelixArraySlice s;
    s.array = (void *)(uintptr_t)(0x1000U + ((uintptr_t)id << 4));
    s.startIdx = id;
    s.endIdx = id + 1U;
    s.srcRegion = id;
    s.flags = 1U;
    return s;
}

static void pushOverflowUnderTest(HelixArraySliceQueue *q,
                                  HelixArraySlice slice) {
    // Ring is pre-filled (`s1, s2`), so `TryPush` deterministically returns
    // false; notify consumer that we are entering the overflow path.
    assert(!helixArraySliceRingTryPush(q, &slice));
    atomic_store_explicit(&g_enteredOverflow, 1, memory_order_release);
#ifdef HELIX_GENMC_BROKEN_OVERFLOW_ORDER
    helix_mutex_lock(&q->lock);
    HelixArraySliceChunk *c = q->head;
    if (c == NULL || c->count == HELIX_ARRAY_SLICE_CHUNK_SIZE) {
        c = (HelixArraySliceChunk *)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixArraySliceChunk));
        c->count = 0U;
        c->next = q->head;
        q->head = c;
    }
    helixArraySliceCopy(&c->items[c->count++], &slice);
    // Broken: publishes `sliceCount++` BEFORE `overflowCount++`.
    atomic_fetch_add_explicit(&q->sliceCount, 1U, memory_order_seq_cst);
    atomic_fetch_add_explicit(&q->overflowCount, 1U, memory_order_release);
    helix_mutex_unlock(&q->lock);
#else
    // Production overflow path (`overflowCount++ (release)` strictly BEFORE
    // `sliceCount++ (seq_cst)` under `q->lock`).
    helix_mutex_lock(&q->lock);
    HelixArraySliceChunk *c = q->head;
    if (c == NULL || c->count == HELIX_ARRAY_SLICE_CHUNK_SIZE) {
        c = (HelixArraySliceChunk *)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixArraySliceChunk));
        c->count = 0U;
        c->next = q->head;
        q->head = c;
    }
    helixArraySliceCopy(&c->items[c->count++], &slice);
    atomic_fetch_add_explicit(&q->overflowCount, 1U, memory_order_release);
    atomic_fetch_add_explicit(&q->sliceCount, 1U, memory_order_seq_cst);
    helix_mutex_unlock(&q->lock);
#endif
}

static void *ovfProducer(void *arg) {
    (void)arg;
    pushOverflowUnderTest(&g_ovfQ, makeSlice(3U));
    return NULL;
}

static void *ovfConsumer(void *arg) {
    (void)arg;
    while (atomic_load_explicit(&g_enteredOverflow, memory_order_acquire) ==
           0) {
    }
    HelixArraySlice out;
    for (uint32_t k = 0U; k < 2U; k++) {
        assert(helixArraySliceRingTryPop(&g_ovfQ, &out));
        assert(out.startIdx == 1U || out.startIdx == 2U);
        atomic_fetch_add_explicit(&g_ovfPopped[out.startIdx], 1,
                                  memory_order_relaxed);
    }
    // Ring is now empty; if `Count > 0` observes overflow `slice 3`, `Pop` MUST
    // observe `overflowCount > 0` and return `true` (never spurious `false`).
    if (HelixArraySliceQueue_Count(&g_ovfQ) > 0U) {
        if (!HelixArraySliceQueue_Pop(&g_ovfQ, &out)) {
            atomic_store_explicit(&g_ovfFalseNegative, 1, memory_order_relaxed);
        } else {
            assert(out.startIdx == 3U);
            atomic_fetch_add_explicit(&g_ovfPopped[3], 1, memory_order_relaxed);
        }
    }
    return NULL;
}

static HelixArraySliceQueue g_termQ;
static atomic_int g_workingWorkers;
static atomic_int g_assistInFlight;
static atomic_int g_termPopped;

static void *assistMutator(void *arg) {
    (void)arg;
    HelixArraySliceQueue_Push(&g_termQ, makeSlice(1U));
    atomic_fetch_sub_explicit(&g_assistInFlight, 1, memory_order_seq_cst);
    return NULL;
}

static void *evacWorker(void *arg) {
    (void)arg;
    HelixArraySlice out;
    if (HelixArraySliceQueue_Pop(&g_termQ, &out)) {
        assert(out.startIdx == 1U);
        atomic_fetch_add_explicit(&g_termPopped, 1, memory_order_relaxed);
        return NULL;
    }
#ifdef HELIX_GENMC_BROKEN_MODEL
    atomic_fetch_sub_explicit(&g_workingWorkers, 1, memory_order_acq_rel);
    if (atomic_load_explicit(&g_termQ.sliceCount, memory_order_acquire) == 0U &&
        atomic_load_explicit(&g_workingWorkers, memory_order_acquire) == 0) {
        return NULL;
    }
    while (!HelixArraySliceQueue_Pop(&g_termQ, &out)) {
    }
    assert(out.startIdx == 1U);
    atomic_fetch_add_explicit(&g_termPopped, 1, memory_order_relaxed);
#else
    atomic_fetch_sub_explicit(&g_workingWorkers, 1, memory_order_seq_cst);
    while (
        HelixArraySliceQueue_Count(&g_termQ) == 0U &&
        (atomic_load_explicit(&g_workingWorkers, memory_order_seq_cst) != 0 ||
         atomic_load_explicit(&g_assistInFlight, memory_order_seq_cst) != 0)) {
    }
    if (HelixArraySliceQueue_Count(&g_termQ) > 0U) {
        atomic_fetch_add_explicit(&g_workingWorkers, 1, memory_order_acq_rel);
        // Retry `Pop` across the 1-instruction `sliceCount++ -> s->seq` ring
        // publication window (matching `HelixYoungGC.c`'s resumed work loop).
        while (!HelixArraySliceQueue_Pop(&g_termQ, &out)) {
        }
        assert(out.startIdx == 1U);
        atomic_fetch_add_explicit(&g_termPopped, 1, memory_order_relaxed);
    }
#endif
    return NULL;
}

int main(void) {
#ifndef HELIX_GENMC_BROKEN_MODEL
    // Part 1: Overflow publication ordering (`overflowCount -> sliceCount`).
    HelixArraySliceQueue_Init(&g_ovfQ);
    atomic_init(&g_enteredOverflow, 0);
    atomic_init(&g_ovfFalseNegative, 0);
    for (int i = 0; i < 4; i++) {
        atomic_init(&g_ovfPopped[i], 0);
    }
    HelixArraySlice s1 = makeSlice(1U);
    HelixArraySlice s2 = makeSlice(2U);
    assert(helixArraySliceRingTryPush(&g_ovfQ, &s1));
    assert(helixArraySliceRingTryPush(&g_ovfQ, &s2));

    pthread_t tp, tc;
    pthread_create(&tp, NULL, ovfProducer, NULL);
    pthread_create(&tc, NULL, ovfConsumer, NULL);
    pthread_join(tp, NULL);
    pthread_join(tc, NULL);

    assert(atomic_load_explicit(&g_ovfFalseNegative, memory_order_relaxed) ==
           0);
    HelixArraySlice rem;
    while (HelixArraySliceQueue_Pop(&g_ovfQ, &rem)) {
        assert(rem.startIdx == 3U);
        atomic_fetch_add_explicit(&g_ovfPopped[3], 1, memory_order_relaxed);
    }
    assert(atomic_load_explicit(&g_ovfPopped[1], memory_order_relaxed) == 1);
    assert(atomic_load_explicit(&g_ovfPopped[2], memory_order_relaxed) == 1);
    assert(atomic_load_explicit(&g_ovfPopped[3], memory_order_relaxed) == 1);
    assert(HelixArraySliceQueue_IsEmpty(&g_ovfQ));
    HelixArraySliceQueue_Destroy(&g_ovfQ);
#endif

#ifndef HELIX_GENMC_BROKEN_OVERFLOW_ORDER
    // Part 2: RC11 / ARMv8 Dekker termination rendezvous with active assist.
    HelixArraySliceQueue_Init(&g_termQ);
    atomic_init(&g_workingWorkers, 1);
    atomic_init(&g_assistInFlight, 1);
    atomic_init(&g_termPopped, 0);

    pthread_t tw, ta;
    pthread_create(&ta, NULL, assistMutator, NULL);
    pthread_create(&tw, NULL, evacWorker, NULL);
    pthread_join(ta, NULL);
    pthread_join(tw, NULL);

    assert(atomic_load_explicit(&g_termPopped, memory_order_relaxed) == 1);
    assert(HelixArraySliceQueue_IsEmpty(&g_termQ));
    HelixArraySliceQueue_Destroy(&g_termQ);
#endif
    return 0;
}

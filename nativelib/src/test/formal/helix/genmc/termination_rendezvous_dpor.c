/*
 * Helix GC Layer-6 Zero-Drift Weak-Memory Microkernel #20 (GenMC RC11 / ARMv8):
 * Multi-Queue Active-Worker Termination Rendezvous Protocol
 * (`HelixOldMark.c:1066-1114` & `HelixYoungGC.c:1129-1169` + `HelixSpanRing.h`)
 *
 * Verifies the exact multi-queue active-worker termination handshake across
 * two parallel GC workers sharing:
 *   - Queue A (`g_q1State`, modeling `oldMarkQueue`/`youngWorkQueue` with
 *     atomic `acq_rel` pop + `acquire` `HasWork` check), AND
 *   - Queue B (REAL production `HelixSpanRing.h` lock-free per-worker SPMC
 *     slots + single-word `spanWorkMask` + Dekker
 *     `helixSpanSpmcMaybeClearMaskBit` transient-0 clear/restore window).
 *
 * Cross-Queue Multi-Hop Graph (Strictly Single-Producer Per Slot):
 *   - Worker 0 (`HELIX_MAX_GC_THREADS` -> slot 0) and Worker 1 (`0` -> slot 1)
 *     start with `g_workingWorkers = 2` and Queue A holding Item 1.
 *   - Whichever worker claims Item 1 marks `g_done[1] = 1` (`relaxed`) and
 *     publishes Span 2 into its OWN exclusive SPMC slot (`selfSlot`) via
 *     production `helixSpanSpmcPushBatch`, strictly preserving the SPMC
 *     single-producer-per-slot invariant.
 *   - Either worker observing `spanWorkMask != 0` pops/steals Span 2 from the
 *     active victim slot via production `helixSpanSpmcPopBatch` (`stealHalf =
 *     (victimSlot != selfSlot)`) and marks `g_done[2] = 1` (`relaxed`).
 *
 * Exact Production Rendezvous (`HelixOldMark.c:1076-1114`):
 *   1. If `hasAnyWork()` (`q1State > 0 || HelixSpanRingPool_HasWork`), keep
 *      working.
 *   2. `atomic_fetch_sub_explicit(&g_workingWorkers, 1, memory_order_acq_rel)`.
 *   3. Wait until either `hasAnyWork()` or `load(&g_workingWorkers, acquire) ==
 *      0`.
 *   4. If `hasAnyWork()`, increment `g_workingWorkers` (`acq_rel`) BEFORE
 *      looping back to pop.
 *   5. Only terminate when `load(&g_workingWorkers, acquire) == 0 &&
 *      !hasAnyWork()`.
 *
 * Safety & Visibility Properties Proven:
 *   1. Zero premature exit & cross-worker mark visibility: the instant EITHER
 *      worker exits the rendezvous loop, BOTH `g_done[1] == 1` and
 *      `g_done[2] == 1` (`relaxed` loads!) MUST already be visible via the
 *      `acq_rel -> acquire` happens-before chain on `g_workingWorkers`.
 *   2. Exact-once processing & clean emptiness after join.
 *
 * Negative Self-Tests:
 *   - Gate A1 (`-DHELIX_GENMC_BROKEN_MODEL=1`): omits `g_workingWorkers`
 *     rendezvous (exiting on first `!hasAnyWork()`, the classic pre-V13 bug)
 *     -> GenMC MUST fail with Assertion violation under RC11 & ARMv8!
 *   - Gate A2 (`-DHELIX_GENMC_BROKEN_RELAXED_MODEL=1`): keeps the full
 *     rendezvous loop intact but weakens `g_workingWorkers` from
 *     `acq_rel`/`acquire` to `relaxed` -> exiting worker observes
 *     `workingWorkers == 0` without happens-before to sibling's `g_done[i]`
 *     -> GenMC MUST fail with Assertion violation under BOTH RC11 & ARMv8!
 */

#ifdef NDEBUG
#error "GenMC verification kernel must not be compiled with -DNDEBUG"
#endif
#if defined(HELIX_GENMC_BROKEN_MODEL) &&                                       \
    defined(HELIX_GENMC_BROKEN_RELAXED_MODEL)
#error "Broken-model Gate A1 and Gate A2 macros are mutually exclusive"
#endif

#define SCALANATIVE_GC_HELIX 1
#define HELIX_FORMAL_TEST 1
#define HELIX_SPAN_RING_TEST_OVERRIDES 1
#define HELIX_SPAN_LOCAL_CAP 4U
#define HELIX_SPAN_SPMC_CAP 2U
#define HELIX_SPAN_SPILL_PERIOD 2U
#define HELIX_SPAN_SPILL_MAX 2U
#define HELIX_SPAN_STEAL_BATCH_MAX 2U
#define HELIX_SPAN_OVERFLOW_CHUNK_SIZE 4U
#define HELIX_SPAN_OVERFLOW_FREE_CAP 2U

#include <assert.h>
#include "HelixSpanRing.h"
#include <pthread.h>

_Static_assert(HELIX_SPAN_SPMC_CAP == 2U && HELIX_SPAN_SPILL_PERIOD == 2U,
               "GenMC test overrides must be active");

uint8_t HelixNuma_CurrentDomain(int slotIdx) {
    (void)slotIdx;
    return 0U;
}

bool mutex_init(mutex_t *ref) { return pthread_mutex_init(ref, NULL) == 0; }
bool mutex_lock(mutex_t *ref) { return pthread_mutex_lock(ref) == 0; }
bool mutex_unlock(mutex_t *ref) { return pthread_mutex_unlock(ref) == 0; }

#ifdef HELIX_GENMC_BROKEN_RELAXED_MODEL
#define WORK_RMW_MO memory_order_relaxed
#define WORK_LOAD_MO memory_order_relaxed
#else
#define WORK_RMW_MO memory_order_acq_rel
#define WORK_LOAD_MO memory_order_acquire
#endif

// Single-word atomic Queue A (atomically claims Item 1 and transitions count
// 1 -> 0 with `acq_rel`, modeling mutex-serialized `HelixWorkQueue_PopChunk`).
static _Atomic(uint32_t) g_q1State;

static HelixSpanRingPool g_spanPool;
static atomic_int g_workingWorkers;

static _Atomic(int) g_done[3];
static _Atomic(int) g_processed[3];

static bool q1TryPop(uint32_t *outItem) {
    uint32_t expected = 1U;
    if (atomic_load_explicit(&g_q1State, memory_order_acquire) == 0U) {
        return false;
    }
    if (atomic_compare_exchange_strong_explicit(&g_q1State, &expected, 0U,
                                                memory_order_acq_rel,
                                                memory_order_relaxed)) {
        *outItem = 1U;
        return true;
    }
    return false;
}

static bool hasAnyWork(void) {
    return atomic_load_explicit(&g_q1State, memory_order_acquire) > 0U ||
           HelixSpanRingPool_HasWork(&g_spanPool);
}

static void *workerThread(void *arg) {
    int workerId = (int)(intptr_t)arg;
    int selfSlot = HelixFj_SlotIndex(workerId);
    assert(selfSlot == 0 || selfSlot == 1);
    uint32_t batch[HELIX_SPAN_STEAL_BATCH_MAX] = {0};

    for (;;) {
        uint32_t obj = 0U;
        if (q1TryPop(&obj)) {
            assert(obj == 1U);
            atomic_store_explicit(&g_done[1], 1, memory_order_relaxed);
            atomic_fetch_add_explicit(&g_processed[1], 1, memory_order_relaxed);
            // Publish Span 2 strictly into this worker's OWN SPMC slot
            // (`selfSlot`), preserving production single-producer-per-slot.
            uint32_t tmpRing[HELIX_SPAN_LOCAL_CAP] = {0};
            tmpRing[0] = 2U;
            uint32_t pushed = helixSpanSpmcPushBatch(
                &g_spanPool, selfSlot, tmpRing, 0U, HELIX_SPAN_LOCAL_MASK, 1U);
            assert(pushed == 1U);
            continue;
        }

        uint64_t mask = atomic_load_explicit(&g_spanPool.spanWorkMask,
                                             memory_order_acquire);
        if (mask != 0ULL) {
            int victimSlot = (int)HelixSwar_Ctz64(mask);
            bool stealHalf = (victimSlot != selfSlot);
            uint32_t got = helixSpanSpmcPopBatch(&g_spanPool, victimSlot,
                                                 stealHalf, batch);
            if (got > 0U) {
                assert(got == 1U && batch[0] == 2U);
                atomic_store_explicit(&g_done[2], 1, memory_order_relaxed);
                atomic_fetch_add_explicit(&g_processed[2], 1,
                                          memory_order_relaxed);
                continue;
            }
        }

        if (hasAnyWork()) {
            continue;
        }

#ifdef HELIX_GENMC_BROKEN_MODEL
        // Broken pre-V13 behavior: exit immediately when queues appear empty,
        // without waiting for `g_workingWorkers == 0`.
        break;
#else
        atomic_fetch_sub_explicit(&g_workingWorkers, 1, WORK_RMW_MO);
        bool resumed = false;
        for (;;) {
            if (hasAnyWork()) {
                atomic_fetch_add_explicit(&g_workingWorkers, 1, WORK_RMW_MO);
                resumed = true;
                break;
            }
            if (atomic_load_explicit(&g_workingWorkers, WORK_LOAD_MO) == 0) {
                if (!hasAnyWork()) {
                    break;
                }
                atomic_fetch_add_explicit(&g_workingWorkers, 1, WORK_RMW_MO);
                resumed = true;
                break;
            }
        }
        if (!resumed) {
            break;
        }
#endif
    }

    // Immediate exit visibility invariant: once a worker terminates the
    // rendezvous, BOTH cross-queue items MUST already be complete & visible!
    assert(atomic_load_explicit(&g_done[1], memory_order_relaxed) == 1);
    assert(atomic_load_explicit(&g_done[2], memory_order_relaxed) == 1);
    return NULL;
}

int main(void) {
    assert(mutex_init(&g_spanPool.overflowLock));
    atomic_init(&g_spanPool.spanWorkMask, 0ULL);
    atomic_init(&g_spanPool.overflowCount, 0U);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_init(&g_spanPool.domainMasks[d], 0ULL);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_init(&g_spanPool.slots[i].head, 0ULL);
        atomic_init(&g_spanPool.slots[i].tail, 0ULL);
    }
    assert(HelixFj_SlotIndex(HELIX_MAX_GC_THREADS) != HelixFj_SlotIndex(0));

    atomic_init(&g_q1State, 1U);
    atomic_init(&g_workingWorkers, 2);
    for (int i = 0; i < 3; i++) {
        atomic_init(&g_done[i], 0);
        atomic_init(&g_processed[i], 0);
    }

    pthread_t w0, w1;
    // `HELIX_MAX_GC_THREADS` (coordinator -> slot 0) and helper `0` (-> slot 1)
    pthread_create(&w0, NULL, workerThread,
                   (void *)(intptr_t)HELIX_MAX_GC_THREADS);
    pthread_create(&w1, NULL, workerThread, (void *)(intptr_t)0);
    pthread_join(w0, NULL);
    pthread_join(w1, NULL);

    assert(atomic_load_explicit(&g_q1State, memory_order_acquire) == 0U);
    assert(HelixSpanRingPool_IsEmpty(&g_spanPool));
    assert(atomic_load_explicit(&g_processed[1], memory_order_relaxed) == 1);
    assert(atomic_load_explicit(&g_processed[2], memory_order_relaxed) == 1);
    return 0;
}

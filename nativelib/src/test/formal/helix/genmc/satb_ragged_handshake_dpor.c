/*
 * Helix GC Layer-6 Weak-Memory Microkernel #24 (GenMC RC11 / ARMv8):
 * FUGC-Inspired Deterministic Ragged-Safepoint SATB Soft Handshake
 * (`HelixBarrier.c`: `HelixBarrier_EnqueueSatbValidated` /
 * `HelixBarrier_FlushSatbHandshakeSlow`, `HelixMutator.c`:
 * `HelixMutatorThread_EnterUnmanaged`, `HelixOldEvac.c`:
 * `helix_runRaggedSatbPreDrain`)
 *
 * Verifies the lock-free Store-Buffer Dekker protocol and `@blocking` Unmanaged
 * pre-flush invariant that allow Old Phase 1 tail convergence to drain mutator
 * SATB buffers without global pre-drain STWs (`mprotect` TLB shootdowns):
 *   1. Thread 1 (Managed mutator, 0->1 `satb.count` transition):
 *      buffers non-atomic payload `101` into local `t1.satb`, publishes
 *      `satbHasPending = 1` (`seq_cst`), reads `satbHandshakeEpoch`
 * (`seq_cst`), and immediately flushes into lock-free MPSC `g_satbQueue` if the
 * epoch was already bumped.
 *   2. Thread 2 (Mutator entering `@blocking` Unmanaged):
 *      buffers payload `202` into `t2.satb`, pre-flushes into `g_satbQueue`
 *      (`seq_cst` Treiber CAS), clears `satbHasPending = 0` (`release`),
 *      advances `satbAckEpoch` (`release`), and publishes `state = UNMANAGED`
 *      (`release`).
 *   3. Thread 3 (Old GC Coordinator):
 *      bumps `target = fetch_add(satbHandshakeEpoch, 1, seq_cst) + 1`, reads
 *      each mutator's `satbHasPending` (`seq_cst`) and `satbAckEpoch`
 *      (`acquire`), and drains `g_satbQueue` (`atomic_exchange(NULL,
 * seq_cst)`).
 *
 * Safety & Completeness Properties Proven (RC11 & ARMv8):
 *   1. Dekker No-Lost-SATB: whenever Coordinator classifies Thread 1 as clean
 *      (`satbHasPending == 0 || ack >= target`), Thread 1 MUST NOT retain
 *      unflushed item `101` locally (`t1.count == 0` and item `101` is 100%
 *      transferred to `g_satbQueue`).
 *   2. Unmanaged Pre-Flush Visibility: whenever Coordinator observes Thread 2
 *      in `UNMANAGED` state with `satbHasPending == 0`, Coordinator's immediate
 *      `g_satbQueue` drain MUST observe payload `202` with zero data races.
 *   3. Zero data races on thread-owned non-atomic SATB slots and transferred
 *      MPSC queue nodes.
 *
 * Negative Self-Tests:
 *   - Gate A1 (`-DHELIX_GENMC_BROKEN_MODEL=1`): downgrades the `satbHasPending`
 *     / `satbHandshakeEpoch` Dekker pair to `memory_order_relaxed` -> rejected
 *     under BOTH `--rc11` and `--arm8` (Thread 1 keeps `101` local while
 *     Coordinator observes `satbHasPending == 0`).
 *   - Gate A2 (`-DHELIX_GENMC_BROKEN_ACQREL_MODEL=1`): downgrades `seq_cst`
 *     Store-Buffer pair to `release`/`acquire` -> rejected under `--rc11`.
 */

#ifdef NDEBUG
#error "GenMC verification kernel must not be compiled with -DNDEBUG"
#endif

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define STATE_MANAGED 0
#define STATE_UNMANAGED 1

typedef struct SatbNode {
    int payload;
    struct SatbNode *next;
} SatbNode;

typedef struct MockMutator {
    int localPayload;
    int count;
    _Atomic(uint8_t) satbHasPending;
    _Atomic(uint32_t) satbAckEpoch;
    _Atomic(int) state;
    SatbNode node;
} MockMutator;

static _Atomic(uint32_t) g_satbHandshakeEpoch = 0U;
static _Atomic(SatbNode *) g_satbQueue = NULL;
static _Atomic(uint64_t) g_satbPublishedBatches = 0ULL;

static MockMutator g_t1;
static MockMutator g_t2;

static bool g_coordSawT1Clean = false;
static bool g_coordSawT2UnmanagedClean = false;
static uint64_t g_coordPubBefore = 0ULL;
static uint64_t g_coordPubAfter = 0ULL;
static int g_coordSeen1 = 0;
static int g_coordSeen2 = 0;

static inline bool epochReached(uint32_t ack, uint32_t target) {
    return (uint32_t)(ack - target) < 0x80000000U;
}

static void mpscPushSatb(SatbNode *n) {
    atomic_fetch_add_explicit(&g_satbPublishedBatches, 1ULL,
                              memory_order_release);
    SatbNode *old = atomic_load_explicit(&g_satbQueue, memory_order_relaxed);
    do {
        n->next = old;
    } while (!atomic_compare_exchange_strong_explicit(
        &g_satbQueue, &old, n, memory_order_seq_cst, memory_order_relaxed));
}

static void flushLocalSatb(MockMutator *m, uint32_t ackEpoch) {
    if (m->count > 0) {
        m->node.payload = m->localPayload;
        mpscPushSatb(&m->node);
        m->count = 0;
    }
    atomic_store_explicit(&m->satbHasPending, 0U, memory_order_release);
    atomic_store_explicit(&m->satbAckEpoch, ackEpoch, memory_order_release);
}

static void drainSatbQueue(int *seen1, int *seen2) {
    SatbNode *list =
        atomic_exchange_explicit(&g_satbQueue, NULL, memory_order_seq_cst);
    while (list != NULL) {
        SatbNode *next = list->next;
        int val = list->payload;
        if (val == 101) {
            (*seen1)++;
        } else if (val == 202) {
            (*seen2)++;
        } else {
            assert(0 && "corrupt SATB payload");
        }
        list = next;
    }
}

static void *mutator1Entry(void *arg) {
    (void)arg;
    // Managed mutator 0->1 SATB transition
    // (`HelixBarrier_EnqueueSatbValidated`)
    g_t1.localPayload = 101;
    g_t1.count = 1;
#ifdef HELIX_GENMC_BROKEN_MODEL
    atomic_store_explicit(&g_t1.satbHasPending, 1U, memory_order_relaxed);
    uint32_t req =
        atomic_load_explicit(&g_satbHandshakeEpoch, memory_order_relaxed);
#elif defined(HELIX_GENMC_BROKEN_ACQREL_MODEL)
    atomic_store_explicit(&g_t1.satbHasPending, 1U, memory_order_release);
    uint32_t req =
        atomic_load_explicit(&g_satbHandshakeEpoch, memory_order_acquire);
#else
    atomic_store_explicit(&g_t1.satbHasPending, 1U, memory_order_seq_cst);
    uint32_t req =
        atomic_load_explicit(&g_satbHandshakeEpoch, memory_order_seq_cst);
#endif
    uint32_t ack =
        atomic_load_explicit(&g_t1.satbAckEpoch, memory_order_relaxed);
    if (!epochReached(ack, req)) {
        flushLocalSatb(&g_t1, req);
    }
    return NULL;
}

static void *mutator2Entry(void *arg) {
    (void)arg;
    // Mutator already holds buffered SATB item `202` (`satbHasPending == 1`)
    // and enters `@blocking` Unmanaged (`HelixMutatorThread_EnterUnmanaged`
    // pre-flush invariant).
    uint32_t req =
        atomic_load_explicit(&g_satbHandshakeEpoch, memory_order_acquire);
    flushLocalSatb(&g_t2, req);
    atomic_store_explicit(&g_t2.state, STATE_UNMANAGED, memory_order_release);
    return NULL;
}

static void *coordinatorEntry(void *arg) {
    (void)arg;
    // Coordinator snapshots monotonic `PublishedBatches`, bumps
    // `satbHandshakeEpoch`, and checks pending flags
    // (`helix_runRaggedSatbPreDrain`).
    g_coordPubBefore =
        atomic_load_explicit(&g_satbPublishedBatches, memory_order_acquire);
#ifdef HELIX_GENMC_BROKEN_MODEL
    uint32_t target = atomic_fetch_add_explicit(&g_satbHandshakeEpoch, 1U,
                                                memory_order_relaxed) +
                      1U;
    uint8_t p1 =
        atomic_load_explicit(&g_t1.satbHasPending, memory_order_relaxed);
#elif defined(HELIX_GENMC_BROKEN_ACQREL_MODEL)
    uint32_t target = atomic_fetch_add_explicit(&g_satbHandshakeEpoch, 1U,
                                                memory_order_release) +
                      1U;
    uint8_t p1 =
        atomic_load_explicit(&g_t1.satbHasPending, memory_order_acquire);
#else
    uint32_t target = atomic_fetch_add_explicit(&g_satbHandshakeEpoch, 1U,
                                                memory_order_seq_cst) +
                      1U;
    uint8_t p1 =
        atomic_load_explicit(&g_t1.satbHasPending, memory_order_seq_cst);
#endif
    uint32_t a1 =
        atomic_load_explicit(&g_t1.satbAckEpoch, memory_order_acquire);
    g_coordSawT1Clean = (p1 == 0U || epochReached(a1, target));

    // Exact production predicate: coordinator checks `satbHasPending == 0`
    // directly (without reading `t2.state`) before draining `g_satbQueue`.
    uint8_t p2 =
        atomic_load_explicit(&g_t2.satbHasPending, memory_order_seq_cst);
    g_coordSawT2UnmanagedClean = (p2 == 0U);
    g_coordPubAfter =
        atomic_load_explicit(&g_satbPublishedBatches, memory_order_acquire);

    drainSatbQueue(&g_coordSeen1, &g_coordSeen2);
    return NULL;
}

int main(void) {
    atomic_init(&g_satbHandshakeEpoch, 0U);
    atomic_init(&g_satbQueue, NULL);
    atomic_init(&g_satbPublishedBatches, 0ULL);

    atomic_init(&g_t1.satbHasPending, 0U);
    atomic_init(&g_t1.satbAckEpoch, 0U);
    atomic_init(&g_t1.state, STATE_MANAGED);
    g_t1.count = 0;

    g_t2.localPayload = 202;
    g_t2.count = 1;
    atomic_init(&g_t2.satbHasPending, 1U);
    atomic_init(&g_t2.satbAckEpoch, 0U);
    atomic_init(&g_t2.state, STATE_MANAGED);

    pthread_t t1, t2, tc;
    pthread_create(&t1, NULL, mutator1Entry, NULL);
    pthread_create(&t2, NULL, mutator2Entry, NULL);
    pthread_create(&tc, NULL, coordinatorEntry, NULL);

    pthread_join(t1, NULL);
    pthread_join(t2, NULL);
    pthread_join(tc, NULL);

    int tailSeen1 = 0;
    int tailSeen2 = 0;
    drainSatbQueue(&tailSeen1, &tailSeen2);

    // Property 1 (Dekker No-Lost-SATB): if Coordinator thought T1 was clean,
    // T1 MUST have flushed item 101 into `g_satbQueue` (zero stranded items!).
    if (g_coordSawT1Clean) {
        assert(g_t1.count == 0);
        assert(g_coordSeen1 + tailSeen1 == 1);
    }

    // Property 2 (Unmanaged Pre-Flush Visibility): if Coordinator observed T2
    // in UNMANAGED state with `satbHasPending == 0`, payload 202 MUST already
    // have been visible in Coordinator's immediate drain (before tail drain)
    // AND the monotonic published-batch counter MUST have advanced.
    if (g_coordSawT2UnmanagedClean) {
        assert(g_coordSeen2 == 1);
        assert(g_coordPubAfter >= 1ULL);
        if (g_coordPubBefore == 0ULL) {
            assert(g_coordPubAfter > g_coordPubBefore);
        }
    }

    // Property 3 (Global Conservation & Monotonic Batch Exactness):
    assert(g_t2.count == 0);
    assert(g_coordSeen2 + tailSeen2 == 1);
    assert(g_t1.count + g_coordSeen1 + tailSeen1 == 1);
    assert(g_coordPubAfter >= g_coordPubBefore);
    assert(
        atomic_load_explicit(&g_satbPublishedBatches, memory_order_acquire) ==
        (uint64_t)(g_coordSeen1 + tailSeen1 + g_coordSeen2 + tailSeen2));
    return 0;
}

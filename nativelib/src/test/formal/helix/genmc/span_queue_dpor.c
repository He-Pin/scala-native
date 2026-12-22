// =============================================================================
// Helix GC Layer 6 (GenMC RC11 DPOR): Green Tea Span Queue & Dekker Re-Check
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldMark.c
//     - helixEnqueueOldSpan() (IDLE -> SINGLE|rep -> MULTI)
//     - sweepOldSpan()        (SINGLE fast path + MULTI SIMD diff + Dekker
//                              post-release check on stack-local localScanned)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. Zero lost marks: every liveBitmap bit set concurrently by producers is
//      eventually scanned (`scannedBitmap == 0x7ULL`) and `spanQueueState ==
//      IDLE`.
//   2. Zero RC11 data races on NON-ATOMIC `scannedBitmap` across concurrent
//      `SINGLE -> MULTI` upgrades and Dekker post-release requeues.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`) weakens memory orders &
//      drops the Dekker fence; GenMC MUST reject it.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define HELIX_SPAN_STATE_IDLE ((uint16_t)0x0000U)
#define HELIX_SPAN_STATE_SINGLE ((uint16_t)0x4000U)
#define HELIX_SPAN_STATE_MULTI ((uint16_t)0x8000U)
#define HELIX_SPAN_STATE_MASK ((uint16_t)0xC000U)
#define HELIX_SPAN_REP_MASK ((uint16_t)0x03FFU)

#ifdef HELIX_GENMC_BROKEN_MODEL
#define LIVE_MARK_ORDER memory_order_relaxed
#define ENQUEUE_LOAD_ORDER memory_order_relaxed
#define IDLE_STORE_ORDER memory_order_relaxed
#define DEKKER_FENCE() ((void)0)
#define RECHECK_LOAD_ORDER memory_order_relaxed
#else
#define LIVE_MARK_ORDER memory_order_seq_cst
#define ENQUEUE_LOAD_ORDER memory_order_seq_cst
#define IDLE_STORE_ORDER memory_order_seq_cst
#define DEKKER_FENCE() atomic_thread_fence(memory_order_seq_cst)
// Exact match to `HelixSimd_SpanHasPending` (`HelixSimd.h:148`): relaxed load
// ordered strictly after `spanQueueState = IDLE (seq_cst)` by `DEKKER_FENCE()`.
#define RECHECK_LOAD_ORDER memory_order_relaxed
#endif

static _Atomic(uint64_t) liveBitmap = 0ULL;
// Deliberately NON-ATOMIC, matching `uint64_t *scannedWords` in
// `HelixOldMark.c:398`: GenMC's RC11 race detector verifies exclusive span
// ownership throughout `sweepOldSpan`.
static uint64_t scannedBitmap = 0ULL;
static _Atomic(uint16_t) spanQueueState = HELIX_SPAN_STATE_IDLE;

// Atomic FIFO token counter modeling `HelixSpanQueue` acquire/release handoff
// (mutex-protected PushChunk/PopChunk synchronizes producer push with consumer
// pop without adding unnecessary mutex-contention interleavings in DPOR).
static _Atomic(int) qPending = 0;

static void pushSpan(void) {
    atomic_fetch_add_explicit(&qPending, 1, memory_order_release);
}

static bool popSpan(void) {
    int cur = atomic_load_explicit(&qPending, memory_order_acquire);
    while (cur > 0) {
        if (atomic_compare_exchange_strong_explicit(&qPending, &cur, cur - 1,
                                                    memory_order_acq_rel,
                                                    memory_order_acquire)) {
            return true;
        }
    }
    return false;
}

static void helixEnqueueOldSpan(uint16_t rep) {
    uint16_t cur = atomic_load_explicit(&spanQueueState, ENQUEUE_LOAD_ORDER);
    for (;;) {
        uint16_t st = cur & HELIX_SPAN_STATE_MASK;
        if (st == HELIX_SPAN_STATE_MULTI) {
            return;
        }
        if (st == HELIX_SPAN_STATE_IDLE) {
            uint16_t desired =
                HELIX_SPAN_STATE_SINGLE | (uint16_t)(rep & HELIX_SPAN_REP_MASK);
            if (atomic_compare_exchange_strong_explicit(
                    &spanQueueState, &cur, desired, memory_order_seq_cst,
                    memory_order_seq_cst)) {
                pushSpan();
                return;
            }
        } else {
            // st == HELIX_SPAN_STATE_SINGLE
            if (atomic_compare_exchange_strong_explicit(
                    &spanQueueState, &cur, HELIX_SPAN_STATE_MULTI,
                    memory_order_seq_cst, memory_order_seq_cst)) {
                return;
            }
        }
    }
}

static void sweepOldSpan(void) {
    uint16_t stWord =
        atomic_load_explicit(&spanQueueState, memory_order_acquire);
    if ((stWord & HELIX_SPAN_STATE_MASK) == HELIX_SPAN_STATE_SINGLE) {
        uint16_t rep = (uint16_t)(stWord & HELIX_SPAN_REP_MASK);
        uint64_t bit = 1ULL << rep;
        if ((scannedBitmap & bit) == 0ULL) {
            scannedBitmap |= bit;
        }
        uint16_t expected = stWord;
        if (atomic_compare_exchange_strong_explicit(
                &spanQueueState, &expected, HELIX_SPAN_STATE_IDLE,
                memory_order_seq_cst, memory_order_acquire)) {
            return;
        }
        // Concurrent hit upgraded SINGLE -> MULTI; fall through to full diff.
    }

    // Models `HelixSimd_SpanDiffAndMark` (`HelixSimd.h:51`): acquire fence
    // followed by relaxed reads of `liveBitmap`, updating non-atomic
    // `scannedBitmap` and snapshotting into stack-local `localScanned` BEFORE
    // releasing ownership.
    atomic_thread_fence(memory_order_acquire);
    uint64_t seen = atomic_load_explicit(&liveBitmap, memory_order_relaxed);
    uint64_t diff = seen & ~scannedBitmap;
    uint64_t localScanned = scannedBitmap | diff;
    scannedBitmap = localScanned;

    // Release span ownership & Dekker post-release check using stack-local
    // `localScanned` (never reading shared `scannedBitmap` after IDLE store).
    atomic_store_explicit(&spanQueueState, HELIX_SPAN_STATE_IDLE,
                          IDLE_STORE_ORDER);
    DEKKER_FENCE();
    uint64_t recheckSeen =
        atomic_load_explicit(&liveBitmap, RECHECK_LOAD_ORDER);
    if ((recheckSeen & ~localScanned) != 0ULL) {
        uint16_t cur =
            atomic_load_explicit(&spanQueueState, memory_order_acquire);
        for (;;) {
            uint16_t st = cur & HELIX_SPAN_STATE_MASK;
            if (st == HELIX_SPAN_STATE_MULTI) {
                break;
            }
            if (st == HELIX_SPAN_STATE_IDLE) {
                if (atomic_compare_exchange_strong_explicit(
                        &spanQueueState, &cur, HELIX_SPAN_STATE_MULTI,
                        memory_order_acq_rel, memory_order_acquire)) {
                    pushSpan();
                    break;
                }
            } else {
                // st == HELIX_SPAN_STATE_SINGLE
                if (atomic_compare_exchange_strong_explicit(
                        &spanQueueState, &cur, HELIX_SPAN_STATE_MULTI,
                        memory_order_acq_rel, memory_order_acquire)) {
                    break;
                }
            }
        }
    }
}

static void *producer0(void *arg) {
    (void)arg;
    // Two distinct hits from producer0 drive IDLE -> SINGLE|0 -> MULTI so
    // consumer0 exercises both the SINGLE fast path and the MULTI Dekker path.
    uint64_t prev0 =
        atomic_fetch_or_explicit(&liveBitmap, 1ULL << 0, LIVE_MARK_ORDER);
    if ((prev0 & (1ULL << 0)) == 0ULL) {
        helixEnqueueOldSpan(0U);
    }
    uint64_t prev1 =
        atomic_fetch_or_explicit(&liveBitmap, 1ULL << 1, LIVE_MARK_ORDER);
    if ((prev1 & (1ULL << 1)) == 0ULL) {
        helixEnqueueOldSpan(1U);
    }
    return NULL;
}

static void *producer1(void *arg) {
    (void)arg;
    // Third hit races directly with consumer's MULTI -> IDLE release + Dekker
    // post-release check (exercising both lost-mark safety and concurrent
    // SINGLE|2 upgrade while another consumer sweeps).
    uint64_t prev =
        atomic_fetch_or_explicit(&liveBitmap, 1ULL << 2, LIVE_MARK_ORDER);
    if ((prev & (1ULL << 2)) == 0ULL) {
        helixEnqueueOldSpan(2U);
    }
    return NULL;
}

static void *consumer(void *arg) {
    (void)arg;
    if (popSpan()) {
        sweepOldSpan();
    }
    return NULL;
}

int main(void) {
    pthread_t p0, p1, c0, c1;
    pthread_create(&p0, NULL, producer0, NULL);
    pthread_create(&p1, NULL, producer1, NULL);
    pthread_create(&c0, NULL, consumer, NULL);
    pthread_create(&c1, NULL, consumer, NULL);

    pthread_join(p0, NULL);
    pthread_join(p1, NULL);
    pthread_join(c0, NULL);
    pthread_join(c1, NULL);

    // Final quiescent drain (models active-worker rendezvous draining any
    // remaining queued spans after all producers finished).
    while (popSpan()) {
        sweepOldSpan();
    }

    assert(scannedBitmap == 0x7ULL);
    assert(atomic_load_explicit(&spanQueueState, memory_order_relaxed) ==
           HELIX_SPAN_STATE_IDLE);
    return 0;
}

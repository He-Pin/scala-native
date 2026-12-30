// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Inline Constant-Order Op.CmpXchg
// Fast Path (`(evacActive | markingActive) == 0`) vs STW Phase Transitions
// =============================================================================
// Mirrors exact C11/LLVM IR semantics from:
//   tools/src/main/scala/scala/scalanative/codegen/HelixLowering.scala
//     - tryGenCmpXchgWithBarriers() (`0x0000FFFF` fastL / slowL lowering)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixSynchronizer.c
//     - Stop-The-World phase flip (`evacActive` / `markingActive`)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across:
//   - Thread 1 (Mutator): loads packed `(markingActive << 8) | evacActive` from
//     `helixStatePacked` (`relaxed`), branches to inline `fastL` when
//     `(packed & 0xFFFF) == 0` (executing hardware `cmpxchg` + 2-instruction
//     post-write card mark with ZERO safepoints inside `fastL`), or falls back
//     to `slowL` (SATB pre-write log + `cmpxchg` + card mark). Polls safepoints
//     strictly before and after the CAS sequence.
//   - Thread 2 (GC Coordinator): stops the world via Dekker safepoint
//     handshake, sets `markingActive = 1` (`helixStatePacked = 0x0100`),
//     resumes mutators, then runs concurrent Old-Mark slot read + card check.
//
// Invariants proved:
//   1. SATB Snapshot Completeness: if `cmpxchg` executes AFTER Init-Mark STW
//      flips `markingActive = 1` (i.e. `OBJ_OLD` belonged to the pre-mark
//      snapshot), either the concurrent marker observes `OBJ_OLD` or `slowL`
//      logged `OBJ_OLD` in the SATB buffer (`satbLogged == 1`).
//   2. Post-Write Card Visibility: whenever `cmpxchg` succeeds and publishes
//      `OBJ_NEW`, any post-CAS STW/Young-GC card scanner observes
//      `cardDirty==1`.
//   3. Gate A negative self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1`: inserts a safepoint poll between
//        loading `helixStatePacked == 0` and executing `fastL` `cmpxchg` ->
//        STW flips `markingActive = 1` in between, `fastL` overwrites `OBJ_OLD`
//        without SATB logging, and `OBJ_OLD` is lost (Safety violation).
//      - `-DHELIX_GENMC_BROKEN_NOCARD_MODEL=1`: omits the 2-instruction card
//        mark on `fastL` CAS success -> post-CAS card scanner observes
//        `OBJ_NEW` with `cardDirty == 0` (Safety violation).
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define OBJ_OLD 1U
#define OBJ_NEW 2U

static _Atomic(uint32_t) helixStatePacked = 0U;
static _Atomic(uint32_t) heapSlot = OBJ_OLD;
static _Atomic(uint32_t) cardDirty = 0U;
static _Atomic(uint32_t) satbLogged = 0U;

// STW safepoint handshake (simplified Dekker + resume flag).
static _Atomic(uint32_t) stwRequest = 0U;
static _Atomic(uint32_t) mutatorParked = 0U;
static _Atomic(uint32_t) stwResume = 0U;
static _Atomic(uint32_t) initMarkPublished = 0U;

// Ghost witness recording whether `OBJ_OLD` was still in `heapSlot` at the
// Init-Mark STW snapshot instant.
static _Atomic(uint32_t) snapAtInitMark = 0U;
static _Atomic(uint32_t) markObservedSlot = 0U;

static void mutatorSafepointPoll(void) {
    if (atomic_load_explicit(&stwRequest, memory_order_acquire) != 0U) {
        atomic_store_explicit(&mutatorParked, 1U, memory_order_release);
        while (atomic_load_explicit(&stwResume, memory_order_acquire) == 0U) {
            // Bounded wait (GenMC spin-assume handles cleanly).
        }
    }
}

static void *mutatorThread(void *arg) {
    (void)arg;
    // Possible safepoint BEFORE the inline CmpXchg sequence.
    mutatorSafepointPoll();

    // Load packed `(markingActive << 8) | evacActive` (E1 `0x0000FFFF` gate).
    uint32_t packed =
        atomic_load_explicit(&helixStatePacked, memory_order_relaxed);

#ifdef HELIX_GENMC_BROKEN_MODEL
    // BROKEN: illegally allow a safepoint poll between reading `packed == 0`
    // and entering `fastL`, letting STW flip `markingActive = 1` mid-sequence.
    mutatorSafepointPoll();
#endif

    if ((packed & 0xFFFFU) == 0U) {
        // Fast path (`fastL`): NO safepoint, inline hardware cmpxchg + card.
        uint32_t expected = OBJ_OLD;
        if (atomic_compare_exchange_strong_explicit(
                &heapSlot, &expected, OBJ_NEW, memory_order_acq_rel,
                memory_order_acquire)) {
#ifndef HELIX_GENMC_BROKEN_NOCARD_MODEL
            atomic_store_explicit(&cardDirty, 1U, memory_order_release);
#endif
        }
    } else {
        // Slow path (`slowL`): SATB pre-write log + cmpxchg + card mark.
        uint32_t prev = atomic_load_explicit(&heapSlot, memory_order_acquire);
        if (prev == OBJ_OLD) {
            atomic_store_explicit(&satbLogged, 1U, memory_order_release);
        }
        uint32_t expected = OBJ_OLD;
        if (atomic_compare_exchange_strong_explicit(
                &heapSlot, &expected, OBJ_NEW, memory_order_acq_rel,
                memory_order_acquire)) {
            atomic_store_explicit(&cardDirty, 1U, memory_order_release);
        }
    }

    // Safepoint AFTER the CAS + card mark complete.
    mutatorSafepointPoll();
    // Ensure GC STW can always complete even if it starts after the mutator
    // finishes this function (models mutator exiting to Unmanaged/termination).
    atomic_store_explicit(&mutatorParked, 1U, memory_order_release);
    return NULL;
}

static void *gcCoordinatorThread(void *arg) {
    (void)arg;
    // Enter Init-Mark STW: request safepoint and wait until mutator parks.
    atomic_store_explicit(&stwRequest, 1U, memory_order_release);
    while (atomic_load_explicit(&mutatorParked, memory_order_acquire) == 0U) {
        // Wait for mutator to reach safepoint.
    }

    // Inside STW: record exact Init-Mark snapshot of `heapSlot` and flip
    // `markingActive = 1` (`0x0100`).
    uint32_t snap = atomic_load_explicit(&heapSlot, memory_order_acquire);
    atomic_store_explicit(&snapAtInitMark, snap, memory_order_relaxed);
    atomic_store_explicit(&helixStatePacked, 0x0100U, memory_order_release);
    atomic_store_explicit(&initMarkPublished, 1U, memory_order_release);

    // Resume mutator.
    atomic_store_explicit(&stwResume, 1U, memory_order_release);

    // Concurrent marker reads `heapSlot` after Init-Mark STW ends.
    uint32_t seen = atomic_load_explicit(&heapSlot, memory_order_acquire);
    atomic_store_explicit(&markObservedSlot, seen, memory_order_relaxed);
    return NULL;
}

int main(void) {
    pthread_t tMut, tGc;
    assert(pthread_create(&tMut, NULL, mutatorThread, NULL) == 0);
    assert(pthread_create(&tGc, NULL, gcCoordinatorThread, NULL) == 0);

    assert(pthread_join(tMut, NULL) == 0);
    assert(pthread_join(tGc, NULL) == 0);

    uint32_t snap = atomic_load_explicit(&snapAtInitMark, memory_order_acquire);
    uint32_t seen =
        atomic_load_explicit(&markObservedSlot, memory_order_acquire);
    uint32_t satb = atomic_load_explicit(&satbLogged, memory_order_acquire);
    uint32_t finalSlot = atomic_load_explicit(&heapSlot, memory_order_acquire);
    uint32_t card = atomic_load_explicit(&cardDirty, memory_order_acquire);

    // Invariant 1 (SATB completeness): if `OBJ_OLD` was present in `heapSlot`
    // at Init-Mark STW, the concurrent marker MUST observe `OBJ_OLD` OR `slowL`
    // MUST have logged it in SATB.
    if (snap == OBJ_OLD && seen != OBJ_OLD && satb == 0U) {
        assert(0 && "E1 inline CmpXchg lost SATB snapshot object across STW!");
        abort();
    }

    // Invariant 2 (Card mark visibility): if CAS published `OBJ_NEW`, the card
    // table entry MUST be dirty after the CAS completes.
    if (finalSlot == OBJ_NEW && card == 0U) {
        assert(0 && "E1 inline CmpXchg published OBJ_NEW without dirty card!");
        abort();
    }
    return 0;
}

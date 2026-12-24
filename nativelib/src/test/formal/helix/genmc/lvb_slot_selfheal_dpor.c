// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): LVB CAS Self-Heal vs Mutator Store
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - scalanative_GC_helix_lvb_slow()     (TryInstallForwarding + CAS heal +
//                                            oldLvbBuf -> oldLvbCopyQueue)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixObject.h
//     - HelixObject_TryInstallForwarding()  (acq_rel CAS on header word)
//     - HelixObject_ResolveForwarded()      (acquire load on header word)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across:
//   - Mutator A (LVB reader): loads `OLD_OBJ` from `heapSlot`, evacuates to
//     To-Space `COPY_A` (publishing non-atomic `copyPayload = 0xCAFE` before
//     `TryInstallForwarding`), pushes winner to `oldLvbCopyQueue`, and heals
//     `heapSlot` via `CAS(OLD_OBJ -> winner)`.
//   - Mutator B (concurrent writer): overwrites `heapSlot` with `NEW_OBJ`
//     (distinct post-TAMS / non-CSet object).
//   - GC Worker (Phase 4.3 card scanner): resolves `heapSlot` and heals
//     `CAS(OLD_OBJ -> winner)`, then Finish-Group drains `oldLvbCopyQueue`
//     and verifies `winner`'s non-atomic `copyPayload == 0xCAFE` with ZERO
//     race.
//
// Invariants proved:
//   1. `heapSlot` NEVER loses Mutator B's `NEW_OBJ` write (`slot == NEW_OBJ`).
//   2. Whichever thread wins `TryInstallForwarding`, the published To-Space
//      copy's non-atomic field `copyPayload == 0xCAFE` is 100% visible without
//      data race to BOTH the reader resolving the forwarding header AND the
//      Finish-Group consumer draining `oldLvbCopyQueue`.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): uses a plain atomic store
//      instead of CAS on LVB self-heal -> overwrites Mutator B's `NEW_OBJ`;
//      GenMC MUST catch the Safety violation under BOTH RC11 & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define OBJ_OLD 1U
#define OBJ_COPY_A 2U
#define OBJ_COPY_W 3U
#define OBJ_NEW 4U

// Header word of OBJ_OLD (0 = unforwarded, >0 = forwarded To-Space object ID)
static _Atomic(uint32_t) oldHeader = 0U;
// Shared reference slot in an Old/Young object (1-element array so GenMC
// prints `heapSlot[0]` unambiguously in coherence traces; models both 32-bit
// compressed and 64-bit wide slots).
static _Atomic(uint32_t) heapSlot[1] = {OBJ_OLD};

// Non-atomic payloads of the two candidate To-Space copies (index 2 and 3).
static uint64_t copyPayload[4] = {0ULL, 0ULL, 0ULL, 0ULL};

// Single-slot lock-free publication representing `oldLvbCopyQueue` push before
// Finish-Group STW drain.
static _Atomic(uint32_t) lvbCopyQueueItem = 0U;

static uint32_t evacuateOldObj(uint32_t candidateId) {
    uint32_t fwd = atomic_load_explicit(&oldHeader, memory_order_acquire);
    if (fwd != 0U) {
        return fwd;
    }
    // Write To-Space copy fields non-atomically strictly BEFORE acq_rel CAS.
    copyPayload[candidateId] = 0xCAFEULL;
    uint32_t expected = 0U;
    if (atomic_compare_exchange_strong_explicit(
            &oldHeader, &expected, candidateId, memory_order_acq_rel,
            memory_order_acquire)) {
        // Winner publishes copy to `oldLvbCopyQueue` with release semantics.
        atomic_store_explicit(&lvbCopyQueueItem, candidateId,
                              memory_order_release);
        return candidateId;
    }
    return expected;
}

static void healSlot(uint32_t expectedOld, uint32_t resolved) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    (void)expectedOld;
    atomic_store_explicit(&heapSlot[0], resolved, memory_order_release);
#else
    uint32_t exp = expectedOld;
    (void)atomic_compare_exchange_strong_explicit(&heapSlot[0], &exp, resolved,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed);
#endif
}

static void *mutatorLvbReader(void *arg) {
    (void)arg;
    uint32_t ref = atomic_load_explicit(&heapSlot[0], memory_order_acquire);
    if (ref == OBJ_OLD) {
        uint32_t resolved = evacuateOldObj(OBJ_COPY_A);
        assert(copyPayload[resolved] == 0xCAFEULL);
        healSlot(OBJ_OLD, resolved);
    }
    return NULL;
}

static void *mutatorWriter(void *arg) {
    (void)arg;
    atomic_store_explicit(&heapSlot[0], OBJ_NEW, memory_order_release);
    return NULL;
}

static void *gcWorkerScanner(void *arg) {
    (void)arg;
    uint32_t ref = atomic_load_explicit(&heapSlot[0], memory_order_acquire);
    if (ref == OBJ_OLD) {
        uint32_t resolved = evacuateOldObj(OBJ_COPY_W);
        assert(copyPayload[resolved] == 0xCAFEULL);
        healSlot(OBJ_OLD, resolved);
    }
    return NULL;
}

int main(void) {
    pthread_t tA, tB, tW;
    assert(pthread_create(&tA, NULL, mutatorLvbReader, NULL) == 0);
    assert(pthread_create(&tB, NULL, mutatorWriter, NULL) == 0);
    assert(pthread_create(&tW, NULL, gcWorkerScanner, NULL) == 0);

    assert(pthread_join(tA, NULL) == 0);
    assert(pthread_join(tB, NULL) == 0);
    assert(pthread_join(tW, NULL) == 0);

    // Mutator B's store of OBJ_NEW must NEVER be overwritten by a stale LVB or
    // GC-worker self-heal.
    uint32_t finalSlot =
        atomic_load_explicit(&heapSlot[0], memory_order_acquire);
    if (finalSlot != OBJ_NEW) {
        assert(0 && "LVB/worker self-heal overwrote concurrent mutator store!");
        abort();
    }
    // Finish-Group drains oldLvbCopyQueue and verifies winner copy visibility.
    uint32_t queued =
        atomic_load_explicit(&lvbCopyQueueItem, memory_order_acquire);
    if (queued != 0U) {
        if (copyPayload[queued] != 0xCAFEULL) {
            assert(0 &&
                   "To-Space copy payload not visible via oldLvbCopyQueue");
            abort();
        }
    }
    return 0;
}

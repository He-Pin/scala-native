// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): STW Permanent-Pin Recompute vs
// Concurrent Unmanaged `scalanative_GC_helix_pin_raw_ptr`
// =============================================================================
// Mirrors exact C11 atomic operations from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixCollector.c
//     - helix_recomputeRegionPermanentPinsSTWEx():
//         Snapshots `pinBitmap.words[w]`, computes `deadPins = pins &
//         ~keepMask` (strictly dead pre-TAMS granules), clears ONLY `deadPins`
//         via `atomic_fetch_and_explicit(..., ~deadPins, acq_rel)`, and
//         subtracts only the bits transitioned 1->0 from `r->permanentPinCount`
//         via a saturating CAS loop.
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - scalanative_GC_helix_pin_raw_ptr() (Unmanaged FFI during Final-Mark /
//       Full STW while `csetTable[rIdx] == HELIX_CSET_NONE`):
//         `AddTransientPin(seq_cst)` -> `load(csetTable, seq_cst) == NONE` ->
//         `atomic_fetch_or(&pinBitmap, liveBit, acq_rel)` ->
//         `atomic_fetch_add(&permanentPinCount, 1, release)` ->
//         `seq_cst fence` -> `ReleaseTransientPin(release)`.
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. Zero lost live pin bits and exact final `permanentPinCount == 1` when an
//      Unmanaged FFI thread pins a live object (bit 1, `keepMask` set) sharing
//      the same 64-granule `pinBitmap` word as a dead pinned object (bit 0).
//   2. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): models the legacy blind
//      `atomic_store_explicit(&pinBitmap, survivingPins)` + blind
//      `atomic_store_explicit(&permanentPinCount, livePinCount)`; GenMC MUST
//      catch the lost pin bit / zeroed `permanentPinCount` UAF under BOTH
//      `--rc11` and `--arm8`.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

static const uint64_t DEAD_BIT = 1ULL << 0;
static const uint64_t LIVE_BIT = 1ULL << 1;
static const uint64_t KEEP_MASK = 1ULL << 1; // bit 0 dead, bit 1 live

static _Atomic(uint64_t) pinBitmapWord = 1ULL << 0; // dead object pre-pinned
static _Atomic(uint32_t) permanentPinCount = 1U;
static _Atomic(uint32_t) transientPinCount = 0U;
static _Atomic(uint8_t) csetTable =
    0U; // HELIX_CSET_NONE during Final-Mark/Full STW

static void *unmanagedPinRawPtrThread(void *arg) {
    (void)arg;
    // Unmanaged FFI thread pins live object (LIVE_BIT) in same word as
    // DEAD_BIT.
    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_seq_cst);
    uint8_t csetAfter = atomic_load_explicit(&csetTable, memory_order_seq_cst);
    assert(csetAfter == 0U);
    uint64_t prev = atomic_fetch_or_explicit(&pinBitmapWord, LIVE_BIT,
                                             memory_order_acq_rel);
    if ((prev & LIVE_BIT) == 0ULL) {
        atomic_fetch_add_explicit(&permanentPinCount, 1U, memory_order_release);
    }
    atomic_thread_fence(memory_order_seq_cst);
    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_release);
    return NULL;
}

static void *stwRecomputeThread(void *arg) {
    (void)arg;
    if (atomic_load_explicit(&permanentPinCount, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint64_t pins = atomic_load_explicit(&pinBitmapWord, memory_order_acquire);
    if (pins == 0ULL) {
        return NULL;
    }
#if defined(HELIX_GENMC_BROKEN_MODEL)
    uint64_t surviving = pins & KEEP_MASK;
    if (surviving != pins) {
        atomic_store_explicit(&pinBitmapWord, surviving, memory_order_relaxed);
    }
    uint32_t liveCount = (uint32_t)__builtin_popcountll(surviving);
    atomic_store_explicit(&permanentPinCount, liveCount, memory_order_release);
#else
    uint64_t deadPins = pins & ~KEEP_MASK;
    uint32_t removed = 0U;
    if (deadPins != 0ULL) {
        uint64_t prev = atomic_fetch_and_explicit(&pinBitmapWord, ~deadPins,
                                                  memory_order_acq_rel);
        removed = (uint32_t)__builtin_popcountll(prev & deadPins);
    }
    if (removed > 0U) {
        uint32_t cur =
            atomic_load_explicit(&permanentPinCount, memory_order_acquire);
        for (;;) {
            uint32_t next = (cur > removed) ? (cur - removed) : 0U;
            if (atomic_compare_exchange_weak_explicit(
                    &permanentPinCount, &cur, next, memory_order_acq_rel,
                    memory_order_acquire)) {
                break;
            }
        }
    }
#endif
    return NULL;
}

int main(void) {
    pthread_t tFfi, tStw;
    pthread_create(&tFfi, NULL, unmanagedPinRawPtrThread, NULL);
    pthread_create(&tStw, NULL, stwRecomputeThread, NULL);
    pthread_join(tFfi, NULL);
    pthread_join(tStw, NULL);

    uint64_t finalBits =
        atomic_load_explicit(&pinBitmapWord, memory_order_acquire);
    uint32_t finalCount =
        atomic_load_explicit(&permanentPinCount, memory_order_acquire);
    uint32_t finalTrans =
        atomic_load_explicit(&transientPinCount, memory_order_acquire);

    // Dead pin MUST be pruned, live FFI pin MUST survive, and count MUST be 1.
    assert((finalBits & DEAD_BIT) == 0ULL);
    assert((finalBits & LIVE_BIT) == LIVE_BIT);
    assert(finalCount == 1U);
    assert(finalTrans == 0U);
    return 0;
}

// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Concurrent Permanent Pin vs
// Init-STW CSet Arming & Worker Evacuation Propagation (`racing_pin_cset_dpor`)
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - scalanative_GC_helix_pin():
//         1. `AddTransientPin` (`seq_cst`) -> stamp `PIN_BITMAP_DIRTY`
//            (`release`) -> `SetAtomic(pinBitmap)` (`acq_rel`) ->
//            `AddPermanentPin` (`acq_rel`) -> `fence(seq_cst)` ->
//            load `csetAfter = csetTable[rIdx]` (`seq_cst`) ->
//            `ReleaseTransientPin` (`release`).
//         2. If `wasInCSet || csetAfter != NONE`, call
//            `HelixObject_SynchronizePinHeader(target)` (idempotent `acq_rel`
//            CAS on `target->header` while unforwarded), then propagate
//            `PIN_BITMAP_DIRTY` + `pinBitmap` + `AddPermanentPin` onto `fwd`
//            whenever `fwd != target`.
//   nativelib/src/main/resources/scala-native/gc/helix/HelixYoungGC.c
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldEvac.c
//     - Init-Young / Init-Group-g CSet arming:
//         store `csetTable[rIdx] = CSET` (`seq_cst`) ->
//         load `transientPinCount || permanentPinCount` (`seq_cst`); if > 0,
//         revert `csetTable[rIdx] = NONE` (`release`).
//   nativelib/src/main/resources/scala-native/gc/helix/HelixCollector.c
//   nativelib/src/main/resources/scala-native/gc/helix/HelixCollectorInternal.h
//     - `evacuateObjectCore` / `youngVisitEasyTarget` +
//       `helix_propagateRacingPin` (ZERO `seq_cst` fence on worker fast path):
//         pre-check `PIN_BITMAP_DIRTY` (`acquire`) && `pinBitmap` (`acquire`);
//         install forwarding via `TryInstallForwarding` (`acq_rel` CAS);
//         re-check `PIN_BITMAP_DIRTY` (`acquire`) && `pinBitmap` (`acquire`)
//         to propagate racing pin onto To-Space `copy`.
//
// Invariants proved under exhaustive RC11 & ARMv8 DPOR:
//   1. Never can an object pinned via `scalanative_GC_helix_pin` be evacuated
//      to To-Space (`objHeader == OBJ_FWD`) without To-Space receiving the
//      permanent pin (`pinBitmapTo == 1 && permanentPinCountTo >= 1`).
//   2. If the object stays unforwarded in From-Space (`objHeader != OBJ_FWD`),
//      From-Space retains `pinBitmapFrom == 1 && permanentPinCountFrom >= 1`.
//   3. Negative self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1` (both RC11 & ARMv8): reproduces the
//        pre-fix `wasInCSet` TOCTOU where `csetTable` was read only before
//        publishing `permanentPinCount`, losing the To-Space pin when Init-STW
//        arms `csetTable` concurrently.
//      - `-DHELIX_GENMC_BROKEN_ACQREL_MODEL=1` (RC11 Store-Buffering `SB`):
//        starts with `csetTable == 1` already armed and omits the single-word
//        `SynchronizePinHeader` `acq_rel` CAS, reproducing the RC11 `SB`
//        lost-pin interleaving where mutator reads unforwarded `objHeader` and
//        worker reads `pinBitmapFrom == 0`.
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define OBJ_UNFWD ((uintptr_t)0x100U)
#define OBJ_FWD ((uintptr_t)0x203U)

#if defined(HELIX_GENMC_BROKEN_ACQREL_MODEL)
static _Atomic(uint8_t) csetTable = 1U;
#else
static _Atomic(uint8_t) csetTable = 0U;
#endif

static _Atomic(uint32_t) transientPinCountFrom = 0U;
static _Atomic(uint32_t) permanentPinCountFrom = 0U;
static _Atomic(uint32_t) regionFlagsFrom = 0U;
static _Atomic(uint64_t) pinBitmapFrom = 0ULL;

static _Atomic(uint32_t) permanentPinCountTo = 0U;
static _Atomic(uint32_t) regionFlagsTo = 0U;
static _Atomic(uint64_t) pinBitmapTo = 0ULL;

static _Atomic(uintptr_t) objHeader = OBJ_UNFWD;

static uintptr_t synchronizePinHeader(_Atomic(uintptr_t) *hdrSlot) {
    uintptr_t h = atomic_load_explicit(hdrSlot, memory_order_acquire);
    for (;;) {
        if ((h & 0x3U) == 0x3U) {
            return h;
        }
        if (atomic_compare_exchange_weak_explicit(
                hdrSlot, &h, h, memory_order_acq_rel, memory_order_acquire)) {
            return h;
        }
    }
}

static void propagatePinToCopy(void) {
    atomic_fetch_or_explicit(&regionFlagsTo, 1U, memory_order_release);
    uint64_t prev =
        atomic_fetch_or_explicit(&pinBitmapTo, 1ULL, memory_order_acq_rel);
    if ((prev & 1ULL) == 0ULL) {
        atomic_fetch_add_explicit(&permanentPinCountTo, 1U,
                                  memory_order_acq_rel);
    }
}

static void *mutatorPinThread(void *arg) {
    (void)arg;
    bool wasInCSet =
        atomic_load_explicit(&csetTable, memory_order_acquire) != 0U;
    if (wasInCSet) {
        uintptr_t h0 = atomic_load_explicit(&objHeader, memory_order_acquire);
        if ((h0 & 0x3U) == 0x3U) {
            propagatePinToCopy();
            return NULL;
        }
    }

#if defined(HELIX_GENMC_BROKEN_MODEL)
    // Legacy TOCTOU bug: no transientPin Dekker guard and no post-pin csetTable
    // re-check when `wasInCSet` was initially false.
    atomic_fetch_or_explicit(&regionFlagsFrom, 1U, memory_order_release);
    uint64_t prev =
        atomic_fetch_or_explicit(&pinBitmapFrom, 1ULL, memory_order_acq_rel);
    if ((prev & 1ULL) == 0ULL) {
        atomic_fetch_add_explicit(&permanentPinCountFrom, 1U,
                                  memory_order_acq_rel);
    }
    if (wasInCSet) {
        uintptr_t h1 = atomic_load_explicit(&objHeader, memory_order_acquire);
        if ((h1 & 0x3U) == 0x3U) {
            propagatePinToCopy();
        }
    }
#elif defined(HELIX_GENMC_BROKEN_ACQREL_MODEL)
    // Legacy RC11 Store-Buffering bug when CSet is already active: plain
    // acquire header load after acq_rel pinBitmap RMW does not synchronize-with
    // worker's acq_rel TryInstallForwarding CAS -> acquire pinBitmap load.
    atomic_fetch_or_explicit(&regionFlagsFrom, 1U, memory_order_release);
    uint64_t prev =
        atomic_fetch_or_explicit(&pinBitmapFrom, 1ULL, memory_order_acq_rel);
    if ((prev & 1ULL) == 0ULL) {
        atomic_fetch_add_explicit(&permanentPinCountFrom, 1U,
                                  memory_order_acq_rel);
    }
    uintptr_t h1 = atomic_load_explicit(&objHeader, memory_order_acquire);
    if ((h1 & 0x3U) == 0x3U) {
        propagatePinToCopy();
    }
#else
    // Production protocol: Dekker `transientPinCount` + `seq_cst` csetTable
    // check + zero-worker-overhead single-word `SynchronizePinHeader` CAS.
    atomic_fetch_add_explicit(&transientPinCountFrom, 1U, memory_order_seq_cst);
    atomic_fetch_or_explicit(&regionFlagsFrom, 1U, memory_order_release);
    uint64_t prev =
        atomic_fetch_or_explicit(&pinBitmapFrom, 1ULL, memory_order_acq_rel);
    if ((prev & 1ULL) == 0ULL) {
        atomic_fetch_add_explicit(&permanentPinCountFrom, 1U,
                                  memory_order_acq_rel);
    }
    atomic_thread_fence(memory_order_seq_cst);
    uint8_t csetAfter = atomic_load_explicit(&csetTable, memory_order_seq_cst);
    atomic_fetch_sub_explicit(&transientPinCountFrom, 1U, memory_order_release);

    if (wasInCSet || csetAfter != 0U) {
        uintptr_t hSync = synchronizePinHeader(&objHeader);
        if ((hSync & 0x3U) == 0x3U) {
            propagatePinToCopy();
        }
    }
#endif
    return NULL;
}

static void *gcArmAndEvacThread(void *arg) {
    (void)arg;
#if !defined(HELIX_GENMC_BROKEN_ACQREL_MODEL)
    // Init-Young / Init-Group-g STW Dekker CSet arming.
    atomic_store_explicit(&csetTable, 1U, memory_order_seq_cst);
    if (atomic_load_explicit(&transientPinCountFrom, memory_order_seq_cst) >
            0U ||
        atomic_load_explicit(&permanentPinCountFrom, memory_order_seq_cst) >
            0U) {
        atomic_store_explicit(&csetTable, 0U, memory_order_release);
        return NULL;
    }
#endif

    // Worker evacuation fast path (`evacuateObjectCore` /
    // `youngVisitEasyTarget` without `USES_SEPARATE_LOCKWORD` — zero `seq_cst`
    // fence!).
    uintptr_t orig = atomic_load_explicit(&objHeader, memory_order_acquire);
    if ((orig & 0x3U) == 0x3U) {
        return NULL;
    }
    if ((atomic_load_explicit(&regionFlagsFrom, memory_order_acquire) & 1U) !=
            0U &&
        (atomic_load_explicit(&pinBitmapFrom, memory_order_acquire) & 1ULL) !=
            0ULL) {
        return NULL;
    }
    for (;;) {
        if (atomic_compare_exchange_strong_explicit(&objHeader, &orig, OBJ_FWD,
                                                    memory_order_acq_rel,
                                                    memory_order_acquire)) {
            break;
        }
        if ((orig & 0x3U) == 0x3U) {
            return NULL;
        }
    }
    // `helix_propagateRacingPin` (`HelixCollectorInternal.h:252-267`)
    if ((atomic_load_explicit(&regionFlagsFrom, memory_order_acquire) & 1U) !=
            0U &&
        (atomic_load_explicit(&pinBitmapFrom, memory_order_acquire) & 1ULL) !=
            0ULL) {
        propagatePinToCopy();
    }
    return NULL;
}

int main(void) {
    pthread_t tMut, tGc;
    assert(pthread_create(&tMut, NULL, mutatorPinThread, NULL) == 0);
    assert(pthread_create(&tGc, NULL, gcArmAndEvacThread, NULL) == 0);
    assert(pthread_join(tMut, NULL) == 0);
    assert(pthread_join(tGc, NULL) == 0);

    assert(atomic_load_explicit(&transientPinCountFrom, memory_order_relaxed) ==
           0U);
    uintptr_t finalH = atomic_load_explicit(&objHeader, memory_order_relaxed);
    if ((finalH & 0x3U) == 0x3U) {
        // Object was forwarded to To-Space: To-Space copy MUST carry the
        // permanent pin!
        assert((atomic_load_explicit(&regionFlagsTo, memory_order_relaxed) &
                1U) != 0U);
        assert((atomic_load_explicit(&pinBitmapTo, memory_order_relaxed) &
                1ULL) != 0ULL);
        assert(atomic_load_explicit(&permanentPinCountTo,
                                    memory_order_relaxed) == 1U);
    } else {
        // Object stayed unforwarded in From-Space: From-Space MUST carry the
        // permanent pin!
        assert((atomic_load_explicit(&regionFlagsFrom, memory_order_relaxed) &
                1U) != 0U);
        assert((atomic_load_explicit(&pinBitmapFrom, memory_order_relaxed) &
                1ULL) != 0ULL);
        assert(atomic_load_explicit(&permanentPinCountFrom,
                                    memory_order_relaxed) == 1U);
    }
    return 0;
}

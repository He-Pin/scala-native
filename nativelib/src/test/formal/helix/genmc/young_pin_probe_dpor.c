// =============================================================================
// GenMC RC11 / ARMv8 DPOR Kernel #40:
// Young-Generation Pin-Probe (`HELIX_CSET_YOUNG_PINNED`) Soundness & Dekker
// Handshake (`HelixYoungGC.c` + `HelixBarrier.c`):
//
// Models two concurrent hazards simultaneously over a permanently-pinned
// `YOUNG_LEAF` region `R` containing two objects `X` (granule 0, initially
// reachable via an Old dirty card `oldSlot == OBJ_X`) and `Y` (granule 1,
// concurrently pinned by an Unmanaged/FFI `scalanative_GC_helix_pin_raw_ptr`
// or `scalanative_GC_pin_scoped` call):
//
// 1. Mutator LVB vs Card-Scan overwrite hazard (Object `X`):
//    - At Init-Young STW, `csetTable[R] = HELIX_CSET_YOUNG_PINNED (3)` is
//      published with `seq_cst` BEFORE mutators resume.
//    - Mutator loads `v = oldSlot`, executes the LVB (marking
//      `youngPinLiveBitmap[X] = 1` when `csetTable[R] == YOUNG_PINNED`), then
//      immediately overwrites `oldSlot = 0` BEFORE the Young card-scan worker
//      visits `oldSlot`!
//    - Under Gate B (production), either Card-Scan observes `oldSlot == OBJ_X`
//      and marks `youngPinLiveBitmap[X]`, OR the Mutator LVB already marked
//      `youngPinLiveBitmap[X]` before overwriting `oldSlot = 0`.
//    - Under `-DHELIX_GENMC_BROKEN_MODEL=1` (omitting LVB mark on
//      `HELIX_CSET_YOUNG_PINNED`), Card-Scan sees `oldSlot == 0` and
//      Finish-Young observes `youngPinLiveBitmap[X] == 0` while Mutator still
//      holds `X` -> assertion fails!
//
// 2. FFI `pin_raw_ptr` / `pin_scoped` `transientPinCount` Dekker hazard
//    (Object `Y`):
//    - Init-Young STW stores `csetTable[R] = YOUNG_PINNED (seq_cst)` -> loads
//      `transientPinCount (seq_cst)`; if `transientPinCount > 0`, backs off to
//      `csetTable[R] = NONE (release)`.
//    - FFI thread increments `transientPinCount (seq_cst)` -> loads
//      `csetTable[R] (seq_cst)`; if `YOUNG_PINNED`, marks
//      `youngPinLiveBitmap[Y] = 1` + `seq_cst` fence before releasing
//      `transientPinCount`.
//    - Under `-DHELIX_GENMC_BROKEN_DEKKER_MODEL=1` (dropping `seq_cst` to
//      `relaxed`), both sides miss each other and Finish-Young falsely reclaims
//      `R` while `Y` was live-pinned -> assertion fails!
// =============================================================================
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define CSET_NONE 0U
#define CSET_YOUNG_PINNED 3U
#define CSET_YOUNG_PINNED_LATCHED 5U
#define OBJ_X 1U

static inline int isYoungPinnedCSet(uint32_t cs) {
    return cs == CSET_YOUNG_PINNED || cs == CSET_YOUNG_PINNED_LATCHED;
}

static _Atomic(uint32_t) csetTableR;
static _Atomic(uint32_t) transientPinCount;
static _Atomic(uint32_t) youngPinLiveBits; // bit 0=X, 1=Y, 2=Z(dead), 3=W(live)
static _Atomic(uint32_t) pinBits;          // bit 0=X, 1=Y, 2=Z(dead), 3=W(live)
static _Atomic(uint32_t) permPinCount;
static _Atomic(uint32_t) weakRefZ;     // WeakReference pointing to dead Z
static _Atomic(uint32_t) oldSlot;      // Old->Young dirty-card slot
static _Atomic(uint32_t) initStwDone;  // STW release barrier (Init-Young)
static _Atomic(uint32_t) mutatorDone;  // Finish-Young STW join for mutator
static _Atomic(uint32_t) cardScanDone; // Finish-Young join for card worker

static uint32_t popcount4(uint32_t mask) {
    return ((mask >> 0) & 1U) + ((mask >> 1) & 1U) + ((mask >> 2) & 1U) +
           ((mask >> 3) & 1U);
}

// Thread 1: Managed Mutator loading `oldSlot` (via LVB) then overwriting it.
static void *mutator_lvb_thread(void *arg) {
    (void)arg;
    // Wait until Init-Young STW releases mutators (acquire pairs with STW).
    if (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint32_t v = atomic_load_explicit(&oldSlot, memory_order_acquire);
    if (v == OBJ_X) {
        // Inline LVB fast-path checks `csetTable[R] != CSET_NONE`.
        uint32_t cs = atomic_load_explicit(&csetTableR, memory_order_acquire);
        if (isYoungPinnedCSet(cs)) {
#ifndef HELIX_GENMC_BROKEN_MODEL
            atomic_fetch_or_explicit(&youngPinLiveBits, 1U << 0,
                                     memory_order_acq_rel);
#endif
        }
        // Mutator overwrites `oldSlot = 0` while still retaining `v` locally!
        atomic_store_explicit(&oldSlot, 0U, memory_order_release);
    }
    atomic_store_explicit(&mutatorDone, 1U, memory_order_release);
    return NULL;
}

// Thread 2: Unmanaged/FFI thread racing `scalanative_GC_pin_scoped(Y)` against
// Init-Young STW Dekker arming of `csetTable[R] = YOUNG_PINNED`. The FFI call
// holds `transientPinCount == 1` across Init-Young STW and calls
// `scalanative_GC_unpin_scoped` after Init-Young completes (before Finish-Young
// STW), modeling an active FFI call overlapping Init-Young STW.
static void *ffi_pinner_thread(void *arg) {
    (void)arg;
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_relaxed);
    uint32_t cs = atomic_load_explicit(&csetTableR, memory_order_relaxed);
#else
    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_seq_cst);
    uint32_t cs = atomic_load_explicit(&csetTableR, memory_order_seq_cst);
#endif
    if (isYoungPinnedCSet(cs)) {
        atomic_fetch_or_explicit(&youngPinLiveBits, 1U << 1,
                                 memory_order_acq_rel);
    }
    uint32_t prev =
        atomic_fetch_or_explicit(&pinBits, 1U << 1, memory_order_acq_rel);
    if ((prev & (1U << 1)) == 0U) {
        atomic_fetch_add_explicit(&permPinCount, 1U, memory_order_acq_rel);
    }
    return NULL;
}

// Thread 4: Unmanaged FFI thread calling `scalanative_GC_helix_pin_raw_ptr(W)`
// on a live unpinned object `W` (bit 3) concurrently with Finish-Young STW
// clearing `csetTable[R] = NONE` and pruning dead pin `Z` (bit 2).
static void *ffi_finish_pinner_thread(void *arg) {
    (void)arg;
    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_seq_cst);
    uint32_t cs = atomic_load_explicit(&csetTableR, memory_order_seq_cst);
    if (isYoungPinnedCSet(cs)) {
        atomic_fetch_or_explicit(&youngPinLiveBits, 1U << 3,
                                 memory_order_acq_rel);
    }
    uint32_t prev =
        atomic_fetch_or_explicit(&pinBits, 1U << 3, memory_order_acq_rel);
    if ((prev & (1U << 3)) == 0U) {
        atomic_fetch_add_explicit(&permPinCount, 1U, memory_order_acq_rel);
    }
    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_release);
    return NULL;
}

// Thread 3: Parallel Young card-scan worker scanning `oldSlot`.
static void *card_scan_worker(void *arg) {
    (void)arg;
    if (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint32_t v = atomic_load_explicit(&oldSlot, memory_order_acquire);
    if (v == OBJ_X) {
        uint32_t cs = atomic_load_explicit(&csetTableR, memory_order_relaxed);
        if (isYoungPinnedCSet(cs)) {
            atomic_fetch_or_explicit(&youngPinLiveBits, 1U << 0,
                                     memory_order_acq_rel);
        }
    }
    atomic_store_explicit(&cardScanDone, 1U, memory_order_release);
    return NULL;
}

int main(void) {
    atomic_init(&csetTableR, CSET_NONE);
    atomic_init(&transientPinCount, 0U);
    atomic_init(&youngPinLiveBits, 1U << 3);      // W (bit 3) live via root
    atomic_init(&pinBits, (1U << 0) | (1U << 2)); // X (live) & Z (dead) pinned
    atomic_init(&permPinCount, 2U);
    atomic_init(&weakRefZ, 1U);
    atomic_init(&oldSlot, OBJ_X); // Old->Young dirty card points to X
    atomic_init(&initStwDone, 0U);
    atomic_init(&mutatorDone, 0U);
    atomic_init(&cardScanDone, 0U);

    // Spawn FFI pinner BEFORE Init-Young STW arming (Unmanaged threads run
    // concurrently during STW!).
    pthread_t tFfi;
    pthread_create(&tFfi, NULL, ffi_pinner_thread, NULL);

    // Init-Young STW: Dekker arm `csetTableR = YOUNG_PINNED` -> check
    // `transientPinCount`.
    int armed = 0;
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_store_explicit(&csetTableR, CSET_YOUNG_PINNED, memory_order_relaxed);
    if (atomic_load_explicit(&transientPinCount, memory_order_relaxed) == 0U) {
        armed = 1;
    } else {
        atomic_store_explicit(&csetTableR, CSET_NONE, memory_order_relaxed);
    }
#else
    atomic_store_explicit(&csetTableR, CSET_YOUNG_PINNED, memory_order_seq_cst);
    if (atomic_load_explicit(&transientPinCount, memory_order_seq_cst) == 0U) {
        armed = 1;
    } else {
        (void)atomic_exchange_explicit(&csetTableR, CSET_NONE,
                                       memory_order_seq_cst);
    }
#endif

    // Release Init-Young STW: Managed mutator and card-scan worker now run.
    atomic_store_explicit(&initStwDone, 1U, memory_order_release);
    pthread_t tMut, tScan;
    pthread_create(&tMut, NULL, mutator_lvb_thread, NULL);
    pthread_create(&tScan, NULL, card_scan_worker, NULL);

    // FFI call finishes during concurrent Young GC (before Finish-Young STW)
    // and calls `scalanative_GC_unpin_scoped(Y)` (`ReleaseTransientPin`).
    pthread_join(tFfi, NULL);
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_relaxed);
#else
    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_release);
#endif

    // Finish-Young STW joins Managed mutator and card-scan worker.
    pthread_join(tMut, NULL);
    pthread_join(tScan, NULL);

    if (armed) {
        // Phase 2: Finish-Young STW races with concurrent Unmanaged FFI
        // `pin_raw_ptr(W)` across WeakRef processing (`weakRefZ` -> dead `Z`)
        // and `atomic_exchange(csetTableR, NONE, seq_cst)` dead-pin pruning.
        pthread_t tFin;
        pthread_create(&tFin, NULL, ffi_finish_pinner_thread, NULL);

        // WeakRef check for `LEAF` region `R`
        // (`HelixHeap_IsYoungPinnedPreservedAndLatch`): if `transientPinCount >
        // 0` preserves `weakRefZ`, MUST CAS-latch `csetTableR` (`3 -> 5`) so
        // Finish-Young does not prune/reclaim `Z` even if `tFin` observes
        // `NONE` and unpins before Finish-Young reads `transientPinCount`.
        uint32_t liveAtWeak =
            atomic_load_explicit(&youngPinLiveBits, memory_order_acquire);
        int pinnedAtWeak =
            (atomic_load_explicit(&csetTableR, memory_order_acquire) ==
             CSET_YOUNG_PINNED_LATCHED);
        if (!pinnedAtWeak && atomic_load_explicit(&transientPinCount,
                                                  memory_order_acquire) > 0U) {
            pinnedAtWeak = 1;
#ifndef HELIX_GENMC_BROKEN_LEAF_WEAK_LATCH
            uint32_t exp = CSET_YOUNG_PINNED;
            (void)atomic_compare_exchange_strong_explicit(
                &csetTableR, &exp, CSET_YOUNG_PINNED_LATCHED,
                memory_order_seq_cst, memory_order_acquire);
#endif
        }
        if (!pinnedAtWeak && (liveAtWeak & (1U << 2)) == 0U) {
            atomic_store_explicit(&weakRefZ, 0U, memory_order_release);
        }

        uint32_t prevCSet = atomic_exchange_explicit(&csetTableR, CSET_NONE,
                                                     memory_order_seq_cst);
        uint32_t trans =
            atomic_load_explicit(&transientPinCount, memory_order_seq_cst);
        if (prevCSet != CSET_YOUNG_PINNED_LATCHED && trans == 0U) {
            uint32_t live =
                atomic_load_explicit(&youngPinLiveBits, memory_order_acquire);
            // 1. Object `X` was reachable at Init-Young (held by Old dirty
            // card,
            //    possibly transferred to Mutator before overwrite): MUST be
            //    marked live (`bit 0 == 1`).
            assert((live & (1U << 0)) != 0U);
            // 2. Object `Y` was actively scoped-pinned across Init-Young STW:
            //    Dekker `seq_cst` guarantees `bit 1 == 1`.
            assert((live & (1U << 1)) != 0U);
            atomic_fetch_and_explicit(&youngPinLiveBits, ~live,
                                      memory_order_acq_rel);
            uint32_t pins =
                atomic_load_explicit(&pinBits, memory_order_acquire);
            uint32_t deadPins = pins & ~live;
            if (deadPins != 0U) {
                uint32_t prev = atomic_fetch_and_explicit(&pinBits, ~deadPins,
                                                          memory_order_acq_rel);
                uint32_t removed = popcount4(prev & deadPins);
                if (removed > 0U) {
                    atomic_fetch_sub_explicit(&permPinCount, removed,
                                              memory_order_acq_rel);
                }
            }
        }
        pthread_join(tFin, NULL);

        // Post-Finish-Young invariants: X, Y, and concurrently-pinned W MUST
        // all remain pinned, `permPinCount` MUST match `popcount(pinBits)`,
        // and if `weakRefZ` was preserved, `Z` MUST NOT have been pruned!
        uint32_t finalPins =
            atomic_load_explicit(&pinBits, memory_order_acquire);
        uint32_t finalCnt =
            atomic_load_explicit(&permPinCount, memory_order_acquire);
        uint32_t finalWeakZ =
            atomic_load_explicit(&weakRefZ, memory_order_acquire);
        assert((finalPins & (1U << 0)) != 0U);
        assert((finalPins & (1U << 1)) != 0U);
        assert((finalPins & (1U << 3)) != 0U);
        if (finalWeakZ != 0U) {
            assert((finalPins & (1U << 2)) != 0U);
        }
        assert(finalCnt == popcount4(finalPins));
    }
    return 0;
}

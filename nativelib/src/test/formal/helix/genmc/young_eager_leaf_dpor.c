// =============================================================================
// GenMC RC11 / ARMv8 DPOR Kernel #41:
// Generational Eager Young Reclamation of Multi-Region Pointer-Free Spans
// (`HELIX_CSET_YOUNG_EAGER_LEAF`) LVB Overwrite & Per-Constituent Dekker
// Handshake (`HelixYoungGC.c` + `HelixBarrier.c` + `HelixHeap.c`):
//
// Models a 2-region `YOUNG_EAGER` span `[R0 (head), R1 (continuation)]`
// (`4x Medium LEAF Super-Region` or `Humongous LEAF`) under three concurrent
// hazards simultaneously:
//
// 1. Mutator LVB vs Card-Scan overwrite hazard on continuation region `R1`:
//    - At Init-Young STW, `csetTable[0] = csetTable[1] = YOUNG_EAGER_LEAF (4)`
//      is published with `seq_cst` BEFORE mutators resume.
//    - Mutator loads `v = oldSlot` (pointing into `R1`), executes the LVB
//      (resolving `head = R0` and setting `headLeafHit = 1` when
//      `csetTable[1] == YOUNG_EAGER_LEAF`), then immediately overwrites
//      `oldSlot = 0` BEFORE the Young card-scan worker visits `oldSlot`!
//    - Under Gate B (production), either Card-Scan observes `oldSlot == OBJ_R1`
//      and stamps `headLeafHit = 1`, OR Mutator LVB already stamped
//      `headLeafHit = 1` before overwriting `oldSlot = 0`.
//    - Under `-DHELIX_GENMC_BROKEN_MODEL=1` (omitting LVB `LEAF_HIT` stamp on
//      `HELIX_CSET_YOUNG_EAGER_LEAF`), Card-Scan sees `oldSlot == 0` and
//      Finish-Young observes `headLeafHit == 0` -> frees `[R0, R1]` while
//      Mutator still holds `v` -> assertion fails!
//
// 2. Unmanaged/FFI `scalanative_GC_pin_scoped` on continuation region `R1`
//    racing Init-Young STW multi-region `seq_cst` Dekker arming:
//    - Init-Young STW stores `csetTable[0..1] = YOUNG_EAGER_LEAF (seq_cst)` ->
//      loads `transientPin[0..1] (seq_cst)`; if any constituent `pin > 0`,
//      backs off `csetTable[0..1] = NONE (release)`.
//    - FFI thread increments `transientPin[1] (seq_cst)` -> loads
//      `csetTable[1] (seq_cst)`; if `YOUNG_EAGER_LEAF`, stamps `headLeafHit =
//      1` on head `R0` before releasing `transientPin[1]`.
//    - Under `-DHELIX_GENMC_BROKEN_DEKKER_MODEL=1` (dropping `seq_cst` to
//      `relaxed`), both sides miss each other and Finish-Young falsely reclaims
//      `[R0, R1]` after FFI unpins -> assertion fails!
//
// 3. Unmanaged/FFI `scalanative_GC_pin_scoped` + `unpin_scoped` on `R1` racing
//    Finish-Young STW symmetric `seq_cst` Dekker disarm:
//    - Finish-Young STW stores `csetTable[0..1] = NONE (seq_cst)` -> checks
//      `transientPin[0..1] (seq_cst)` STRICTLY BEFORE `headLeafHit (acquire)`.
//    - If the racing FFI thread observed `csetTable[1] == YOUNG_EAGER_LEAF`
//      and stamped `headLeafHit = 1 (rel)` before `transientPin[1]-- (rel)`,
//      Finish-Young MUST observe `spanAlive == 1` across every RC11 & ARMv8
//      interleaving!
// 4. Unmanaged/FFI `scalanative_GC_helix_pin_raw_ptr` on a `YOUNG_EAGER`
//    Humongous continuation region `R1` resolving head `R0` and executing the
//    symmetric `seq_cst` Dekker handshake (`transientPin[0]++ (sc) -> load
//    cset[0] (sc) -> headLeafHit=1 / permPin[0]=1 -> fence(sc) ->
//    transientPin[0]-- (rel)`) racing Finish-Young STW disarm & reclamation.
//    Under `-DHELIX_GENMC_BROKEN_PIN_RAW_MODEL=1` (bypassing `transientPin`
//    and doing a relaxed/acquire check of `csetTable[1]` before stamping
//    `headLeafHit`), Finish-Young frees `[R0, R1]` while the waking FFI thread
//    stamps a stale `LEAF_HIT` onto the freed span -> assertion fails!
// =============================================================================
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

#define CSET_NONE 0U
#define CSET_YOUNG_EAGER_LEAF 4U
#define OBJ_R1 1U

static _Atomic(uint32_t) csetTable[2];
static _Atomic(uint32_t) transientPin[2];
static _Atomic(uint32_t) permPin[2];
static _Atomic(uint32_t) headLeafHit; // HELIX_REGION_FLAG_LEAF_HIT on R0
static _Atomic(uint32_t) spanFreed;   // 1 after Finish-Young frees [R0, R1]
static _Atomic(uint32_t) oldSlot;     // Old->R1 dirty-card slot
static _Atomic(uint32_t) initStwDone; // Init-Young STW release barrier
static _Atomic(uint32_t) finSawArmed; // Thread 4 saw cset == YOUNG_EAGER_LEAF
static _Atomic(uint32_t) rawPinSawArmed;
static _Atomic(uint32_t) rawPinStampedAfterFree;

// Thread 1: Managed Mutator loading `oldSlot` (via LVB) then overwriting it.
static void *mutator_lvb_thread(void *arg) {
    (void)arg;
    if (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint32_t v = atomic_load_explicit(&oldSlot, memory_order_acquire);
    if (v == OBJ_R1) {
        uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_acquire);
        if (cs == CSET_YOUNG_EAGER_LEAF) {
#ifndef HELIX_GENMC_BROKEN_MODEL
            atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
#endif
        }
        atomic_store_explicit(&oldSlot, 0U, memory_order_release);
    }
    return NULL;
}

// Thread 2: Unmanaged FFI `pin_scoped` on continuation region `R1` racing
// Init-Young STW Dekker arming (unpins after Init-Young before Finish-Young).
static void *ffi_init_pinner_thread(void *arg) {
    (void)arg;
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_fetch_add_explicit(&transientPin[1], 1U, memory_order_relaxed);
    uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_relaxed);
#else
    atomic_fetch_add_explicit(&transientPin[1], 1U, memory_order_seq_cst);
    uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_seq_cst);
#endif
    if (cs == CSET_YOUNG_EAGER_LEAF) {
        atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
    }
    return NULL;
}

// Thread 3: Parallel Young card-scan worker scanning `oldSlot`.
static void *card_scan_worker(void *arg) {
    (void)arg;
    if (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint32_t v = atomic_load_explicit(&oldSlot, memory_order_acquire);
    if (v == OBJ_R1) {
        uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_relaxed);
        if (cs == CSET_YOUNG_EAGER_LEAF) {
            atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
        }
    }
    return NULL;
}

// Thread 4: Unmanaged FFI `pin_scoped` + `unpin_scoped` on `R1` racing
// Finish-Young STW disarm: stamps `headLeafHit = 1 (rel)` before releasing
// `transientPin[1]-- (rel)`.
static void *ffi_finish_pinner_thread(void *arg) {
    (void)arg;
    atomic_fetch_add_explicit(&transientPin[1], 1U, memory_order_seq_cst);
    uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_seq_cst);
    if (cs == CSET_YOUNG_EAGER_LEAF) {
        atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
        atomic_store_explicit(&finSawArmed, 1U, memory_order_release);
    }
    atomic_fetch_sub_explicit(&transientPin[1], 1U, memory_order_release);
    return NULL;
}

// Thread 5: Unmanaged FFI `scalanative_GC_helix_pin_raw_ptr` on a `YOUNG_EAGER`
// Humongous continuation pointer (`R1`) resolving head `R0` and executing the
// full `seq_cst` Dekker handshake vs Finish-Young STW disarm & reclamation.
static void *ffi_pin_raw_ptr_humongous_thread(void *arg) {
    (void)arg;
#ifdef HELIX_GENMC_BROKEN_PIN_RAW_MODEL
    // Buggy pre-fix fast path: no `transientPin`, acquire-load `csetTable[1]`
    // then stamp `headLeafHit` -> races Finish-Young disarm & free!
    uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_acquire);
    if (cs == CSET_YOUNG_EAGER_LEAF) {
        atomic_store_explicit(&rawPinSawArmed, 1U, memory_order_release);
        if (atomic_load_explicit(&spanFreed, memory_order_acquire) != 0U) {
            atomic_store_explicit(&rawPinStampedAfterFree, 1U,
                                  memory_order_release);
        }
        atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
    }
#else
    // Production fix: resolve `head = R0`, take `transientPin[0]++ (seq_cst)`,
    // verify `!spanFreed (seq_cst)`, load `csetTable[0] (seq_cst)`, stamp
    // `headLeafHit` (when armed) + `permPin[0] = 1` + `fence(seq_cst)`, then
    // release `transientPin[0]--`. Whenever `cs == CSET_YOUNG_EAGER_LEAF`,
    // Dekker guarantees Finish-Young sees `rawAlive == 1` (`spanFreed == 0`).
    atomic_fetch_add_explicit(&transientPin[0], 1U, memory_order_seq_cst);
    if (atomic_load_explicit(&spanFreed, memory_order_seq_cst) == 0U) {
        uint32_t cs = atomic_load_explicit(&csetTable[0], memory_order_seq_cst);
        if (cs == CSET_YOUNG_EAGER_LEAF) {
            atomic_store_explicit(&rawPinSawArmed, 1U, memory_order_release);
            if (atomic_load_explicit(&spanFreed, memory_order_acquire) != 0U) {
                atomic_store_explicit(&rawPinStampedAfterFree, 1U,
                                      memory_order_release);
            }
            atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
        }
        atomic_store_explicit(&permPin[0], 1U, memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
    }
    atomic_fetch_sub_explicit(&transientPin[0], 1U, memory_order_release);
#endif
    return NULL;
}

// Thread 6: Unmanaged FFI `scalanative_GC_helix_pin_raw_ptr` on a `YOUNG_EAGER`
// Humongous continuation (`R1`) racing Init-Young STW arming `R0..R1`.
static void *ffi_pin_raw_ptr_init_thread(void *arg) {
    (void)arg;
#ifdef HELIX_GENMC_BROKEN_PIN_RAW_MODEL
    uint32_t cs = atomic_load_explicit(&csetTable[1], memory_order_acquire);
    if (cs == CSET_YOUNG_EAGER_LEAF) {
        atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
    }
#else
    atomic_fetch_add_explicit(&transientPin[0], 1U, memory_order_seq_cst);
    uint32_t cs = atomic_load_explicit(&csetTable[0], memory_order_seq_cst);
    if (cs == CSET_YOUNG_EAGER_LEAF) {
        atomic_fetch_or_explicit(&headLeafHit, 1U, memory_order_acq_rel);
    }
    atomic_store_explicit(&permPin[0], 1U, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    atomic_fetch_sub_explicit(&transientPin[0], 1U, memory_order_release);
#endif
    return NULL;
}

int main(void) {
    atomic_init(&csetTable[0], CSET_NONE);
    atomic_init(&csetTable[1], CSET_NONE);
    atomic_init(&transientPin[0], 0U);
    atomic_init(&transientPin[1], 0U);
    atomic_init(&permPin[0], 0U);
    atomic_init(&permPin[1], 0U);
    atomic_init(&headLeafHit, 0U);
    atomic_init(&spanFreed, 0U);
    atomic_init(&oldSlot, OBJ_R1);
    atomic_init(&initStwDone, 0U);
    atomic_init(&finSawArmed, 0U);
    atomic_init(&rawPinSawArmed, 0U);
    atomic_init(&rawPinStampedAfterFree, 0U);

    // Scenario A: LVB vs Card-Scan overwrite on `R1` (no FFI pin).
    atomic_store_explicit(&csetTable[0], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    atomic_store_explicit(&initStwDone, 1U, memory_order_release);

    pthread_t tMut, tScan;
    pthread_create(&tMut, NULL, mutator_lvb_thread, NULL);
    pthread_create(&tScan, NULL, card_scan_worker, NULL);
    pthread_join(tMut, NULL);
    pthread_join(tScan, NULL);

    atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);
    // `R1` was reachable via `oldSlot` at Init-Young: MUST be marked alive!
    assert(atomic_load_explicit(&headLeafHit, memory_order_acquire) != 0U);

    // Scenario B: FFI `pin_scoped` on continuation `R1` racing Init-Young STW
    // multi-region Dekker arming (with zero heap slots).
    atomic_store_explicit(&headLeafHit, 0U, memory_order_relaxed);
    pthread_t tFfi;
    pthread_create(&tFfi, NULL, ffi_init_pinner_thread, NULL);

    int armed = 0;
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_store_explicit(&csetTable[0], CSET_YOUNG_EAGER_LEAF,
                          memory_order_relaxed);
    atomic_store_explicit(&csetTable[1], CSET_YOUNG_EAGER_LEAF,
                          memory_order_relaxed);
    uint32_t p0 = atomic_load_explicit(&transientPin[0], memory_order_relaxed);
    uint32_t p1 = atomic_load_explicit(&transientPin[1], memory_order_relaxed);
    if ((p0 | p1) == 0U) {
        armed = 1;
    } else {
        atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_relaxed);
        atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_relaxed);
    }
#else
    atomic_store_explicit(&csetTable[0], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    uint32_t p0 = atomic_load_explicit(&transientPin[0], memory_order_seq_cst);
    uint32_t p1 = atomic_load_explicit(&transientPin[1], memory_order_seq_cst);
    if ((p0 | p1) == 0U) {
        armed = 1;
    } else {
        atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_release);
        atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_release);
    }
#endif

    pthread_join(tFfi, NULL);
    // FFI finishes and unpins before Finish-Young STW.
    atomic_fetch_sub_explicit(&transientPin[1], 1U, memory_order_release);

    if (armed) {
        atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
        atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);
        // Because `tFfi` held `transientPin[1]` across Init-Young STW while
        // `armed == 1`, Dekker guarantees `headLeafHit == 1`!
        assert(atomic_load_explicit(&headLeafHit, memory_order_acquire) != 0U);
    }

    // Scenario C: FFI `pin_scoped` + `unpin_scoped` on `R1` racing Finish-Young
    // STW symmetric `seq_cst` Dekker disarm. Checking `transientPin` (`sc`)
    // STRICTLY BEFORE `headLeafHit` (`acq`) guarantees `spanAlive == 1`
    // whenever `tFin` observed `csetTable[1] == YOUNG_EAGER_LEAF`!
    atomic_store_explicit(&headLeafHit, 0U, memory_order_relaxed);
    atomic_store_explicit(&finSawArmed, 0U, memory_order_relaxed);
    atomic_store_explicit(&csetTable[0], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);

    pthread_t tFin;
    pthread_create(&tFin, NULL, ffi_finish_pinner_thread, NULL);

    atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);
    uint32_t fp0 = atomic_load_explicit(&transientPin[0], memory_order_seq_cst);
    uint32_t fp1 = atomic_load_explicit(&transientPin[1], memory_order_seq_cst);
    uint32_t hit = atomic_load_explicit(&headLeafHit, memory_order_acquire);
    uint32_t spanAlive = ((fp0 | fp1 | hit) != 0U) ? 1U : 0U;
    pthread_join(tFin, NULL);

    if (atomic_load_explicit(&finSawArmed, memory_order_acquire) != 0U) {
        assert(spanAlive == 1U);
    }

    // Scenario D: Unmanaged `scalanative_GC_helix_pin_raw_ptr` on a
    // `YOUNG_EAGER` Humongous continuation (`R1`) racing Finish-Young STW
    // disarm & reclamation (`spanFreed = 1` when `spanAlive == 0`).
    atomic_store_explicit(&headLeafHit, 0U, memory_order_relaxed);
    atomic_store_explicit(&permPin[0], 0U, memory_order_relaxed);
    atomic_store_explicit(&permPin[1], 0U, memory_order_relaxed);
    atomic_store_explicit(&spanFreed, 0U, memory_order_relaxed);
    atomic_store_explicit(&rawPinSawArmed, 0U, memory_order_relaxed);
    atomic_store_explicit(&rawPinStampedAfterFree, 0U, memory_order_relaxed);
    atomic_store_explicit(&csetTable[0], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);

    pthread_t tRaw;
    pthread_create(&tRaw, NULL, ffi_pin_raw_ptr_humongous_thread, NULL);

    atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);
    uint32_t rp0 = atomic_load_explicit(&transientPin[0], memory_order_seq_cst);
    uint32_t rp1 = atomic_load_explicit(&transientPin[1], memory_order_seq_cst);
    uint32_t pp0 = atomic_load_explicit(&permPin[0], memory_order_seq_cst);
    uint32_t pp1 = atomic_load_explicit(&permPin[1], memory_order_seq_cst);
    uint32_t rhit = atomic_load_explicit(&headLeafHit, memory_order_acquire);
    uint32_t rawAlive = ((rp0 | rp1 | pp0 | pp1 | rhit) != 0U) ? 1U : 0U;
    if (!rawAlive) {
        atomic_store_explicit(&spanFreed, 1U, memory_order_seq_cst);
    }
    pthread_join(tRaw, NULL);

    assert(atomic_load_explicit(&rawPinStampedAfterFree,
                                memory_order_acquire) == 0U);
    if (atomic_load_explicit(&rawPinSawArmed, memory_order_acquire) != 0U) {
        assert(rawAlive == 1U);
    }

    // Scenario E: Unmanaged `scalanative_GC_helix_pin_raw_ptr` on `YOUNG_EAGER`
    // Humongous continuation (`R1`) racing Init-Young STW arming `R0..R1`:
    // either Init-Young observes `transientPin[0] || permPin[0]` and disarms,
    // or `tRawInit` observes `YOUNG_EAGER_LEAF` and stamps `headLeafHit` +
    // `permPin[0]` so Finish-Young NEVER reclaims the live pinned span!
    atomic_store_explicit(&headLeafHit, 0U, memory_order_relaxed);
    atomic_store_explicit(&permPin[0], 0U, memory_order_relaxed);
    atomic_store_explicit(&permPin[1], 0U, memory_order_relaxed);
    atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);

    pthread_t tRawInit;
    pthread_create(&tRawInit, NULL, ffi_pin_raw_ptr_init_thread, NULL);

    atomic_store_explicit(&csetTable[0], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    atomic_store_explicit(&csetTable[1], CSET_YOUNG_EAGER_LEAF,
                          memory_order_seq_cst);
    uint32_t ir0 = atomic_load_explicit(&transientPin[0], memory_order_seq_cst);
    uint32_t ir1 = atomic_load_explicit(&transientPin[1], memory_order_seq_cst);
    uint32_t ip0 = atomic_load_explicit(&permPin[0], memory_order_seq_cst);
    uint32_t ip1 = atomic_load_explicit(&permPin[1], memory_order_seq_cst);
    uint32_t rawInitArmed = 1U;
    if ((ir0 | ir1 | ip0 | ip1) != 0U) {
        atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
        atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);
        rawInitArmed = 0U;
    }
    pthread_join(tRawInit, NULL);
    if (rawInitArmed) {
        atomic_store_explicit(&csetTable[0], CSET_NONE, memory_order_seq_cst);
        atomic_store_explicit(&csetTable[1], CSET_NONE, memory_order_seq_cst);
        uint32_t fpp0 = atomic_load_explicit(&permPin[0], memory_order_seq_cst);
        uint32_t fhit =
            atomic_load_explicit(&headLeafHit, memory_order_acquire);
        assert((fpp0 | fhit) != 0U);
    }
    return 0;
}

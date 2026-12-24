// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Dormant VT `oldMarkScannedHandle`
// & `delimcc_oneshot` Unpark/Re-Park SATB Snapshot Soundness
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/delimcc_oneshot.c
//     - scalanative_continuation_oneshot_resume()
//         `atomic_store_explicit((_Atomic(uintptr_t) *)stacks, 0, release)`
//   nativelib/src/main/resources/scala-native/gc/helix/HelixObject.h
//     - HelixObject_IsResumedTracerOwner()
//         `atomic_load_explicit(&obj->fields[0], acquire) == 0`
//   nativelib/src/main/resources/scala-native/gc/helix/HelixStwRoots.c
//     - helix_scanSpecialEntrySTW() (Init-Old-Mark t=0 SATB snapshot +
//                                    `oldMarkScannedHandle = curHandle`)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldMark.c
//     - helix_workerStwTraceVtStacks() (Final-Mark O(1) skip iff
//                                       `curHandle == oldMarkScannedHandle`)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. At Init-Old-Mark STW (t=0), VT1 is parked with `fields[0] = H1` holding
//      the sole reference to pre-TAMS Old object `OBJ_T0`. Scanning specials
//      at Init-Old-Mark captures `OBJ_T0` into the Yuasa SATB snapshot and
//      stamps `oldMarkScannedHandle = H1`.
//   2. During concurrent Phase 1:
//      - Carrier 1 resumes VT1 (`vtFields0 = 0` release store, NO SATB
//        barrier!), migrates `OBJ_T0` to a post-TAMS holder, and then re-parks
//        VT1 with a brand-new stack handle `H2` holding `OBJ_T1` (published
//        before `vtFields0 = H2` release store).
//      - Carrier 2 concurrently performs lock-free `specialBuf` L1 compaction
//        checking `HelixObject_IsResumedTracerOwner` (`acquire` load of
//        `vtFields0`), proving ZERO C11 data race with Carrier 1's release
//        store.
//   3. At Final-Mark STW, `curHandle` (`H2 != H1` or `0`) NEVER falsely takes
//      the O(1) `oldMarkScannedHandle == H1` skip: BOTH `OBJ_T0` (from t=0)
//      AND `OBJ_T1` (from re-parked `H2`) are guaranteed marked live!
//   4. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): skips Init-Old-Mark special
//      scanning (`scanSpecials = false`) -> `OBJ_T0` escapes Yuasa SATB when
//      Carrier 1 resumes VT1 -> GenMC catches Safety violation under BOTH RC11
//      & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define HANDLE_NONE 0U
#define HANDLE_H1 1U
#define HANDLE_H2 2U

#define OBJ_NONE 0U
#define OBJ_T0 1U
#define OBJ_T1 2U

// SuspendedStacks.fields[0] (handle ID: 0 = resumed, 1 = H1, 2 = H2).
static _Atomic(uintptr_t) vtFields0 = HANDLE_H1;

// Non-atomic suspended stack payloads indexed by handle ID.
static uint32_t stackRef[3] = {OBJ_NONE, OBJ_T0, OBJ_NONE};

// Cached `HelixSpecialEntry.oldMarkScannedHandle` (written only in STW).
static uintptr_t oldMarkScannedHandle = HANDLE_NONE;

// Old liveBitmap bits (bit 1 = OBJ_T0, bit 2 = OBJ_T1).
static _Atomic(uint32_t) liveBitmap = 0U;

// Observed by Carrier 2's concurrent L1 `specialBuf` compaction.
static _Atomic(uint32_t) carrier2ObservedState = 0U;

static void markObj(uint32_t objId) {
    if (objId != OBJ_NONE) {
        atomic_fetch_or_explicit(&liveBitmap, 1U << objId,
                                 memory_order_acq_rel);
    }
}

static void initOldMarkStw(void) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Legacy bug: Init-Old-Mark skipped `specialObjects`
    // (`scanSpecials=false`).
    oldMarkScannedHandle = HANDLE_NONE;
#else
    uintptr_t h = atomic_load_explicit(&vtFields0, memory_order_acquire);
    if (h != HANDLE_NONE) {
        markObj(stackRef[h]);
        oldMarkScannedHandle = h;
    } else {
        oldMarkScannedHandle = HANDLE_NONE;
    }
#endif
}

static void *carrier1ResumeAndRepark(void *arg) {
    (void)arg;
    // 1. Resume VT1 (`delimcc_oneshot.c:1485`): clears `fields[0] = NULL`
    //    with release store and ZERO SATB barrier, moving `OBJ_T0` into a
    //    post-TAMS object and freeing stack H1.
    uintptr_t h = atomic_load_explicit(&vtFields0, memory_order_acquire);
    assert(h == HANDLE_H1);
    assert(stackRef[HANDLE_H1] == OBJ_T0);
    atomic_store_explicit(&vtFields0, HANDLE_NONE, memory_order_release);

    // 2. Re-park VT1 on a fresh stack frame H2 holding `OBJ_T1` (written
    //    before releasing `vtFields0 = H2`).
    stackRef[HANDLE_H2] = OBJ_T1;
    atomic_store_explicit(&vtFields0, HANDLE_H2, memory_order_release);
    return NULL;
}

static void *carrier2SpecialBufCompact(void *arg) {
    (void)arg;
    // Concurrent `HelixHeap_RegisterSpecialObjectFast` L1 compaction checking
    // `HelixObject_IsResumedTracerOwner`: acquire load of `fields[0]` must be
    // 100% C11 data-race-free with Carrier 1's release stores!
    uintptr_t seen = atomic_load_explicit(&vtFields0, memory_order_acquire);
    if (seen == HANDLE_NONE) {
        atomic_store_explicit(&carrier2ObservedState, 1U, memory_order_relaxed);
    } else if (seen == HANDLE_H2) {
        // Because Carrier 1 stored `stackRef[H2] = OBJ_T1` BEFORE
        // `vtFields0 = H2 (release)`, acquiring `H2` sees `OBJ_T1` race-free!
        assert(stackRef[HANDLE_H2] == OBJ_T1);
        atomic_store_explicit(&carrier2ObservedState, 2U, memory_order_relaxed);
    } else {
        assert(seen == HANDLE_H1);
        assert(stackRef[HANDLE_H1] == OBJ_T0);
        atomic_store_explicit(&carrier2ObservedState, 3U, memory_order_relaxed);
    }
    return NULL;
}

static void finalMarkStw(void) {
    uintptr_t curHandle =
        atomic_load_explicit(&vtFields0, memory_order_acquire);
    if (curHandle == HANDLE_NONE) {
        return;
    }
    if (curHandle == oldMarkScannedHandle) {
        // O(1) dormant VT skip (zero stack scan): sound ONLY because `t=0`
        // Init-Old-Mark already scanned `curHandle` and handle never changed.
        return;
    }
    // Handle changed (or wasn't scanned at t=0): scan the current stack!
    markObj(stackRef[curHandle]);
    oldMarkScannedHandle = curHandle;
}

int main(void) {
    // 1. Init-Old-Mark STW (all carriers paused).
    initOldMarkStw();

    // 2. Phase 1 concurrent marking while Carrier 1 resumes & re-parks VT1 and
    //    Carrier 2 concurrently inspects `vtFields0` during L1 compaction.
    pthread_t c1, c2;
    assert(pthread_create(&c1, NULL, carrier1ResumeAndRepark, NULL) == 0);
    assert(pthread_create(&c2, NULL, carrier2SpecialBufCompact, NULL) == 0);
    assert(pthread_join(c1, NULL) == 0);
    assert(pthread_join(c2, NULL) == 0);

    // 3. Final-Mark STW (all carriers paused).
    finalMarkStw();

    // Verify BOTH `OBJ_T0` (live at t=0 before unpark!) AND `OBJ_T1` (live on
    // re-parked stack H2!) are marked in `liveBitmap`!
    uint32_t bm = atomic_load_explicit(&liveBitmap, memory_order_acquire);
    if ((bm & (1U << OBJ_T0)) == 0U) {
        assert(0 && "Pre-TAMS OBJ_T0 escaped Yuasa SATB via unparked VT!");
        abort();
    }
    if ((bm & (1U << OBJ_T1)) == 0U) {
        assert(0 && "Re-parked VT stack OBJ_T1 missed by Final-Mark!");
        abort();
    }
    assert(atomic_load_explicit(&carrier2ObservedState, memory_order_relaxed) !=
           0U);
    return 0;
}

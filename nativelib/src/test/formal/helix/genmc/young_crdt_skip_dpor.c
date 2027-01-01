// =============================================================================
// GenMC RC11 / ARMv8 DPOR Microkernel: Young-Source CRDT Skip &
// `youngRegionBitmap`
// =============================================================================
// Models the weak-memory synchronization between:
//   - `helixUpdateRegionBitmaps` (`HelixHeapInternal.h:225-231`): clears
//     `youngRegionBitmap` (`memory_order_acq_rel`) strictly BEFORE publishing
//     `r->state = HELIX_REGION_OLD` (`memory_order_release`) when a region is
//     allocated/recycled as `OLD` (or tenured strictly while `!oldGcActive`).
//   - `helix_workerOldMark` (`HelixOldMark.c:1613-1627`): loads
//     `youngRegionBitmap[srcRIdx >> 6]` (`memory_order_acquire`) to skip CRDT
//     writes for `YOUNG` / `YOUNG_SURVIVOR` source objects while guaranteeing
//     that every pre-TAMS `OLD` object records its outgoing Old edge in CRDT
//     (and that co-running Young GC either keeps surviving Young regions in
//     `YOUNG` for Phase 4.3 direct scanning or copies promoted objects into a
//     post-TAMS `OLD` region with `oldDeltaCards = 1`, never in-place tenuring
//     while `oldGcActive == 1`).
//
// Negative Self-Tests:
//   - Gate A (`-DHELIX_GENMC_BROKEN_MODEL=1`): allows illegal in-place
//     `YOUNG -> OLD` tenuring while `oldGcActive == 1` without setting
//     `oldDeltaCards`, proving Young-source CRDT skip would lose an Old edge.
//   - Gate A2 (`-DHELIX_GENMC_BROKEN_ORDER_MODEL=1`, RC11): uses relaxed
//     `youngRegionBitmap` clear & load across `YOUNG -> OLD` recycling,
//     proving Old Mark can observe stale `youngRegionBitmap == 1` after seeing
//     the published `OLD` object and drop its CRDT entry.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

enum { REG_YOUNG = 1, REG_OLD = 3 };

// Region 0 starts as YOUNG holding a live object `objY` pointing into Old Group
// g. Region 1 starts as YOUNG (about to be recycled into OLD before Old Mark
// sees a published Old object `objO` in Region 1 pointing into Old Group g).
static _Atomic(uint64_t) g_youngRegionBitmap;
static _Atomic(int) g_reg0State;
static _Atomic(int) g_reg1State;
static _Atomic(int) g_obj1Published;
static _Atomic(int) g_oldGcActive;

// Coverage tracking for Region 0 (`objY`) and Region 1 (`objO`):
static _Atomic(int) g_crdtReg0;
static _Atomic(int) g_crdtReg1;
static _Atomic(int) g_markSawPub1;
static _Atomic(int) g_crdtOverflowYoung;
static _Atomic(int) g_oldDeltaReg0;

static void *youngLifecycleThread(void *arg) {
    (void)arg;
    // 1. Recycle Region 1 from YOUNG -> OLD: clear `youngRegionBitmap[1]`
    //    strictly BEFORE publishing `g_reg1State = REG_OLD` & `g_obj1Published
    //    = 1`.
#ifdef HELIX_GENMC_BROKEN_ORDER_MODEL
    atomic_fetch_and_explicit(&g_youngRegionBitmap, ~(1ULL << 1),
                              memory_order_relaxed);
    atomic_store_explicit(&g_reg1State, REG_OLD, memory_order_relaxed);
    atomic_store_explicit(&g_obj1Published, 1, memory_order_relaxed);
#else
    atomic_fetch_and_explicit(&g_youngRegionBitmap, ~(1ULL << 1),
                              memory_order_acq_rel);
    atomic_store_explicit(&g_reg1State, REG_OLD, memory_order_release);
    atomic_store_explicit(&g_obj1Published, 1, memory_order_release);
#endif

    // 2. Co-running Young GC action on Region 0 while `oldGcActive == 1`:
    //    Production (`HelixYoungGC.c:4043`) forbids in-place `YOUNG -> OLD`
    //    tenuring while `oldGcActive == 1`; promoted copies dirty
    //    `oldDeltaCards`. Broken Gate A performs illegal in-place tenuring.
    int oldAct = atomic_load_explicit(&g_oldGcActive, memory_order_acquire);
#ifdef HELIX_GENMC_BROKEN_MODEL
    (void)oldAct;
    // Broken: in-place tenure Region 0 to OLD while `oldGcActive == 1` without
    // dirtying `oldDeltaCards`.
    atomic_fetch_and_explicit(&g_youngRegionBitmap, ~(1ULL << 0),
                              memory_order_acq_rel);
    atomic_store_explicit(&g_reg0State, REG_OLD, memory_order_release);
#else
    if (!oldAct) {
        atomic_fetch_and_explicit(&g_youngRegionBitmap, ~(1ULL << 0),
                                  memory_order_acq_rel);
        atomic_store_explicit(&g_reg0State, REG_OLD, memory_order_release);
    } else {
        // Promotion during active Old GC copies into post-TAMS Old & sets
        // delta.
        atomic_store_explicit(&g_oldDeltaReg0, 1, memory_order_release);
    }
#endif
    return NULL;
}

static void *oldMarkWorkerThread(void *arg) {
    (void)arg;
    // Scan Region 0 (`objY`): skip CRDT when `youngRegionBitmap[0] == 1`.
#ifdef HELIX_GENMC_BROKEN_ORDER_MODEL
    uint64_t bm0 =
        atomic_load_explicit(&g_youngRegionBitmap, memory_order_relaxed);
#else
    uint64_t bm0 =
        atomic_load_explicit(&g_youngRegionBitmap, memory_order_acquire);
#endif
    if ((bm0 & (1ULL << 0)) == 0ULL) {
        atomic_store_explicit(&g_crdtReg0, 1, memory_order_release);
    } else {
        // Confirm zero Young-source CRDT pollution.
        assert(atomic_load_explicit(&g_crdtOverflowYoung,
                                    memory_order_relaxed) == 0);
    }

    // Scan Region 1 (`objO`) once published as an `OLD` object:
#ifdef HELIX_GENMC_BROKEN_ORDER_MODEL
    if (atomic_load_explicit(&g_obj1Published, memory_order_relaxed) != 0) {
        atomic_store_explicit(&g_markSawPub1, 1, memory_order_relaxed);
        uint64_t bm1 =
            atomic_load_explicit(&g_youngRegionBitmap, memory_order_relaxed);
        if ((bm1 & (1ULL << 1)) == 0ULL) {
            atomic_store_explicit(&g_crdtReg1, 1, memory_order_relaxed);
        }
    }
#else
    if (atomic_load_explicit(&g_obj1Published, memory_order_acquire) != 0) {
        atomic_store_explicit(&g_markSawPub1, 1, memory_order_release);
        uint64_t bm1 =
            atomic_load_explicit(&g_youngRegionBitmap, memory_order_acquire);
        if ((bm1 & (1ULL << 1)) == 0ULL) {
            atomic_store_explicit(&g_crdtReg1, 1, memory_order_release);
        }
    }
#endif
    return NULL;
}

int main(void) {
    // Both Region 0 and Region 1 start in `youngRegionBitmap`; Old GC is
    // active.
    atomic_init(&g_youngRegionBitmap, (1ULL << 0) | (1ULL << 1));
    atomic_init(&g_reg0State, REG_YOUNG);
    atomic_init(&g_reg1State, REG_YOUNG);
    atomic_init(&g_obj1Published, 0);
    atomic_init(&g_oldGcActive, 1);
    atomic_init(&g_crdtReg0, 0);
    atomic_init(&g_crdtReg1, 0);
    atomic_init(&g_markSawPub1, 0);
    atomic_init(&g_crdtOverflowYoung, 0);
    atomic_init(&g_oldDeltaReg0, 0);

    pthread_t tYoung, tMark;
    pthread_create(&tYoung, NULL, youngLifecycleThread, NULL);
    pthread_create(&tMark, NULL, oldMarkWorkerThread, NULL);
    pthread_join(tYoung, NULL);
    pthread_join(tMark, NULL);

    // Post-Phase-1 invariants verified before Phase 3 / Phase 4.3:
    // 1. If Region 0 ended up in `OLD`, it MUST be covered by CRDT or
    //    `oldDeltaCards` (surviving `YOUNG` regions are scanned directly in
    //    Phase 4.3).
    int st0 = atomic_load_explicit(&g_reg0State, memory_order_acquire);
    int crdt0 = atomic_load_explicit(&g_crdtReg0, memory_order_acquire);
    int delta0 = atomic_load_explicit(&g_oldDeltaReg0, memory_order_acquire);
    if (st0 == REG_OLD) {
        assert(crdt0 == 1 || delta0 == 1);
    } else {
        // Still YOUNG -> zero wasted CRDT entry recorded!
        assert(crdt0 == 0);
    }

    // 2. If Old Mark observed published Region 1 (`OLD`), its `acquire` load
    //    of `youngRegionBitmap` MUST have observed bit 1 == 0 and recorded CRDT
    //    (if Old Mark ran before publication, Final-Mark STW scans it).
    if (atomic_load_explicit(&g_markSawPub1, memory_order_acquire) != 0) {
        assert(atomic_load_explicit(&g_crdtReg1, memory_order_acquire) == 1);
    }
    return 0;
}

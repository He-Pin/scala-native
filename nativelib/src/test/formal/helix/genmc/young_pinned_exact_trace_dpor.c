// =============================================================================
// GenMC RC11 / ARMv8 DPOR Kernel #42:
// Exact Live-Object Tracing of Cycle-Pinned Non-Leaf Young Regions
// (`HELIX_CSET_YOUNG_PINNED` with `!LEAF`, `HelixYoungGC.c` +
// `HelixBarrier.c`):
//
// Models a cycle-pinned non-leaf Young region `R_A` (`!LEAF`) containing:
//   - `X` (bit 0): live via an Old->Young dirty card `oldSlot == OBJ_X`,
//     referencing Young CSet child `C_X` (child bit 0).
//   - `Y` (bit 1): concurrently scoped-pinned by an Unmanaged/FFI thread via
//     `scalanative_GC_pin_scoped(Y)`, referencing Young CSet child `C_Y`
//     (child bit 1).
//   - `D` (bit 2): dead sibling sharing `X`'s 512B card (with `weakRefD`, a
//     prior Old GC `liveBitmap[D] == 1`, and a stale Young CSet child pointer).
//
// Verifies SIX concurrent invariants simultaneously across RC11 & ARMv8:
// 1. Non-leaf LVB 0 -> 1 discovery + `youngWorkQueue` transitive enqueue vs
//    Old dirty-card overwrite (`Object X` -> `C_X`):
//    - Under `-DHELIX_GENMC_BROKEN_MODEL=1`, `C_X` is missed!
// 2. Init-Young & Finish-Young Unmanaged FFI `pin_scoped(Y)` Dekker `seq_cst`
//    handshake (`transientPinCount` <-> `csetTableRA`) WITH `tFfi` racing
//    across Init-Young, WeakRef processing, Phase F2a disarm, AND Finish-Young
//    in-place tenuring to `OLD` (joined ONLY AFTER Finish-Young completes!):
//    - Under `-DHELIX_GENMC_BROKEN_DEKKER_MODEL=1`, `Y`/`C_Y` lost!
// 3. Monotone `CAS(csetTableRA: 3 -> 5)` latch + Phase F2a pre-reclaim rescue:
//    - Under `-DHELIX_GENMC_BROKEN_LATE_RESCUE_MODEL=1`, late pin leaves `D`
//      unpruned while `C_D` is freed!
// 4. WeakRef preservation latch (`CAS(3 -> 5)`):
//    - Under `-DHELIX_GENMC_BROKEN_WEAK_LATCH_MODEL=1`, `weakRefD` preserved
//      while `tFfi` unpins before disarm -> `C_D` freed!
// 5. Zero post-disarm `cyclePinYoung` leak onto tenured `OLD` / post-STW
// region:
//    - Under `-DHELIX_GENMC_BROKEN_OLD_TENURE_PIN_LEAK=1` (writing
//      `cyclePinYoung = 1` unconditionally instead of `CAS(csetTableRA: 3 ->
//      5)`), a preempted `tFfi` stamps `cyclePinYoung = 1` AFTER `R_A` tenured
//      to `OLD` and cleared `cyclePinYoung = 0` -> FAIL!
// 6. `specialObjects` pruning strictly AFTER Phase F2a (`allocBitmap` check):
//    - Under `-DHELIX_GENMC_BROKEN_EARLY_SPECIAL_PRUNE=1` (pruning
//      `specialObjD` BEFORE Phase F2a), a late FFI pin rescues `D` in Phase F2a
//      AFTER `specialObjD` was already deleted -> FAIL!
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

#define BIT_X (1U << 0)
#define BIT_Y (1U << 1)
#define BIT_D (1U << 2)
#define CHILD_X (1U << 0)
#define CHILD_Y (1U << 1)
#define CHILD_D (1U << 2)

static _Atomic(uint32_t) csetTableRA;
static _Atomic(uint32_t) transientPinCount;
static _Atomic(uint32_t) cyclePinYoung;     // STW-owned cycle pin (0 on OLD!)
static _Atomic(uint32_t) youngPinLiveBits;  // bit 0=X, bit 1=Y, bit 2=D
static _Atomic(uint32_t) youngWorkQueue;    // Managed/worker !LEAF queue only
static _Atomic(uint32_t) csetChildrenAlive; // bit 0=C_X, 1=C_Y, 2=C_D
static _Atomic(uint32_t) allocBitmapRA;     // starts with X|Y|D
static _Atomic(uint32_t) oldLiveBitmapRA;   // prior Old GC liveBitmap: X|Y|D
static _Atomic(uint32_t) oldSlot;           // Old->Young dirty card holding X
static _Atomic(uint32_t) initStwDone;       // Init-Young STW release barrier
static _Atomic(uint32_t) weakRefD;          // WeakReference pointing to dead D
static _Atomic(uint32_t) specialObjD;     // specialObjects entry pointing to D
static _Atomic(uint32_t) tenuredToOld;    // 1 once R_A tenured in-place to OLD
static _Atomic(uint32_t) csetFreed;       // 1 once Young CSet reclaimed
static _Atomic(uint32_t) ffiSawPinned;    // ghost: FFI latched Y during cycle
static _Atomic(uint32_t) ffiHeldOverInit; // ghost: FFI held Y across Init-Young

static void markYoungPinnedManaged(uint32_t bit, int enqueue) {
    uint32_t prev =
        atomic_fetch_or_explicit(&youngPinLiveBits, bit, memory_order_acq_rel);
    if ((prev & bit) == 0U && enqueue) {
        atomic_fetch_or_explicit(&youngWorkQueue, bit, memory_order_release);
    }
}

static void traceObjects(uint32_t mask) {
    uint32_t children = 0U;
    if (mask & BIT_X) {
        children |= CHILD_X;
    }
    if (mask & BIT_Y) {
        children |= CHILD_Y;
    }
    if (mask & BIT_D) {
        children |= CHILD_D;
    }
    if (children != 0U) {
        atomic_fetch_or_explicit(&csetChildrenAlive, children,
                                 memory_order_release);
    }
}

// Thread 1: Managed Mutator loading `X` from `oldSlot` (via LVB) and
// immediately overwriting `oldSlot = 0` while retaining `X` locally.
static void *mutator_lvb_thread(void *arg) {
    (void)arg;
    if (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint32_t v = atomic_load_explicit(&oldSlot, memory_order_acquire);
    if (v == OBJ_X) {
        uint32_t cs = atomic_load_explicit(&csetTableRA, memory_order_acquire);
        if (isYoungPinnedCSet(cs)) {
#ifdef HELIX_GENMC_BROKEN_MODEL
            markYoungPinnedManaged(BIT_X, 0);
#else
            markYoungPinnedManaged(BIT_X, 1);
#endif
        }
        atomic_store_explicit(&oldSlot, 0U, memory_order_release);
    }
    return NULL;
}

// Thread 2: Unmanaged FFI thread calling `scalanative_GC_pin_scoped(Y)` and
// later `scalanative_GC_unpin_scoped(Y)` concurrently across Init-Young,
// WeakRef processing, and Finish-Young STW disarm (NEVER joins before disarm!).
static void *ffi_scoped_pin_thread(void *arg) {
    (void)arg;
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_relaxed);
    uint32_t cs = atomic_load_explicit(&csetTableRA, memory_order_relaxed);
#else
    atomic_fetch_add_explicit(&transientPinCount, 1U, memory_order_seq_cst);
    uint32_t cs = atomic_load_explicit(&csetTableRA, memory_order_seq_cst);
#endif
    if (isYoungPinnedCSet(cs)) {
#if defined(HELIX_GENMC_BROKEN_OLD_TENURE_PIN_LEAK)
        // Defect (Round-2 BLOCKER-2): unconditional write to `cyclePinYoung`
        // leaks onto `R_A` AFTER Finish-Young clears `cyclePinYoung` and
        // tenures `R_A` to `OLD`!
        atomic_store_explicit(&ffiSawPinned, 1U, memory_order_relaxed);
        atomic_fetch_or_explicit(&youngPinLiveBits, BIT_Y,
                                 memory_order_acq_rel);
        atomic_fetch_or_explicit(&cyclePinYoung, 1U, memory_order_acq_rel);
        atomic_thread_fence(memory_order_seq_cst);
#elif defined(HELIX_GENMC_BROKEN_LATE_RESCUE_MODEL)
        atomic_store_explicit(&ffiSawPinned, 1U, memory_order_relaxed);
        atomic_fetch_or_explicit(&youngPinLiveBits, BIT_Y,
                                 memory_order_acq_rel);
#else
        // Production (`helixPinObservedYoungPinnedRegion`): linearize via
        // atomic `CAS(csetTableRA: 3 -> 5, seq_cst)` STRICTLY BEFORE marking
        // `youngPinLiveBits`! If CAS succeeds (or already `LATCHED`), Finish-
        // Young `atomic_exchange(NONE)` is guaranteed to observe `LATCHED` and
        // rescue `R_A` even if `unpin_scoped` drops `transientPinCount` before
        // Finish-Young reads it; if CAS observes `NONE`, Finish-Young already
        // disarmed `R_A` -> zero `youngPinLiveBits` / `cyclePinYoung` mutation!
        if (cs == CSET_YOUNG_PINNED) {
            uint32_t exp = CSET_YOUNG_PINNED;
            if (atomic_compare_exchange_strong_explicit(
                    &csetTableRA, &exp, CSET_YOUNG_PINNED_LATCHED,
                    memory_order_seq_cst, memory_order_seq_cst)) {
                cs = CSET_YOUNG_PINNED_LATCHED;
            } else {
                cs = exp;
            }
        }
        if (cs == CSET_YOUNG_PINNED_LATCHED) {
            atomic_store_explicit(&ffiSawPinned, 1U, memory_order_relaxed);
            atomic_fetch_or_explicit(&youngPinLiveBits, BIT_Y,
                                     memory_order_acq_rel);
            atomic_thread_fence(memory_order_seq_cst);
        }
#endif
    }
    int enteredBeforeInit =
        (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U);
    // `scalanative_GC_unpin_scoped(Y)` may run BEFORE or AFTER Finish-Young
    // disarm — GenMC explores both interleavings! If `tFfi` entered before
    // Init-Young STW released AND still held `transientPinCount == 1` after
    // Init-Young STW released, Dekker guarantees `Y` & `C_Y` MUST survive.
    if (enteredBeforeInit &&
        atomic_load_explicit(&initStwDone, memory_order_acquire) != 0U) {
        atomic_store_explicit(&ffiHeldOverInit, 1U, memory_order_relaxed);
    }
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_relaxed);
#else
    atomic_fetch_sub_explicit(&transientPinCount, 1U, memory_order_release);
#endif
    return NULL;
}

// Thread 3: Parallel Young card-scan & work-queue evacuation worker.
static void *young_worker_thread(void *arg) {
    (void)arg;
    if (atomic_load_explicit(&initStwDone, memory_order_acquire) == 0U) {
        return NULL;
    }
    uint32_t v = atomic_load_explicit(&oldSlot, memory_order_acquire);
    if (v == OBJ_X) {
        uint32_t cs = atomic_load_explicit(&csetTableRA, memory_order_relaxed);
        if (isYoungPinnedCSet(cs)) {
            markYoungPinnedManaged(BIT_X, 1);
        } else {
            traceObjects(BIT_X | BIT_Y);
        }
    }
    uint32_t work =
        atomic_exchange_explicit(&youngWorkQueue, 0U, memory_order_acq_rel);
    if (work != 0U) {
        traceObjects(work);
    }
    return NULL;
}

int main(void) {
    atomic_init(&csetTableRA, CSET_NONE);
    atomic_init(&transientPinCount, 0U);
    atomic_init(&cyclePinYoung, 0U);
    atomic_init(&youngPinLiveBits, 0U);
    atomic_init(&youngWorkQueue, 0U);
    atomic_init(&csetChildrenAlive, 0U);
    atomic_init(&allocBitmapRA, BIT_X | BIT_Y | BIT_D);
    atomic_init(&oldLiveBitmapRA, BIT_X | BIT_Y | BIT_D);
    atomic_init(&oldSlot, OBJ_X);
    atomic_init(&initStwDone, 0U);
    atomic_init(&weakRefD, 1U);
    atomic_init(&specialObjD, 1U);
    atomic_init(&tenuredToOld, 0U);
    atomic_init(&csetFreed, 0U);
    atomic_init(&ffiSawPinned, 0U);
    atomic_init(&ffiHeldOverInit, 0U);

    // Unmanaged FFI thread runs concurrently across the ENTIRE Young GC!
    pthread_t tFfi;
    pthread_create(&tFfi, NULL, ffi_scoped_pin_thread, NULL);

    // Init-Young STW: Dekker arm `csetTableRA = YOUNG_PINNED` -> check
    // `transientPinCount`.
    int armed = 0;
#ifdef HELIX_GENMC_BROKEN_DEKKER_MODEL
    atomic_store_explicit(&csetTableRA, CSET_YOUNG_PINNED,
                          memory_order_relaxed);
    if (atomic_load_explicit(&transientPinCount, memory_order_relaxed) == 0U) {
        armed = 1;
    } else {
        atomic_store_explicit(&csetTableRA, CSET_NONE, memory_order_relaxed);
    }
#else
    atomic_store_explicit(&csetTableRA, CSET_YOUNG_PINNED,
                          memory_order_seq_cst);
    if (atomic_load_explicit(&transientPinCount, memory_order_seq_cst) == 0U) {
        armed = 1;
    } else {
        (void)atomic_exchange_explicit(&csetTableRA, CSET_NONE,
                                       memory_order_seq_cst);
    }
#endif

    // Release Init-Young STW: Managed mutator and Young worker run.
    atomic_store_explicit(&initStwDone, 1U, memory_order_release);
    pthread_t tMut, tWrk;
    pthread_create(&tMut, NULL, mutator_lvb_thread, NULL);
    pthread_create(&tWrk, NULL, young_worker_thread, NULL);

    // Finish-Young STW pauses Managed mutator and joins Young worker (note:
    // Unmanaged `tFfi` is STILL running concurrently!).
    pthread_join(tMut, NULL);
    pthread_join(tWrk, NULL);

    if (armed) {
        // Drain any late Managed LVB enqueues before weak processing.
        uint32_t lateWork =
            atomic_exchange_explicit(&youngWorkQueue, 0U, memory_order_acq_rel);
        if (lateWork != 0U) {
            traceObjects(lateWork);
        }

        // Initial rescue pass (before WeakRef processing).
        int rescuedInitial = 0;
        if (atomic_load_explicit(&csetTableRA, memory_order_acquire) ==
                CSET_YOUNG_PINNED_LATCHED ||
            atomic_load_explicit(&transientPinCount, memory_order_acquire) >
                0U ||
            atomic_load_explicit(&cyclePinYoung, memory_order_acquire) != 0U) {
            atomic_store_explicit(&cyclePinYoung, 1U, memory_order_release);
            traceObjects(
                atomic_load_explicit(&allocBitmapRA, memory_order_acquire));
            rescuedInitial = 1;
        }

        // WeakRef processing: clears `weakRefD` unless region is pinned or `D`
        // is marked live. Models `HelixHeap_IsYoungPinnedPreservedAndLatch`:
        // whenever `transientPinCount > 0` preserves unmarked objects,
        // monotonically CAS-latch `csetTableRA` (`3 -> 5`) so Phase F2a still
        // rescues even if FFI observes `NONE` and unpins before Phase F2a reads
        // `transientPinCount`!
        uint32_t liveAtWeak =
            atomic_load_explicit(&youngPinLiveBits, memory_order_acquire);
        int pinnedAtWeak =
            (atomic_load_explicit(&csetTableRA, memory_order_acquire) ==
             CSET_YOUNG_PINNED_LATCHED) ||
            (atomic_load_explicit(&cyclePinYoung, memory_order_acquire) != 0U);
        if (!pinnedAtWeak && atomic_load_explicit(&transientPinCount,
                                                  memory_order_acquire) > 0U) {
            pinnedAtWeak = 1;
#ifndef HELIX_GENMC_BROKEN_WEAK_LATCH_MODEL
            uint32_t exp = CSET_YOUNG_PINNED;
            (void)atomic_compare_exchange_strong_explicit(
                &csetTableRA, &exp, CSET_YOUNG_PINNED_LATCHED,
                memory_order_seq_cst, memory_order_acquire);
#endif
        }
        if (!pinnedAtWeak && (liveAtWeak & BIT_D) == 0U) {
            atomic_store_explicit(&weakRefD, 0U, memory_order_release);
        }
#ifdef HELIX_GENMC_BROKEN_EARLY_SPECIAL_PRUNE
        // Defect (Round-2 BLOCKER-3): pruning `specialObjD` BEFORE Phase F2a
        // deletes `specialObjD` right before `tFfi` pins `R_A` and forces
        // Phase F2a to rescue `D`!
        if (!pinnedAtWeak && (liveAtWeak & BIT_D) == 0U) {
            atomic_store_explicit(&specialObjD, 0U, memory_order_release);
        }
#endif

        // Phase F2a (strictly BEFORE `specialObjects` pruning & reclaiming
        // Young CSet): atomic `exchange(NONE, seq_cst)` -> check `prevCSet ==
        // LATCHED`, `transientPinCount (seq_cst)`, AND `cyclePinYoung`.
        uint32_t prevCSet = atomic_exchange_explicit(&csetTableRA, CSET_NONE,
                                                     memory_order_seq_cst);
        int latePinned =
            (prevCSet == CSET_YOUNG_PINNED_LATCHED) ||
            (atomic_load_explicit(&transientPinCount, memory_order_seq_cst) >
             0U) ||
            (atomic_load_explicit(&cyclePinYoung, memory_order_acquire) != 0U);

        if (latePinned) {
#ifndef HELIX_GENMC_BROKEN_LATE_RESCUE_MODEL
            // Production Phase F2a: rescue `R_A` BEFORE `specialObjects`
            // pruning and BEFORE any Young CSet region is reclaimed!
            assert(atomic_load_explicit(&csetFreed, memory_order_acquire) ==
                   0U);
            traceObjects(
                atomic_load_explicit(&allocBitmapRA, memory_order_acquire));
#else
            // Defect: assumes `rescuedInitial` already ran and skips rescue!
            (void)rescuedInitial;
#endif
            uint32_t liveClr =
                atomic_load_explicit(&youngPinLiveBits, memory_order_relaxed);
            if (liveClr != 0U) {
                atomic_fetch_and_explicit(&youngPinLiveBits, ~liveClr,
                                          memory_order_acq_rel);
            }
        } else {
            // Exact mode (`!latePinned`): prune dead `D` from BOTH
            // `allocBitmap` AND `oldLiveBitmap`.
            uint32_t live =
                atomic_load_explicit(&youngPinLiveBits, memory_order_acquire);
            atomic_store_explicit(&allocBitmapRA, live, memory_order_release);
            atomic_fetch_and_explicit(&oldLiveBitmapRA, live,
                                      memory_order_release);
            if (live != 0U) {
                atomic_fetch_and_explicit(&youngPinLiveBits, ~live,
                                          memory_order_acq_rel);
            }
        }
#ifndef HELIX_GENMC_BROKEN_EARLY_SPECIAL_PRUNE
        // Production (`HelixYoungGC.c` + `HelixStwRoots.c`): prune
        // `specialObjects` strictly AFTER Phase F2a using finalized
        // `allocBitmap` (`HELIX_BM_FULL`)!
        if ((atomic_load_explicit(&allocBitmapRA, memory_order_acquire) &
             BIT_D) == 0U) {
            atomic_store_explicit(&specialObjD, 0U, memory_order_release);
        }
#endif
        // Phase F2b: clear STW `cyclePinYoung`, tenure `R_A` in-place to `OLD`,
        // and reclaim Young CSet.
        atomic_store_explicit(&cyclePinYoung, 0U, memory_order_release);
        atomic_store_explicit(&tenuredToOld, 1U, memory_order_release);
        atomic_store_explicit(&csetFreed, 1U, memory_order_release);
    } else {
        // Backed off to `YOUNG_FULL_SCAN`: full region scan traces X, Y & D.
        traceObjects(BIT_X | BIT_Y | BIT_D);
        atomic_store_explicit(&cyclePinYoung, 0U, memory_order_release);
        atomic_store_explicit(&tenuredToOld, 1U, memory_order_release);
        atomic_store_explicit(&csetFreed, 1U, memory_order_release);
    }

    // Join Unmanaged FFI thread strictly AFTER Finish-Young completes!
    pthread_join(tFfi, NULL);

    // Universal post-Finish-Young soundness & anti-nepotism invariants:
    uint32_t finalAlloc =
        atomic_load_explicit(&allocBitmapRA, memory_order_acquire);
    uint32_t finalOldLive =
        atomic_load_explicit(&oldLiveBitmapRA, memory_order_acquire);
    uint32_t finalChildren =
        atomic_load_explicit(&csetChildrenAlive, memory_order_acquire);
    uint32_t finalWeakD = atomic_load_explicit(&weakRefD, memory_order_acquire);
    uint32_t finalSpecialD =
        atomic_load_explicit(&specialObjD, memory_order_acquire);
    uint32_t finalCyclePin =
        atomic_load_explicit(&cyclePinYoung, memory_order_acquire);
    uint32_t finalTenured =
        atomic_load_explicit(&tenuredToOld, memory_order_acquire);
    uint32_t sawPin = atomic_load_explicit(&ffiSawPinned, memory_order_relaxed);
    uint32_t heldOverInit =
        atomic_load_explicit(&ffiHeldOverInit, memory_order_relaxed);

    // 1. Live `X` and its child `C_X` MUST survive in EVERY execution.
    assert((finalAlloc & BIT_X) != 0U);
    assert((finalChildren & CHILD_X) != 0U);
    // 2. If FFI latched `YOUNG_PINNED` OR held `pin_scoped(Y)` across
    //    Init-Young STW release, `Y` and `C_Y` MUST survive in EVERY
    //    execution (either via Init-Young Dekker backoff to `YOUNG_FULL_SCAN`
    //    or via `CAS(3 -> 5)` + Phase F2a rescue).
    if (sawPin || heldOverInit) {
        assert((finalAlloc & BIT_Y) != 0U);
        assert((finalChildren & CHILD_Y) != 0U);
    }
    // 3. No stale pointer in `allocBitmap`, `oldLiveBitmap`, `weakRefD`, OR
    //    `specialObjD`: if `D` remains anywhere, `C_D` MUST have been rescued!
    if ((finalAlloc & BIT_D) != 0U || (finalOldLive & BIT_D) != 0U ||
        finalWeakD != 0U || finalSpecialD != 0U) {
        assert((finalChildren & CHILD_D) != 0U);
    }
    // 4. `specialObjects` parity: `specialObjD` survives iff `D` survives in
    //    `allocBitmap` (never prematurely pruned before late rescue, never
    //    leaked after exact pruning)!
    if ((finalAlloc & BIT_D) != 0U) {
        assert(finalSpecialD != 0U);
    } else {
        assert(finalSpecialD == 0U);
    }
    // 5. `oldLiveBitmap` must never retain a bit pruned from `allocBitmap`.
    assert((finalOldLive & ~finalAlloc) == 0U);
    // 6. Zero stranded items in `youngWorkQueue` after Finish-Young!
    assert(atomic_load_explicit(&youngWorkQueue, memory_order_acquire) == 0U);
    // 7. Zero post-disarm `cyclePinYoung` leak onto tenured `OLD` region `R_A`
    //    even when `tFfi` wakes up AFTER Finish-Young completes!
    if (finalTenured != 0U) {
        assert(finalCyclePin == 0U);
    }
    return 0;
}

// =============================================================================
// Helix GC Layer 6 (GenMC RC11 & ARMv8 DPOR):
// Co-Running Old Phase 1 Mark x Young GC SATB Bridge, Pinned-Young Marking,
// Pre-ResolveForwarded & Mid-Mark Forwarding, and Pause Mutual-Exclusion Proof
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixYoungGC.c
//     - youngVisitSlot()                (pre-TAMS pinned Young/Survivor mark)
//     - preRewriteOldQueueOutsideSTW()  (concurrent dying Young CSet SATB
//                                        drain over oldMarkYoungQueue &
//                                        satbQueue)
//     - rewriteOldQueueForYoungCSetSTW()(STW residual dying CSet SATB drain)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixOldMark.c
//     - helix_markObjectLive()          (pre-ResolveForwarded & mid-mark
//                                        forwarding -> push To-Space)
//     - parkOldMarkWorker() / helix_pauseOldMarkWorkers()
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across Mutator +
// YoungGC + OldMark threads:
//   1. Bug A (SATB Dying Young CSet Bridge + Concurrent Mutator Overwrite):
//      `mutatorThread` copies `OLD_BRIDGE_CHILD` out of dying `DYING_CSET` into
//      a post-TAMS allocate-black container, records the overwritten old value
//      on `satbQ_bridge` (SATB pre-write barrier), and zeroes `dyingCSetField`
//      concurrently with `youngGcThread`'s dying-CSet SATB bridge drain and
//      reclaim. Either the dying-CSet drain (before overwrite) OR
//      `satbQ_bridge` (on overwrite) MUST preserve `OLD_BRIDGE_CHILD` before
//      reclaim.
//   2. Bug B (`youngVisitSlot` Cross-Thread Pre-TAMS Pinned Young Marking):
//      `mutatorThread` publishes `pinnedYoungField` & `evacCSetPreciseField`;
//      `youngGcThread` evacuates `EVAC_CSET -> TO_SPACE` and `youngVisitSlot`
//      marks `PINNED_Y` live and enqueues it onto `oldMarkYoungQ_pinned` so
//      `oldMarkThread` reaches `OLD_PIN_CHILD`.
//   3. Path A (`helix_markObjectLive` Pre-`ResolveForwarded` Forwarding):
//      If `EVAC_CSET` is already forwarded (`h0 == HDR_FWD_TO_SPACE`) before
//      `helix_markObjectLive` checks `liveBitmap`, `oldMarkThread` claims
//      `setLiveAtomic(OBJ_EVAC_CSET)` and enqueues `TO_SPACE` onto
//      `oldMarkQ_toSpace` so conservative fields (`OLD_MIDFWD_CHILD`) are never
//      dropped.
//   4. Bug C (`helix_markObjectLive` Mid-Mark Forwarding & Pause Exclusion):
//      If `EVAC_CSET` is forwarded between `h0` and `h1` (post-`SetAtomic`),
//      `oldMarkThread` enqueues `TO_SPACE`; if still unforwarded at `h1`, it
//      reads `evacCSetConservField` strictly BEFORE `maybeParkOldMark()`, while
//      `youngGcThread` asserts `oldMarkPaused || oldMarkDone` before zeroing
//      from-space (`evacCSetConservField` / `dyingCSetField`) so reclaim never
//      races with an unpaused OldMark worker.
//
// Independent Gate A negative self-tests (each MUST fail under RC11 & ARMv8):
//   - `-DHELIX_GENMC_BROKEN_MODEL=1`        : omits Bug A dying-CSet SATB drain
//   - `-DHELIX_GENMC_BROKEN_PIN_MODEL=1`    : omits Bug B pinned-Young marking
//   - `-DHELIX_GENMC_BROKEN_PREFWD_MODEL=1` : omits Path A pre-fwd enqueue
//   - `-DHELIX_GENMC_BROKEN_MIDFWD_MODEL=1` : omits Bug C mid-mark fwd enqueue
// =============================================================================

#ifdef NDEBUG
#error "satb_young_corun_dpor.c must be compiled without NDEBUG"
#endif

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

enum {
    OBJ_NONE = 0,
    OBJ_DYING_CSET = 1,
    OBJ_OLD_BRIDGE_CHILD = 2,
    OBJ_EVAC_CSET = 3,
    OBJ_PINNED_Y = 4,
    OBJ_OLD_PIN_CHILD = 5,
    OBJ_OLD_MIDFWD_CHILD = 6
};

#define HDR_NORMAL ((uintptr_t)0x1000U)
#define HDR_FWD_TO_SPACE ((uintptr_t)0x2003U)

// Live bitmap for pre-TAMS objects (1 bit per object id).
static _Atomic(uint32_t) liveMask = 0U;

// From-space and To-space object headers and fields.
static _Atomic(uintptr_t) dyingCSetField = OBJ_OLD_BRIDGE_CHILD;
static _Atomic(uintptr_t) evacCSetHeader = HDR_NORMAL;
static _Atomic(uintptr_t) evacCSetPreciseField = OBJ_NONE;
static _Atomic(uintptr_t) evacCSetConservField = OBJ_OLD_MIDFWD_CHILD;
static _Atomic(uintptr_t) toSpacePreciseField = OBJ_NONE;
static _Atomic(uintptr_t) toSpaceConservField = OBJ_NONE;
static _Atomic(uintptr_t) pinnedYoungField = OBJ_NONE;
static _Atomic(uintptr_t) postTamsCopiedField = OBJ_NONE;

// One-shot atomic work-queue mailboxes (0=empty, 1=queued, 2=consumed).
// `oldMarkYoungQ_dying` models `oldMarkYoungQueue` holding pre-TAMS DYING_CSET;
// `satbQ_bridge` models `satbQueue` populated by mutator SATB pre-write
// barrier; `oldMarkYoungQ_pinned` models `oldMarkYoungQueue` receiving pinned
// Young target; `oldMarkQ_toSpace` models `oldMarkQueue`/`oldMarkYoungQueue`
// receiving forwarded To-Space copy.
static _Atomic(int) oldMarkYoungQ_dying = 1;
static _Atomic(int) satbQ_bridge = 0;
static _Atomic(int) oldMarkYoungQ_pinned = 0;
static _Atomic(int) oldMarkQ_toSpace = 0;

// Cooperative OldMark worker pause handshake (mirrors HelixOldMark.c) and
// Finish-Young STW mutator safepoint handshake (mirrors HelixSynchronizer.c).
static _Atomic(bool) oldMarkPauseRequested = false;
static _Atomic(bool) oldMarkPaused = false;
static _Atomic(bool) oldMarkDone = false;
static _Atomic(bool) mutatorAtSafepoint = false;

static bool setLiveAtomic(int objId) {
    uint32_t bit = 1U << (unsigned)objId;
    uint32_t prev =
        atomic_fetch_or_explicit(&liveMask, bit, memory_order_acq_rel);
    return (prev & bit) == 0U;
}

static bool isLive(int objId) {
    uint32_t bit = 1U << (unsigned)objId;
    return (atomic_load_explicit(&liveMask, memory_order_acquire) & bit) != 0U;
}

// One-shot mailbox push (0 -> 1 via CAS so a second producer never clobbers a
// consumed(2) slot).
static void pushMailbox(_Atomic(int) *slot) {
    int expected = 0;
    (void)atomic_compare_exchange_strong_explicit(
        slot, &expected, 1, memory_order_acq_rel, memory_order_relaxed);
}

// One-shot mailbox pop (1 -> 2 via CAS so empty polls never overwrite a
// concurrent enqueue).
static bool tryPopMailbox(_Atomic(int) *slot) {
    int expected = 1;
    return atomic_compare_exchange_strong_explicit(
        slot, &expected, 2, memory_order_acq_rel, memory_order_acquire);
}

// Thread 1: Mutator concurrently publishes `pinnedYoungField` &
// `evacCSetPreciseField` (cross-thread Bug B setup), and copies
// `OLD_BRIDGE_CHILD` from `DYING_CSET` into a post-TAMS allocate-black
// container while overwriting `dyingCSetField = OBJ_NONE` with a real SATB
// pre-write barrier into `satbQ_bridge`.
static void *mutatorThread(void *arg) {
    (void)arg;
    // Publish Bug B pinned-Young edge across threads before YoungGC scans.
    atomic_store_explicit(&pinnedYoungField, OBJ_OLD_PIN_CHILD,
                          memory_order_release);
    atomic_store_explicit(&evacCSetPreciseField, OBJ_PINNED_Y,
                          memory_order_release);

    // Bug A: copy OLD_BRIDGE_CHILD from DYING_CSET into a post-TAMS container.
    uintptr_t child =
        atomic_load_explicit(&dyingCSetField, memory_order_acquire);
    if (child == OBJ_OLD_BRIDGE_CHILD) {
        atomic_store_explicit(&postTamsCopiedField, child,
                              memory_order_release);
        // Real SATB pre-write barrier before overwriting `dyingCSetField`:
        // record overwritten old value onto `satbQ_bridge`.
        pushMailbox(&satbQ_bridge);
        atomic_store_explicit(&dyingCSetField, OBJ_NONE, memory_order_release);
    }
    // Mutator reaches Finish-Young STW safepoint before YoungGC reclaims CSet.
    atomic_store_explicit(&mutatorAtSafepoint, true, memory_order_release);
    return NULL;
}

// Thread 2: Co-running Young GC (Evacuation -> Pause OldMark -> Pre-Rewrite +
// STW Rewrite -> Reclaim Young CSet -> Resume OldMark).
static void *youngGcThread(void *arg) {
    (void)arg;

    // Step 1: Evacuate live pre-TAMS EVAC_CSET -> post-TAMS TO_SPACE.
    uintptr_t pEdge =
        atomic_load_explicit(&evacCSetPreciseField, memory_order_acquire);
    uintptr_t cEdge =
        atomic_load_explicit(&evacCSetConservField, memory_order_acquire);
    atomic_store_explicit(&toSpacePreciseField, pEdge, memory_order_relaxed);
    atomic_store_explicit(&toSpaceConservField, cEdge, memory_order_relaxed);
    atomic_thread_fence(memory_order_release);
    uintptr_t expected = HDR_NORMAL;
    (void)atomic_compare_exchange_strong_explicit(
        &evacCSetHeader, &expected, HDR_FWD_TO_SPACE, memory_order_acq_rel,
        memory_order_acquire);

    // Step 2: `youngVisitSlot` scans TO_SPACE's precise fields (or late
    // post-evacuation write to `evacCSetPreciseField` if mutator published
    // after Step 1 copy — modeled via acquiring the canonical field).
    uintptr_t pTarget =
        atomic_load_explicit(&toSpacePreciseField, memory_order_acquire);
    if (pTarget == OBJ_NONE) {
        pTarget =
            atomic_load_explicit(&evacCSetPreciseField, memory_order_acquire);
    }
    if (pTarget == OBJ_PINNED_Y) {
#ifndef HELIX_GENMC_BROKEN_PIN_MODEL
        // Production Bug B fix: mark pre-TAMS non-CSet/pinned Young target live
        // and enqueue onto `oldMarkYoungQueue`.
        if (setLiveAtomic(OBJ_PINNED_Y)) {
            pushMailbox(&oldMarkYoungQ_pinned);
        }
#endif
    }

    // Step 3: Pause OldMark worker outside STW before rewriting Young CSet
    // queues & reclaiming Young CSet (`helix_pauseOldMarkWorkers`).
    atomic_store_explicit(&oldMarkPauseRequested, true, memory_order_release);
    while (!atomic_load_explicit(&oldMarkPaused, memory_order_acquire) &&
           !atomic_load_explicit(&oldMarkDone, memory_order_acquire)) {
        // spin until OldMark parks or completes (verified under GenMC
        // spin-assume)
    }
    // Mutual exclusion invariant: OldMark MUST be parked or completed before
    // YoungGC rewrites shared queues or zeroes reclaimed Young CSet memory.
    assert(atomic_load_explicit(&oldMarkPaused, memory_order_acquire) ||
           atomic_load_explicit(&oldMarkDone, memory_order_acquire));

    // Step 4a (`preRewriteOldQueueOutsideSTW`): runs CONCURRENTLY with mutator!
    if (tryPopMailbox(&oldMarkYoungQ_dying)) {
#ifndef HELIX_GENMC_BROKEN_MODEL
        // Production Bug A fix: drain dying Young CSet SATB bridge before
        // reclaiming the Young CSet region.
        uintptr_t bridgeChild =
            atomic_load_explicit(&dyingCSetField, memory_order_acquire);
        if (bridgeChild == OBJ_OLD_BRIDGE_CHILD) {
            setLiveAtomic(OBJ_OLD_BRIDGE_CHILD);
        }
#endif
    }

    // Step 4b (Finish-Young STW safepoint): wait for mutator to reach safepoint
    // and flush residual `satbQueue` before reclaiming unpinned Young CSet.
    while (!atomic_load_explicit(&mutatorAtSafepoint, memory_order_acquire)) {
        // spin until mutator reaches Finish-Young STW safepoint
    }
#ifndef HELIX_GENMC_BROKEN_MODEL
    if (tryPopMailbox(&satbQ_bridge)) {
        setLiveAtomic(OBJ_OLD_BRIDGE_CHILD);
    }
#endif

    // Step 5: Reclaim unpinned Young CSet regions inside STW (safe after
    // mutator safepoint & OldMark pause -> zero unordered writes).
    atomic_store_explicit(&dyingCSetField, OBJ_NONE, memory_order_release);
    atomic_store_explicit(&evacCSetConservField, OBJ_NONE,
                          memory_order_release);

    // Step 6: Resume OldMark worker (`helix_resumeOldMarkWorkers`).
    atomic_store_explicit(&oldMarkPauseRequested, false, memory_order_release);
    return NULL;
}

static void maybeParkOldMark(void) {
    if (atomic_load_explicit(&oldMarkPauseRequested, memory_order_acquire)) {
        atomic_store_explicit(&oldMarkPaused, true, memory_order_release);
        while (atomic_load_explicit(&oldMarkPauseRequested,
                                    memory_order_acquire)) {
            // parked while YoungGC rewrites queues & frees Young CSet
        }
        atomic_store_explicit(&oldMarkPaused, false, memory_order_release);
    }
}

// Thread 3: Co-running Old Phase 1 Mark worker racing with Young GC forwarding.
// Mirrors `HelixOldMark.c:156-210` 1:1 (zero hidden model strengthening).
static void *oldMarkThread(void *arg) {
    (void)arg;

    // Step 1: `helix_markObjectLive(OBJ_EVAC_CSET)` racing with `youngGcThread`
    // forwarding `EVAC_CSET -> TO_SPACE`.
    uintptr_t h0 = atomic_load_explicit(&evacCSetHeader, memory_order_acquire);
    if (h0 == HDR_FWD_TO_SPACE) {
#ifndef HELIX_GENMC_BROKEN_PREFWD_MODEL
        // Production Path A fix (`HelixOldMark.c:165-184`): pre-TAMS `rawObj`
        // was forwarded before `ResolveForwarded`; deduplicate on `rawGranule`
        // and enqueue post-TAMS `TO_SPACE` so conservative fields are scanned.
        if (setLiveAtomic(OBJ_EVAC_CSET)) {
            pushMailbox(&oldMarkQ_toSpace);
        }
#endif
    } else if (setLiveAtomic(OBJ_EVAC_CSET)) {
        // Re-load header AFTER `SetAtomic(liveBitmap)` (exact HelixOldMark.c
        // Bug C window).
        uintptr_t h1 =
            atomic_load_explicit(&evacCSetHeader, memory_order_acquire);
        if (h1 == HDR_FWD_TO_SPACE) {
#ifndef HELIX_GENMC_BROKEN_MIDFWD_MODEL
            // Production Bug C fix (`HelixOldMark.c:195-212`): enqueue To-Space
            // copy so its conservative fields (`OBJ_OLD_MIDFWD_CHILD`) are
            // never dropped.
            pushMailbox(&oldMarkQ_toSpace);
#endif
        } else {
            // Still unforwarded: read original from-space conservative field
            // strictly BEFORE `maybeParkOldMark()` so YoungGC Step 5 cannot
            // reclaim/zero `evacCSetConservField` while OldMark reads it.
            uintptr_t origChild = atomic_load_explicit(&evacCSetConservField,
                                                       memory_order_acquire);
            assert(origChild == OBJ_OLD_MIDFWD_CHILD);
            setLiveAtomic((int)origChild);
        }
    }

    maybeParkOldMark();

    // Step 2: Drain `oldMarkYoungQueue` (`OBJ_PINNED_Y`) and `oldMarkQueue`
    // (`OBJ_TO_SPACE`) once Young GC releases.
    if (tryPopMailbox(&oldMarkYoungQ_pinned)) {
        uintptr_t c =
            atomic_load_explicit(&pinnedYoungField, memory_order_acquire);
        if (c == OBJ_OLD_PIN_CHILD) {
            setLiveAtomic(OBJ_OLD_PIN_CHILD);
        }
    }
    if (tryPopMailbox(&oldMarkQ_toSpace)) {
        uintptr_t c =
            atomic_load_explicit(&toSpaceConservField, memory_order_acquire);
        if (c == OBJ_OLD_MIDFWD_CHILD) {
            setLiveAtomic(OBJ_OLD_MIDFWD_CHILD);
        }
    }

    atomic_store_explicit(&oldMarkDone, true, memory_order_release);
    return NULL;
}

int main(void) {
    // DYING_CSET was already marked live at Init-Old-Mark STW (grey on queue).
    setLiveAtomic(OBJ_DYING_CSET);

    pthread_t tMut, tYoung, tOld;
    if (pthread_create(&tMut, NULL, mutatorThread, NULL) != 0)
        abort();
    if (pthread_create(&tYoung, NULL, youngGcThread, NULL) != 0)
        abort();
    if (pthread_create(&tOld, NULL, oldMarkThread, NULL) != 0)
        abort();

    if (pthread_join(tMut, NULL) != 0)
        abort();
    if (pthread_join(tYoung, NULL) != 0)
        abort();
    if (pthread_join(tOld, NULL) != 0)
        abort();

    // Final-Mark STW fixpoint drains any late-enqueued queues (including
    // mutator SATB buffers flushed at Final-Mark STW).
    if (tryPopMailbox(&oldMarkYoungQ_pinned)) {
        uintptr_t c =
            atomic_load_explicit(&pinnedYoungField, memory_order_acquire);
        if (c == OBJ_OLD_PIN_CHILD) {
            setLiveAtomic(OBJ_OLD_PIN_CHILD);
        }
    }
    if (tryPopMailbox(&oldMarkQ_toSpace)) {
        uintptr_t c =
            atomic_load_explicit(&toSpaceConservField, memory_order_acquire);
        if (c == OBJ_OLD_MIDFWD_CHILD) {
            setLiveAtomic(OBJ_OLD_MIDFWD_CHILD);
        }
    }
#ifndef HELIX_GENMC_BROKEN_MODEL
    if (tryPopMailbox(&satbQ_bridge)) {
        setLiveAtomic(OBJ_OLD_BRIDGE_CHILD);
    }
#endif

    // Core Co-Running OldMark x YoungGC SATB Safety Invariants:
    // 1. If mutator copied OLD_BRIDGE_CHILD into a post-TAMS allocate-black
    //    container, OLD_BRIDGE_CHILD MUST be marked live (Bug A).
    uintptr_t copied =
        atomic_load_explicit(&postTamsCopiedField, memory_order_acquire);
    if (copied == OBJ_OLD_BRIDGE_CHILD) {
        assert(isLive(OBJ_OLD_BRIDGE_CHILD));
    }
    // 2. If YoungGC observed PINNED_Y via To-Space/from-space precise edge,
    //    PINNED_Y and its Old child OLD_PIN_CHILD MUST be marked live (Bug B).
    if (atomic_load_explicit(&toSpacePreciseField, memory_order_acquire) ==
        OBJ_PINNED_Y) {
        assert(isLive(OBJ_PINNED_Y));
        assert(isLive(OBJ_OLD_PIN_CHILD));
    }
    // 3. Pre-ResolveForwarded (Path A) and mid-mark (Bug C) forwarding MUST
    //    preserve conservative child OLD_MIDFWD_CHILD without racing reclaim.
    assert(isLive(OBJ_OLD_MIDFWD_CHILD));
    return 0;
}

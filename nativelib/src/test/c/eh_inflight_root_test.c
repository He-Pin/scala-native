// Whitebox unit & concurrency test for exact in-flight exception GC roots in
// eh.c (Wave D1: precise-stack safety across BlobArray.alloc in
// acquireExceptionWrapper, libunwind + enterLandingPad Admit, moving GC across
// finally + scalanative_rethrow embedded->obj refresh, escaping throw out of
// onCatchHandler, >8-deep unbounded intrusive stack, >64 overflow block
// allocation, and 4-thread TSan/LSan stress).

#ifdef NDEBUG
#error                                                                         \
    "eh_inflight_root_test.c requires assertions enabled (do not pass -DNDEBUG)"
#endif

#include <assert.h>
#include <pthread.h>
#include <setjmp.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Include eh.c directly to test internal in-flight root & landing-pad paths
// without requiring custom Scala Native LSDA tables.
#include "eh.c"

// =============================================================================
// Minimal Runtime Stubs
// =============================================================================
typedef struct FakeThrowable {
    uint64_t tag;
    _Alignas(64) uint8_t wrapperStorage[sizeof(ExceptionWrapper) + 64];
    void *externalWrapperStorage; // overrides wrapperStorage when non-NULL
    OnCatchHandler onCatch;
} FakeThrowable;

static atomic_bool g_verifyRootOnAdmit = false;
static atomic_uintptr_t g_expectedObjOnAdmit = 0;
static atomic_uintptr_t g_expectedWrapOnAdmit = 0;
static atomic_int g_admitScanSawObj = 0;
static atomic_int g_admitScanSawWrap = 0;
static atomic_bool g_probeOnWrapperAlloc = false;
static atomic_int g_wrapperAllocScanSawObj = 0;
static atomic_int g_nestedCatchRan = 0;
static _Thread_local GC_MutatorThreadState g_tlsMutatorState =
    GC_MutatorThreadState_Managed;
static _Thread_local void *g_tlsRelocFrom = NULL;
static _Thread_local void *g_tlsRelocTo = NULL;
static _Thread_local void **g_tlsCustomRootLow = NULL;
static _Thread_local void **g_tlsCustomRootHigh = NULL;
static _Thread_local int g_tlsCustomRootCount = 0;
#if defined(SCALANATIVE_GC_HELIX)
static _Thread_local uintptr_t g_tlsLastPruneFloorSp = 0U;
static _Thread_local unsigned g_tlsPruneCalls = 0U;

void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp) {
    // Must only ever mutate thread-local stackRootFrames while Managed.
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(floorSp != 0U);
    g_tlsLastPruneFloorSp = floorSp;
    g_tlsPruneCalls++;
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
static _Thread_local void *g_tlsCurrentExObj = NULL;
static _Thread_local void *g_tlsCurrentExWrap = NULL;

void HelixMutator_SetCurrentException(void *obj, void *wrapper) {
    g_tlsCurrentExObj = obj;
    g_tlsCurrentExWrap = wrapper;
}

void *HelixMutator_TakeCurrentException(void **outWrapper) {
    void *obj = g_tlsCurrentExObj;
    if (outWrapper != NULL) {
        *outWrapper = g_tlsCurrentExWrap;
    }
    g_tlsCurrentExObj = NULL;
    g_tlsCurrentExWrap = NULL;
    return obj;
}
#endif
#endif
#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
static _Thread_local ContinuationExceptionHandler g_tlsCeh = {NULL, NULL};
static _Thread_local bool g_tlsBoundaryActive = false;
static _Thread_local jmp_buf g_tlsBoundaryEnv;
static _Thread_local Exception g_tlsBoundaryEscaped = NULL;
#endif

// =============================================================================
// Root Scanner Probe (simulates STW GCHooks_scanDynamicRoots without aliasing
// UB: loads `_Atomic(void *)` through the declared slot type).
// =============================================================================
typedef struct RootProbeCtx {
    void *targetObj;
    void *targetWrap;
    int sawObj;
    int sawWrap;
    int totalNonNull;
} RootProbeCtx;

static void rootProbeScan(void *rawCtx, void *low, void *high) {
    RootProbeCtx *ctx = (RootProbeCtx *)rawCtx;
    _Atomic(void *) *p = (_Atomic(void *) *)low;
    _Atomic(void *) *end = (_Atomic(void *) *)high;
    for (; p < end; p++) {
        void *v = atomic_load_explicit(p, memory_order_acquire);
        if (v != NULL) {
            ctx->totalNonNull++;
            if (ctx->targetObj != NULL && v == ctx->targetObj)
                ctx->sawObj++;
            if (ctx->targetWrap != NULL && v == ctx->targetWrap)
                ctx->sawWrap++;
        }
    }
}

static RootProbeCtx runDynamicRootScan(void *obj, void *wrap) {
    RootProbeCtx ctx = {obj, wrap, 0, 0, 0};
    GCHooks_scanDynamicRoots(rootProbeScan, &ctx);
    return ctx;
}

static void simulateStwRelocationOnAllRoots(void);

void *scalanative_Throwable_exceptionWrapper(Exception exception) {
    FakeThrowable *t = (FakeThrowable *)exception;
    simulateStwRelocationOnAllRoots();
    if (atomic_exchange_explicit(&g_probeOnWrapperAlloc, false,
                                 memory_order_acq_rel)) {
        // Simulate STW GC triggered by `BlobArray.alloc(size)` on first throw:
        // `obj` MUST ALREADY be rooted before `acquireExceptionWrapper` runs!
        RootProbeCtx p = runDynamicRootScan(exception, NULL);
        atomic_store_explicit(&g_wrapperAllocScanSawObj, p.sawObj,
                              memory_order_release);
    }
    if (t == NULL)
        return NULL;
    return t->externalWrapperStorage != NULL ? t->externalWrapperStorage
                                             : (void *)t->wrapperStorage;
}

OnCatchHandler scalanative_Throwable_onCatchHandler(Exception exception) {
    FakeThrowable *t = (FakeThrowable *)exception;
    return t != NULL ? t->onCatch : NULL;
}

char *scalanative_Throwable_describe(Exception exception, int flags) {
    (void)exception;
    (void)flags;
    return NULL;
}

char *scalanative_exception_describe(Exception exception, int flags) {
    (void)exception;
    (void)flags;
    return NULL;
}

void scalanative_GC_yield(void) {}

void scalanative_GC_add_roots(void *addr_low, void *addr_high) {
    (void)addr_low;
    (void)addr_high;
}

static void relocateRootRange(void *rawCtx, void *low, void *high) {
    (void)rawCtx;
    if (g_tlsRelocFrom == NULL || g_tlsRelocTo == NULL)
        return;
    _Atomic(void *) *p = (_Atomic(void *) *)low;
    _Atomic(void *) *end = (_Atomic(void *) *)high;
    for (; p < end; p++) {
        void *v = atomic_load_explicit(p, memory_order_acquire);
        if (v == g_tlsRelocFrom) {
            atomic_store_explicit(p, g_tlsRelocTo, memory_order_release);
        }
    }
}

static void simulateStwRelocationOnAllRoots(void) {
    if (g_tlsRelocFrom == NULL || g_tlsRelocTo == NULL)
        return;
    GCHooks_scanDynamicRoots(relocateRootRange, NULL);
    if (g_tlsCustomRootLow != NULL &&
        g_tlsCustomRootHigh > g_tlsCustomRootLow) {
        relocateRootRange(NULL, g_tlsCustomRootLow, g_tlsCustomRootHigh);
    }
}

void scalanative_GC_remove_roots(void *addr_low, void *addr_high) {
    if (g_tlsCustomRootLow == (void **)addr_low &&
        g_tlsCustomRootHigh == (void **)addr_high) {
        g_tlsCustomRootLow = NULL;
        g_tlsCustomRootHigh = NULL;
        assert(g_tlsCustomRootCount > 0);
        g_tlsCustomRootCount--;
    }
}

bool scalanative_externalGC_addRoots(void *addr_low, void *addr_high) {
    g_tlsCustomRootLow = (void **)addr_low;
    g_tlsCustomRootHigh = (void **)addr_high;
    g_tlsCustomRootCount++;
    return true;
}

void scalanative_leave_managed(scalanative_thread_scope_t scope) {
    (void)scope;
    g_tlsMutatorState = GC_MutatorThreadState_Unmanaged;
}

#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
void scalanative_continuation_exception_handler_set(
    ContinuationExceptionHandler handler) {
    g_tlsCeh = handler;
}

ContinuationExceptionHandler scalanative_continuation_exception_handler(void) {
    return g_tlsCeh;
}

bool scalanative_continuation_has_boundary_escape(void) {
    return g_tlsBoundaryActive;
}

bool scalanative_continuation_has_escape_target(void) {
    return (g_tlsCeh.env != NULL && g_tlsCeh.exception_slot != NULL) ||
           g_tlsBoundaryActive;
}

int scalanative_continuation_exception_escape(Exception exception) {
    if (!g_tlsBoundaryActive)
        return 0;
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    g_tlsBoundaryEscaped = exception;
    g_tlsBoundaryActive = false;
    SN_CONTINUATION_LONGJMP(g_tlsBoundaryEnv, 1);
    __builtin_unreachable();
}
#endif

void scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState state) {
    if (state == GC_MutatorThreadState_Managed &&
        g_tlsMutatorState != GC_MutatorThreadState_Managed) {
        simulateStwRelocationOnAllRoots();
    }
    g_tlsMutatorState = state;
    if (state == GC_MutatorThreadState_Managed &&
        atomic_exchange_explicit(&g_verifyRootOnAdmit, false,
                                 memory_order_acq_rel)) {
        void *expObj = (void *)atomic_load_explicit(&g_expectedObjOnAdmit,
                                                    memory_order_acquire);
        void *expWrap = (void *)atomic_load_explicit(&g_expectedWrapOnAdmit,
                                                     memory_order_acquire);
        RootProbeCtx probe = runDynamicRootScan(expObj, expWrap);
        atomic_store_explicit(&g_admitScanSawObj, probe.sawObj,
                              memory_order_release);
        atomic_store_explicit(&g_admitScanSawWrap, probe.sawWrap,
                              memory_order_release);
    }
}

// =============================================================================
// Helper mirroring `scalanative_throw` pre-unwind sequence (push BEFORE
// acquireExceptionWrapper -> setInFlightWrapperRoot).
// =============================================================================
static NOINLINE ExceptionWrapper *simulateThrowSetup(Exception obj) {
    InFlightExceptionSlot *slot = pushInFlightExceptionRoot(
        obj, NULL, (uintptr_t)__builtin_frame_address(0));
    ExceptionWrapper *w = acquireExceptionWrapper(obj);
    assert(w != NULL);
    obj = atomic_load_explicit(&slot->roots[0], memory_order_acquire);
    slot->cleanupSp = 0U;
    atomic_store_explicit(&w->obj, obj, memory_order_release);
    setInFlightWrapperRoot(slot, w);
    return w;
}

// =============================================================================
// Test 1: GC During BlobArray.alloc + Admit-Time Scan + Nested onCatchHandler
// =============================================================================
static FakeThrowable *g_outerForNestedCheck = NULL;
static ExceptionWrapper *g_outerWrapForNestedCheck = NULL;

static void nestedOnCatchHandler(Exception outerObj) {
    // Inside onCatchHandler, outer `obj` MUST remain rooted while its
    // released `wrapperAddr` has ALREADY been cleared before wrapper release.
    RootProbeCtx p1 =
        runDynamicRootScan(g_outerForNestedCheck, g_outerWrapForNestedCheck);
    assert(p1.sawObj >= 1);
    assert(p1.sawWrap == 0);
    assert(outerObj == (Exception)g_outerForNestedCheck);

    // Nested throw + catch inside onCatchHandler must push/pop cleanly without
    // touching the outer root.
    FakeThrowable inner;
    memset(&inner, 0, sizeof(inner));
    inner.tag = 0xBEEF2ULL;
    ExceptionWrapper *innerW = simulateThrowSetup(&inner);

    RootProbeCtx p2 = runDynamicRootScan(&inner, innerW);
    assert(p2.sawObj >= 1);
    assert(p2.sawWrap >= 1);
    RootProbeCtx p2Outer = runDynamicRootScan(g_outerForNestedCheck, NULL);
    assert(p2Outer.sawObj >= 1);

    Exception caughtInner = scalanative_catch(&innerW->unwindException);
    assert(caughtInner == (Exception)&inner);

    RootProbeCtx p3Outer =
        runDynamicRootScan(g_outerForNestedCheck, g_outerWrapForNestedCheck);
    assert(p3Outer.sawObj >= 1);
    assert(p3Outer.sawWrap == 0);
    atomic_fetch_add_explicit(&g_nestedCatchRan, 1, memory_order_release);
}

static void test_pre_alloc_admit_and_nested_catch(void) {
    FakeThrowable outer;
    memset(&outer, 0, sizeof(outer));
    outer.tag = 0xCAFE1ULL;
    outer.onCatch = nestedOnCatchHandler;

    // Prove `obj` is already rooted during `BlobArray.alloc` inside
    // `acquireExceptionWrapper`.
    atomic_store_explicit(&g_wrapperAllocScanSawObj, 0, memory_order_release);
    atomic_store_explicit(&g_probeOnWrapperAlloc, true, memory_order_release);
    ExceptionWrapper *w = simulateThrowSetup(&outer);
    assert(atomic_load_explicit(&g_wrapperAllocScanSawObj,
                                memory_order_acquire) >= 1);

    g_outerForNestedCheck = &outer;
    g_outerWrapForNestedCheck = w;

    // Arm Admit-time STW root probe (exact helix-directbc crash window).
    atomic_store_explicit(&g_expectedObjOnAdmit, (uintptr_t)&outer,
                          memory_order_release);
    atomic_store_explicit(&g_expectedWrapOnAdmit, (uintptr_t)w,
                          memory_order_release);
    atomic_store_explicit(&g_admitScanSawObj, 0, memory_order_release);
    atomic_store_explicit(&g_admitScanSawWrap, 0, memory_order_release);
    atomic_store_explicit(&g_verifyRootOnAdmit, true, memory_order_release);

    Exception caught = scalanative_catch(&w->unwindException);
    assert(caught == (Exception)&outer);
    assert(atomic_load_explicit(&g_admitScanSawObj, memory_order_acquire) >= 1);
    assert(atomic_load_explicit(&g_admitScanSawWrap, memory_order_acquire) >=
           1);
    assert(atomic_load_explicit(&g_nestedCatchRan, memory_order_acquire) == 1);
    assert(threadInFlightHead == NULL);

    RootProbeCtx after = runDynamicRootScan(&outer, w);
    assert(after.sawObj == 0 && after.sawWrap == 0 && after.totalNonNull == 0);
}

// =============================================================================
// Test 2: Moving GC Across `finally` -> `scalanative_rethrow` Refresh of
//         `embedded->obj` + Abandoned Cleanup + Foreign Cleanup
// =============================================================================
static void test_moving_gc_rethrow_refresh_and_cleanups(void) {
    // 2a. Simulate `Throwable` moving from `v1` to `v2` during `finally` while
    //     its pinned `BlobArray` wrapper (`pinnedBlob`) stays at the same addr:
    //     `scalanative_rethrow` MUST refresh `embedded->obj = &v2` so the outer
    //     `scalanative_catch` returns `&v2` instead of dead From-Space `&v1`.
    _Alignas(64) uint8_t pinnedBlob[sizeof(ExceptionWrapper) + 64];
    memset(pinnedBlob, 0, sizeof(pinnedBlob));
    FakeThrowable v1, v2;
    memset(&v1, 0, sizeof(v1));
    memset(&v2, 0, sizeof(v2));
    v1.tag = 0x1111ULL;
    v1.externalWrapperStorage = pinnedBlob;
    v2.tag = 0x2222ULL;
    v2.externalWrapperStorage = pinnedBlob;

    ExceptionWrapper *w = simulateThrowSetup(&v1);
    int dummyFrame = 0;
    Exception inFinally =
        scalanative_enter_cleanup(&w->unwindException, &dummyFrame);
    assert(inFinally == (Exception)&v1);
    assert(threadInFlightHead == NULL);
    // Simulate moving GC: `v1` moved to `v2` (`w->obj` still holds stale `v1`).
    assert(atomic_load_explicit(&w->obj, memory_order_acquire) ==
           (Exception)&v1);
    // Mirror `scalanative_rethrow(&v2, &w->unwindException, &dummyFrame)`
    // pre-`_Unwind_Resume` refresh steps directly:
    InFlightExceptionSlot *reSlot = pushInFlightExceptionRoot(
        &v2, NULL, (uintptr_t)__builtin_frame_address(0));
    ExceptionWrapper *emb = embeddedExceptionWrapper(&v2);
    assert(emb == w);
    void *expectedFrame = &dummyFrame;
    assert(atomic_compare_exchange_strong_explicit(
        &emb->cleanupFrame, &expectedFrame, NULL, memory_order_relaxed,
        memory_order_relaxed));
    reSlot->cleanupSp = 0U;
    atomic_store_explicit(&emb->obj, &v2, memory_order_release);
    setInFlightWrapperRoot(reSlot, emb);

    Exception caughtOuter = scalanative_catch(&w->unwindException);
    assert(caughtOuter == (Exception)&v2);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);

    // 2b. Abandoned `finally` cleanup (enter_cleanup without rethrow):
    FakeThrowable ex;
    memset(&ex, 0, sizeof(ex));
    ex.tag = 0xDEAD3ULL;
    w = simulateThrowSetup(&ex);
    Exception caught =
        scalanative_enter_cleanup(&w->unwindException, &dummyFrame);
    assert(caught == (Exception)&ex);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(&ex, w).totalNonNull == 0);
    releaseExceptionWrapper(w);

    // 2c. Foreign C++ catch calling `generic_exception_cleanup` directly:
    w = simulateThrowSetup(&ex);
    generic_exception_cleanup(_URC_FOREIGN_EXCEPTION_CAUGHT,
                              &w->unwindException);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(&ex, w).totalNonNull == 0);
}

// =============================================================================
// Test 3: Escaping Throw Out of `onCatchHandler` (Unwind Past enterLandingPad)
//         Must Reclaim Bypassed Outer Slot With ZERO Leaked Roots!
// =============================================================================
static jmp_buf g_escapeJmp;
static ExceptionWrapper *g_escapingWrap = NULL;
static FakeThrowable g_escapingEx;

static NOINLINE void escapingOnCatchHandler(Exception outerObj) {
    (void)outerObj;
    // Throw a new exception that escapes OUT OF `enterLandingPad` to an outer
    // landing pad (simulated via `longjmp` to a shallower stack frame).
    memset(&g_escapingEx, 0, sizeof(g_escapingEx));
    g_escapingEx.tag = 0xE5CA9EULL;
    g_escapingWrap = simulateThrowSetup(&g_escapingEx);
    longjmp(g_escapeJmp, 1);
}

static NOINLINE void triggerEscapingCatchDeepFrame(FakeThrowable *outer) {
    ExceptionWrapper *outerW = simulateThrowSetup(outer);
    (void)scalanative_catch(&outerW->unwindException);
}

static NOINLINE void test_escaping_throw_from_on_catch_zero_leak(void) {
    FakeThrowable outer;
    memset(&outer, 0, sizeof(outer));
    outer.tag = 0x007E4ULL;
    outer.onCatch = escapingOnCatchHandler;

    if (setjmp(g_escapeJmp) == 0) {
        triggerEscapingCatchDeepFrame(&outer);
        assert(!"unreachable: escapingOnCatchHandler must longjmp");
    }
    // We are now in the shallower outer landing pad: catching `g_escapingEx`
    // MUST pop `g_escapingEx`'s slot AND reclaim the bypassed `outer` slot!
    Exception caught = scalanative_catch(&g_escapingWrap->unwindException);
    assert(caught == (Exception)&g_escapingEx);
    assert(threadInFlightHead == NULL);
    RootProbeCtx after = runDynamicRootScan(&outer, g_escapingWrap);
    assert(after.sawObj == 0 && after.sawWrap == 0 && after.totalNonNull == 0);
}

// =============================================================================
// Test 4: Deep Nesting (>8, 12-Deep Unbounded Intrusive Linked Stack)
// =============================================================================
#define DEEP_NEST_LEVELS 12
static FakeThrowable g_deepObjs[DEEP_NEST_LEVELS];
static int g_deepLevel = 0;

static void deepNestedOnCatch(Exception curObj) {
    int myLevel = g_deepLevel;
    assert(curObj == (Exception)&g_deepObjs[myLevel]);
    // Every ancestor `0 .. myLevel` MUST remain rooted simultaneously!
    for (int k = 0; k <= myLevel; k++) {
        RootProbeCtx p = runDynamicRootScan(&g_deepObjs[k], NULL);
        assert(p.sawObj >= 1);
    }
    if (myLevel + 1 < DEEP_NEST_LEVELS) {
        g_deepLevel = myLevel + 1;
        ExceptionWrapper *nextW = simulateThrowSetup(&g_deepObjs[g_deepLevel]);
        Exception c = scalanative_catch(&nextW->unwindException);
        assert(c == (Exception)&g_deepObjs[myLevel + 1]);
        g_deepLevel = myLevel;
        // Ancestors `0 .. myLevel` MUST STILL be rooted after inner unwind!
        for (int k = 0; k <= myLevel; k++) {
            RootProbeCtx p = runDynamicRootScan(&g_deepObjs[k], NULL);
            assert(p.sawObj >= 1);
        }
    }
}

static void test_deep_nesting_gt_8_unbounded(void) {
    for (int i = 0; i < DEEP_NEST_LEVELS; i++) {
        memset(&g_deepObjs[i], 0, sizeof(g_deepObjs[i]));
        g_deepObjs[i].tag = 0xD000ULL + (uint64_t)i;
        g_deepObjs[i].onCatch = deepNestedOnCatch;
    }
    g_deepLevel = 0;
    ExceptionWrapper *w0 = simulateThrowSetup(&g_deepObjs[0]);
    Exception c0 = scalanative_catch(&w0->unwindException);
    assert(c0 == (Exception)&g_deepObjs[0]);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);
}

// =============================================================================
// Test 5: >64 Simultaneous In-Flight Overflow Block Allocation via Real Push
// =============================================================================
static void test_overflow_block_gt_64_slots(void) {
    const size_t N = INFLIGHT_STATIC_SLOTS + 12U;
    InFlightExceptionSlot *held[INFLIGHT_STATIC_SLOTS + 12U];
    FakeThrowable objs[INFLIGHT_STATIC_SLOTS + 12U];
    memset(objs, 0, sizeof(objs));

    for (size_t i = 0U; i < N; i++) {
        objs[i].tag = 0x9000ULL + i;
        held[i] =
            pushInFlightExceptionRoot(&objs[i], &objs[i].wrapperStorage[0], 0U);
        assert(held[i] != NULL);
    }

    RootProbeCtx first =
        runDynamicRootScan(&objs[0], &objs[0].wrapperStorage[0]);
    assert(first.sawObj == 1 && first.sawWrap == 1);
    RootProbeCtx overflow =
        runDynamicRootScan(&objs[N - 1U], &objs[N - 1U].wrapperStorage[0]);
    assert(overflow.sawObj == 1 && overflow.sawWrap == 1);
    assert(overflow.totalNonNull == (int)(2U * N));

    for (size_t i = N; i > 0U; i--) {
        popSpecificInFlightSlot(held[i - 1U]);
    }
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);
}

// =============================================================================
// Test 6: 4-Thread Concurrent Throw/Catch + Root-Scan Stress (TSan/LSan)
// =============================================================================
#define EH_STRESS_THREADS 4
#define EH_STRESS_ITERS 2500

static void *ehStressWorker(void *arg) {
    int tid = (int)(intptr_t)arg;
    FakeThrowable ex;
    memset(&ex, 0, sizeof(ex));
    ex.tag = 0x50000ULL + (uint64_t)tid;
    for (int i = 0; i < EH_STRESS_ITERS; i++) {
        ExceptionWrapper *w = simulateThrowSetup(&ex);
        Exception caught = scalanative_catch(&w->unwindException);
        assert(caught == (Exception)&ex);
        assert(threadInFlightHead == NULL);
    }
    return NULL;
}

static void test_multithreaded_tsan_stress(void) {
    pthread_t th[EH_STRESS_THREADS];
    for (int i = 0; i < EH_STRESS_THREADS; i++) {
        assert(pthread_create(&th[i], NULL, ehStressWorker,
                              (void *)(intptr_t)i) == 0);
    }
    for (int i = 0; i < EH_STRESS_THREADS; i++) {
        assert(pthread_join(th[i], NULL) == 0);
    }
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);
}

#if defined(SCALANATIVE_GC_HELIX)
static NOINLINE void recordDeepUnwoundFrameAndEscape(
    jmp_buf *env, volatile uintptr_t *outDeepFrameAddr, FakeThrowable *ex,
    ExceptionWrapper *volatile *outWrap) {
    volatile uintptr_t deepFrameSlot[16];
    for (size_t i = 0; i < 16; i++) {
        deepFrameSlot[i] = 0xABCD0000ULL + i;
    }
    *outDeepFrameAddr = (uintptr_t)&deepFrameSlot[0];
    *outWrap = simulateThrowSetup(ex);
    // Simulate unwinding out of an Unmanaged native call so landing-pad
    // admission + stack-root pruning ordering is exercised end-to-end.
    g_tlsMutatorState = GC_MutatorThreadState_Unmanaged;
    longjmp(*env, 1);
}

static NOINLINE void test_helix_landing_pad_stack_root_prune_floor(void) {
    jmp_buf env;
    volatile uintptr_t catcherLocalMarker = 0xCA7C4E2ULL;
    (void)catcherLocalMarker;
    volatile uintptr_t unwoundDeepAddr = 0U;
    ExceptionWrapper *volatile wrap = NULL;
    FakeThrowable ex;
    memset(&ex, 0, sizeof(ex));
    ex.tag = 0x778899ULL;

    g_tlsPruneCalls = 0U;
    g_tlsLastPruneFloorSp = 0U;
    if (setjmp(env) == 0) {
        recordDeepUnwoundFrameAndEscape(&env, &unwoundDeepAddr, &ex, &wrap);
        assert(!"unreachable");
    }
    assert(unwoundDeepAddr != 0U);
    assert(unwoundDeepAddr < (uintptr_t)&catcherLocalMarker);

    Exception caught = scalanative_catch(&wrap->unwindException);
    assert(caught == (Exception)&ex);
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(g_tlsPruneCalls >= 1U);
    assert(g_tlsLastPruneFloorSp > unwoundDeepAddr);
    assert(g_tlsLastPruneFloorSp <= (uintptr_t)&catcherLocalMarker);

    // Also verify scalanative_enter_cleanup and (with precise stacks)
    // prepareLandingPad + scalanative_take_current_exception.
    g_tlsPruneCalls = 0U;
    g_tlsLastPruneFloorSp = 0U;
    if (setjmp(env) == 0) {
        recordDeepUnwoundFrameAndEscape(&env, &unwoundDeepAddr, &ex, &wrap);
        assert(!"unreachable");
    }
    int cleanupFrameSlot = 0;
    Exception inCleanup =
        scalanative_enter_cleanup(&wrap->unwindException, &cleanupFrameSlot);
    assert(inCleanup == (Exception)&ex);
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(g_tlsPruneCalls >= 1U);
    assert(g_tlsLastPruneFloorSp > unwoundDeepAddr);
    assert(g_tlsLastPruneFloorSp <= (uintptr_t)&catcherLocalMarker);
    releaseExceptionWrapper(wrap);

#if defined(SCALANATIVE_HELIX_STATEPOINT)
    g_tlsPruneCalls = 0U;
    g_tlsLastPruneFloorSp = 0U;
    if (setjmp(env) == 0) {
        recordDeepUnwoundFrameAndEscape(&env, &unwoundDeepAddr, &ex, &wrap);
        assert(!"unreachable");
    }
    uintptr_t syntheticLpSp = (uintptr_t)&catcherLocalMarker;
    prepareLandingPad(&wrap->unwindException, syntheticLpSp);
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(g_tlsPruneCalls == 1U);
    assert(g_tlsLastPruneFloorSp == syntheticLpSp);
    Exception taken = scalanative_take_current_exception();
    assert(taken == (Exception)&ex);
    assert(g_tlsPruneCalls == 2U);
    assert(g_tlsLastPruneFloorSp > unwoundDeepAddr);
    assert(g_tlsLastPruneFloorSp <= (uintptr_t)&catcherLocalMarker);
    assert(threadInFlightHead == NULL);
#endif
}
#endif
static void test_admit_and_alloc_relocation_of_embedded_wrapper(void) {
    _Alignas(64) uint8_t pinnedBlob[sizeof(ExceptionWrapper) + 64];
    memset(pinnedBlob, 0, sizeof(pinnedBlob));
    FakeThrowable v1, v2, v3;
    memset(&v1, 0, sizeof(v1));
    memset(&v2, 0, sizeof(v2));
    memset(&v3, 0, sizeof(v3));
    v1.tag = 0xA1ULL;
    v2.tag = 0xA2ULL;
    v3.tag = 0xA3ULL;
    v1.externalWrapperStorage = pinnedBlob;
    v2.externalWrapperStorage = pinnedBlob;
    v3.externalWrapperStorage = pinnedBlob;

    // 1. Moving GC during `BlobArray.alloc` (`acquireExceptionWrapper`) moves
    //    `slot->roots[0]` from `&v1` to `&v2`; `w->obj` must receive `&v2`!
    g_tlsRelocFrom = &v1;
    g_tlsRelocTo = &v2;
    ExceptionWrapper *w = simulateThrowSetup(&v1);
    g_tlsRelocFrom = NULL;
    g_tlsRelocTo = NULL;
    assert(atomic_load_explicit(&w->obj, memory_order_acquire) ==
           (Exception)&v2);

    // 2. Moving GC during `Managed` admission in `scalanative_catch` moves
    //    `slot->roots[0]` from `&v2` to `&v3` WITHOUT updating `pinnedBlob`'s
    //    interior `w->obj`; `scalanative_catch` must return `&v3`!
    g_tlsMutatorState = GC_MutatorThreadState_Unmanaged;
    g_tlsRelocFrom = &v2;
    g_tlsRelocTo = &v3;
    Exception caught = scalanative_catch(&w->unwindException);
    g_tlsRelocFrom = NULL;
    g_tlsRelocTo = NULL;
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(caught == (Exception)&v3);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);

#if defined(SCALANATIVE_HELIX_STATEPOINT)
    // 2b. Token landing-pad admission relocation: moving GC during
    //     `prepareLandingPad` moves `slot->roots[0]` from `&v2` to `&v3`
    //     without rewriting `pinnedBlob`'s interior `w->obj`;
    //     `scalanative_take_current_exception()` must observe `&v3`!
    w = simulateThrowSetup(&v2);
    g_tlsMutatorState = GC_MutatorThreadState_Unmanaged;
    g_tlsRelocFrom = &v2;
    g_tlsRelocTo = &v3;
    volatile uintptr_t lpSpAnchor = 0U;
    prepareLandingPad(&w->unwindException, (uintptr_t)&lpSpAnchor);
    g_tlsRelocFrom = NULL;
    g_tlsRelocTo = NULL;
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    Exception tokenCaught = scalanative_take_current_exception();
    assert(tokenCaught == (Exception)&v3);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);
#endif

#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
    // 3a. Fast-exit when no continuation handler or boundary is active:
    //     `escapeToContinuation` must return `false` without popping `slot`
    //     or releasing `w`.
    scalanative_continuation_exception_handler_clear();
    g_tlsBoundaryActive = false;
    w = simulateThrowSetup(&v1);
    InFlightExceptionSlot *origSlot = threadInFlightHead;
    assert(origSlot != NULL);
    assert(!escapeToContinuation(w));
    assert(threadInFlightHead == origSlot);
    assert(atomic_load_explicit(&w->inFlight, memory_order_acquire));
    assert(scalanative_catch(&w->unwindException) == (Exception)&v1);
    assert(threadInFlightHead == NULL);

    // 3b. Resumer continuation escape from `Unmanaged` with moving-GC
    //     relocation (`&v1 -> &v2`) during `Managed` admission (embedded).
    w = simulateThrowSetup(&v1);
    g_tlsMutatorState = GC_MutatorThreadState_Unmanaged;
    g_tlsRelocFrom = &v1;
    g_tlsRelocTo = &v2;
    jmp_buf resumerEnv;
    volatile Exception resumerSlot = NULL;
    ContinuationExceptionHandler ceh = {&resumerEnv, (Exception *)&resumerSlot};
    scalanative_continuation_exception_handler_set(ceh);
    if (SN_CONTINUATION_SETJMP(resumerEnv) == 0) {
        (void)escapeToContinuation(w);
        assert(!"unreachable: resumer escape must longjmp");
    }
    g_tlsRelocFrom = NULL;
    g_tlsRelocTo = NULL;
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(resumerSlot == (Exception)&v2);
    assert(threadInFlightHead == NULL);
    assert(runDynamicRootScan(NULL, NULL).totalNonNull == 0);

    // 3c. Boundary continuation escape from `Unmanaged` `HostException` with
    //     moving-GC relocation (`&v2 -> &v3`) during `Managed` admission and
    //     zero leaked `hostExceptions` / `customRoots`.
    HostException *hostEx = calloc(1, sizeof(HostException));
    assert(hostEx != NULL);
    atomic_store_explicit(&hostEx->wrapper.obj, (Exception)&v2,
                          memory_order_relaxed);
    assert(scalanative_externalGC_addRoots((void *)&hostEx->wrapper.obj,
                                           (void *)(&hostEx->wrapper.obj + 1)));
    hostEx->wrapper.nativeAllocated = true;
    hostEx->wrapper.hostException = true;
    hostEx->next = hostExceptions;
    hostExceptions = hostEx;

    g_tlsMutatorState = GC_MutatorThreadState_Unmanaged;
    g_tlsRelocFrom = &v2;
    g_tlsRelocTo = &v3;
    g_tlsBoundaryActive = true;
    g_tlsBoundaryEscaped = NULL;
    if (SN_CONTINUATION_SETJMP(g_tlsBoundaryEnv) == 0) {
        (void)escapeToContinuation(&hostEx->wrapper);
        assert(!"unreachable: boundary escape must longjmp");
    }
    g_tlsRelocFrom = NULL;
    g_tlsRelocTo = NULL;
    assert(g_tlsMutatorState == GC_MutatorThreadState_Managed);
    assert(g_tlsBoundaryEscaped == (Exception)&v3);
    assert(hostExceptions == NULL);
    assert(g_tlsCustomRootCount == 0);
    assert(scalanative_current_exception() == NULL);
#endif
}

int main(void) {
    test_pre_alloc_admit_and_nested_catch();
    test_moving_gc_rethrow_refresh_and_cleanups();
    test_escaping_throw_from_on_catch_zero_leak();
    test_deep_nesting_gt_8_unbounded();
    test_overflow_block_gt_64_slots();
    test_multithreaded_tsan_stress();
#if defined(SCALANATIVE_GC_HELIX)
    test_helix_landing_pad_stack_root_prune_floor();
#endif
    test_admit_and_alloc_relocation_of_embedded_wrapper();
    printf("EH_INFLIGHT_ROOT_TEST_PASS (preAlloc+admit+movingRethrow+"
           "escapeReclaim+nest12+overflow76+4T_10k+delimccEscape=OK)\n");
    return 0;
}

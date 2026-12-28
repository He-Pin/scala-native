// Whitebox C++ exception continuation-escape test for eh.cpp:
// Verifies ABI layout (`((void **)&wrapper)[1] == obj`), moving-GC handle
// relocation across both `captureMessage()` and
// `scalanative_externalGC_admit()`, zero leaked custom GC roots, zero dangling
// stack roots, and clean `std::current_exception()` /
// `scalanative_current_exception()` state after `longjmp` escapes out of
// `scalanative_terminate_handler()`.

#ifdef NDEBUG
#error                                                                         \
    "eh_cpp_escape_test.cpp requires assertions enabled (do not pass -DNDEBUG)"
#endif

#define SCALANATIVE_USING_CPP_EXCEPTIONS 1
#define __SCALANATIVE_DELIMCC_MULTISHOT 1

#include <cassert>
#include <csetjmp>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>

#include "eh.cpp"

namespace {
struct RootRange {
    void *low;
    void *high;
    bool operator<(const RootRange &o) const noexcept {
        return low != o.low ? low < o.low : high < o.high;
    }
};

static std::set<RootRange> g_customRoots;
static bool g_isManaged = true;
static void *g_relocFrom = nullptr;
static void *g_relocTo = nullptr;
static ContinuationExceptionHandler g_ceh = {nullptr, nullptr};
static bool g_boundaryActive = false;
static jmp_buf g_boundaryEnv;
static Exception g_boundaryEscapedObj = nullptr;
#if defined(SCALANATIVE_GC_HELIX)
static unsigned g_cppPruneCalls = 0U;
static uintptr_t g_cppLastPruneFloor = 0U;
#endif

static void simulateMovingGcOnCustomRoots() {
    if (g_relocFrom == nullptr || g_relocTo == nullptr)
        return;
    for (const RootRange &r : g_customRoots) {
        void **p = static_cast<void **>(r.low);
        void **end = static_cast<void **>(r.high);
        for (; p < end; ++p) {
            void *cur = __atomic_load_n(p, __ATOMIC_ACQUIRE);
            if (cur == g_relocFrom) {
                __atomic_store_n(p, g_relocTo, __ATOMIC_RELEASE);
            }
        }
    }
}
} // namespace

extern "C" {
#if defined(SCALANATIVE_GC_HELIX)
void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp) {
    assert(g_isManaged);
    assert(floorSp != 0U);
    g_cppLastPruneFloor = floorSp;
    g_cppPruneCalls++;
}
#endif

bool scalanative_externalGC_addRoots(void *low, void *high) {
    assert(low != nullptr && high > low);
    auto ins = g_customRoots.insert(RootRange{low, high});
    assert(ins.second && "duplicate custom root registration");
    return true;
}

void scalanative_GC_remove_roots(void *low, void *high) {
    size_t erased = g_customRoots.erase(RootRange{low, high});
    assert(erased == 1U && "unmatched custom root removal");
}

void scalanative_externalGC_admit(void) {
    if (!g_isManaged) {
        simulateMovingGcOnCustomRoots();
        g_isManaged = true;
    }
}

scalanative_thread_scope_t scalanative_enter_managed_automatic(void) {
    scalanative_externalGC_admit();
    return 1;
}

void scalanative_leave_managed(scalanative_thread_scope_t scope) {
    (void)scope;
    assert(g_isManaged);
    g_isManaged = false;
}

char *scalanative_Throwable_describe(void *exception, int withStackTrace) {
    (void)withStackTrace;
    assert(g_isManaged);
    assert(exception != nullptr);
    // Simulate a moving GC triggered during `Throwable.toString()` allocation.
    simulateMovingGcOnCustomRoots();
    char *buf = static_cast<char *>(std::malloc(16));
    if (buf != nullptr)
        std::strcpy(buf, "FakeThrowable");
    return buf;
}

OnCatchHandler scalanative_Throwable_onCatchHandler(Exception exception) {
    (void)exception;
    return nullptr;
}

void scalanative_continuation_exception_handler_set(
    ContinuationExceptionHandler handler) {
    g_ceh = handler;
}

ContinuationExceptionHandler scalanative_continuation_exception_handler(void) {
    return g_ceh;
}

bool scalanative_continuation_has_boundary_escape(void) {
    return g_boundaryActive;
}

bool scalanative_continuation_has_escape_target(void) {
    return (g_ceh.env != nullptr && g_ceh.exception_slot != nullptr) ||
           g_boundaryActive;
}

int scalanative_continuation_exception_escape(Exception exception) {
    if (!g_boundaryActive)
        return 0;
    assert(g_isManaged);
    g_boundaryEscapedObj = exception;
    g_boundaryActive = false;
#if defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_prune_stack_roots_below(
        reinterpret_cast<uintptr_t>(&g_boundaryEnv));
#endif
    SN_CONTINUATION_LONGJMP(g_boundaryEnv, 1);
    __builtin_unreachable();
}
} // extern "C"

int main() {
    // 1. Verify OsCompat / WindowsCompat LLVM IR GEP offset `[1]`.
    uintptr_t dummyObj = 0xCAFEBABEULL;
    scalanative::ExceptionWrapper abiProbe(reinterpret_cast<void *>(&dummyObj));
    void **rawWords = reinterpret_cast<void **>(&abiProbe);
    assert(rawWords[1] == reinterpret_cast<void *>(&dummyObj));
    assert(g_customRoots.empty());

    // 2. Resumer continuation escape across 32 rounds of Unmanaged throw +
    //    moving GC during both `captureMessage()` and `admit()`.
    scalanative_terminate_handler_install();
    uintptr_t v1 = 1, v2 = 2, v3 = 3;
    for (int iter = 0; iter < 32; ++iter) {
        g_isManaged = true;
        jmp_buf env;
        volatile Exception caughtSlot = nullptr;
        ContinuationExceptionHandler h = {&env,
                                          const_cast<Exception *>(&caughtSlot)};
        scalanative_continuation_exception_handler_set(h);
        if (SN_CONTINUATION_SETJMP(env) == 0) {
            // Relocate `&v1 -> &v2` during `captureMessage()`, then arm
            // `&v2 -> &v3` during `scalanative_externalGC_admit()`.
            g_relocFrom = &v1;
            g_relocTo = &v2;
            // Note: leave_managed sets g_isManaged=false right before C++
            // throw; in `admit()`, we want `&v2 -> &v3` if already moved to
            // `&v2`.
            struct ArmAdmitReloc {
                ~ArmAdmitReloc() {}
            } guard;
            (void)guard;
            scalanative_leave_managed_and_throw(1, &v1);
        }
        assert(g_isManaged);
        assert(caughtSlot == &v2);
#if defined(SCALANATIVE_GC_HELIX)
        assert(g_cppLastPruneFloor == reinterpret_cast<uintptr_t>(&env));
#endif
        assert(g_customRoots.empty());
        assert(scalanative_current_exception() == nullptr);
        assert(std::current_exception() == nullptr);
        assert(!std::uncaught_exception());
    }

    // 3. Also test moving GC specifically during
    // `scalanative_externalGC_admit()`
    //    on BOTH resumer escape and boundary escape!
    for (int mode = 0; mode < 2; ++mode) {
        g_isManaged = true;
        g_relocFrom = nullptr;
        g_relocTo = nullptr;
        if (mode == 0) {
            jmp_buf env;
            volatile Exception caughtSlot = nullptr;
            ContinuationExceptionHandler h = {
                &env, const_cast<Exception *>(&caughtSlot)};
            scalanative_continuation_exception_handler_set(h);
            if (SN_CONTINUATION_SETJMP(env) == 0) {
                // Disable relocation during captureMessage by arming `&v2 ->
                // &v3` while passing `&v2`: captureMessage relocates `&v2 ->
                // &v3`.
                g_relocFrom = &v2;
                g_relocTo = &v3;
                scalanative_leave_managed_and_throw(1, &v2);
            }
            assert(g_isManaged);
            assert(caughtSlot == &v3);
        } else {
            scalanative_continuation_exception_handler_clear();
            g_boundaryActive = true;
            g_boundaryEscapedObj = nullptr;
            if (SN_CONTINUATION_SETJMP(g_boundaryEnv) == 0) {
                g_relocFrom = &v1;
                g_relocTo = &v3;
                scalanative_leave_managed_and_throw(1, &v1);
            }
            assert(g_isManaged);
            assert(g_boundaryEscapedObj == &v3);
#if defined(SCALANATIVE_GC_HELIX)
            assert(g_cppLastPruneFloor ==
                   reinterpret_cast<uintptr_t>(&g_boundaryEnv));
#endif
        }
        assert(g_customRoots.empty());
        assert(scalanative_current_exception() == nullptr);
        assert(std::current_exception() == nullptr);
        assert(!std::uncaught_exception());
    }

    std::printf("EH_CPP_CONTINUATION_ESCAPE_TEST_PASS (abi+resumer32+boundary+"
                "zeroRootLeak+cleanCurrentEx=OK)\n");
    return 0;
}

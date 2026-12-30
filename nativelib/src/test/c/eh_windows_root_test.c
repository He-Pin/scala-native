// Whitebox moving-GC root and continuation-escape test for
// `platform/windows/eh.c`:
// Compiles the production Windows landing-pad EH translation unit verbatim on
// POSIX hosts via `win_eh_mock/windows.h` and deterministically verifies:
// 1. Rooted HostException landing across Unmanaged host cleanups + moving-GC
//    relocation (`&v1 -> &v2` in `landing->obj`): `RtlUnwindEx` receives stale
//    `&v1`, `EXCEPTION_TARGET_UNWIND` admits to Managed before the context of
//    the landing pad is restored and stashes `pendingLanding` without
//    unrooting, and `scalanative_windows_eh_land(staleV1)` returns the latest
//    address, unroots, and frees `landing` with 0 leaked roots.
// 2. Fast-path `scalanative_windows_eh_land(&v1)` when `pendingLanding == NULL`
//    returns `&v1` directly.
// 3. Unrooted `EXCEPTION_TARGET_UNWIND` (`landing == NULL`) admits cleanly.
// 4. `copyHostException` registers `&copy->obj` before copying and catches
//    relocation occurring concurrently during `addRoot`.
// 5. `terminateHandler` multishot resumer escape AND boundary escape under
//    `scalanative_leave_managed_and_throw` + moving GC during `admit()`:
//    admits to Managed BEFORE reading `exception->obj`, returns relocated
//    `&v2`, unroots stack-resident `HostException` BEFORE `longjmp` (0 leaked
//    stack roots), and leaves `destroyHostException` idempotent.
// 6. `reportUncaughtException` enters Managed BEFORE reading `exception->obj`
//    so `scalanative_Throwable_describe` observes the post-admission pointer.

#ifdef NDEBUG
#error                                                                         \
    "eh_windows_root_test.c requires assertions enabled (do not pass -DNDEBUG)"
#endif

#ifndef _WIN32
#define _WIN32 1
#endif
#undef SCALANATIVE_USING_CPP_EXCEPTIONS
#define __SCALANATIVE_DELIMCC_MULTISHOT 1

#include <assert.h>
#include <setjmp.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Map MSVC-mangled `typeInfoVtable` and `dllexport` cleanly on POSIX hosts so
// production `platform/windows/eh.c` compiles verbatim under `-Werror`.
#if !defined(__MINGW32__) && !defined(_MSC_VER)
#define __declspec(x)
#endif

#include "platform/windows/eh.c"

// Satisfy `extern const void *const typeInfoVtable
// __asm__("??_7type_info@@6B@")` and `__ImageBase` referenced by
// `platform/windows/eh.c`.
const void *const mockTypeInfoVtable __asm__("??_7type_info@@6B@") = NULL;
IMAGE_DOS_HEADER __ImageBase = {0x5A4D};

#define MAX_MOCK_ROOTS 32
typedef struct MockRootRange {
    void *low;
    void *high;
} MockRootRange;

static MockRootRange g_roots[MAX_MOCK_ROOTS];
static size_t g_rootCount = 0;
static bool g_isManaged = true;
static void *g_relocFrom = NULL;
static void *g_relocTo = NULL;
// The relocation that the admission after the host cleanups waits for
static void *g_admitRelocFrom = NULL;
static void *g_admitRelocTo = NULL;
static bool g_relocDuringAddRoot = false;
static EXCEPTION_RECORD *g_currentRecord = NULL;
static TerminateHandler g_installedTerminate = NULL;
static jmp_buf g_unwindEnv;
static Exception g_unwindRawReturnVal = NULL;
static ContinuationExceptionHandler g_ceh = {NULL, NULL};
static bool g_boundaryActive = false;
static jmp_buf g_boundaryEnv;
static Exception g_boundaryEscapedObj = NULL;
static Exception g_lastDescribedObj = NULL;
static bool g_lastDescribedWasManaged = false;

static void simulateMovingGc(void) {
    if (g_relocFrom == NULL || g_relocTo == NULL)
        return;
    for (size_t i = 0; i < g_rootCount; i++) {
        _Atomic(void *) *p = (_Atomic(void *) *)g_roots[i].low;
        _Atomic(void *) *end = (_Atomic(void *) *)g_roots[i].high;
        for (; p < end; p++) {
            void *cur = atomic_load_explicit(p, memory_order_acquire);
            if (cur == g_relocFrom) {
                atomic_store_explicit(p, g_relocTo, memory_order_release);
            }
        }
    }
}

bool scalanative_externalGC_addRoots(void *low, void *high) {
    assert(low != NULL && high > low);
    for (size_t i = 0; i < g_rootCount; i++) {
        assert(!(g_roots[i].low == low && g_roots[i].high == high) &&
               "duplicate custom root registration");
    }
    assert(g_rootCount < MAX_MOCK_ROOTS);
    g_roots[g_rootCount].low = low;
    g_roots[g_rootCount].high = high;
    g_rootCount++;
    if (g_relocDuringAddRoot) {
        g_relocDuringAddRoot = false;
        simulateMovingGc();
    }
    return true;
}

void scalanative_GC_remove_roots(void *low, void *high) {
    for (size_t i = 0; i < g_rootCount; i++) {
        if (g_roots[i].low == low && g_roots[i].high == high) {
            g_roots[i] = g_roots[g_rootCount - 1];
            g_rootCount--;
            return;
        }
    }
    assert(0 && "unmatched custom root removal");
}

void scalanative_externalGC_admit(void) {
    if (!g_isManaged) {
        simulateMovingGc();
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

OnCatchHandler scalanative_Throwable_onCatchHandler(Exception exception) {
    (void)exception;
    return NULL;
}

char *scalanative_Throwable_describe(Exception exception, int withStackTrace) {
    (void)withStackTrace;
    g_lastDescribedObj = exception;
    g_lastDescribedWasManaged = g_isManaged;
    char *buf = malloc(16);
    if (buf != NULL)
        strcpy(buf, "MockWinExc");
    return buf;
}

EXCEPTION_RECORD **__current_exception(void) { return &g_currentRecord; }

TerminateHandler set_terminate(TerminateHandler handler) {
    TerminateHandler prev = g_installedTerminate;
    g_installedTerminate = handler;
    return prev;
}

TerminateHandler _get_terminate(void) { return g_installedTerminate; }

void AcquireSRWLockExclusive(SRWLOCK *lock) { (void)lock; }
void ReleaseSRWLockExclusive(SRWLOCK *lock) { (void)lock; }

void RtlCaptureContext(CONTEXT *ctx) { memset(ctx, 0, sizeof(*ctx)); }
PRUNTIME_FUNCTION RtlLookupFunctionEntry(DWORD64 pc, DWORD64 *imageBase,
                                         PVOID historyTable) {
    (void)pc;
    (void)imageBase;
    (void)historyTable;
    return NULL;
}
PVOID RtlVirtualUnwind(DWORD handlerType, DWORD64 imageBase, DWORD64 controlPc,
                       PRUNTIME_FUNCTION fn, CONTEXT *ctx, PVOID *handlerData,
                       DWORD64 *establisherFrame, PVOID ctxPointers) {
    (void)handlerType;
    (void)imageBase;
    (void)controlPc;
    (void)fn;
    (void)ctx;
    (void)handlerData;
    (void)establisherFrame;
    (void)ctxPointers;
    return NULL;
}

void RaiseException(DWORD code, DWORD flags, DWORD nArgs,
                    const ULONG_PTR *args) {
    EXCEPTION_RECORD rec;
    memset(&rec, 0, sizeof(rec));
    rec.ExceptionCode = code;
    rec.ExceptionFlags = flags;
    rec.NumberParameters = nArgs;
    for (DWORD i = 0; i < nArgs && i < EXCEPTION_MAXIMUM_PARAMETERS; i++) {
        rec.ExceptionInformation[i] = args[i];
    }
    g_currentRecord = &rec;
    assert(g_installedTerminate != NULL);
    g_installedTerminate();
    abort();
}

void RtlUnwindEx(PVOID targetFrame, PVOID targetIp, EXCEPTION_RECORD *record,
                 PVOID returnValue, CONTEXT *ctx, PVOID historyTable) {
    (void)targetFrame;
    (void)targetIp;
    (void)historyTable;
    // Simulate host C++ destructors / __finally running while Unmanaged,
    // triggering a moving GC that relocates `landing->obj` (`&v1 -> &v2`)
    // while `returnValue` (which Windows places in Rax/X0) stays `&v1`.
    assert(!g_isManaged);
    simulateMovingGc();
    // The admission may wait for another one
    g_relocFrom = g_admitRelocFrom;
    g_relocTo = g_admitRelocTo;

    // Windows calls `scalanative_personality` with EXCEPTION_TARGET_UNWIND
    // right before `RtlRestoreContext` overwrites Rax/X0 with `returnValue`.
    record->ExceptionFlags |= EXCEPTION_UNWIND | EXCEPTION_TARGET_UNWIND;
    DISPATCHER_CONTEXT dummyDisp;
    memset(&dummyDisp, 0, sizeof(dummyDisp));
    EXCEPTION_DISPOSITION disp =
        scalanative_personality(record, targetFrame, ctx, &dummyDisp);
    assert(disp == ExceptionContinueSearch);

    // Must be Managed before RtlRestoreContext, which leaves references only
    // in registers, and still rooted across it.
    assert(g_isManaged);
    if (record->ExceptionInformation[LANDING_EXCEPTION] != 0)
        assert(g_rootCount == 1U);

    g_unwindRawReturnVal = returnValue;
    longjmp(g_unwindEnv, 1);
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
    return (g_ceh.env != NULL && g_ceh.exception_slot != NULL) ||
           g_boundaryActive;
}
int scalanative_continuation_exception_escape(Exception exception) {
    if (!g_boundaryActive)
        return 0;
    assert(g_isManaged);
    g_boundaryEscapedObj = exception;
    g_boundaryActive = false;
    SN_CONTINUATION_LONGJMP(g_boundaryEnv, 1);
    __builtin_unreachable();
}

static void buildFakeLsda(uint8_t *buf, size_t *outLen) {
    // Minimal Itanium LSDA with 1 call-site matching offset 0..0x100,
    // landingPad = 0x40, action = 1 (catch-all type index 1).
    size_t p = 0;
    buf[p++] = 0xFF; // lpStartEncoding = DW_EH_PE_omit
    buf[p++] = 0xFF; // ttypeEncoding = DW_EH_PE_omit
    buf[p++] = 0x01; // callSiteEncoding = DW_EH_PE_uleb128
    buf[p++] = 4;    // callSiteTableLength
    buf[p++] = 0x00; // csStart = 0
    buf[p++] = 0x7F; // csLen = 127
    buf[p++] = 0x40; // csLP = 0x40
    buf[p++] = 0x01; // csAction = 1 (offset 0 in action table)
    buf[p++] = 0x01; // action table: typeFilter = 1
    buf[p++] = 0x00; // next action = 0
    *outLen = p;
}

int main(void) {
    scalanative_terminate_handler_install();
    uintptr_t v1 = 0x1111, v2 = 0x2222, v3 = 0x3333;

    // 1. Fast path: pendingLanding == NULL -> returns rawException unchanged.
    assert(scalanative_windows_eh_land(&v1) == &v1);
    assert(g_rootCount == 0U);

    // 2. Rooted HostException landing across Unmanaged host cleanups + moving
    //    GC relocation (`&v1 -> &v2` during RtlUnwindEx, then `&v2 -> &v3`
    //    during `scalanative_externalGC_admit()` inside the personality).
    {
        g_isManaged = false;
        g_rootCount = 0U;
        HostException hostExc = {.rooted = true};
        atomic_init(&hostExc.obj, &v1);
        addRoot(&hostExc);
        assert(g_rootCount == 1U);

        // Initialize ThrowInfo offsets cleanly.
        setOffset(&catchableType.typeDescriptor, &typeDescriptor);
        setOffset(&catchableType.copyFunction, (void *)copyHostException);
        setOffset(&catchableTypes.types[0], &catchableType);
        setOffset(&throwInfo.destructor, (void *)destroyHostException);
        setOffset(&throwInfo.catchableTypes, &catchableTypes);

        // Build a minimal fake x86_64/arm64 RUNTIME_FUNCTION + UnwindInfo.
        static uint8_t unwindBuf[64];
        memset(unwindBuf, 0, sizeof(unwindBuf));
#if defined(__x86_64__)
        UnwindInfo *ui = (UnwindInfo *)unwindBuf;
        ui->version = 1;
        ui->flags = UNW_FLAG_EHANDLER;
        ui->codeCount = 0;
#elif defined(__aarch64__)
        IMAGE_ARM64_RUNTIME_FUNCTION_ENTRY_XDATA *hdr =
            (IMAGE_ARM64_RUNTIME_FUNCTION_ENTRY_XDATA *)unwindBuf;
        hdr->Version = 0;
        hdr->ExceptionDataPresent = 1;
        hdr->EpilogInHeader = 1;
        hdr->EpilogCount = 0;
        hdr->CodeWords = 0;
#endif
        RUNTIME_FUNCTION fn;
        memset(&fn, 0, sizeof(fn));
        fn.BeginAddress = 0x1000;
        fn.UnwindData = (DWORD)((uintptr_t)unwindBuf - (uintptr_t)&__ImageBase);

        uint8_t lsda[32];
        size_t lsdaLen = 0;
        buildFakeLsda(lsda, &lsdaLen);

        EXCEPTION_RECORD rec;
        memset(&rec, 0, sizeof(rec));
        rec.ExceptionCode = CXX_EXCEPTION;
        rec.ExceptionFlags = EXCEPTION_NONCONTINUABLE;
        rec.NumberParameters = CXX_PARAMETERS;
        rec.ExceptionInformation[CXX_VERSION] = CXX_MAGIC;
        rec.ExceptionInformation[CXX_OBJECT] = (ULONG_PTR)&hostExc;
        rec.ExceptionInformation[CXX_THROW_INFO] = (ULONG_PTR)&throwInfo;
        rec.ExceptionInformation[CXX_IMAGE] = (ULONG_PTR)&__ImageBase;

        CONTEXT ctx;
        memset(&ctx, 0, sizeof(ctx));
        DISPATCHER_CONTEXT disp;
        memset(&disp, 0, sizeof(disp));
        disp.ImageBase = (DWORD64)(uintptr_t)&__ImageBase;
        disp.ControlPc = disp.ImageBase + 0x1010;
        disp.FunctionEntry = &fn;
        disp.ContextRecord = &ctx;
        disp.HandlerData = lsda;

        g_relocFrom = &v1;
        g_relocTo = &v2;
        g_admitRelocFrom = &v2;
        g_admitRelocTo = &v3;
        if (setjmp(g_unwindEnv) == 0) {
            scalanative_personality(&rec, NULL, &ctx, &disp);
            assert(0 && "RtlUnwindEx must not return");
        }
        // RtlUnwindEx received stale `&v1`; `landing->obj` is now `&v3`.
        assert(g_unwindRawReturnVal == &v1);
        assert(g_isManaged);
        assert(g_rootCount == 1U);

        Exception landed = scalanative_windows_eh_land(g_unwindRawReturnVal);
        assert(g_isManaged);
        assert(landed == &v3);
        assert(g_rootCount == 0U);
        assert(pendingLanding == NULL);
        // Host exception was already unrooted; destroyHostException is a safe
        // idempotent no-op.
        destroyHostException(&hostExc);
        assert(g_rootCount == 0U);
    }

    // 3. Unrooted EXCEPTION_TARGET_UNWIND (`landing == NULL`) admits cleanly.
    {
        g_isManaged = false;
        g_relocFrom = NULL;
        g_relocTo = NULL;
        EXCEPTION_RECORD rec;
        memset(&rec, 0, sizeof(rec));
        rec.ExceptionCode = CXX_EXCEPTION;
        rec.ExceptionFlags = EXCEPTION_UNWIND | EXCEPTION_TARGET_UNWIND;
        rec.NumberParameters = CXX_PARAMETERS;
        rec.ExceptionInformation[LANDING_EXCEPTION] = 0;
        CONTEXT ctx;
        DISPATCHER_CONTEXT disp;
        assert(scalanative_personality(&rec, NULL, &ctx, &disp) ==
               ExceptionContinueSearch);
        assert(g_isManaged);
        assert(pendingLanding == NULL);
    }

    // 4. `copyHostException` catches concurrent relocation during `addRoot`.
    {
        g_isManaged = false;
        g_rootCount = 0U;
        HostException src = {.rooted = true};
        atomic_init(&src.obj, &v1);
        addRoot(&src);

        g_relocFrom = &v1;
        g_relocTo = &v2;
        g_relocDuringAddRoot = true;
        HostException dst;
        copyHostException(&dst, &src);
        assert(atomic_load_explicit(&dst.obj, memory_order_acquire) == &v2);
        assert(g_rootCount == 2U);
        destroyHostException(&dst);
        destroyHostException(&src);
        assert(g_rootCount == 0U);
    }

    // 5. `terminateHandler` multishot resumer escape AND boundary escape:
    //    must admit BEFORE reading `exception->obj` and unroot stack-resident
    //    `HostException` BEFORE `longjmp` (0 leaked roots across 16 rounds).
    for (int mode = 0; mode < 2; mode++) {
        for (int iter = 0; iter < 16; iter++) {
            g_isManaged = true;
            g_rootCount = 0U;
            g_relocFrom = &v1;
            g_relocTo = &v2;
            if (mode == 0) {
                jmp_buf env;
                volatile Exception caughtSlot = NULL;
                ContinuationExceptionHandler h = {&env,
                                                  (Exception *)&caughtSlot};
                scalanative_continuation_exception_handler_set(h);
                if (SN_CONTINUATION_SETJMP(env) == 0) {
                    scalanative_leave_managed_and_throw(1, &v1);
                }
                assert(g_isManaged);
                assert(caughtSlot == &v2);
                assert(g_rootCount == 0U);
            } else {
                scalanative_continuation_exception_handler_clear();
                g_boundaryActive = true;
                g_boundaryEscapedObj = NULL;
                if (SN_CONTINUATION_SETJMP(g_boundaryEnv) == 0) {
                    scalanative_leave_managed_and_throw(1, &v1);
                }
                assert(g_isManaged);
                assert(g_boundaryEscapedObj == &v2);
                assert(g_rootCount == 0U);
            }
        }
    }

    // 6. `reportUncaughtException` enters Managed BEFORE loading `obj`.
    {
        g_isManaged = false;
        g_rootCount = 0U;
        HostException exc = {.rooted = true};
        atomic_init(&exc.obj, &v1);
        addRoot(&exc);
        g_relocFrom = &v1;
        g_relocTo = &v3;
        g_lastDescribedObj = NULL;
        g_lastDescribedWasManaged = false;
        reportUncaughtException(&exc);
        assert(g_lastDescribedWasManaged);
        assert(g_lastDescribedObj == &v3);
        assert(!g_isManaged);
        destroyHostException(&exc);
        assert(g_rootCount == 0U);
    }

    printf("EH_WINDOWS_ROOT_TEST_PASS "
           "(landingReloc+fastPath+copyRace+resumer16+boundary16+report=OK)\n");
    return 0;
}

#if defined(SCALANATIVE_USING_CPP_EXCEPTIONS)

#include <atomic>
#include <cstdint>
#include <cstdio>
#ifdef _MSC_VER
#include <intrin.h>
#endif
#include <cstdlib>
#include <exception>
#include <memory>
#include <mutex>
#include <utility>
#define SCALANATIVE_EXCEPTIONS_EXPORT
#include "exceptions.h"
#include "externalThreads.h"
#include "string_constants.h"
extern "C" {
// Keep this translation unit independent of the collector's C-only headers.
bool scalanative_externalGC_addRoots(void *low, void *high);
void scalanative_GC_remove_roots(void *low, void *high);
void scalanative_externalGC_admit(void);
char *scalanative_Throwable_describe(void *exception, int withStackTrace);
#if defined(SCALANATIVE_GC_HELIX)
void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp);
#endif
#if !defined(_WIN32)
void __cxa_end_catch(void);
#endif
}

#if defined(_MSC_VER) && !defined(__clang__)
#define SN_EH_NOINLINE __declspec(noinline)
#else
#define SN_EH_NOINLINE __attribute__((noinline))
#endif

#if defined(__aarch64__) && defined(__has_builtin)
#if __has_builtin(__builtin_sponentry)
#define SN_HELIX_CALLER_SP() ((uintptr_t)__builtin_sponentry())
#endif
#endif
#ifndef SN_HELIX_CALLER_SP
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_IX86)
#define SN_HELIX_CALLER_SP()                                                   \
    ((uintptr_t)_AddressOfReturnAddress() + sizeof(void *))
#else
#define SN_HELIX_CALLER_SP() ((uintptr_t)0U)
#endif
#else
#define SN_HELIX_CALLER_SP() ((uintptr_t)__builtin_dwarf_cfa())
#endif
#endif

#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
#include "delimcc_multishot.h"
#endif

// Scala Native compiles Scala's exception in C++-compatible
// manner under the hood. Every exception thrown on the Scala
// side is wrapped into ExceptionWrapper and only
// ExceptionWrapper-based exceptions can be caught by
// Scala code. We currently do not support catching arbitrary
// C++ exceptions.

typedef void *Exception;
typedef void (*OnCatchHandler)(Exception);
extern "C" OnCatchHandler
scalanative_Throwable_onCatchHandler(Exception exception);

#if !defined(_WIN32)
#include "unwind.h"
// Link the whole _Unwind_* API from a static library: a host linked with
// libgcc_s would otherwise mix both unwinders and terminate (#3893).
__attribute__((used)) static void *const scalanative_unwind_api =
    (void *)&_Unwind_GetIPInfo;
#endif

namespace scalanative {
// Layout contract: `Exception obj` MUST remain the first member after
// `std::exception` so pointer index 1 (`((void **)wrapper)[1]`) remains ABI-
// stable. C++ landing pads call `scalanative_cxx_eh_extract(wrapper)` so
// `scalanative_externalGC_admit()` runs BEFORE reading `obj` or destroying the
// wrapper.
class ExceptionWrapper : public std::exception {
  public:
    explicit ExceptionWrapper(Exception _obj) : obj(_obj) {}
    ExceptionWrapper(scalanative_thread_scope_t scope, Exception _obj)
        : obj(_obj), rooted(true) {
        // Register `&obj` (constructed in-place inside
        // `__cxa_allocate_exception` storage) BEFORE `captureMessage()` so any
        // moving GC triggered while formatting the message relocates `obj` in
        // place, and leave Managed only after both root registration and
        // message capture complete.
        addRoot();
        captureMessage();
        scalanative_leave_managed(scope);
    }
    ExceptionWrapper(const ExceptionWrapper &other)
        : std::exception(other), obj(nullptr), rooted(other.rooted),
          message(other.message) {
        syncObjFrom(other);
    }
    ExceptionWrapper(ExceptionWrapper &&other) noexcept
        : std::exception(other), obj(nullptr), rooted(other.rooted),
          message(std::move(other.message)) {
        syncObjFrom(other);
        other.releaseRoot();
        __atomic_store_n(&other.obj, nullptr, __ATOMIC_RELEASE);
    }
    ~ExceptionWrapper() override { releaseRoot(); }

    // The Throwable's toString() once the exception left Scala code (#3595)
    const char *what() const noexcept override {
        return message ? message.get()
                       : "scalanative::ExceptionWrapper (Scala exception)";
    }

    // Must be called in managed state, what() may be called outside of it
    void captureMessage() noexcept {
        try {
            message.reset(scalanative_Throwable_describe(loadObj(), 0), free);
        } catch (...) {
            // Out of memory, what() stays generic
        }
    }

    // Only exceptions leaving Scala code through a guarded entry are rooted
    bool leftManaged() const noexcept { return rooted; }

    Exception loadObj() const noexcept {
        return __atomic_load_n(&obj, __ATOMIC_ACQUIRE);
    }

    void releaseRoot() noexcept {
        if (rooted) {
            rooted = false;
            scalanative_GC_remove_roots(&obj, &obj + 1);
        }
    }

    Exception obj;

  private:
    bool rooted = false;
    std::shared_ptr<const char> message;
    void addRoot() {
        if (rooted && !scalanative_externalGC_addRoots(&obj, &obj + 1)) {
            fprintf(stderr, "Scala Native external thread: exception root "
                            "allocation failure\n");
            std::abort();
        }
    }
    void syncObjFrom(const ExceptionWrapper &other) noexcept {
        if (!rooted) {
            __atomic_store_n(&obj, other.loadObj(), __ATOMIC_RELEASE);
            return;
        }
        // PITFALL: Register `&obj` (initialized to nullptr) as a custom GC root
        // BEFORE copying `other.obj`, then publish with seq_cst and re-read
        // `other.obj` until stable. Reading `other.obj` before `addRoot()`
        // would copy a stale From-Space address if a moving GC relocates
        // `other.obj` while `addRoot()` is executing.
        addRoot();
        for (;;) {
            Exception cur = other.loadObj();
            __atomic_store_n(&obj, cur, __ATOMIC_SEQ_CST);
            if (__atomic_load_n(&other.obj, __ATOMIC_SEQ_CST) == cur) {
                break;
            }
        }
    }
};
} // namespace scalanative

extern "C" {
/*
 * Process-wide std::terminate handler, installed when the runtime is loaded.
 * It handles scalanative::ExceptionWrapper and defers everything else to the
 * previously installed handler.
 *
 * An uncaught Scala exception is reported with its stack trace, like the C
 * unwinder does, instead of the opaque "std::exception" (#3595).
 *
 * With multishot continuations, an exception not caught in a resumed body
 * reaches std::terminate, as the C++ unwinder cannot cross the longjmp
 * boundary of the copied stack. It is then passed on to the resumer, or to
 * the enclosing boundary handler, instead. The handler is reinstalled on each
 * resume in case the host replaced it.
 */
static void scalanative_terminate_handler();
static std::atomic<std::terminate_handler> previous_terminate_handler{nullptr};

static std::mutex terminate_handler_install_lock;

// Idempotent: chains whatever handler is installed when called. The chained
// handler is recorded before ours is published, and corrected if the host
// replaced it meanwhile. Installers are serialized, but host calls to
// std::set_terminate cannot be synchronized with, so a termination racing
// with both may still forward to the handler the host just replaced.
void scalanative_terminate_handler_install(void) {
    std::lock_guard<std::mutex> guard(terminate_handler_install_lock);
    std::terminate_handler current = std::get_terminate();
    if (current == scalanative_terminate_handler)
        return;
    previous_terminate_handler.store(current);
    std::terminate_handler displaced =
        std::set_terminate(scalanative_terminate_handler);
    if (displaced != current && displaced != scalanative_terminate_handler)
        previous_terminate_handler.store(displaced);
}

namespace {
struct TerminateHandlerInstaller {
    TerminateHandlerInstaller() { scalanative_terminate_handler_install(); }
} terminate_handler_installer;
} // namespace

static void report_uncaught_exception(scalanative::ExceptionWrapper &e) {
    // The stack was not unwound, describe it in managed state
    bool enter = e.leftManaged();
    scalanative_thread_scope_t scope =
        enter ? scalanative_enter_managed_automatic() : 0;
    char *trace = scalanative_Throwable_describe(e.loadObj(), 1);
    if (enter)
        scalanative_leave_managed(scope);

    fflush(stdout);
    fprintf(stderr,
            SN_FATAL_ERROR_MSG("Failed to throw exception, not found a valid "
                               "catch handler for exception when unwinding "
                               "execution stack.\n"));
    fprintf(stderr, "%s\n", trace ? trace : e.what());
    fflush(stderr);
    free(trace);
}

static void scalanative_terminate_handler() {
#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
    ContinuationExceptionHandler ceh =
        scalanative_continuation_exception_handler();
    bool hasResumer = ceh.env != NULL && ceh.exception_slot != NULL;
    bool hasBoundary =
        !hasResumer && scalanative_continuation_has_boundary_escape();
    volatile Exception escapedObj = nullptr;
    bool shouldEscape = false;
#endif
    {
        std::exception_ptr eptr = std::current_exception();
        if (eptr != nullptr) {
            try {
                std::rethrow_exception(eptr);
            } catch (scalanative::ExceptionWrapper &e) {
#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
                if (hasResumer || hasBoundary) {
                    // Re-enter Managed BEFORE reading `e.obj` or unrooting `e`
                    // so any moving GC observed during admission relocates
                    // `e.obj` in place first.
                    scalanative_externalGC_admit();
                    escapedObj = e.loadObj();
                    e.releaseRoot();
                    shouldEscape = true;
                } else
#endif
                {
                    report_uncaught_exception(e);
                }
            } catch (...) {
                /* not our exception, fall through */
            }
        }
    }
#if defined(__SCALANATIVE_DELIMCC_MULTISHOT)
    if (shouldEscape) {
#if !defined(_WIN32)
        // `__cxa_throw` entered `__cxa_begin_catch` before calling
        // `std::terminate`. Balance it after `eptr` and the inner `catch` have
        // exited so the primary exception storage is freed and
        // `std::current_exception()` returns `nullptr` after `longjmp`.
        if (std::current_exception() != nullptr) {
            __cxa_end_catch();
        }
#endif
        Exception targetObj = const_cast<Exception>(escapedObj);
        if (hasResumer) {
            jmp_buf *env = ceh.env;
            *ceh.exception_slot = targetObj;
            scalanative_continuation_exception_handler_clear();
#if defined(SCALANATIVE_GC_HELIX)
            scalanative_helix_prune_stack_roots_below((uintptr_t)env);
#endif
            SN_CONTINUATION_LONGJMP(*env, 1);
        }
        if (scalanative_continuation_exception_escape(targetObj))
            __builtin_unreachable();
    }
#endif
    // A chained handler may chain back to us, do not loop
    static thread_local bool chaining = false;
    std::terminate_handler previous = previous_terminate_handler.load();
    if (previous && !chaining) {
        chaining = true;
        previous();
    }
    std::abort();
}

void scalanative_throw(void *obj) { throw scalanative::ExceptionWrapper(obj); }
[[noreturn]] void
scalanative_leave_managed_and_throw(scalanative_thread_scope_t scope,
                                    void *obj) {
    throw scalanative::ExceptionWrapper(scope, obj);
}
// Part of the public API (exceptions.h), exported by its declaration
void *scalanative_current_exception(void) {
    std::exception_ptr eptr = std::current_exception();
    if (eptr == nullptr)
        return nullptr;
    try {
        std::rethrow_exception(eptr);
    } catch (scalanative::ExceptionWrapper &e) {
        return e.loadObj();
    } catch (...) {
    }
    return nullptr;
}
size_t scalanative_Throwable_sizeOfExceptionWrapper() { return 0; }
// PITFALL: C++ landing pads (`OsCompat.genCxxLandingPad` and
// `WindowsCxxCompat.genLandingPad`) run while an exception escaping through C++
// host frames still has the thread in Unmanaged state. Loading `wrapper->obj`
// and destroying `ExceptionWrapper` (`__cxa_end_catch` / `catchret`) before
// `scalanative_externalGC_admit()` would unroot the Throwable while this
// thread's stack/registers are invisible to a moving or concurrent GC.
// Admitting first guarantees any in-flight GC completes and relocates
// `wrapper->obj` in place while rooted, and keeps the returned `Exception` live
// in the Managed landing-pad frame across wrapper destruction.
Exception scalanative_cxx_eh_extract(const void *wrapper) {
    scalanative_externalGC_admit();
    if (!wrapper)
        return nullptr;
    return static_cast<const scalanative::ExceptionWrapper *>(wrapper)
        ->loadObj();
}
SN_EH_NOINLINE void scalanative_Exception_onCatch(Exception self) {
    uintptr_t callerSp = SN_HELIX_CALLER_SP();
    scalanative_externalGC_admit();
#if defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_prune_stack_roots_below(callerSp);
#else
    (void)callerSp;
#endif
    if (self) {
        OnCatchHandler handler = scalanative_Throwable_onCatchHandler(self);
        if (handler)
            handler(self);
    }
}
}
#endif

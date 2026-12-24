#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixTrace.h"

#if defined(__APPLE__) && defined(__has_include)
#if __has_include(<os/signpost.h>)
#include <os/log.h>
#include <os/signpost.h>
#define HELIX_TRACE_HAS_SIGNPOST 1
#endif
#endif

#ifdef __APPLE__
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#ifdef HELIX_TRACE_HAS_SIGNPOST
// Opt-in via GC_HELIX_SIGNPOST=1 (default off: zero libsystem_trace init cost
// and strictly disabled in forked children because libsystem_trace is not
// fork-safe after multithreaded fork() without exec()).
static _Atomic(int) g_helixSignpostEnabled = 0;
static os_log_t g_helixSignpostLog = NULL;
#endif

HELIX_INTERNAL void HelixTrace_Init(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    const char *env = getenv("GC_HELIX_SIGNPOST");
    if (env != NULL && (strcmp(env, "1") == 0 || strcmp(env, "true") == 0 ||
                        strcmp(env, "TRUE") == 0)) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            g_helixSignpostLog =
                os_log_create("org.scala-native.helix-gc",
                              OS_LOG_CATEGORY_POINTS_OF_INTEREST);
            if (g_helixSignpostLog != NULL) {
                atomic_store_explicit(&g_helixSignpostEnabled, 1,
                                      memory_order_release);
            }
        }
    }
#endif
}

HELIX_INTERNAL void HelixTrace_AfterForkChild(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
#endif
}

HELIX_INTERNAL void HelixTrace_StwBegin(int phase, uint64_t sid) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (__builtin_expect(atomic_load_explicit(&g_helixSignpostEnabled,
                                              memory_order_acquire) == 0,
                         1)) {
        return;
    }
    if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0, watchOS 5.0, *)) {
        os_log_t log = g_helixSignpostLog;
        if (__builtin_expect(os_signpost_enabled(log), 0)) {
            os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                       "HelixSTW_TTSP", "phase=%d", phase);
        }
    }
#else
    (void)phase;
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_StwStopped(int phase, uint64_t sid) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (__builtin_expect(atomic_load_explicit(&g_helixSignpostEnabled,
                                              memory_order_acquire) == 0,
                         1)) {
        return;
    }
    if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0, watchOS 5.0, *)) {
        os_log_t log = g_helixSignpostLog;
        if (__builtin_expect(os_signpost_enabled(log), 0)) {
            os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                     "HelixSTW_TTSP");
            os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                       "HelixSTW_Work", "phase=%d", phase);
        }
    }
#else
    (void)phase;
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (__builtin_expect(atomic_load_explicit(&g_helixSignpostEnabled,
                                              memory_order_acquire) == 0,
                         1)) {
        return;
    }
    if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0, watchOS 5.0, *)) {
        os_log_t log = g_helixSignpostLog;
        if (__builtin_expect(os_signpost_enabled(log), 0)) {
            os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                     "HelixSTW_Work");
        }
    }
#else
    (void)sid;
#endif
}
#endif // __APPLE__

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

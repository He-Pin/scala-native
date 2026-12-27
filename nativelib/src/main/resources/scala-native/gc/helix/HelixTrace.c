#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)

#include "HelixTrace.h"
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

#if defined(__APPLE__)
#if defined(__has_include)
#if __has_include(<os/signpost.h>)
#include <os/log.h>
#include <os/signpost.h>
#define HELIX_TRACE_HAS_SIGNPOST 1
#endif
#endif

static _Atomic(uint64_t) g_helixTraceSid = 1ULL;

#ifdef HELIX_TRACE_HAS_SIGNPOST
// Opt-in via GC_HELIX_SIGNPOST=1 (default off: zero libsystem_trace init cost
// and strictly disabled in forked children because libsystem_trace is not
// fork-safe after multithreaded fork() without exec()).
static _Atomic(int) g_helixSignpostEnabled = 0;
static os_log_t g_helixSignpostLog = NULL;
#endif

HELIX_INTERNAL void HelixTrace_Init(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
        0) {
        return;
    }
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

HELIX_INTERNAL void HelixTrace_Shutdown(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
#endif
}

HELIX_INTERNAL void HelixTrace_AfterForkChild(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
#endif
}

HELIX_INTERNAL bool HelixTrace_IsEnabled(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    return atomic_load_explicit(&g_helixSignpostEnabled,
                                memory_order_acquire) != 0;
#else
    return false;
#endif
}

HELIX_INTERNAL uint64_t HelixTrace_NextId(void) {
    uint64_t id =
        atomic_fetch_add_explicit(&g_helixTraceSid, 1ULL, memory_order_relaxed);
    return id == 0ULL ? 1ULL : id;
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

HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (__builtin_expect(atomic_load_explicit(&g_helixSignpostEnabled,
                                              memory_order_acquire) == 0,
                         1)) {
        return;
    }
    if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0, watchOS 5.0, *)) {
        os_log_t log = g_helixSignpostLog;
        if (__builtin_expect(os_signpost_enabled(log), 0)) {
            switch (phase) {
            case HELIX_TRACE_CONC_OLD_MARK:
                os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                           "HelixConc_OldMark");
                break;
            case HELIX_TRACE_CONC_OLD_EVAC:
                os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                           "HelixConc_OldEvac");
                break;
            case HELIX_TRACE_CONC_WEAK_REF:
                os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                           "HelixConc_WeakRef");
                break;
            case HELIX_TRACE_CONC_ASSIST:
                os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                           "HelixConc_Assist");
                break;
            }
        }
    }
#else
    (void)phase;
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_ConcEnd(HelixTraceConcPhase phase,
                                       uint64_t sid) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (__builtin_expect(atomic_load_explicit(&g_helixSignpostEnabled,
                                              memory_order_acquire) == 0,
                         1)) {
        return;
    }
    if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0, watchOS 5.0, *)) {
        os_log_t log = g_helixSignpostLog;
        if (__builtin_expect(os_signpost_enabled(log), 0)) {
            switch (phase) {
            case HELIX_TRACE_CONC_OLD_MARK:
                os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                         "HelixConc_OldMark");
                break;
            case HELIX_TRACE_CONC_OLD_EVAC:
                os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                         "HelixConc_OldEvac");
                break;
            case HELIX_TRACE_CONC_WEAK_REF:
                os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                         "HelixConc_WeakRef");
                break;
            case HELIX_TRACE_CONC_ASSIST:
                os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                         "HelixConc_Assist");
                break;
            }
        }
    }
#else
    (void)phase;
    (void)sid;
#endif
}

#elif defined(__linux__)

#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <unistd.h>

// Zero-allocation Linux ftrace `trace_marker` writer emitting Perfetto /
// Systrace `B|<pid>|<name>` and `E|<pid>` events. Strictly opt-in via
// `GC_HELIX_FTRACE=1` (or `GC_HELIX_FTRACE_PATH=<path>`) so default overhead
// is a single predicted-not-taken atomic load.
#define HELIX_FTRACE_CLOSING_BIT (1U << 30)
static _Atomic(int) g_helixFtraceFd = -1;
static _Atomic(uint32_t) g_helixFtraceWriters = 0U;
static _Atomic(uint32_t) g_helixFtraceLifecycleLock = 0U;
static _Atomic(uint64_t) g_helixTraceSid = 1ULL;

static void helixTraceLockLifecycle(void) {
    uint32_t spins = 0U;
    while (atomic_exchange_explicit(&g_helixFtraceLifecycleLock, 1U,
                                    memory_order_acquire) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            sched_yield();
        }
    }
}

static void helixTraceUnlockLifecycle(void) {
    atomic_store_explicit(&g_helixFtraceLifecycleLock, 0U,
                          memory_order_release);
}

static char *helixTraceCopyStr(char *dst, const char *src) {
    while (*src != '\0') {
        *dst++ = *src++;
    }
    return dst;
}

static char *helixTraceWriteU64(char *dst, uint64_t value) {
    char tmp[24];
    int len = 0;
    do {
        tmp[len++] = (char)('0' + (value % 10ULL));
        value /= 10ULL;
    } while (value != 0ULL);
    while (len > 0) {
        *dst++ = tmp[--len];
    }
    return dst;
}

static void helixTraceWriteFull(int fd, const char *buf, size_t len) {
    size_t off = 0U;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n > 0) {
            off += (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
}

static void helixTraceWriteEvent(char kind, const char *name, int phase,
                                 bool withPhase) {
    if (__builtin_expect(
            atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire) < 0,
            1)) {
        return;
    }
    uint32_t prev = atomic_fetch_add_explicit(&g_helixFtraceWriters, 1U,
                                              memory_order_acq_rel);
    if ((prev & HELIX_FTRACE_CLOSING_BIT) != 0U) {
        atomic_fetch_sub_explicit(&g_helixFtraceWriters, 1U,
                                  memory_order_release);
        return;
    }
    int fd = atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire);
    if (fd < 0) {
        atomic_fetch_sub_explicit(&g_helixFtraceWriters, 1U,
                                  memory_order_release);
        return;
    }
    char buf[128];
    char *p = buf;
    *p++ = kind;
    *p++ = '|';
    pid_t pid = getpid();
    p = helixTraceWriteU64(p, pid > 0 ? (uint64_t)pid : 0ULL);
    if (kind == 'B' && name != NULL) {
        *p++ = '|';
        p = helixTraceCopyStr(p, name);
        if (withPhase) {
            p = helixTraceCopyStr(p, ":p");
            p = helixTraceWriteU64(p, phase >= 0 ? (uint64_t)phase : 0ULL);
        }
    }
    *p++ = '\n';
    helixTraceWriteFull(fd, buf, (size_t)(p - buf));
    atomic_fetch_sub_explicit(&g_helixFtraceWriters, 1U, memory_order_release);
}

static const char *helixTraceConcName(HelixTraceConcPhase phase) {
    switch (phase) {
    case HELIX_TRACE_CONC_OLD_MARK:
        return "HelixConc_OldMark";
    case HELIX_TRACE_CONC_OLD_EVAC:
        return "HelixConc_OldEvac";
    case HELIX_TRACE_CONC_WEAK_REF:
        return "HelixConc_WeakRef";
    case HELIX_TRACE_CONC_ASSIST:
        return "HelixConc_Assist";
    }
    return "HelixConc_Unknown";
}

HELIX_INTERNAL void HelixTrace_Init(void) {
    if (atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire) >= 0) {
        return;
    }
    const char *customPath = getenv("GC_HELIX_FTRACE_PATH");
    int fd = -1;
    if (customPath != NULL && customPath[0] != '\0') {
        fd = open(customPath, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
    } else {
        const char *env = getenv("GC_HELIX_FTRACE");
        if (env != NULL && (strcmp(env, "1") == 0 || strcmp(env, "true") == 0 ||
                            strcmp(env, "TRUE") == 0)) {
            fd = open("/sys/kernel/tracing/trace_marker", O_WRONLY | O_CLOEXEC);
            if (fd < 0) {
                fd = open("/sys/kernel/debug/tracing/trace_marker",
                          O_WRONLY | O_CLOEXEC);
            }
        }
    }
    if (fd >= 0) {
        helixTraceLockLifecycle();
        int expected = -1;
        if (!atomic_compare_exchange_strong_explicit(
                &g_helixFtraceFd, &expected, fd, memory_order_acq_rel,
                memory_order_acquire)) {
            helixTraceUnlockLifecycle();
            close(fd);
            return;
        }
        helixTraceUnlockLifecycle();
    }
}

HELIX_INTERNAL void HelixTrace_Shutdown(void) {
    helixTraceLockLifecycle();
    atomic_fetch_or_explicit(&g_helixFtraceWriters, HELIX_FTRACE_CLOSING_BIT,
                             memory_order_acq_rel);
    int fd =
        atomic_exchange_explicit(&g_helixFtraceFd, -1, memory_order_acq_rel);
    uint32_t spins = 0U;
    while ((atomic_load_explicit(&g_helixFtraceWriters, memory_order_acquire) &
            ~HELIX_FTRACE_CLOSING_BIT) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            sched_yield();
        }
    }
    if (fd >= 0) {
        close(fd);
    }
    atomic_fetch_and_explicit(&g_helixFtraceWriters, ~HELIX_FTRACE_CLOSING_BIT,
                              memory_order_release);
    helixTraceUnlockLifecycle();
}

HELIX_INTERNAL void HelixTrace_AfterForkChild(void) {
    // Only the fork()-calling thread survives in the child process; reset
    // parent lifecycle/writer counts directly without waiting on vanished
    // peers.
    atomic_store_explicit(&g_helixFtraceLifecycleLock, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixFtraceWriters, 0U, memory_order_relaxed);
    int fd =
        atomic_exchange_explicit(&g_helixFtraceFd, -1, memory_order_acq_rel);
    if (fd >= 0) {
        close(fd);
    }
}

HELIX_INTERNAL bool HelixTrace_IsEnabled(void) {
    return atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire) >= 0;
}

HELIX_INTERNAL uint64_t HelixTrace_NextId(void) {
    uint64_t id =
        atomic_fetch_add_explicit(&g_helixTraceSid, 1ULL, memory_order_relaxed);
    return id == 0ULL ? 1ULL : id;
}

HELIX_INTERNAL void HelixTrace_StwBegin(int phase, uint64_t sid) {
    (void)sid;
    helixTraceWriteEvent('B', "HelixSTW_TTSP", phase, true);
}

HELIX_INTERNAL void HelixTrace_StwStopped(int phase, uint64_t sid) {
    (void)sid;
    helixTraceWriteEvent('E', NULL, 0, false);
    helixTraceWriteEvent('B', "HelixSTW_Work", phase, true);
}

HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid) {
    (void)sid;
    helixTraceWriteEvent('E', NULL, 0, false);
}

HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid) {
    (void)sid;
    helixTraceWriteEvent('B', helixTraceConcName(phase), 0, false);
}

HELIX_INTERNAL void HelixTrace_ConcEnd(HelixTraceConcPhase phase,
                                       uint64_t sid) {
    (void)phase;
    (void)sid;
    helixTraceWriteEvent('E', NULL, 0, false);
}

#endif // __APPLE__ / __linux__

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&
       // !defined(SCALANATIVE_GC_HELIX_NO_MMU)

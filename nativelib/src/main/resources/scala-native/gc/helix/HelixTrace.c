#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&                                   \
    (defined(__APPLE__) || defined(__linux__))

#include "HelixTrace.h"
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#if defined(__has_include)
#if __has_include(<os/signpost.h>)
#include <os/log.h>
#include <os/signpost.h>
#define HELIX_TRACE_HAS_SIGNPOST 1
#endif
#endif
#elif defined(__linux__)
#include <fcntl.h>
#include <sys/syscall.h>
#endif

#define HELIX_TRACE_MASK_OS (1U << 0)
#define HELIX_TRACE_MASK_PERFETTO (1U << 1)

#define HELIX_PERFETTO_PAUSE_BIT (1U << 30)
#define HELIX_PERFETTO_DEFAULT_CAP 32768U
#define HELIX_PERFETTO_MIN_CAP 1024U
#define HELIX_PERFETTO_MAX_CAP 262144U

typedef enum HelixPerfettoEventKind {
    HELIX_PERFETTO_EV_COMPLETE = 1,
    HELIX_PERFETTO_EV_COUNTER = 2,
    HELIX_PERFETTO_EV_ALLOC = 3,
} HelixPerfettoEventKind;

typedef enum HelixPerfettoNameId {
    HELIX_PERFETTO_NAME_STW_TTSP = 1,
    HELIX_PERFETTO_NAME_STW_WORK = 2,
    HELIX_PERFETTO_NAME_CONC_OLD_MARK = 3,
    HELIX_PERFETTO_NAME_CONC_OLD_EVAC = 4,
    HELIX_PERFETTO_NAME_CONC_WEAK_REF = 5,
    HELIX_PERFETTO_NAME_CONC_ASSIST = 6,
    HELIX_PERFETTO_NAME_HEAP = 7,
    HELIX_PERFETTO_NAME_ALLOC = 8,
} HelixPerfettoNameId;

typedef struct HelixPerfettoEvent {
    _Atomic(uint8_t) busy;
    uint8_t kind;
    uint8_t nameId;
    uint8_t reserved;
    uint32_t val3;
    _Atomic(uint64_t) seq;
    uint64_t tsNs;
    uint64_t durNs;
    uint64_t tid;
    uint64_t val0;
    uint64_t val1;
    uint64_t val2;
    char label[48];
} HelixPerfettoEvent;

static _Atomic(uint32_t) g_helixTraceActiveMask = 0U;
static _Atomic(uint64_t) g_helixTraceSid = 1ULL;

static _Atomic(uint32_t) g_perfettoLock = 0U;
static _Atomic(uint32_t) g_perfettoWriters = 0U;
static _Atomic(uint64_t) g_perfettoWriteSeq = 0ULL;
static HelixPerfettoEvent *g_perfettoRing = NULL;
static uint32_t g_perfettoCap = 0U;
static uint64_t g_perfettoBaseNs = 0ULL;
static char g_perfettoAutoPath[1024];

static _Thread_local uint64_t g_tlsCachedTid = 0ULL;
static _Thread_local uint64_t g_tlsStwBeginNs = 0ULL;
static _Thread_local uint64_t g_tlsStwStoppedNs = 0ULL;
static _Thread_local int g_tlsStwPhase = 0;
static _Thread_local uint64_t g_tlsConcBeginNs[5];

static bool helixTraceParseBoolEnv(const char *name) {
    const char *env = getenv(name);
    return env != NULL && (strcmp(env, "1") == 0 || strcmp(env, "true") == 0 ||
                           strcmp(env, "TRUE") == 0 || strcmp(env, "yes") == 0);
}

static uint64_t helixTraceMonoNs(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0ULL;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t helixTraceCurrentTid(void) {
    uint64_t tid = g_tlsCachedTid;
    if (__builtin_expect(tid != 0ULL, 1)) {
        return tid;
    }
#if defined(__linux__)
    long ktid = syscall(SYS_gettid);
    tid = ktid > 0 ? (uint64_t)ktid : (uint64_t)(uintptr_t)pthread_self();
#elif defined(__APPLE__)
    uint64_t machTid = 0ULL;
    if (pthread_threadid_np(NULL, &machTid) == 0 && machTid != 0ULL) {
        tid = machTid;
    } else {
        tid = (uint64_t)(uintptr_t)pthread_self();
    }
#else
    tid = (uint64_t)(uintptr_t)pthread_self();
#endif
    g_tlsCachedTid = tid;
    return tid;
}

static void helixPerfettoLockAcquire(void) {
    uint32_t spins = 0U;
    while (atomic_exchange_explicit(&g_perfettoLock, 1U,
                                    memory_order_acquire) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            sched_yield();
        }
    }
}

static void helixPerfettoLockRelease(void) {
    atomic_store_explicit(&g_perfettoLock, 0U, memory_order_release);
}

static uint32_t helixPerfettoParseCapEnv(void) {
    const char *env = getenv("GC_HELIX_PERFETTO_CAP");
    if (env == NULL || env[0] == '\0') {
        return HELIX_PERFETTO_DEFAULT_CAP;
    }
    char *end = NULL;
    unsigned long raw = strtoul(env, &end, 10);
    if (end == env || raw == 0UL) {
        return HELIX_PERFETTO_DEFAULT_CAP;
    }
    if (raw < HELIX_PERFETTO_MIN_CAP) {
        raw = HELIX_PERFETTO_MIN_CAP;
    } else if (raw > HELIX_PERFETTO_MAX_CAP) {
        raw = HELIX_PERFETTO_MAX_CAP;
    }
    uint32_t cap = HELIX_PERFETTO_MIN_CAP;
    while (cap < (uint32_t)raw && cap < HELIX_PERFETTO_MAX_CAP) {
        cap <<= 1U;
    }
    return cap;
}

static const char *helixPerfettoEventName(uint8_t nameId) {
    switch ((HelixPerfettoNameId)nameId) {
    case HELIX_PERFETTO_NAME_STW_TTSP:
        return "HelixSTW_TTSP";
    case HELIX_PERFETTO_NAME_STW_WORK:
        return "HelixSTW_Work";
    case HELIX_PERFETTO_NAME_CONC_OLD_MARK:
        return "HelixConc_OldMark";
    case HELIX_PERFETTO_NAME_CONC_OLD_EVAC:
        return "HelixConc_OldEvac";
    case HELIX_PERFETTO_NAME_CONC_WEAK_REF:
        return "HelixConc_WeakRef";
    case HELIX_PERFETTO_NAME_CONC_ASSIST:
        return "HelixConc_Assist";
    case HELIX_PERFETTO_NAME_HEAP:
        return "HelixHeap";
    case HELIX_PERFETTO_NAME_ALLOC:
        return "AllocSample";
    }
    return "HelixEvent";
}

static const char *helixPerfettoEventCat(uint8_t nameId) {
    switch ((HelixPerfettoNameId)nameId) {
    case HELIX_PERFETTO_NAME_STW_TTSP:
    case HELIX_PERFETTO_NAME_STW_WORK:
        return "gc,stw";
    case HELIX_PERFETTO_NAME_CONC_OLD_MARK:
    case HELIX_PERFETTO_NAME_CONC_OLD_EVAC:
    case HELIX_PERFETTO_NAME_CONC_WEAK_REF:
    case HELIX_PERFETTO_NAME_CONC_ASSIST:
        return "gc,conc";
    case HELIX_PERFETTO_NAME_HEAP:
        return "gc,heap";
    case HELIX_PERFETTO_NAME_ALLOC:
        return "gc,alloc";
    }
    return "gc";
}

static uint8_t helixPerfettoConcNameId(HelixTraceConcPhase phase) {
    switch (phase) {
    case HELIX_TRACE_CONC_OLD_MARK:
        return (uint8_t)HELIX_PERFETTO_NAME_CONC_OLD_MARK;
    case HELIX_TRACE_CONC_OLD_EVAC:
        return (uint8_t)HELIX_PERFETTO_NAME_CONC_OLD_EVAC;
    case HELIX_TRACE_CONC_WEAK_REF:
        return (uint8_t)HELIX_PERFETTO_NAME_CONC_WEAK_REF;
    case HELIX_TRACE_CONC_ASSIST:
        return (uint8_t)HELIX_PERFETTO_NAME_CONC_ASSIST;
    }
    return (uint8_t)HELIX_PERFETTO_NAME_CONC_OLD_MARK;
}

// Zero-allocation lock-free ring push (safe inside STW_COORDINATOR_ROOTS).
static void helixPerfettoPushEvent(uint8_t kind, uint8_t nameId, uint64_t tsNs,
                                   uint64_t durNs, uint64_t val0, uint64_t val1,
                                   uint64_t val2, uint32_t val3,
                                   const char *label) {
    if (__builtin_expect((atomic_load_explicit(&g_helixTraceActiveMask,
                                               memory_order_acquire) &
                          HELIX_TRACE_MASK_PERFETTO) == 0U,
                         1)) {
        return;
    }
    uint32_t prev =
        atomic_fetch_add_explicit(&g_perfettoWriters, 1U, memory_order_acq_rel);
    if ((prev & HELIX_PERFETTO_PAUSE_BIT) != 0U) {
        atomic_fetch_sub_explicit(&g_perfettoWriters, 1U, memory_order_release);
        return;
    }
    HelixPerfettoEvent *ring = g_perfettoRing;
    uint32_t cap = g_perfettoCap;
    if (ring == NULL || cap == 0U ||
        (atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire) &
         HELIX_TRACE_MASK_PERFETTO) == 0U) {
        atomic_fetch_sub_explicit(&g_perfettoWriters, 1U, memory_order_release);
        return;
    }
    uint64_t tid = helixTraceCurrentTid();
    uint64_t ticket = atomic_fetch_add_explicit(&g_perfettoWriteSeq, 1ULL,
                                                memory_order_relaxed);
    HelixPerfettoEvent *ev = &ring[(uint32_t)ticket & (cap - 1U)];
    uint8_t expectedBusy = 0U;
    if (atomic_compare_exchange_strong_explicit(&ev->busy, &expectedBusy, 1U,
                                                memory_order_acquire,
                                                memory_order_relaxed)) {
        atomic_store_explicit(&ev->seq, 0ULL, memory_order_relaxed);
        ev->kind = kind;
        ev->nameId = nameId;
        ev->reserved = 0U;
        ev->val3 = val3;
        ev->tsNs = tsNs;
        ev->durNs = durNs;
        ev->tid = tid;
        ev->val0 = val0;
        ev->val1 = val1;
        ev->val2 = val2;
        if (label != NULL) {
            size_t i = 0U;
            while (i + 1U < sizeof(ev->label) && label[i] != '\0') {
                ev->label[i] = label[i];
                i++;
            }
            ev->label[i] = '\0';
        } else {
            ev->label[0] = '\0';
        }
        atomic_store_explicit(&ev->seq, ticket + 1ULL, memory_order_release);
        atomic_store_explicit(&ev->busy, 0U, memory_order_release);
    }
    atomic_fetch_sub_explicit(&g_perfettoWriters, 1U, memory_order_release);
}

static void helixPerfettoWriteJsonEscaped(FILE *fp, const char *s) {
    if (s == NULL) {
        return;
    }
    for (const unsigned char *p = (const unsigned char *)s; *p != 0U; p++) {
        unsigned char c = *p;
        if (c == '"' || c == '\\') {
            fputc('\\', fp);
            fputc((int)c, fp);
        } else if (c >= 0x20U && c < 0x7FU) {
            fputc((int)c, fp);
        } else {
            fprintf(fp, "\\u%04x", (unsigned int)c);
        }
    }
}

static bool helixPerfettoDumpLocked(const char *path) {
    if (path == NULL || path[0] == '\0' || g_perfettoRing == NULL ||
        g_perfettoCap == 0U) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    atomic_fetch_or_explicit(&g_perfettoWriters, HELIX_PERFETTO_PAUSE_BIT,
                             memory_order_acq_rel);
    uint32_t spins = 0U;
    while ((atomic_load_explicit(&g_perfettoWriters, memory_order_acquire) &
            ~HELIX_PERFETTO_PAUSE_BIT) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            sched_yield();
        }
    }

    pid_t pidRaw = getpid();
    unsigned long long pid = pidRaw > 0 ? (unsigned long long)pidRaw : 1ULL;
    uint64_t baseNs = g_perfettoBaseNs;
    fprintf(fp,
            "{\"displayTimeUnit\":\"ms\",\"traceEvents\":[\n"
            "{\"name\":\"process_name\",\"ph\":\"M\",\"pid\":%llu,\"tid\":0,"
            "\"args\":{\"name\":\"scala-native (helix-gc)\"}}",
            pid);

    uint64_t total =
        atomic_load_explicit(&g_perfettoWriteSeq, memory_order_acquire);
    uint64_t startTicket = total > (uint64_t)g_perfettoCap
                               ? (total - (uint64_t)g_perfettoCap)
                               : 0ULL;
    for (uint64_t t = startTicket; t < total; t++) {
        const HelixPerfettoEvent *ev =
            &g_perfettoRing[(uint32_t)t & (g_perfettoCap - 1U)];
        uint64_t seq = atomic_load_explicit(&ev->seq, memory_order_acquire);
        if (seq != t + 1ULL) {
            continue;
        }
        uint64_t relNs = ev->tsNs >= baseNs ? (ev->tsNs - baseNs) : 0ULL;
        unsigned long long tsUsWhole = (unsigned long long)(relNs / 1000ULL);
        unsigned long long tsUsFrac = (unsigned long long)(relNs % 1000ULL);
        const char *name = helixPerfettoEventName(ev->nameId);
        const char *cat = helixPerfettoEventCat(ev->nameId);
        unsigned long long tid = (unsigned long long)ev->tid;

        if (ev->kind == (uint8_t)HELIX_PERFETTO_EV_COMPLETE) {
            unsigned long long durUsWhole =
                (unsigned long long)(ev->durNs / 1000ULL);
            unsigned long long durUsFrac =
                (unsigned long long)(ev->durNs % 1000ULL);
            if (ev->nameId == (uint8_t)HELIX_PERFETTO_NAME_STW_TTSP ||
                ev->nameId == (uint8_t)HELIX_PERFETTO_NAME_STW_WORK) {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"X\","
                        "\"ts\":%llu.%03llu,\"dur\":%llu.%03llu,"
                        "\"pid\":%llu,\"tid\":%llu,\"args\":{\"phase\":%llu}}",
                        name, cat, tsUsWhole, tsUsFrac, durUsWhole, durUsFrac,
                        pid, tid, (unsigned long long)ev->val0);
            } else {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"X\","
                        "\"ts\":%llu.%03llu,\"dur\":%llu.%03llu,"
                        "\"pid\":%llu,\"tid\":%llu}",
                        name, cat, tsUsWhole, tsUsFrac, durUsWhole, durUsFrac,
                        pid, tid);
            }
        } else if (ev->kind == (uint8_t)HELIX_PERFETTO_EV_COUNTER) {
            fprintf(fp,
                    ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"C\","
                    "\"ts\":%llu.%03llu,\"pid\":%llu,\"tid\":%llu,"
                    "\"args\":{\"usedBytes\":%llu,\"freeBytes\":%llu,"
                    "\"committedBytes\":%llu,\"pinnedRegions\":%u}}",
                    name, cat, tsUsWhole, tsUsFrac, pid, tid,
                    (unsigned long long)ev->val0, (unsigned long long)ev->val1,
                    (unsigned long long)ev->val2, (unsigned int)ev->val3);
        } else if (ev->kind == (uint8_t)HELIX_PERFETTO_EV_ALLOC) {
            fprintf(fp,
                    ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"i\","
                    "\"s\":\"t\",\"ts\":%llu.%03llu,\"pid\":%llu,\"tid\":%llu,"
                    "\"args\":{\"class\":\"",
                    name, cat, tsUsWhole, tsUsFrac, pid, tid);
            helixPerfettoWriteJsonEscaped(
                fp, ev->label[0] != '\0' ? ev->label : "<unknown>");
            fprintf(fp, "\",\"objBytes\":%llu,\"sampledBytes\":%llu}}",
                    (unsigned long long)ev->val0, (unsigned long long)ev->val1);
        }
    }
    fprintf(fp, "\n]}\n");

    atomic_fetch_and_explicit(&g_perfettoWriters, ~HELIX_PERFETTO_PAUSE_BIT,
                              memory_order_release);

    bool ok = (fflush(fp) == 0) && (ferror(fp) == 0);
    if (fclose(fp) != 0) {
        ok = false;
    }
    if (!ok) {
        (void)unlink(path);
    }
    return ok;
}

static bool helixPerfettoEnableLocked(bool enabled) {
    if (enabled) {
        if (g_perfettoRing == NULL) {
            uint32_t cap = helixPerfettoParseCapEnv();
            HelixPerfettoEvent *ring =
                (HelixPerfettoEvent *)calloc(cap, sizeof(HelixPerfettoEvent));
            if (ring == NULL) {
                return false;
            }
            g_perfettoRing = ring;
            g_perfettoCap = cap;
            g_perfettoBaseNs = helixTraceMonoNs();
            atomic_store_explicit(&g_perfettoWriteSeq, 0ULL,
                                  memory_order_release);
        }
        atomic_fetch_or_explicit(&g_helixTraceActiveMask,
                                 HELIX_TRACE_MASK_PERFETTO,
                                 memory_order_acq_rel);
        return true;
    }
    atomic_fetch_and_explicit(&g_helixTraceActiveMask,
                              ~HELIX_TRACE_MASK_PERFETTO, memory_order_acq_rel);
    return true;
}

HELIX_INTERNAL bool HelixTrace_SetPerfettoEnabled(bool enabled) {
    helixPerfettoLockAcquire();
    bool ok = helixPerfettoEnableLocked(enabled);
    helixPerfettoLockRelease();
    return ok;
}

HELIX_INTERNAL bool HelixTrace_IsPerfettoEnabled(void) {
    return (atomic_load_explicit(&g_helixTraceActiveMask,
                                 memory_order_acquire) &
            HELIX_TRACE_MASK_PERFETTO) != 0U;
}

HELIX_INTERNAL bool HelixTrace_DumpPerfetto(const char *path) {
    if (path == NULL || path[0] == '\0') {
        return false;
    }
    helixPerfettoLockAcquire();
    bool ok = helixPerfettoDumpLocked(path);
    helixPerfettoLockRelease();
    return ok;
}

static void helixPerfettoInitFromEnv(void) {
    const char *autoPath = getenv("GC_HELIX_PERFETTO_PATH");
    bool hasPath = (autoPath != NULL && autoPath[0] != '\0');
    bool want = hasPath || helixTraceParseBoolEnv("GC_HELIX_PERFETTO");
    if (!want) {
        return;
    }
    helixPerfettoLockAcquire();
    if (hasPath) {
        size_t len = strlen(autoPath);
        if (len < sizeof(g_perfettoAutoPath)) {
            memcpy(g_perfettoAutoPath, autoPath, len + 1U);
        }
    }
    (void)helixPerfettoEnableLocked(true);
    helixPerfettoLockRelease();
}

static void helixPerfettoShutdown(void) {
    helixPerfettoLockAcquire();
    if (g_perfettoAutoPath[0] != '\0' && g_perfettoRing != NULL) {
        (void)helixPerfettoDumpLocked(g_perfettoAutoPath);
        g_perfettoAutoPath[0] = '\0';
    }
    atomic_fetch_and_explicit(&g_helixTraceActiveMask,
                              ~HELIX_TRACE_MASK_PERFETTO, memory_order_acq_rel);
    atomic_fetch_or_explicit(&g_perfettoWriters, HELIX_PERFETTO_PAUSE_BIT,
                             memory_order_acq_rel);
    uint32_t spins = 0U;
    while ((atomic_load_explicit(&g_perfettoWriters, memory_order_acquire) &
            ~HELIX_PERFETTO_PAUSE_BIT) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            sched_yield();
        }
    }
    HelixPerfettoEvent *ring = g_perfettoRing;
    g_perfettoRing = NULL;
    g_perfettoCap = 0U;
    atomic_store_explicit(&g_perfettoWriteSeq, 0ULL, memory_order_relaxed);
    atomic_fetch_and_explicit(&g_perfettoWriters, ~HELIX_PERFETTO_PAUSE_BIT,
                              memory_order_release);
    helixPerfettoLockRelease();
    free(ring);
}

static void helixPerfettoAfterForkChild(void) {
    atomic_store_explicit(&g_perfettoLock, 0U, memory_order_relaxed);
    atomic_store_explicit(&g_perfettoWriters, 0U, memory_order_relaxed);
    g_tlsCachedTid = 0ULL;
    g_perfettoAutoPath[0] = '\0';
    atomic_fetch_and_explicit(&g_helixTraceActiveMask,
                              ~HELIX_TRACE_MASK_PERFETTO, memory_order_release);
}

HELIX_INTERNAL bool HelixTrace_IsEnabled(void) {
    return atomic_load_explicit(&g_helixTraceActiveMask,
                                memory_order_acquire) != 0U;
}

HELIX_INTERNAL uint64_t HelixTrace_NextId(void) {
    uint64_t id =
        atomic_fetch_add_explicit(&g_helixTraceSid, 1ULL, memory_order_relaxed);
    return id == 0ULL ? 1ULL : id;
}

HELIX_INTERNAL void HelixTrace_RecordHeapCounters(uint64_t usedBytes,
                                                  uint64_t freeBytes,
                                                  uint64_t committedBytes,
                                                  uint64_t pinnedRegions) {
    if (__builtin_expect((atomic_load_explicit(&g_helixTraceActiveMask,
                                               memory_order_acquire) &
                          HELIX_TRACE_MASK_PERFETTO) == 0U,
                         1)) {
        return;
    }
    helixPerfettoPushEvent(
        (uint8_t)HELIX_PERFETTO_EV_COUNTER, (uint8_t)HELIX_PERFETTO_NAME_HEAP,
        helixTraceMonoNs(), 0ULL, usedBytes, freeBytes, committedBytes,
        pinnedRegions > (uint64_t)UINT32_MAX ? UINT32_MAX
                                             : (uint32_t)pinnedRegions,
        NULL);
}

HELIX_INTERNAL void HelixTrace_RecordAllocSample(const char *className,
                                                 size_t objBytes,
                                                 uint64_t weightBytes) {
    if (__builtin_expect((atomic_load_explicit(&g_helixTraceActiveMask,
                                               memory_order_acquire) &
                          HELIX_TRACE_MASK_PERFETTO) == 0U,
                         1)) {
        return;
    }
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_ALLOC,
                           (uint8_t)HELIX_PERFETTO_NAME_ALLOC,
                           helixTraceMonoNs(), 0ULL, (uint64_t)objBytes,
                           weightBytes, 0ULL, 0U, className);
}

#if defined(__APPLE__)

#ifdef HELIX_TRACE_HAS_SIGNPOST
// Opt-in via GC_HELIX_SIGNPOST=1 (default off: zero libsystem_trace init cost
// and strictly disabled in forked children because libsystem_trace is not
// fork-safe after multithreaded fork() without exec()).
static _Atomic(int) g_helixSignpostEnabled = 0;
static os_log_t g_helixSignpostLog = NULL;
#endif

HELIX_INTERNAL void HelixTrace_Init(void) {
    helixPerfettoInitFromEnv();
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
        0) {
        return;
    }
    if (helixTraceParseBoolEnv("GC_HELIX_SIGNPOST")) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            g_helixSignpostLog =
                os_log_create("org.scala-native.helix-gc",
                              OS_LOG_CATEGORY_POINTS_OF_INTEREST);
            if (g_helixSignpostLog != NULL) {
                atomic_store_explicit(&g_helixSignpostEnabled, 1,
                                      memory_order_release);
                atomic_fetch_or_explicit(&g_helixTraceActiveMask,
                                         HELIX_TRACE_MASK_OS,
                                         memory_order_acq_rel);
            }
        }
    }
#endif
}

HELIX_INTERNAL void HelixTrace_Shutdown(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
    atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                              memory_order_acq_rel);
#endif
    helixPerfettoShutdown();
}

HELIX_INTERNAL void HelixTrace_AfterForkChild(void) {
    helixPerfettoAfterForkChild();
#ifdef HELIX_TRACE_HAS_SIGNPOST
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
    atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                              memory_order_release);
#endif
}

HELIX_INTERNAL void HelixTrace_StwBegin(int phase, uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        g_tlsStwBeginNs = helixTraceMonoNs();
        g_tlsStwPhase = phase;
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log = g_helixSignpostLog;
            if (__builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                           "HelixSTW_TTSP", "phase=%d", phase);
            }
        }
    }
#else
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_StwStopped(int phase, uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        uint64_t nowNs = helixTraceMonoNs();
        uint64_t startNs = g_tlsStwBeginNs != 0ULL ? g_tlsStwBeginNs : nowNs;
        uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
        g_tlsStwStoppedNs = nowNs;
        g_tlsStwPhase = phase;
        helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                               (uint8_t)HELIX_PERFETTO_NAME_STW_TTSP, startNs,
                               durNs, phase >= 0 ? (uint64_t)phase : 0ULL, 0ULL,
                               0ULL, 0U, NULL);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log = g_helixSignpostLog;
            if (__builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                         "HelixSTW_TTSP");
                os_signpost_interval_begin(log, (os_signpost_id_t)sid,
                                           "HelixSTW_Work", "phase=%d", phase);
            }
        }
    }
#else
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        uint64_t nowNs = helixTraceMonoNs();
        uint64_t startNs =
            g_tlsStwStoppedNs != 0ULL ? g_tlsStwStoppedNs : nowNs;
        uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
        helixPerfettoPushEvent(
            (uint8_t)HELIX_PERFETTO_EV_COMPLETE,
            (uint8_t)HELIX_PERFETTO_NAME_STW_WORK, startNs, durNs,
            g_tlsStwPhase >= 0 ? (uint64_t)g_tlsStwPhase : 0ULL, 0ULL, 0ULL, 0U,
            NULL);
        g_tlsStwBeginNs = 0ULL;
        g_tlsStwStoppedNs = 0ULL;
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log = g_helixSignpostLog;
            if (__builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_interval_end(log, (os_signpost_id_t)sid,
                                         "HelixSTW_Work");
            }
        }
    }
#else
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U && (int)phase >= 1 &&
        (int)phase <= 4) {
        g_tlsConcBeginNs[(int)phase] = helixTraceMonoNs();
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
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
    }
#else
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_ConcEnd(HelixTraceConcPhase phase,
                                       uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U && (int)phase >= 1 &&
        (int)phase <= 4) {
        uint64_t nowNs = helixTraceMonoNs();
        uint64_t startNs = g_tlsConcBeginNs[(int)phase];
        if (startNs == 0ULL) {
            startNs = nowNs;
        }
        uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
        g_tlsConcBeginNs[(int)phase] = 0ULL;
        helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                               helixPerfettoConcNameId(phase), startNs, durNs,
                               0ULL, 0ULL, 0ULL, 0U, NULL);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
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
    }
#else
    (void)sid;
#endif
}

#elif defined(__linux__)

// Zero-allocation Linux ftrace `trace_marker` writer emitting Perfetto /
// Systrace `B|<pid>|<name>` and `E|<pid>` events. Strictly opt-in via
// `GC_HELIX_FTRACE=1` (or `GC_HELIX_FTRACE_PATH=<path>`) so default overhead
// is a single predicted-not-taken atomic load.
#define HELIX_FTRACE_CLOSING_BIT (1U << 30)
static _Atomic(int) g_helixFtraceFd = -1;
static _Atomic(uint32_t) g_helixFtraceWriters = 0U;
static _Atomic(uint32_t) g_helixFtraceLifecycleLock = 0U;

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
    helixPerfettoInitFromEnv();
    if (atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire) >= 0) {
        return;
    }
    const char *customPath = getenv("GC_HELIX_FTRACE_PATH");
    int fd = -1;
    if (customPath != NULL && customPath[0] != '\0') {
        fd = open(customPath, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
    } else if (helixTraceParseBoolEnv("GC_HELIX_FTRACE")) {
        fd = open("/sys/kernel/tracing/trace_marker", O_WRONLY | O_CLOEXEC);
        if (fd < 0) {
            fd = open("/sys/kernel/debug/tracing/trace_marker",
                      O_WRONLY | O_CLOEXEC);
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
        atomic_fetch_or_explicit(&g_helixTraceActiveMask, HELIX_TRACE_MASK_OS,
                                 memory_order_acq_rel);
        helixTraceUnlockLifecycle();
    }
}

HELIX_INTERNAL void HelixTrace_Shutdown(void) {
    helixTraceLockLifecycle();
    atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                              memory_order_acq_rel);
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

    helixPerfettoShutdown();
}

HELIX_INTERNAL void HelixTrace_AfterForkChild(void) {
    // Only the fork()-calling thread survives in the child process; reset
    // parent lifecycle/writer counts directly without waiting on vanished
    // peers.
    helixPerfettoAfterForkChild();
    atomic_store_explicit(&g_helixFtraceLifecycleLock, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixFtraceWriters, 0U, memory_order_relaxed);
    atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                              memory_order_release);
    int fd =
        atomic_exchange_explicit(&g_helixFtraceFd, -1, memory_order_acq_rel);
    if (fd >= 0) {
        close(fd);
    }
}

HELIX_INTERNAL void HelixTrace_StwBegin(int phase, uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        g_tlsStwBeginNs = helixTraceMonoNs();
        g_tlsStwPhase = phase;
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('B', "HelixSTW_TTSP", phase, true);
    }
}

HELIX_INTERNAL void HelixTrace_StwStopped(int phase, uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        uint64_t nowNs = helixTraceMonoNs();
        uint64_t startNs = g_tlsStwBeginNs != 0ULL ? g_tlsStwBeginNs : nowNs;
        uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
        g_tlsStwStoppedNs = nowNs;
        g_tlsStwPhase = phase;
        helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                               (uint8_t)HELIX_PERFETTO_NAME_STW_TTSP, startNs,
                               durNs, phase >= 0 ? (uint64_t)phase : 0ULL, 0ULL,
                               0ULL, 0U, NULL);
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('E', NULL, 0, false);
        helixTraceWriteEvent('B', "HelixSTW_Work", phase, true);
    }
}

HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        uint64_t nowNs = helixTraceMonoNs();
        uint64_t startNs =
            g_tlsStwStoppedNs != 0ULL ? g_tlsStwStoppedNs : nowNs;
        uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
        helixPerfettoPushEvent(
            (uint8_t)HELIX_PERFETTO_EV_COMPLETE,
            (uint8_t)HELIX_PERFETTO_NAME_STW_WORK, startNs, durNs,
            g_tlsStwPhase >= 0 ? (uint64_t)g_tlsStwPhase : 0ULL, 0ULL, 0ULL, 0U,
            NULL);
        g_tlsStwBeginNs = 0ULL;
        g_tlsStwStoppedNs = 0ULL;
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('E', NULL, 0, false);
    }
}

HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U && (int)phase >= 1 &&
        (int)phase <= 4) {
        g_tlsConcBeginNs[(int)phase] = helixTraceMonoNs();
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('B', helixTraceConcName(phase), 0, false);
    }
}

HELIX_INTERNAL void HelixTrace_ConcEnd(HelixTraceConcPhase phase,
                                       uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U && (int)phase >= 1 &&
        (int)phase <= 4) {
        uint64_t nowNs = helixTraceMonoNs();
        uint64_t startNs = g_tlsConcBeginNs[(int)phase];
        if (startNs == 0ULL) {
            startNs = nowNs;
        }
        uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
        g_tlsConcBeginNs[(int)phase] = 0ULL;
        helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                               helixPerfettoConcNameId(phase), startNs, durNs,
                               0ULL, 0ULL, 0ULL, 0U, NULL);
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('E', NULL, 0, false);
    }
}

#endif // __APPLE__ / __linux__

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&
       // !defined(SCALANATIVE_GC_HELIX_NO_MMU)

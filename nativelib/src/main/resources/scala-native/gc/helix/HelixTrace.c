#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&  \
    (defined(__APPLE__) || defined(__linux__))

#include "HelixTrace.h"
#include "HelixFootprint.h"
#include <errno.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

#if (UINTPTR_MAX == UINT64_MAX)
#define HELIX_TRACE_HAS_PERFETTO 1
#include <pthread.h>
#include <stdio.h>
#include <time.h>
#include <unistd.h>
#endif

#if defined(__APPLE__)
#include <TargetConditionals.h>
#if defined(__has_include)
#if __has_include(<os/signpost.h>)
#include <os/log.h>
#include <os/signpost.h>
#define HELIX_TRACE_HAS_SIGNPOST 1
#endif
#endif
#elif defined(__linux__)
#include <fcntl.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

#define HELIX_TRACE_MASK_OS (1U << 0)
#define HELIX_TRACE_MASK_PERFETTO (1U << 1)
#define HELIX_TRACE_DEFAULT_STRAGGLER_US 500ULL

static _Atomic(uint32_t) g_helixTraceActiveMask = 0U;
static _Atomic(int) g_helixTraceForkDisabled = 0;
static _Atomic(uint64_t) g_helixTraceSid = 1ULL;
static _Atomic(uint64_t) g_helixTraceStragglerNs =
    HELIX_TRACE_DEFAULT_STRAGGLER_US * 1000ULL;

#if defined(HELIX_TRACE_HAS_PERFETTO) || defined(__linux__)
static bool helixTraceParseBoolEnv(const char *name) {
    const char *env = getenv(name);
    return env != NULL && (strcmp(env, "1") == 0 || strcmp(env, "true") == 0 ||
                           strcmp(env, "TRUE") == 0 || strcmp(env, "yes") == 0);
}
#endif

static uint64_t helixTraceParseStragglerNs(void) {
    const char *env = getenv("GC_HELIX_TRACE_STRAGGLER_US");
    if (env == NULL || env[0] < '0' || env[0] > '9') {
        return HELIX_TRACE_DEFAULT_STRAGGLER_US * 1000ULL;
    }
    char *end = NULL;
    unsigned long long us = strtoull(env, &end, 10);
    if (end == env || (end != NULL && *end != '\0')) {
        return HELIX_TRACE_DEFAULT_STRAGGLER_US * 1000ULL;
    }
    if (us == 0ULL) {
        return 0ULL;
    }
    if ((uint64_t)us > (UINT64_MAX / 1000ULL)) {
        return UINT64_MAX;
    }
    return (uint64_t)us * 1000ULL;
}

static inline const char *helixTraceSafePhase(const char *phaseName) {
    return (phaseName != NULL && phaseName[0] != '\0') ? phaseName : "stw";
}

HELIX_INTERNAL bool HelixTrace_IsEnabled(void) {
    return atomic_load_explicit(&g_helixTraceActiveMask,
                                memory_order_acquire) != 0U;
}

HELIX_INTERNAL uint64_t HelixTrace_NextId(void) {
    uint64_t id =
        atomic_fetch_add_explicit(&g_helixTraceSid, 1ULL, memory_order_relaxed);
    if (id == 0ULL || id == UINT64_MAX) {
        return 1ULL;
    }
    return id;
}

HELIX_INTERNAL uint64_t HelixTrace_StragglerThresholdNs(void) {
    return atomic_load_explicit(&g_helixTraceStragglerNs, memory_order_relaxed);
}

// =============================================================================
// Lock-Free Perfetto / Chrome Trace Event JSON Ring (64-bit MMU)
// =============================================================================
#ifdef HELIX_TRACE_HAS_PERFETTO

#define HELIX_PERFETTO_PAUSE_BIT (1U << 30)
#define HELIX_PERFETTO_DEFAULT_CAP 32768U
#define HELIX_PERFETTO_MIN_CAP 1024U
#define HELIX_PERFETTO_MAX_CAP 262144U

typedef enum HelixPerfettoEventKind {
    HELIX_PERFETTO_EV_COMPLETE = 1,
    HELIX_PERFETTO_EV_COUNTER = 2,
    HELIX_PERFETTO_EV_ALLOC = 3,
    HELIX_PERFETTO_EV_STRAGGLER = 4,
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
    HELIX_PERFETTO_NAME_STW_STRAGGLER = 9,
    HELIX_PERFETTO_NAME_NATIVE_MEMORY = 10,
    HELIX_PERFETTO_NAME_ALLOC_STALL = 11,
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

#define HELIX_PERFETTO_TID_NAME_CAP 128U

typedef struct HelixPerfettoTidNameSlot {
    _Atomic(uint8_t) state; // 0 = empty, 1 = writing, 2 = published
    uint64_t tid;
    char name[32];
} HelixPerfettoTidNameSlot;

static _Atomic(uint32_t) g_perfettoLock = 0U;
static _Atomic(uint32_t) g_perfettoWriters = 0U;
static _Atomic(uint64_t) g_perfettoWriteSeq = 0ULL;
static _Atomic(HelixPerfettoEvent *) g_perfettoRing = NULL;
static _Atomic(uint32_t) g_perfettoCap = 0U;
static uint64_t g_perfettoBaseNs = 0ULL;
static _Atomic(bool) g_perfettoHasAutoPath = false;
static char g_perfettoAutoPath[1024];
static HelixPerfettoTidNameSlot g_perfettoTidNames[HELIX_PERFETTO_TID_NAME_CAP];

static _Thread_local uint64_t g_tlsCachedTid = 0ULL;
static _Thread_local uint64_t g_tlsStwBeginNs = 0ULL;
static _Thread_local uint64_t g_tlsStwStoppedNs = 0ULL;
static _Thread_local uint64_t g_tlsConcBeginNs[5];

static uint64_t helixTraceMonoNs(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0ULL;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void helixPerfettoCacheCurrentThreadName(uint64_t tid) {
    if (tid == 0ULL) {
        return;
    }
    char comm[32];
    comm[0] = '\0';
#if defined(__linux__)
    if (prctl(PR_GET_NAME, comm, 0, 0, 0) == 0) {
        comm[15] = '\0';
    } else {
        comm[0] = '\0';
    }
#elif defined(__APPLE__)
    if (pthread_getname_np(pthread_self(), comm, sizeof(comm)) != 0) {
        comm[0] = '\0';
    }
    comm[sizeof(comm) - 1U] = '\0';
#endif
    if (comm[0] == '\0') {
        return;
    }
    uint32_t mask = HELIX_PERFETTO_TID_NAME_CAP - 1U;
    uint32_t start = (uint32_t)(((tid * 0x9E3779B97F4A7C15ULL) >> 57U) & mask);
    for (uint32_t p = 0U; p < 16U; p++) {
        HelixPerfettoTidNameSlot *slot =
            &g_perfettoTidNames[(start + p) & mask];
        uint8_t st = atomic_load_explicit(&slot->state, memory_order_acquire);
        if (st == 2U && slot->tid == tid) {
            return;
        }
        if (st == 0U) {
            uint8_t expected = 0U;
            if (atomic_compare_exchange_strong_explicit(
                    &slot->state, &expected, 1U, memory_order_acq_rel,
                    memory_order_acquire)) {
                slot->tid = tid;
                size_t i = 0U;
                while (i + 1U < sizeof(slot->name) && comm[i] != '\0') {
                    slot->name[i] = comm[i];
                    i++;
                }
                slot->name[i] = '\0';
                atomic_store_explicit(&slot->state, 2U, memory_order_release);
                return;
            }
        }
    }
}

static bool helixPerfettoLookupCachedThreadName(uint64_t tid, char *out,
                                                size_t cap) {
    if (tid == 0ULL || out == NULL || cap < 2U) {
        return false;
    }
    uint32_t mask = HELIX_PERFETTO_TID_NAME_CAP - 1U;
    uint32_t start = (uint32_t)(((tid * 0x9E3779B97F4A7C15ULL) >> 57U) & mask);
    for (uint32_t p = 0U; p < 16U; p++) {
        const HelixPerfettoTidNameSlot *slot =
            &g_perfettoTidNames[(start + p) & mask];
        uint8_t st = atomic_load_explicit(&slot->state, memory_order_acquire);
        if (st == 0U) {
            return false;
        }
        if (st == 2U && slot->tid == tid && slot->name[0] != '\0') {
            size_t i = 0U;
            while (i + 1U < cap && slot->name[i] != '\0') {
                out[i] = slot->name[i];
                i++;
            }
            out[i] = '\0';
            return i > 0U;
        }
    }
    return false;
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
    helixPerfettoCacheCurrentThreadName(tid);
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

static void helixTraceShortSleep(void) {
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 100000L; // 100 us
    (void)nanosleep(&ts, NULL);
}

static bool helixPerfettoTryLockTimeout(uint64_t timeoutMs) {
    uint32_t spins = 0U;
    uint32_t clockFallbackIters = 0U;
    uint64_t startNs = helixTraceMonoNs();
    uint64_t limitNs = timeoutMs * 1000000ULL;
    uint64_t fallbackCap = timeoutMs > 0ULL ? (timeoutMs * 10ULL) : 1ULL;
    while (atomic_load_explicit(&g_perfettoLock, memory_order_relaxed) != 0U ||
           atomic_exchange_explicit(&g_perfettoLock, 1U,
                                    memory_order_acquire) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            uint64_t nowNs = helixTraceMonoNs();
            if (startNs != 0ULL && nowNs >= startNs) {
                if ((nowNs - startNs) >= limitNs) {
                    return false;
                }
            } else if ((uint64_t)(++clockFallbackIters) >= fallbackCap) {
                return false;
            }
            helixTraceShortSleep();
        }
    }
    return true;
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
    case HELIX_PERFETTO_NAME_STW_STRAGGLER:
        return "HelixSTW_Straggler";
    case HELIX_PERFETTO_NAME_NATIVE_MEMORY:
        return "HelixNativeMemory";
    case HELIX_PERFETTO_NAME_ALLOC_STALL:
        return "HelixAllocStall";
    }
    return "HelixEvent";
}

static const char *helixPerfettoEventCat(uint8_t nameId) {
    switch ((HelixPerfettoNameId)nameId) {
    case HELIX_PERFETTO_NAME_STW_TTSP:
    case HELIX_PERFETTO_NAME_STW_WORK:
    case HELIX_PERFETTO_NAME_STW_STRAGGLER:
        return "gc,stw";
    case HELIX_PERFETTO_NAME_CONC_OLD_MARK:
    case HELIX_PERFETTO_NAME_CONC_OLD_EVAC:
    case HELIX_PERFETTO_NAME_CONC_WEAK_REF:
    case HELIX_PERFETTO_NAME_CONC_ASSIST:
        return "gc,conc";
    case HELIX_PERFETTO_NAME_HEAP:
        return "gc,heap";
    case HELIX_PERFETTO_NAME_NATIVE_MEMORY:
        return "gc,memory";
    case HELIX_PERFETTO_NAME_ALLOC:
    case HELIX_PERFETTO_NAME_ALLOC_STALL:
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
    if ((atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire) &
         HELIX_TRACE_MASK_PERFETTO) == 0U) {
        atomic_fetch_sub_explicit(&g_perfettoWriters, 1U, memory_order_release);
        return;
    }
    HelixPerfettoEvent *ring =
        atomic_load_explicit(&g_perfettoRing, memory_order_acquire);
    uint32_t cap = atomic_load_explicit(&g_perfettoCap, memory_order_acquire);
    if (ring == NULL || cap == 0U) {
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

#if defined(__linux__)
static bool helixTraceReadProcComm(const char *path, char *out, size_t cap) {
    if (path == NULL || out == NULL || cap < 2U) {
        return false;
    }
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        return false;
    }
    ssize_t n = read(fd, out, cap - 1U);
    close(fd);
    if (n <= 0) {
        out[0] = '\0';
        return false;
    }
    size_t len = (size_t)n;
    while (len > 0U && (out[len - 1U] == '\n' || out[len - 1U] == '\r' ||
                        out[len - 1U] == '\0')) {
        len--;
    }
    out[len] = '\0';
    return len > 0U;
}
#endif

static void helixPerfettoCollectTid(uint64_t *tids, size_t *count, size_t maxN,
                                    uint64_t tid) {
    if (tid == 0ULL || *count >= maxN) {
        return;
    }
    for (size_t i = 0U; i < *count; i++) {
        if (tids[i] == tid) {
            return;
        }
    }
    tids[(*count)++] = tid;
}

static HELIX_COLD bool helixPerfettoDumpLockedEx(const char *path,
                                                 uint64_t maxWaitMs) {
    HelixPerfettoEvent *ring =
        atomic_load_explicit(&g_perfettoRing, memory_order_acquire);
    uint32_t cap = atomic_load_explicit(&g_perfettoCap, memory_order_acquire);
    if (path == NULL || path[0] == '\0' || ring == NULL || cap == 0U) {
        return false;
    }
    // Pause and drain active writers BEFORE opening/truncating `path` so a
    // bounded exit-timeout never clobbers or deletes an existing file.
    atomic_fetch_or_explicit(&g_perfettoWriters, HELIX_PERFETTO_PAUSE_BIT,
                             memory_order_acq_rel);
    uint32_t spins = 0U;
    uint32_t clockFallbackIters = 0U;
    uint64_t startNs = (maxWaitMs > 0ULL) ? helixTraceMonoNs() : 0ULL;
    uint64_t limitNs = maxWaitMs * 1000000ULL;
    uint64_t fallbackCap = maxWaitMs > 0ULL ? (maxWaitMs * 10ULL) : 1ULL;
    while ((atomic_load_explicit(&g_perfettoWriters, memory_order_acquire) &
            ~HELIX_PERFETTO_PAUSE_BIT) != 0U) {
        if (spins < 64U) {
            spins++;
        } else if (maxWaitMs > 0ULL) {
            uint64_t nowNs = helixTraceMonoNs();
            if (startNs != 0ULL && nowNs >= startNs) {
                if ((nowNs - startNs) >= limitNs) {
                    atomic_fetch_and_explicit(&g_perfettoWriters,
                                              ~HELIX_PERFETTO_PAUSE_BIT,
                                              memory_order_release);
                    return false;
                }
            } else if ((uint64_t)(++clockFallbackIters) >= fallbackCap) {
                atomic_fetch_and_explicit(&g_perfettoWriters,
                                          ~HELIX_PERFETTO_PAUSE_BIT,
                                          memory_order_release);
                return false;
            }
            helixTraceShortSleep();
        } else {
            sched_yield();
        }
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        atomic_fetch_and_explicit(&g_perfettoWriters, ~HELIX_PERFETTO_PAUSE_BIT,
                                  memory_order_release);
        return false;
    }

    pid_t pidRaw = getpid();
    unsigned long long pid = pidRaw > 0 ? (unsigned long long)pidRaw : 1ULL;
    uint64_t baseNs = g_perfettoBaseNs;
    fprintf(fp,
            "{\"displayTimeUnit\":\"ms\",\"traceEvents\":[\n"
            "{\"name\":\"process_name\",\"ph\":\"M\",\"pid\":%llu,\"tid\":0,"
            "\"args\":{\"name\":\"",
            pid);
#if defined(__linux__)
    char procComm[64];
    if (helixTraceReadProcComm("/proc/self/comm", procComm, sizeof(procComm))) {
        helixPerfettoWriteJsonEscaped(fp, procComm);
        fprintf(fp, " (helix-gc)\"}}");
    } else {
        fprintf(fp, "scala-native (helix-gc)\"}}");
    }
#else
    fprintf(fp, "scala-native (helix-gc)\"}}");
#endif

    uint64_t total =
        atomic_load_explicit(&g_perfettoWriteSeq, memory_order_acquire);
    uint64_t startTicket =
        total > (uint64_t)cap ? (total - (uint64_t)cap) : 0ULL;

    // Emit `thread_name` metadata for every TID seen in the ring (including
    // already-exited GC workers `helix-gc-bg`/`helix-gc-old`/`helix-gc-wN` via
    // the cached name table and live Linux threads via `/proc/self/task`).
    uint64_t seenTids[128];
    size_t seenTidCount = 0U;
    for (uint64_t t = startTicket; t < total; t++) {
        const HelixPerfettoEvent *ev = &ring[(uint32_t)t & (cap - 1U)];
        uint64_t seq = atomic_load_explicit(&ev->seq, memory_order_acquire);
        if (seq != t + 1ULL) {
            continue;
        }
        helixPerfettoCollectTid(seenTids, &seenTidCount, 128U, ev->tid);
#if defined(__linux__)
        if (ev->kind == (uint8_t)HELIX_PERFETTO_EV_STRAGGLER &&
            ev->val2 > 0ULL && ev->val2 <= (uint64_t)INT32_MAX) {
            helixPerfettoCollectTid(seenTids, &seenTidCount, 128U, ev->val2);
        }
#endif
    }
    for (size_t i = 0U; i < seenTidCount; i++) {
        char threadComm[32];
        bool hasName = false;
#if defined(__linux__)
        char commPath[64];
        snprintf(commPath, sizeof(commPath), "/proc/self/task/%llu/comm",
                 (unsigned long long)seenTids[i]);
        hasName =
            helixTraceReadProcComm(commPath, threadComm, sizeof(threadComm));
#endif
        if (!hasName) {
            hasName = helixPerfettoLookupCachedThreadName(
                seenTids[i], threadComm, sizeof(threadComm));
        }
        if (hasName) {
            fprintf(fp,
                    ",\n{\"name\":\"thread_name\",\"ph\":\"M\",\"pid\":%llu,"
                    "\"tid\":%llu,\"args\":{\"name\":\"",
                    pid, (unsigned long long)seenTids[i]);
            helixPerfettoWriteJsonEscaped(fp, threadComm);
            fprintf(fp, "\"}}");
        }
    }

    for (uint64_t t = startTicket; t < total; t++) {
        const HelixPerfettoEvent *ev = &ring[(uint32_t)t & (cap - 1U)];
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
            if (ev->nameId == (uint8_t)HELIX_PERFETTO_NAME_STW_TTSP) {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"X\","
                        "\"ts\":%llu.%03llu,\"dur\":%llu.%03llu,"
                        "\"pid\":%llu,\"tid\":%llu,\"args\":{\"phase\":\"",
                        name, cat, tsUsWhole, tsUsFrac, durUsWhole, durUsFrac,
                        pid, tid);
                helixPerfettoWriteJsonEscaped(
                    fp, ev->label[0] != '\0' ? ev->label : "stw");
                fprintf(fp, "\"}}");
            } else if (ev->nameId == (uint8_t)HELIX_PERFETTO_NAME_STW_WORK) {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"X\","
                        "\"ts\":%llu.%03llu,\"dur\":%llu.%03llu,"
                        "\"pid\":%llu,\"tid\":%llu,\"args\":{\"phase\":\"",
                        name, cat, tsUsWhole, tsUsFrac, durUsWhole, durUsFrac,
                        pid, tid);
                helixPerfettoWriteJsonEscaped(
                    fp, ev->label[0] != '\0' ? ev->label : "stw");
                fprintf(fp,
                        "\",\"ttspUs\":%llu,\"freeRegions\":%llu,"
                        "\"committedRegions\":%llu,\"pinnedRegions\":%u}}",
                        (unsigned long long)ev->val2,
                        (unsigned long long)ev->val0,
                        (unsigned long long)ev->val1, (unsigned int)ev->val3);
            } else if (ev->nameId == (uint8_t)HELIX_PERFETTO_NAME_ALLOC_STALL) {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"X\","
                        "\"ts\":%llu.%03llu,\"dur\":%llu.%03llu,"
                        "\"pid\":%llu,\"tid\":%llu,\"args\":{\"cause\":\"",
                        name, cat, tsUsWhole, tsUsFrac, durUsWhole, durUsFrac,
                        pid, tid);
                helixPerfettoWriteJsonEscaped(
                    fp, ev->label[0] != '\0' ? ev->label : "alloc_stall");
                fprintf(fp,
                        "\",\"cpuNs\":%llu,\"assistNs\":%llu,"
                        "\"minRegions\":%u}}",
                        (unsigned long long)ev->val0,
                        (unsigned long long)ev->val1, (unsigned int)ev->val3);
            } else {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"X\","
                        "\"ts\":%llu.%03llu,\"dur\":%llu.%03llu,"
                        "\"pid\":%llu,\"tid\":%llu}",
                        name, cat, tsUsWhole, tsUsFrac, durUsWhole, durUsFrac,
                        pid, tid);
            }
        } else if (ev->kind == (uint8_t)HELIX_PERFETTO_EV_COUNTER) {
            if (ev->nameId == (uint8_t)HELIX_PERFETTO_NAME_NATIVE_MEMORY) {
                uint64_t cleanBytes = (uint64_t)ev->val3 * 1024ULL;
                fprintf(
                    fp,
                    ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"C\","
                    "\"ts\":%llu.%03llu,\"pid\":%llu,\"tid\":%llu,"
                    "\"args\":{\"metaBytes\":%llu,"
                    "\"runtimeBuffersBytes\":%llu,"
                    "\"diagnosticsBytes\":%llu,"
                    "\"heapFreeMuzzyBytes\":%llu,"
                    "\"heapFreeCleanBytes\":%llu}}",
                    name, cat, tsUsWhole, tsUsFrac, pid, tid,
                    (unsigned long long)ev->val0, (unsigned long long)ev->val1,
                    (unsigned long long)ev->val2, (unsigned long long)ev->durNs,
                    (unsigned long long)cleanBytes);
            } else {
                fprintf(fp,
                        ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"C\","
                        "\"ts\":%llu.%03llu,\"pid\":%llu,\"tid\":%llu,"
                        "\"args\":{\"usedBytes\":%llu,\"freeBytes\":%llu,"
                        "\"committedBytes\":%llu,\"pinnedRegions\":%u}}",
                        name, cat, tsUsWhole, tsUsFrac, pid, tid,
                        (unsigned long long)ev->val0,
                        (unsigned long long)ev->val1,
                        (unsigned long long)ev->val2, (unsigned int)ev->val3);
            }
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
        } else if (ev->kind == (uint8_t)HELIX_PERFETTO_EV_STRAGGLER) {
            unsigned int firstActive = (unsigned int)(ev->val3 >> 16U);
            unsigned int mutatorCount = (unsigned int)(ev->val3 & 0xFFFFU);
            fprintf(fp,
                    ",\n{\"name\":\"%s\",\"cat\":\"%s\",\"ph\":\"i\","
                    "\"s\":\"t\",\"ts\":%llu.%03llu,\"pid\":%llu,\"tid\":%llu,"
                    "\"args\":{\"phase\":\"",
                    name, cat, tsUsWhole, tsUsFrac, pid, tid);
            helixPerfettoWriteJsonEscaped(fp, ev->label[0] != '\0' ? ev->label
                                                                   : "stw");
#if defined(__linux__)
            fprintf(fp,
                    "\",\"ttspUs\":%llu,\"maxTargetUs\":%llu,"
                    "\"stragglerTid\":\"0x%llx\",\"stragglerKernelTid\":%llu,"
                    "\"active\":%u,\"mutators\":%u}}",
                    (unsigned long long)ev->val0, (unsigned long long)ev->val1,
                    (unsigned long long)ev->val2, (unsigned long long)ev->val2,
                    firstActive, mutatorCount);
#else
            fprintf(fp,
                    "\",\"ttspUs\":%llu,\"maxTargetUs\":%llu,"
                    "\"stragglerTid\":\"0x%llx\",\"active\":%u,"
                    "\"mutators\":%u}}",
                    (unsigned long long)ev->val0, (unsigned long long)ev->val1,
                    (unsigned long long)ev->val2, firstActive, mutatorCount);
#endif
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

static bool helixPerfettoDumpLocked(const char *path) {
    return helixPerfettoDumpLockedEx(path, 0ULL);
}

static bool helixPerfettoEnableLocked(bool enabled) {
    if (enabled) {
        if (atomic_load_explicit(&g_perfettoRing, memory_order_acquire) ==
            NULL) {
            uint32_t cap = helixPerfettoParseCapEnv();
            HelixPerfettoEvent *ring =
                (HelixPerfettoEvent *)HelixFootprint_Calloc(
                    HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, cap,
                    sizeof(HelixPerfettoEvent));
            if (ring == NULL) {
                return false;
            }
            g_perfettoBaseNs = helixTraceMonoNs();
            atomic_store_explicit(&g_perfettoWriteSeq, 0ULL,
                                  memory_order_relaxed);
            atomic_store_explicit(&g_perfettoCap, cap, memory_order_release);
            atomic_store_explicit(&g_perfettoRing, ring, memory_order_release);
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
    if (enabled && atomic_load_explicit(&g_helixTraceForkDisabled,
                                        memory_order_acquire) != 0) {
        return false;
    }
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
            atomic_store_explicit(&g_perfettoHasAutoPath, true,
                                  memory_order_release);
        }
    }
    (void)helixPerfettoEnableLocked(true);
    helixPerfettoLockRelease();
}

static void helixPerfettoShutdown(void) {
    helixPerfettoLockAcquire();
    if (g_perfettoAutoPath[0] != '\0' &&
        atomic_load_explicit(&g_perfettoRing, memory_order_acquire) != NULL) {
        (void)helixPerfettoDumpLocked(g_perfettoAutoPath);
    }
    g_perfettoAutoPath[0] = '\0';
    atomic_store_explicit(&g_perfettoHasAutoPath, false, memory_order_release);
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
    HelixPerfettoEvent *ring =
        atomic_exchange_explicit(&g_perfettoRing, NULL, memory_order_acq_rel);
    uint32_t cap =
        atomic_exchange_explicit(&g_perfettoCap, 0U, memory_order_acq_rel);
    atomic_store_explicit(&g_perfettoWriteSeq, 0ULL, memory_order_relaxed);
    atomic_fetch_and_explicit(&g_perfettoWriters, ~HELIX_PERFETTO_PAUSE_BIT,
                              memory_order_release);
    helixPerfettoLockRelease();
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, ring,
                        (size_t)cap * sizeof(HelixPerfettoEvent));
}

static bool helixPerfettoHasPendingAutoDump(void) {
    return atomic_load_explicit(&g_helixTraceForkDisabled,
                                memory_order_acquire) == 0 &&
           atomic_load_explicit(&g_perfettoHasAutoPath, memory_order_acquire) &&
           atomic_load_explicit(&g_perfettoRing, memory_order_acquire) != NULL;
}

static void helixPerfettoFlushAutoOnExit(void) {
    if (!helixPerfettoHasPendingAutoDump()) {
        return;
    }
    if (!helixPerfettoTryLockTimeout(200ULL)) {
        return;
    }
    if (atomic_load_explicit(&g_helixTraceForkDisabled, memory_order_acquire) ==
            0 &&
        g_perfettoAutoPath[0] != '\0' &&
        atomic_load_explicit(&g_perfettoRing, memory_order_acquire) != NULL) {
        (void)helixPerfettoDumpLockedEx(g_perfettoAutoPath, 200ULL);
        g_perfettoAutoPath[0] = '\0';
        atomic_store_explicit(&g_perfettoHasAutoPath, false,
                              memory_order_release);
    }
    helixPerfettoLockRelease();
}

static void helixPerfettoAfterForkChild(void) {
    atomic_store_explicit(&g_perfettoLock, 0U, memory_order_relaxed);
    atomic_store_explicit(&g_perfettoWriters, 0U, memory_order_relaxed);
    atomic_store_explicit(&g_perfettoRing, NULL, memory_order_release);
    atomic_store_explicit(&g_perfettoCap, 0U, memory_order_release);
    atomic_store_explicit(&g_perfettoWriteSeq, 0ULL, memory_order_relaxed);
    for (uint32_t i = 0U; i < HELIX_PERFETTO_TID_NAME_CAP; i++) {
        atomic_store_explicit(&g_perfettoTidNames[i].state, 0U,
                              memory_order_relaxed);
    }
    g_tlsCachedTid = 0ULL;
    g_perfettoAutoPath[0] = '\0';
    atomic_store_explicit(&g_perfettoHasAutoPath, false, memory_order_release);
    atomic_fetch_and_explicit(&g_helixTraceActiveMask,
                              ~HELIX_TRACE_MASK_PERFETTO, memory_order_release);
}

static inline void helixPerfettoOnHeapCounters(uint64_t usedBytes,
                                               uint64_t freeBytes,
                                               uint64_t committedBytes,
                                               uint64_t pinnedRegions) {
    helixPerfettoPushEvent(
        (uint8_t)HELIX_PERFETTO_EV_COUNTER, (uint8_t)HELIX_PERFETTO_NAME_HEAP,
        helixTraceMonoNs(), 0ULL, usedBytes, freeBytes, committedBytes,
        pinnedRegions > (uint64_t)UINT32_MAX ? UINT32_MAX
                                             : (uint32_t)pinnedRegions,
        NULL);
}

static inline void helixPerfettoOnNativeMemoryCounters(
    uint64_t metaTotalBytes, uint64_t runtimeBufBytes, uint64_t diagBufBytes,
    uint64_t freeMuzzyBytes, uint64_t freeCleanBytes) {
    uint64_t cleanKiB = freeCleanBytes >> 10;
    uint32_t cleanKiB32 =
        cleanKiB > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)cleanKiB;
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COUNTER,
                           (uint8_t)HELIX_PERFETTO_NAME_NATIVE_MEMORY,
                           helixTraceMonoNs(), freeMuzzyBytes, metaTotalBytes,
                           runtimeBufBytes, diagBufBytes, cleanKiB32, NULL);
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

HELIX_INTERNAL void HelixTrace_RecordAllocStall(const char *cause,
                                                uint64_t startNs,
                                                uint64_t wallNs, uint64_t cpuNs,
                                                uint64_t assistNs,
                                                uint32_t minRegionsNeeded) {
    if (__builtin_expect((atomic_load_explicit(&g_helixTraceActiveMask,
                                               memory_order_acquire) &
                          HELIX_TRACE_MASK_PERFETTO) == 0U,
                         1)) {
        return;
    }
    uint64_t endMono = helixTraceMonoNs();
    (void)startNs;
    uint64_t tsMono = endMono >= wallNs ? (endMono - wallNs) : 0ULL;
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                           (uint8_t)HELIX_PERFETTO_NAME_ALLOC_STALL, tsMono,
                           wallNs, cpuNs, assistNs, 0ULL, minRegionsNeeded,
                           (cause != NULL && cause[0] != '\0') ? cause
                                                               : "alloc_stall");
}

static inline void helixPerfettoOnStwBegin(void) {
    g_tlsStwBeginNs = helixTraceMonoNs();
}

static inline void helixPerfettoOnStwStopped(const char *phaseName) {
    uint64_t nowNs = helixTraceMonoNs();
    uint64_t startNs = g_tlsStwBeginNs != 0ULL ? g_tlsStwBeginNs : nowNs;
    uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
    g_tlsStwStoppedNs = nowNs;
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                           (uint8_t)HELIX_PERFETTO_NAME_STW_TTSP, startNs,
                           durNs, 0ULL, 0ULL, 0ULL, 0U,
                           helixTraceSafePhase(phaseName));
}

static inline void
helixPerfettoOnStraggler(const char *phaseName, uint64_t ttspNs,
                         uint64_t maxTargetWaitNs, uintptr_t threadHandle,
                         uint32_t firstActive, uint32_t mutatorCount) {
    uint32_t fa = firstActive > 0xFFFFU ? 0xFFFFU : firstActive;
    uint32_t mc = mutatorCount > 0xFFFFU ? 0xFFFFU : mutatorCount;
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_STRAGGLER,
                           (uint8_t)HELIX_PERFETTO_NAME_STW_STRAGGLER,
                           helixTraceMonoNs(), 0ULL, ttspNs / 1000ULL,
                           maxTargetWaitNs / 1000ULL, (uint64_t)threadHandle,
                           (fa << 16U) | mc, helixTraceSafePhase(phaseName));
}

static inline void helixPerfettoOnStwEnd(const char *phaseName, uint64_t ttspNs,
                                         uint64_t workNs, uint32_t freeRegions,
                                         uint32_t committedRegions,
                                         uint32_t pinnedRegions) {
    uint64_t nowNs = helixTraceMonoNs();
    uint64_t startNs = g_tlsStwStoppedNs != 0ULL
                           ? g_tlsStwStoppedNs
                           : (nowNs >= workNs ? (nowNs - workNs) : 0ULL);
    uint64_t durNs = (g_tlsStwStoppedNs != 0ULL && nowNs >= g_tlsStwStoppedNs)
                         ? (nowNs - g_tlsStwStoppedNs)
                         : workNs;
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                           (uint8_t)HELIX_PERFETTO_NAME_STW_WORK, startNs,
                           durNs, (uint64_t)freeRegions,
                           (uint64_t)committedRegions, ttspNs / 1000ULL,
                           pinnedRegions, helixTraceSafePhase(phaseName));
    g_tlsStwBeginNs = 0ULL;
    g_tlsStwStoppedNs = 0ULL;
}

static inline void helixPerfettoOnConcBegin(HelixTraceConcPhase phase) {
    uint32_t idx = (uint32_t)phase;
    if (idx < 5U) {
        g_tlsConcBeginNs[idx] = helixTraceMonoNs();
    }
}

static inline void helixPerfettoOnConcEnd(HelixTraceConcPhase phase) {
    uint64_t nowNs = helixTraceMonoNs();
    uint32_t idx = (uint32_t)phase;
    uint64_t startNs = (idx < 5U && g_tlsConcBeginNs[idx] != 0ULL)
                           ? g_tlsConcBeginNs[idx]
                           : nowNs;
    uint64_t durNs = nowNs >= startNs ? (nowNs - startNs) : 0ULL;
    if (idx < 5U) {
        g_tlsConcBeginNs[idx] = 0ULL;
    }
    helixPerfettoPushEvent((uint8_t)HELIX_PERFETTO_EV_COMPLETE,
                           helixPerfettoConcNameId(phase), startNs, durNs, 0ULL,
                           0ULL, 0ULL, 0U, NULL);
}

#else // 32-bit Apple & Linux targets: OS trace only, Perfetto ring disabled

static inline void helixPerfettoInitFromEnv(void) {}
static inline void helixPerfettoShutdown(void) {}
static inline void helixPerfettoFlushAutoOnExit(void) {}
static inline bool helixPerfettoHasPendingAutoDump(void) { return false; }
static inline void helixPerfettoAfterForkChild(void) {}
static inline void helixPerfettoOnStwBegin(void) {}
static inline void helixPerfettoOnStwStopped(const char *phaseName) {
    (void)phaseName;
}
static inline void
helixPerfettoOnStraggler(const char *phaseName, uint64_t ttspNs,
                         uint64_t maxTargetWaitNs, uintptr_t threadHandle,
                         uint32_t firstActive, uint32_t mutatorCount) {
    (void)phaseName;
    (void)ttspNs;
    (void)maxTargetWaitNs;
    (void)threadHandle;
    (void)firstActive;
    (void)mutatorCount;
}
static inline void helixPerfettoOnStwEnd(const char *phaseName, uint64_t ttspNs,
                                         uint64_t workNs, uint32_t freeRegions,
                                         uint32_t committedRegions,
                                         uint32_t pinnedRegions) {
    (void)phaseName;
    (void)ttspNs;
    (void)workNs;
    (void)freeRegions;
    (void)committedRegions;
    (void)pinnedRegions;
}
static inline void helixPerfettoOnConcBegin(HelixTraceConcPhase phase) {
    (void)phase;
}
static inline void helixPerfettoOnConcEnd(HelixTraceConcPhase phase) {
    (void)phase;
}
static inline void helixPerfettoOnHeapCounters(uint64_t usedBytes,
                                               uint64_t freeBytes,
                                               uint64_t committedBytes,
                                               uint64_t pinnedRegions) {
    (void)usedBytes;
    (void)freeBytes;
    (void)committedBytes;
    (void)pinnedRegions;
}
static inline void helixPerfettoOnNativeMemoryCounters(
    uint64_t metaTotalBytes, uint64_t runtimeBufBytes, uint64_t diagBufBytes,
    uint64_t freeMuzzyBytes, uint64_t freeCleanBytes) {
    (void)metaTotalBytes;
    (void)runtimeBufBytes;
    (void)diagBufBytes;
    (void)freeMuzzyBytes;
    (void)freeCleanBytes;
}

HELIX_INTERNAL bool HelixTrace_SetPerfettoEnabled(bool enabled) {
    (void)enabled;
    return false;
}
HELIX_INTERNAL bool HelixTrace_IsPerfettoEnabled(void) { return false; }
HELIX_INTERNAL bool HelixTrace_DumpPerfetto(const char *path) {
    (void)path;
    return false;
}
HELIX_INTERNAL void HelixTrace_RecordAllocSample(const char *className,
                                                 size_t objBytes,
                                                 uint64_t weightBytes) {
    (void)className;
    (void)objBytes;
    (void)weightBytes;
}
HELIX_INTERNAL void HelixTrace_RecordAllocStall(const char *cause,
                                                uint64_t startNs,
                                                uint64_t wallNs, uint64_t cpuNs,
                                                uint64_t assistNs,
                                                uint32_t minRegionsNeeded) {
    (void)cause;
    (void)startNs;
    (void)wallNs;
    (void)cpuNs;
    (void)assistNs;
    (void)minRegionsNeeded;
}

#endif // HELIX_TRACE_HAS_PERFETTO

HELIX_INTERNAL void HelixTrace_FlushAutoOnExit(void) {
    helixPerfettoFlushAutoOnExit();
}

HELIX_INTERNAL bool HelixTrace_HasPendingAutoDump(void) {
    return helixPerfettoHasPendingAutoDump();
}

// =============================================================================
// OS-Native Tracing Backends: Apple os_signpost & Linux ftrace trace_marker
// =============================================================================
#if defined(__APPLE__)

#ifdef HELIX_TRACE_HAS_SIGNPOST
// Three-state signpost toggle:
//   - Explicit `GC_HELIX_SIGNPOST=0/false/FALSE` forces off (no os_log_create)
//   - Explicit `GC_HELIX_SIGNPOST=1/true/TRUE` forces on
//   - Unset: honors optional compile-time `SCALANATIVE_GC_CONFIG_SIGNPOST`
//     (must be an integer literal `0` or `1`), otherwise defaults ON for
//     iOS/tvOS/watchOS (`TARGET_OS_IPHONE`, where SpringBoard launches cannot
//     inject env vars and `os_signpost_enabled` is a single shared-memory byte
//     check when no profiler is attached) and defaults OFF on macOS
//     desktop/CLI (zero startup `os_log_create` cost).
// Always permanently fused OFF in `HelixTrace_AfterForkChild()` because
// `libsystem_trace` is not fork-safe after multithreaded `fork()`.
static _Atomic(int) g_helixSignpostEnabled = 0;
static _Atomic(uint32_t) g_helixSignpostInitLock = 0U;
static _Atomic(os_log_t) g_helixSignpostLog = NULL;

// Startup/Init-only spinlock (never called from signal handlers or STW
// coordinator paths; reset directly in `HelixTrace_AfterForkChild()`).
static void helixSignpostLockInit(void) {
    uint32_t spins = 0U;
    while (atomic_exchange_explicit(&g_helixSignpostInitLock, 1U,
                                    memory_order_acquire) != 0U) {
        if (spins < 64U) {
            spins++;
        } else {
            sched_yield();
        }
    }
}

static void helixSignpostUnlockInit(void) {
    atomic_store_explicit(&g_helixSignpostInitLock, 0U, memory_order_release);
}

static inline os_signpost_id_t helixTraceToSignpostId(uint64_t sid) {
    os_signpost_id_t spid = (os_signpost_id_t)sid;
    if (spid == OS_SIGNPOST_ID_NULL || spid == OS_SIGNPOST_ID_INVALID) {
        spid = (os_signpost_id_t)1U;
    }
    return spid;
}

static bool helixSignpostShouldEnable(void) {
    const char *env = getenv("GC_HELIX_SIGNPOST");
    if (env != NULL && env[0] != '\0') {
        if (strcmp(env, "0") == 0 || strcmp(env, "false") == 0 ||
            strcmp(env, "FALSE") == 0) {
            return false;
        }
        if (strcmp(env, "1") == 0 || strcmp(env, "true") == 0 ||
            strcmp(env, "TRUE") == 0) {
            return true;
        }
    }
#ifdef SCALANATIVE_GC_CONFIG_SIGNPOST
    return (SCALANATIVE_GC_CONFIG_SIGNPOST) != 0;
#elif defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    return true;
#else
    return false;
#endif
}
#endif

HELIX_INTERNAL void HelixTrace_Init(void) {
    // Check permanent post-fork fuse BEFORE touching `getenv`/`strtoull` or
    // locks so calling `HelixTrace_Init()` in a forked child stays strictly
    // async-signal-safe and never re-arms `libsystem_trace` or Perfetto.
    if (atomic_load_explicit(&g_helixTraceForkDisabled, memory_order_acquire) !=
        0) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
        atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
#endif
        atomic_store_explicit(&g_helixTraceActiveMask, 0U,
                              memory_order_release);
        return;
    }
    atomic_store_explicit(&g_helixTraceStragglerNs,
                          helixTraceParseStragglerNs(), memory_order_relaxed);
    helixPerfettoInitFromEnv();
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if (!helixSignpostShouldEnable()) {
        helixSignpostLockInit();
        atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
        atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                                  memory_order_acq_rel);
        helixSignpostUnlockInit();
        return;
    }
    if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0, watchOS 5.0, *)) {
        helixSignpostLockInit();
        if (atomic_load_explicit(&g_helixTraceForkDisabled,
                                 memory_order_acquire) == 0) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log == NULL) {
                log = os_log_create("org.scala-native.helix-gc",
                                    OS_LOG_CATEGORY_POINTS_OF_INTEREST);
                if (log != NULL) {
                    atomic_store_explicit(&g_helixSignpostLog, log,
                                          memory_order_release);
                }
            }
            if (log != NULL) {
                atomic_store_explicit(&g_helixSignpostEnabled, 1,
                                      memory_order_release);
                atomic_fetch_or_explicit(&g_helixTraceActiveMask,
                                         HELIX_TRACE_MASK_OS,
                                         memory_order_acq_rel);
            }
        }
        helixSignpostUnlockInit();
    }
#endif
}

HELIX_INTERNAL void HelixTrace_Shutdown(void) {
#ifdef HELIX_TRACE_HAS_SIGNPOST
    // Serialize with `HelixTrace_Init()` under `g_helixSignpostInitLock` so a
    // concurrent `Init()` cannot resurrect `g_helixSignpostEnabled = 1` across
    // teardown; keep `g_helixSignpostLog` immortal (never `os_release`) so any
    // concurrent reader that passed `g_helixSignpostEnabled != 0` never sees a
    // released handle.
    helixSignpostLockInit();
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
    atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                              memory_order_acq_rel);
    helixSignpostUnlockInit();
#endif
    helixPerfettoShutdown();
}

HELIX_INTERNAL void HelixTrace_AfterForkChild(void) {
    atomic_store_explicit(&g_helixTraceForkDisabled, 1, memory_order_release);
    helixPerfettoAfterForkChild();
#ifdef HELIX_TRACE_HAS_SIGNPOST
    // Only the fork()-calling thread survives in the child; permanently fuse
    // signposts OFF and drop the parent's `os_log_t` reference without calling
    // `os_release` or any `libsystem_trace` API.
    atomic_store_explicit(&g_helixSignpostEnabled, 0, memory_order_release);
    atomic_store_explicit(&g_helixSignpostLog, NULL, memory_order_release);
    atomic_store_explicit(&g_helixSignpostInitLock, 0U, memory_order_relaxed);
    atomic_fetch_and_explicit(&g_helixTraceActiveMask, ~HELIX_TRACE_MASK_OS,
                              memory_order_release);
#endif
}

HELIX_INTERNAL bool HelixTrace_IsRecording(void) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return false;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        return true;
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            return log != NULL && __builtin_expect(os_signpost_enabled(log), 0);
        }
    }
#endif
    return false;
}

HELIX_INTERNAL void HelixTrace_StwBegin(const char *phaseName, uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStwBegin();
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log != NULL && __builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_interval_begin(log, helixTraceToSignpostId(sid),
                                           "HelixSTW_TTSP", "phase=%{public}s",
                                           helixTraceSafePhase(phaseName));
            }
        }
    }
#else
    (void)phaseName;
    (void)sid;
#endif
}

HELIX_INTERNAL void HelixTrace_StwStopped(const char *phaseName, uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStwStopped(phaseName);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log != NULL && __builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_id_t spid = helixTraceToSignpostId(sid);
                os_signpost_interval_end(log, spid, "HelixSTW_TTSP");
                os_signpost_interval_begin(log, spid, "HelixSTW_Work",
                                           "phase=%{public}s",
                                           helixTraceSafePhase(phaseName));
            }
        }
    }
#else
    (void)phaseName;
    (void)sid;
#endif
}

HELIX_INTERNAL void
HelixTrace_TtspStraggler(uint64_t sid, const char *phaseName, uint64_t ttspNs,
                         uint64_t maxTargetWaitNs, uintptr_t threadHandle,
                         uint32_t firstActive, uint32_t mutatorCount) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStraggler(phaseName, ttspNs, maxTargetWaitNs,
                                 threadHandle, firstActive, mutatorCount);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log != NULL && __builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_event_emit(
                    log, helixTraceToSignpostId(sid), "HelixSTW_Straggler",
                    "phase=%{public}s ttsp_us=%llu max_target_us=%llu "
                    "straggler_tid=0x%llx active=%u/%u",
                    helixTraceSafePhase(phaseName),
                    (unsigned long long)(ttspNs / 1000ULL),
                    (unsigned long long)(maxTargetWaitNs / 1000ULL),
                    (unsigned long long)threadHandle, (unsigned)firstActive,
                    (unsigned)mutatorCount);
            }
        }
    }
#else
    (void)sid;
    (void)phaseName;
    (void)ttspNs;
    (void)maxTargetWaitNs;
    (void)threadHandle;
    (void)firstActive;
    (void)mutatorCount;
#endif
}

HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid, const char *phaseName,
                                      uint64_t ttspNs, uint64_t workNs,
                                      uint32_t freeRegions,
                                      uint32_t committedRegions,
                                      uint32_t pinnedRegions) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStwEnd(phaseName, ttspNs, workNs, freeRegions,
                              committedRegions, pinnedRegions);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log != NULL && __builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_interval_end(
                    log, helixTraceToSignpostId(sid), "HelixSTW_Work",
                    "phase=%{public}s ttsp_us=%llu work_us=%llu free_reg=%u "
                    "comm_reg=%u pinned_reg=%u",
                    helixTraceSafePhase(phaseName),
                    (unsigned long long)(ttspNs / 1000ULL),
                    (unsigned long long)(workNs / 1000ULL),
                    (unsigned)freeRegions, (unsigned)committedRegions,
                    (unsigned)pinnedRegions);
            }
        }
    }
#else
    (void)sid;
    (void)phaseName;
    (void)ttspNs;
    (void)workNs;
    (void)freeRegions;
    (void)committedRegions;
    (void)pinnedRegions;
#endif
}

HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnConcBegin(phase);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log != NULL && __builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_id_t spid = helixTraceToSignpostId(sid);
                switch (phase) {
                case HELIX_TRACE_CONC_OLD_MARK:
                    os_signpost_interval_begin(log, spid, "HelixConc_OldMark");
                    break;
                case HELIX_TRACE_CONC_OLD_EVAC:
                    os_signpost_interval_begin(log, spid, "HelixConc_OldEvac");
                    break;
                case HELIX_TRACE_CONC_WEAK_REF:
                    os_signpost_interval_begin(log, spid, "HelixConc_WeakRef");
                    break;
                case HELIX_TRACE_CONC_ASSIST:
                    os_signpost_interval_begin(log, spid, "HelixConc_Assist");
                    break;
                }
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
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnConcEnd(phase);
    }
#ifdef HELIX_TRACE_HAS_SIGNPOST
    if ((mask & HELIX_TRACE_MASK_OS) != 0U &&
        atomic_load_explicit(&g_helixSignpostEnabled, memory_order_acquire) !=
            0) {
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            os_log_t log =
                atomic_load_explicit(&g_helixSignpostLog, memory_order_acquire);
            if (log != NULL && __builtin_expect(os_signpost_enabled(log), 0)) {
                os_signpost_id_t spid = helixTraceToSignpostId(sid);
                switch (phase) {
                case HELIX_TRACE_CONC_OLD_MARK:
                    os_signpost_interval_end(log, spid, "HelixConc_OldMark");
                    break;
                case HELIX_TRACE_CONC_OLD_EVAC:
                    os_signpost_interval_end(log, spid, "HelixConc_OldEvac");
                    break;
                case HELIX_TRACE_CONC_WEAK_REF:
                    os_signpost_interval_end(log, spid, "HelixConc_WeakRef");
                    break;
                case HELIX_TRACE_CONC_ASSIST:
                    os_signpost_interval_end(log, spid, "HelixConc_Assist");
                    break;
                }
            }
        }
    }
#else
    (void)phase;
    (void)sid;
#endif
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
    helixPerfettoOnHeapCounters(usedBytes, freeBytes, committedBytes,
                                pinnedRegions);
}

HELIX_INTERNAL void HelixTrace_RecordNativeMemoryCounters(
    uint64_t metaTotalBytes, uint64_t runtimeBufBytes, uint64_t diagBufBytes,
    uint64_t freeMuzzyBytes, uint64_t freeCleanBytes) {
    if (__builtin_expect((atomic_load_explicit(&g_helixTraceActiveMask,
                                               memory_order_acquire) &
                          HELIX_TRACE_MASK_PERFETTO) == 0U,
                         1)) {
        return;
    }
    helixPerfettoOnNativeMemoryCounters(metaTotalBytes, runtimeBufBytes,
                                        diagBufBytes, freeMuzzyBytes,
                                        freeCleanBytes);
}

#elif defined(__linux__)

// Zero-allocation Linux ftrace `trace_marker` writer emitting Perfetto /
// Systrace `B|<pid>|<name>`, `E|<pid>`, `I|<pid>|<name>`, and
// `C|<pid>|<name>|<val>` events without `snprintf`, `malloc`, or stdio locks.
// Strictly opt-in via `GC_HELIX_FTRACE=1` (or `GC_HELIX_FTRACE_PATH=<path>`) so
// default overhead is a single predicted-not-taken atomic load.
#define HELIX_FTRACE_CLOSING_BIT (1U << 30)
static _Atomic(int) g_helixFtraceFd = -1;
static _Atomic(uint32_t) g_helixFtraceWriters = 0U;
static _Atomic(uint32_t) g_helixFtraceLifecycleLock = 0U;
static _Atomic(uint64_t) g_helixFtracePid = 0ULL;

static inline uint64_t helixFtracePid(void) {
    uint64_t cached =
        atomic_load_explicit(&g_helixFtracePid, memory_order_relaxed);
    if (__builtin_expect(cached != 0ULL, 1)) {
        return cached;
    }
    pid_t pid = getpid();
    uint64_t pidVal = pid > 0 ? (uint64_t)pid : 0ULL;
    atomic_store_explicit(&g_helixFtracePid, pidVal, memory_order_relaxed);
    return pidVal;
}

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

static char *helixTraceCopyStrBounded(char *dst, char *end, const char *src) {
    if (src == NULL) {
        return dst;
    }
    while (*src != '\0' && dst < end) {
        *dst++ = *src++;
    }
    return dst;
}

static char *helixTraceWriteU64Bounded(char *dst, char *end, uint64_t value) {
    char tmp[24];
    int len = 0;
    do {
        tmp[len++] = (char)('0' + (value % 10ULL));
        value /= 10ULL;
    } while (value != 0ULL);
    while (len > 0 && dst < end) {
        *dst++ = tmp[--len];
    }
    return dst;
}

static char *helixTraceWriteHexBounded(char *dst, char *end, uintptr_t value) {
    static const char kHex[] = "0123456789abcdef";
    char tmp[sizeof(uintptr_t) * 2U];
    int len = 0;
    do {
        tmp[len++] = kHex[value & 0xFU];
        value >>= 4;
    } while (value != 0U);
    while (len > 0 && dst < end) {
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

static bool helixFtraceAcquireWriter(int *outFd) {
    if (__builtin_expect(
            atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire) < 0,
            1)) {
        return false;
    }
    uint32_t prev = atomic_fetch_add_explicit(&g_helixFtraceWriters, 1U,
                                              memory_order_acq_rel);
    if ((prev & HELIX_FTRACE_CLOSING_BIT) != 0U) {
        atomic_fetch_sub_explicit(&g_helixFtraceWriters, 1U,
                                  memory_order_release);
        return false;
    }
    int fd = atomic_load_explicit(&g_helixFtraceFd, memory_order_acquire);
    if (fd < 0) {
        atomic_fetch_sub_explicit(&g_helixFtraceWriters, 1U,
                                  memory_order_release);
        return false;
    }
    *outFd = fd;
    return true;
}

static void helixFtraceReleaseWriter(void) {
    atomic_fetch_sub_explicit(&g_helixFtraceWriters, 1U, memory_order_release);
}

static void helixFtraceWriteCounter(int fd, uint64_t pidVal, const char *name,
                                    uint64_t value) {
    char buf[128];
    char *end = buf + sizeof(buf) - 1U;
    char *p = buf;
    *p++ = 'C';
    *p++ = '|';
    p = helixTraceWriteU64Bounded(p, end, pidVal);
    if (p < end) {
        *p++ = '|';
    }
    p = helixTraceCopyStrBounded(p, end, name);
    if (p < end) {
        *p++ = '|';
    }
    p = helixTraceWriteU64Bounded(p, end, value);
    *p++ = '\n';
    helixTraceWriteFull(fd, buf, (size_t)(p - buf));
}

static void helixTraceWriteEvent(char kind, const char *name,
                                 const char *phaseName) {
    int fd = -1;
    if (!helixFtraceAcquireWriter(&fd)) {
        return;
    }
    char buf[160];
    char *end = buf + sizeof(buf) - 1U;
    char *p = buf;
    *p++ = kind;
    *p++ = '|';
    p = helixTraceWriteU64Bounded(p, end, helixFtracePid());
    if (kind == 'B' && name != NULL) {
        if (p < end) {
            *p++ = '|';
        }
        p = helixTraceCopyStrBounded(p, end, name);
        if (phaseName != NULL && phaseName[0] != '\0') {
            p = helixTraceCopyStrBounded(p, end, ":");
            p = helixTraceCopyStrBounded(p, end, phaseName);
        }
    }
    *p++ = '\n';
    helixTraceWriteFull(fd, buf, (size_t)(p - buf));
    helixFtraceReleaseWriter();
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
    if (atomic_load_explicit(&g_helixTraceForkDisabled, memory_order_acquire) !=
        0) {
        atomic_store_explicit(&g_helixTraceActiveMask, 0U,
                              memory_order_release);
        return;
    }
    pid_t pid = getpid();
    atomic_store_explicit(&g_helixFtracePid, pid > 0 ? (uint64_t)pid : 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixTraceStragglerNs,
                          helixTraceParseStragglerNs(), memory_order_relaxed);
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
    // Only the fork()-calling thread survives in the child process; permanently
    // fuse tracing OFF and reset parent lifecycle/writer counts directly
    // without waiting on vanished peers.
    atomic_store_explicit(&g_helixTraceForkDisabled, 1, memory_order_release);
    atomic_store_explicit(&g_helixFtracePid, 0ULL, memory_order_relaxed);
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

HELIX_INTERNAL bool HelixTrace_IsRecording(void) {
    return atomic_load_explicit(&g_helixTraceActiveMask,
                                memory_order_acquire) != 0U;
}

HELIX_INTERNAL void HelixTrace_StwBegin(const char *phaseName, uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStwBegin();
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('B', "HelixSTW_TTSP",
                             helixTraceSafePhase(phaseName));
    }
}

HELIX_INTERNAL void HelixTrace_StwStopped(const char *phaseName, uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStwStopped(phaseName);
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('E', NULL, NULL);
        helixTraceWriteEvent('B', "HelixSTW_Work",
                             helixTraceSafePhase(phaseName));
    }
}

HELIX_INTERNAL void
HelixTrace_TtspStraggler(uint64_t sid, const char *phaseName, uint64_t ttspNs,
                         uint64_t maxTargetWaitNs, uintptr_t threadHandle,
                         uint32_t firstActive, uint32_t mutatorCount) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStraggler(phaseName, ttspNs, maxTargetWaitNs,
                                 threadHandle, firstActive, mutatorCount);
    }
    if ((mask & HELIX_TRACE_MASK_OS) == 0U) {
        return;
    }
    int fd = -1;
    if (!helixFtraceAcquireWriter(&fd)) {
        return;
    }
    char buf[192];
    char *end = buf + sizeof(buf) - 1U;
    char *p = buf;
    *p++ = 'I';
    *p++ = '|';
    p = helixTraceWriteU64Bounded(p, end, helixFtracePid());
    p = helixTraceCopyStrBounded(p, end, "|HelixSTW_Straggler:");
    p = helixTraceCopyStrBounded(p, end, helixTraceSafePhase(phaseName));
    p = helixTraceCopyStrBounded(p, end, " ttsp_us=");
    p = helixTraceWriteU64Bounded(p, end, ttspNs / 1000ULL);
    p = helixTraceCopyStrBounded(p, end, " max_target_us=");
    p = helixTraceWriteU64Bounded(p, end, maxTargetWaitNs / 1000ULL);
    p = helixTraceCopyStrBounded(p, end, " tid=0x");
    p = helixTraceWriteHexBounded(p, end, threadHandle);
    p = helixTraceCopyStrBounded(p, end, " active=");
    p = helixTraceWriteU64Bounded(p, end, (uint64_t)firstActive);
    p = helixTraceCopyStrBounded(p, end, "/");
    p = helixTraceWriteU64Bounded(p, end, (uint64_t)mutatorCount);
    p = helixTraceCopyStrBounded(p, end, " ktid=");
    p = helixTraceWriteU64Bounded(p, end, (uint64_t)threadHandle);
    *p++ = '\n';
    helixTraceWriteFull(fd, buf, (size_t)(p - buf));
    helixFtraceReleaseWriter();
}

HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid, const char *phaseName,
                                      uint64_t ttspNs, uint64_t workNs,
                                      uint32_t freeRegions,
                                      uint32_t committedRegions,
                                      uint32_t pinnedRegions) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnStwEnd(phaseName, ttspNs, workNs, freeRegions,
                              committedRegions, pinnedRegions);
    }
    if ((mask & HELIX_TRACE_MASK_OS) == 0U) {
        return;
    }
    int fd = -1;
    if (!helixFtraceAcquireWriter(&fd)) {
        return;
    }
    uint64_t pidVal = helixFtracePid();
    // Emit a Perfetto/Systrace-visible instant summary record first (because
    // `E|<pid>` discards trailing fields in Perfetto's atrace parser), then
    // emit the matching `E|<pid>` slice close.
    char buf[160];
    char *end = buf + sizeof(buf) - 1U;
    char *p = buf;
    *p++ = 'I';
    *p++ = '|';
    p = helixTraceWriteU64Bounded(p, end, pidVal);
    p = helixTraceCopyStrBounded(p, end, "|HelixSTW_End:");
    p = helixTraceCopyStrBounded(p, end, helixTraceSafePhase(phaseName));
    p = helixTraceCopyStrBounded(p, end, " ttsp_us=");
    p = helixTraceWriteU64Bounded(p, end, ttspNs / 1000ULL);
    p = helixTraceCopyStrBounded(p, end, " work_us=");
    p = helixTraceWriteU64Bounded(p, end, workNs / 1000ULL);
    p = helixTraceCopyStrBounded(p, end, " free_reg=");
    p = helixTraceWriteU64Bounded(p, end, (uint64_t)freeRegions);
    p = helixTraceCopyStrBounded(p, end, " comm_reg=");
    p = helixTraceWriteU64Bounded(p, end, (uint64_t)committedRegions);
    p = helixTraceCopyStrBounded(p, end, " pinned_reg=");
    p = helixTraceWriteU64Bounded(p, end, (uint64_t)pinnedRegions);
    *p++ = '\n';
    helixTraceWriteFull(fd, buf, (size_t)(p - buf));

    char endBuf[32];
    char *eEnd = endBuf + sizeof(endBuf) - 1U;
    char *ep = endBuf;
    *ep++ = 'E';
    *ep++ = '|';
    ep = helixTraceWriteU64Bounded(ep, eEnd, pidVal);
    *ep++ = '\n';
    helixTraceWriteFull(fd, endBuf, (size_t)(ep - endBuf));
    helixFtraceReleaseWriter();
}

HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid) {
    (void)sid;
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnConcBegin(phase);
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('B', helixTraceConcName(phase), NULL);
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
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnConcEnd(phase);
    }
    if ((mask & HELIX_TRACE_MASK_OS) != 0U) {
        helixTraceWriteEvent('E', NULL, NULL);
    }
}

HELIX_INTERNAL void HelixTrace_RecordHeapCounters(uint64_t usedBytes,
                                                  uint64_t freeBytes,
                                                  uint64_t committedBytes,
                                                  uint64_t pinnedRegions) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnHeapCounters(usedBytes, freeBytes, committedBytes,
                                    pinnedRegions);
    }
    if ((mask & HELIX_TRACE_MASK_OS) == 0U) {
        return;
    }
    int fd = -1;
    if (!helixFtraceAcquireWriter(&fd)) {
        return;
    }
    uint64_t pidVal = helixFtracePid();
    helixFtraceWriteCounter(fd, pidVal, "HelixHeap_UsedKiB", usedBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixHeap_FreeKiB", freeBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixHeap_CommittedKiB",
                            committedBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixHeap_PinnedRegions",
                            pinnedRegions);
    helixFtraceReleaseWriter();
}

HELIX_INTERNAL void HelixTrace_RecordNativeMemoryCounters(
    uint64_t metaTotalBytes, uint64_t runtimeBufBytes, uint64_t diagBufBytes,
    uint64_t freeMuzzyBytes, uint64_t freeCleanBytes) {
    uint32_t mask =
        atomic_load_explicit(&g_helixTraceActiveMask, memory_order_acquire);
    if (__builtin_expect(mask == 0U, 1)) {
        return;
    }
    if ((mask & HELIX_TRACE_MASK_PERFETTO) != 0U) {
        helixPerfettoOnNativeMemoryCounters(metaTotalBytes, runtimeBufBytes,
                                            diagBufBytes, freeMuzzyBytes,
                                            freeCleanBytes);
    }
    if ((mask & HELIX_TRACE_MASK_OS) == 0U) {
        return;
    }
    int fd = -1;
    if (!helixFtraceAcquireWriter(&fd)) {
        return;
    }
    uint64_t pidVal = helixFtracePid();
    helixFtraceWriteCounter(fd, pidVal, "HelixMem_MetaKiB",
                            metaTotalBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixMem_RuntimeBufKiB",
                            runtimeBufBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixMem_DiagBufKiB",
                            diagBufBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixMem_FreeMuzzyKiB",
                            freeMuzzyBytes >> 10);
    helixFtraceWriteCounter(fd, pidVal, "HelixMem_FreeCleanKiB",
                            freeCleanBytes >> 10);
    helixFtraceReleaseWriter();
}

#endif // __APPLE__ / __linux__

#endif // defined(SCALANATIVE_GC_HELIX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
       // && (defined(__APPLE__) || defined(__linux__))

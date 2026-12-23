#if !defined(_WIN32)
#if defined(__APPLE__)
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE 1
#endif
#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#elif defined(__linux__)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE 1
#endif
#else
#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#endif
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixSynchronizer.h"
#include "HelixMutator.h"
#include "HelixHeap.h"
#include "shared/ScalaNativeGC.h"
#include "shared/Parsing.h"
#include "shared/Settings.h"
#include "shared/ThreadUtil.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/Time.h"
#include "stackOverflowGuards.h"
#include <errno.h>
#if defined(__linux__)
#include <limits.h>
#include <linux/futex.h>
#include <sys/syscall.h>
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
#if defined(__has_include)
#if __has_include(<linux/membarrier.h>)
#include <linux/membarrier.h>
#endif
#endif
#ifndef MEMBARRIER_CMD_QUERY
#define MEMBARRIER_CMD_QUERY 0
#endif
#ifndef MEMBARRIER_CMD_PRIVATE_EXPEDITED
#define MEMBARRIER_CMD_PRIVATE_EXPEDITED (1 << 3)
#endif
#ifndef MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
#define MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED (1 << 4)
#endif
#endif
#endif
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__linux__)
#include <limits.h>
#include <linux/futex.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

#if !defined(_WIN32)
bool HelixSynchronizer_IsAccessPermissionFault(int sig, int si_code) {
    if (sig == SIGSEGV)
        return si_code == SEGV_ACCERR;
#ifdef __APPLE__
    // Darwin XNU delivers KERN_PROTECTION_FAILURE on PROT_NONE pages as
    // SIGBUS with BUS_ADRERR (x86_64) or BUS_ADRALN / BUS_ADRERR (arm64),
    // while unmapped pages (KERN_INVALID_ADDRESS) deliver SIGSEGV/SEGV_MAPERR
    // and software signals deliver 0 / SI_USER / SI_QUEUE.
    if (sig == SIGBUS) {
#if defined(__aarch64__)
        return si_code == BUS_ADRERR || si_code == BUS_ADRALN;
#else
        return si_code == BUS_ADRERR;
#endif
    }
#endif
    return false;
}
#endif

_Alignas(HELIX_CACHE_LINE_SIZE)
    atomic_bool HelixSynchronizer_stopThreads = false;
_Alignas(HELIX_CACHE_LINE_SIZE) static mutex_t synchronizerLock;
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
// Read-mostly flag padded to a full cache line so STW writes to neighboring
// globals (stopThreads, synchronizerLock, telemetry) never invalidate mutator
// L1 caches on HelixMutatorThread_Admit's fast path.
HelixMembarrierFlag HelixSynchronizer_membarrier = {.enabled = false};

// Async-signal-safe raw syscall probe + registration + one-shot self-test.
// Returns true strictly when MEMBARRIER_CMD_PRIVATE_EXPEDITED is both
// registered and confirmed executable (zero chance of silent runtime fallback).
static bool helixProbeAndRegisterMembarrierSyscall(void) {
#ifdef SYS_membarrier
    int savedErrno = errno;
    const long needed = (long)(MEMBARRIER_CMD_PRIVATE_EXPEDITED |
                               MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED);
    long supported = syscall(SYS_membarrier, MEMBARRIER_CMD_QUERY, 0);
    bool ok = false;
    if (supported >= 0 && (supported & needed) == needed &&
        syscall(SYS_membarrier, MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED, 0) ==
            0 &&
        syscall(SYS_membarrier, MEMBARRIER_CMD_PRIVATE_EXPEDITED, 0) == 0) {
        ok = true;
    }
    errno = savedErrno;
    return ok;
#else
    return false;
#endif
}
#endif

bool HelixSynchronizer_IsMembarrierEnabled(void) {
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    return atomic_load_explicit(&HelixSynchronizer_membarrier.enabled,
                                memory_order_relaxed);
#else
    return false;
#endif
}

void HelixSynchronizer_AsymmetricHeavyBarrier(void) {
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&       \
    defined(SYS_membarrier)
    if (LIKELY(atomic_load_explicit(&HelixSynchronizer_membarrier.enabled,
                                    memory_order_relaxed))) {
        int savedErrno = errno;
        if (UNLIKELY(syscall(SYS_membarrier, MEMBARRIER_CMD_PRIVATE_EXPEDITED,
                             0) != 0)) {
            GC_LOG_ERROR("Helix GC: fatal membarrier(PRIVATE_EXPEDITED) "
                         "failure (errno=%d)",
                         errno);
            abort();
        }
        errno = savedErrno;
        return;
    }
#endif
    atomic_thread_fence(memory_order_seq_cst);
}

// Optional zero-overhead STW pause telemetry enabled only when GC_STATS_FILE
// is set in the environment. All formatting/flushing happens outside STW after
// mutators have already resumed.
typedef struct HelixStwRecord {
    uint64_t startNs;
    uint64_t ttspNs;
    uint64_t workNs;
    uint64_t totalNs;
    int phase;
    uint8_t youngActive;
    uint8_t oldActive;
} HelixStwRecord;

#define HELIX_STW_STATS_BATCH 32
#define HELIX_STW_STATS_EXIT_WAIT_MS 200ULL
static atomic_bool helixStwStatsEnabled = false;
static bool helixStwStatsAtExitRegistered = false;
static FILE *helixStwStatsFile = NULL;
static mutex_t helixStwStatsIoLock;
static HelixStwRecord helixStwBuf[HELIX_STW_STATS_BATCH];
static size_t helixStwBufCount = 0;
static bool helixCurStwRecording = false;
static uint64_t helixCurStwStartNs = 0;
static uint64_t helixCurStwStoppedNs = 0;

static const char *helixStwLabel(const HelixStwRecord *r) {
    if (r->phase == HELIX_PHASE_FULL_STW)
        return "full_stw";
    if (r->youngActive)
        return "young_stw";
    if (r->phase == HELIX_PHASE_OLD_EVAC_GROUP)
        return "old_group_stw";
    if (r->oldActive || r->phase == HELIX_PHASE_OLD_MARK)
        return "old_mark_stw";
    return "stw";
}

static void helixStwStatsWriteBatch(const HelixStwRecord *recs, size_t n) {
    if (n == 0)
        return;
    mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        for (size_t i = 0; i < n; i++) {
            fprintf(helixStwStatsFile, "stw_pause,%s,%llu,%llu,%llu,%llu\n",
                    helixStwLabel(&recs[i]),
                    (unsigned long long)recs[i].startNs,
                    (unsigned long long)recs[i].ttspNs,
                    (unsigned long long)recs[i].workNs,
                    (unsigned long long)recs[i].totalNs);
        }
        fflush(helixStwStatsFile);
    }
    mutex_unlock(&helixStwStatsIoLock);
}

NOINLINE void HelixSynchronizer_FlushStatsOnExit(void) {
    if (!atomic_load_explicit(&helixStwStatsEnabled, memory_order_acquire))
        return;

    // A Managed mutator entering atexit() (e.g. main() return or
    // Runtime.exit()) must enter Unmanaged BEFORE waiting on synchronizerLock.
    // Otherwise, a concurrent background GC thread holding synchronizerLock in
    // acquireCommonLocked() blocks waiting for this thread to reach a
    // safepoint, causing an AB-BA deadlock until the 60s safepoint timeout
    // aborts the process. Guard with !IsAtSafepoint(self) so an already
    // Unmanaged caller never overwrites registersBuffer concurrently with an
    // active STW root scan.
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && !HelixMutatorThread_IsAtSafepoint(self)) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
        atomic_thread_fence(memory_order_seq_cst);
    }

    HelixStwRecord tail[HELIX_STW_STATS_BATCH];
    size_t n = 0;
    bool locked = false;
    uint64_t startMs = (uint64_t)Time_current_millis();
    for (;;) {
        if (mutex_tryLock(&synchronizerLock)) {
            locked = true;
            break;
        }
        if ((uint64_t)Time_current_millis() - startMs >=
            HELIX_STW_STATS_EXIT_WAIT_MS) {
            break;
        }
        thread_yield();
    }

    if (locked) {
        atomic_store_explicit(&helixStwStatsEnabled, false,
                              memory_order_release);
        n = helixStwBufCount;
        if (n > 0) {
            memcpy(tail, helixStwBuf, n * sizeof(HelixStwRecord));
            helixStwBufCount = 0;
        }
        mutex_unlock(&synchronizerLock);
        helixStwStatsWriteBatch(tail, n);
    } else {
        // Pathological 3-way exit race (e.g. another Managed thread blocked on
        // libc's atexit lock while GC holds synchronizerLock): stop further
        // buffering without deadlocking process exit.
        atomic_store_explicit(&helixStwStatsEnabled, false,
                              memory_order_release);
    }

    mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        fflush(helixStwStatsFile);
        fclose(helixStwStatsFile);
        helixStwStatsFile = NULL;
    }
    mutex_unlock(&helixStwStatsIoLock);
}

static void lockSynchronizerSafely(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && !HelixMutatorThread_IsAtSafepoint(self)) {
        while (!mutex_tryLock(&synchronizerLock)) {
            Synchronizer_yield();
        }
    } else {
        mutex_lock(&synchronizerLock);
    }
#else
    mutex_lock(&synchronizerLock);
#endif
}

bool HelixSynchronizer_OpenStatsFile(const char *path) {
    if (path == NULL || path[0] == '\0')
        return false;
    FILE *f = fopen(path, "w");
    if (f == NULL) {
        GC_LOG_WARN("Helix GC: failed to open GC_STATS_FILE=%s", path);
        return false;
    }
    fprintf(f, "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n");
    fflush(f);

    if (atomic_load_explicit(&helixStwStatsEnabled, memory_order_acquire)) {
        HelixStwRecord prevTail[HELIX_STW_STATS_BATCH];
        size_t prevCount = 0;
        lockSynchronizerSafely();
        atomic_store_explicit(&helixStwStatsEnabled, false,
                              memory_order_release);
        prevCount = helixStwBufCount;
        if (prevCount > 0) {
            memcpy(prevTail, helixStwBuf, prevCount * sizeof(HelixStwRecord));
            helixStwBufCount = 0;
        }
        helixCurStwRecording = false;
        mutex_unlock(&synchronizerLock);
        helixStwStatsWriteBatch(prevTail, prevCount);
    }

    mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        fflush(helixStwStatsFile);
        fclose(helixStwStatsFile);
    }
    helixStwStatsFile = f;
    bool needAtExit = !helixStwStatsAtExitRegistered;
    if (needAtExit) {
        helixStwStatsAtExitRegistered = true;
    }
    mutex_unlock(&helixStwStatsIoLock);

    if (needAtExit) {
        atexit(HelixSynchronizer_FlushStatsOnExit);
    }

    lockSynchronizerSafely();
    helixStwBufCount = 0;
    helixCurStwRecording = false;
    atomic_store_explicit(&helixStwStatsEnabled, true, memory_order_release);
    mutex_unlock(&synchronizerLock);
    return true;
}

// Optional opt-in STW phase timing (GC_HELIX_STW_STATS=1).
// Uses relaxed atomics + fixed ring buffer, zero allocation, single atexit line.
#define HELIX_STW_PHASE_SAMPLE_CAP 4096U
atomic_bool HelixSynchronizer_stwPhaseStatsEnabled = false;
static bool helixStwPhaseAtExitRegistered = false;
static struct {
    atomic_uint_fast64_t count;
    atomic_uint_fast64_t totalNs;
    atomic_uint_fast64_t maxNs;
    atomic_uint_fast64_t samples[HELIX_STW_PHASE_SAMPLE_CAP];
} helixStwPhaseStats[HELIX_STW_PHASE_COUNT];

static int helixCompareU64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static void helixStwPhaseStatsDump(void) {
    static const char *const kNames[HELIX_STW_PHASE_COUNT] = {
        "park", "roots", "reloc"};
    if (!atomic_load_explicit(&HelixSynchronizer_stwPhaseStatsEnabled,
                              memory_order_relaxed)) {
        return;
    }
    fprintf(stderr, "[HelixStwStats]");
    uint64_t sorted[HELIX_STW_PHASE_SAMPLE_CAP];
    for (int p = 0; p < HELIX_STW_PHASE_COUNT; p++) {
        uint64_t n = atomic_load_explicit(&helixStwPhaseStats[p].count,
                                          memory_order_relaxed);
        uint64_t tot = atomic_load_explicit(&helixStwPhaseStats[p].totalNs,
                                            memory_order_relaxed);
        uint64_t mx = atomic_load_explicit(&helixStwPhaseStats[p].maxNs,
                                           memory_order_relaxed);
        uint64_t p99 = 0;
        if (n > 0) {
            size_t m = n < HELIX_STW_PHASE_SAMPLE_CAP
                           ? (size_t)n
                           : (size_t)HELIX_STW_PHASE_SAMPLE_CAP;
            for (size_t i = 0; i < m; i++) {
                sorted[i] = atomic_load_explicit(
                    &helixStwPhaseStats[p].samples[i], memory_order_relaxed);
            }
            qsort(sorted, m, sizeof(uint64_t), helixCompareU64);
            size_t idx = (size_t)((99ULL * (uint64_t)(m - 1)) / 100ULL);
            p99 = sorted[idx];
        }
        double totalMs = (double)tot / 1e6;
        double avgUs = n > 0 ? ((double)tot / (double)n) / 1e3 : 0.0;
        double p99Us = (double)p99 / 1e3;
        double maxUs = (double)mx / 1e3;
        fprintf(stderr,
                " %s(n=%llu, total=%.3fms, avg=%.1fus, p99=%.1fus, max=%.1fus)",
                kNames[p], (unsigned long long)n, totalMs, avgUs, p99Us, maxUs);
    }
    fprintf(stderr, "\n");
}

void HelixSynchronizer_RecordStwPhase(int phase, uint64_t elapsedNs) {
    if (phase < 0 || phase >= HELIX_STW_PHASE_COUNT) {
        return;
    }
    uint64_t idx = atomic_fetch_add_explicit(&helixStwPhaseStats[phase].count,
                                           1ULL, memory_order_relaxed);
    atomic_fetch_add_explicit(&helixStwPhaseStats[phase].totalNs, elapsedNs,
                              memory_order_relaxed);
    uint64_t curMax = atomic_load_explicit(&helixStwPhaseStats[phase].maxNs,
                                           memory_order_relaxed);
    while (elapsedNs > curMax &&
           !atomic_compare_exchange_weak_explicit(
               &helixStwPhaseStats[phase].maxNs, &curMax, elapsedNs,
               memory_order_relaxed, memory_order_relaxed)) {
    }
    atomic_store_explicit(
        &helixStwPhaseStats[phase].samples[idx % HELIX_STW_PHASE_SAMPLE_CAP],
        elapsedNs, memory_order_relaxed);
}

static void helixStwStatsInit(void) {
    mutex_init(&helixStwStatsIoLock);
    const char *path = getenv("GC_STATS_FILE");
    if (path != NULL && path[0] != '\0') {
        (void)HelixSynchronizer_OpenStatsFile(path);
    }
    const char *phaseEnv = getenv("GC_HELIX_STW_STATS");
    if (phaseEnv != NULL && phaseEnv[0] == '1') {
        atomic_store_explicit(&HelixSynchronizer_stwPhaseStatsEnabled, true,
                              memory_order_relaxed);
        if (!helixStwPhaseAtExitRegistered) {
            helixStwPhaseAtExitRegistered = true;
            atexit(helixStwPhaseStatsDump);
        }
    }
}

static void helixStwStatsAfterForkChild(void) {
    mutex_init(&helixStwStatsIoLock);
    atomic_store_explicit(&helixStwStatsEnabled, false, memory_order_release);
    atomic_store_explicit(&HelixSynchronizer_stwPhaseStatsEnabled, false,
                          memory_order_relaxed);
    helixStwStatsFile = NULL;
    helixStwBufCount = 0;
    helixCurStwRecording = false;
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED

_Alignas(HELIX_CACHE_LINE_SIZE)
    atomic_int HelixSynchronizer_lifecycleWaiters = 0;

static void diagnoseStuckThreads(MutatorThread *self, int activeCount) {
    GC_LOG_WARN("Helix GC: %d thread(s) not reaching safepoint:", activeCount);
    HelixMutatorThreads_ForEach(thread) {
        if (thread != self && !HelixMutatorThread_IsAtSafepoint(thread)) {
            bool alive = HelixMutatorThread_IsAlive(thread);
            GC_MutatorThreadState state =
                atomic_load_explicit(&thread->state, memory_order_acquire);
#ifdef _WIN32
            GC_LOG_WARN("  Thread id=%p, stackBottom=%p, state=%s, alive=%s",
                        (void *)thread->threadHandle,
#else
            GC_LOG_WARN("  Thread id=%lu, stackBottom=%p, state=%s, alive=%s",
                        (unsigned long)thread->thread,
#endif
                        (void *)thread->stackBottom,
                        state == GC_MutatorThreadState_Managed ? "Managed"
                                                               : "Unmanaged",
                        alive ? "yes" : "NO (zombie)");
        }
    }
}

static void suspendThreads(void);
#if !(defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS) && defined(__linux__))
static void resumeThreads(void);
#endif
static void waitForResumption(MutatorThread *selfThread);

#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
#include "shared/YieldPointTrap.h"
#include "shared/SafepointPollTrampoline.h"
#ifdef _WIN32
#include "StackTrace.h"
#include <errhandlingapi.h>
#else
#include <pthread.h>
#include <ucontext.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif
#if __has_include("../../SignalDiagnostics.h")
#include "../../SignalDiagnostics.h"
#define HELIX_HAS_SHARED_SIGNAL_DIAGNOSTICS 1
#endif
#endif

void **scalanative_GC_yieldpoint_trap = NULL;
static uintptr_t cachedTrapPageSize = 0;

static bool isTrapFault(const void *faultAddress, MutatorThread *self) {
    void **trap = scalanative_GC_yieldpoint_trap;
    if (self == NULL || faultAddress == NULL || trap == NULL) {
        return false;
    }
    uintptr_t pageSize = cachedTrapPageSize;
    if (UNLIKELY(pageSize == 0)) {
        pageSize = 4096;
    }
    return (((uintptr_t)faultAddress) / pageSize) ==
           (((uintptr_t)trap) / pageSize);
}

#ifdef _WIN32
static LONG WINAPI HelixSafepointTrapHandler(EXCEPTION_POINTERS *ex) {
    EXCEPTION_RECORD *record = ex->ExceptionRecord;
    if (record->ExceptionFlags == 0 &&
        record->ExceptionCode == EXCEPTION_ACCESS_VIOLATION &&
        isTrapFault((void *)(uintptr_t)record->ExceptionInformation[1],
                    currentMutatorThread)) {
        Synchronizer_yield();
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    return EXCEPTION_CONTINUE_SEARCH;
}
#else
static struct sigaction previousSigsegvHandler = {};
#ifdef __APPLE__
static struct sigaction previousSigbusHandler = {};
static sigset_t trapSignals;

static void unblockTrapSignals(void) {
    sigprocmask(SIG_UNBLOCK, &trapSignals, NULL);
}
#endif

static bool isSafepointTrapSignal(int sig) {
#ifdef __APPLE__
    return sig == SIGBUS || sig == SIGSEGV;
#else
    return sig == SIGSEGV;
#endif
}

static struct sigaction *previousHandlerFor(int sig) {
    if (sig == SIGSEGV)
        return &previousSigsegvHandler;
#ifdef __APPLE__
    if (sig == SIGBUS)
        return &previousSigbusHandler;
#endif
    return NULL;
}

#ifndef HELIX_HAS_SHARED_SIGNAL_DIAGNOSTICS
// Async-signal-safe fatal signal reporter matching PR #5082
// SignalDiagnostics.c: zero heap allocation, zero stdio locks, zero unwinding;
// writes bounded record directly to STDERR_FILENO, restores SIG_DFL, unblocks,
// and re-raises `sig` so the OS preserves the original signal exit status and
// core dump.
static atomic_flag helixSignalReporting = ATOMIC_FLAG_INIT;

static char *helixSigText(char *p, const char *s) {
    while (*s)
        *p++ = *s++;
    return p;
}

static char *helixSigNumber(char *p, uintptr_t value, unsigned base) {
    char digits[sizeof(uintptr_t) * 8];
    unsigned n = 0;
    do {
        digits[n++] = "0123456789abcdef"[value % base];
        value /= base;
    } while (value);
    while (n)
        *p++ = digits[--n];
    return p;
}

static char *helixSigHexField(char *p, const char *name, uintptr_t value) {
    return helixSigNumber(helixSigText(helixSigText(p, name), "0x"), value, 16);
}

__attribute__((noreturn)) static void
helixSignalFatal(int sig, siginfo_t *info, void *context, const void *mutator,
                 const void *trap, bool stopping) {
    if (atomic_flag_test_and_set_explicit(&helixSignalReporting,
                                          memory_order_relaxed)) {
        _exit(128 + sig);
    }
    uintptr_t pc = 0, sp = 0;
    ucontext_t *uc = (ucontext_t *)context;
    if (uc != NULL) {
#if defined(__linux__) && defined(__x86_64__)
        pc = (uintptr_t)uc->uc_mcontext.gregs[REG_RIP];
        sp = (uintptr_t)uc->uc_mcontext.gregs[REG_RSP];
#elif defined(__linux__) && defined(__aarch64__)
        pc = (uintptr_t)uc->uc_mcontext.pc;
        sp = (uintptr_t)uc->uc_mcontext.sp;
#elif defined(__APPLE__) && defined(__x86_64__)
        pc = (uintptr_t)uc->uc_mcontext->__ss.__rip;
        sp = (uintptr_t)uc->uc_mcontext->__ss.__rsp;
#elif defined(__APPLE__) && defined(__aarch64__)
        pc = (uintptr_t)uc->uc_mcontext->__ss.__pc;
        sp = (uintptr_t)uc->uc_mcontext->__ss.__sp;
#endif
    }
    char buffer[1024];
    char *p = helixSigText(buffer, "ScalaNative: fatal signal=");
    p = helixSigNumber(p, (unsigned)sig, 10);
    p = helixSigText(p, " code=");
    int code = info != NULL ? info->si_code : 0;
    if (code < 0)
        p = helixSigText(p, "-");
    p = helixSigNumber(
        p, code < 0 ? (uintptr_t)(-(intptr_t)code) : (uintptr_t)code, 10);
    bool fromSender = (code == SI_USER || code == SI_QUEUE);
#ifdef SI_TKILL
    fromSender = fromSender || (code == SI_TKILL);
#endif
    if (info != NULL && fromSender) {
        p = helixSigNumber(helixSigText(p, " sender_pid="),
                           (uintptr_t)info->si_pid, 10);
        p = helixSigNumber(helixSigText(p, " sender_uid="),
                           (uintptr_t)info->si_uid, 10);
    } else if (info != NULL && code > 0 && (sig == SIGSEGV || sig == SIGBUS)) {
        p = helixSigHexField(p, " address=", (uintptr_t)info->si_addr);
    }
    p = helixSigHexField(p, " pc=", pc);
    p = helixSigHexField(p, " sp=", sp);
    p = helixSigNumber(helixSigText(p, " pid="), (uintptr_t)getpid(), 10);
#ifdef __linux__
    p = helixSigNumber(helixSigText(p, " tid="), (uintptr_t)syscall(SYS_gettid),
                       10);
#endif
    p = helixSigHexField(p, " mutator=", (uintptr_t)mutator);
    p = helixSigHexField(p, " trap=", (uintptr_t)trap);
    p = helixSigNumber(helixSigText(p, " gc_stopping="), (uintptr_t)stopping,
                       10);
    p = helixSigText(p, "\n");
    ssize_t written = write(STDERR_FILENO, buffer, (size_t)(p - buffer));
    (void)written;

    struct sigaction action;
    memset(&action, 0, sizeof(action));
    action.sa_handler = SIG_DFL;
    sigemptyset(&action.sa_mask);
    sigaction(sig, &action, NULL);
    sigset_t mask;
    sigemptyset(&mask);
    sigaddset(&mask, sig);
    sigprocmask(SIG_UNBLOCK, &mask, NULL);
    raise(sig);
    _exit(128 + sig);
}
#endif

static void HelixSafepointTrapHandler(int sig, siginfo_t *siginfo, void *uap) {
    int old_errno = errno;
    if (isSelfSentSignal(siginfo) ||
        (isSafepointTrapSignal(sig) && siginfo != NULL &&
         siginfo->si_code != SI_USER &&
         scalanative_gc_safepoint_is_stale_fault_signal(uap))) {
        errno = old_errno;
        return;
    }
    MutatorThread *self = currentMutatorThread;
    // PR #5082: Require a genuine hardware access-permission fault
    // (SEGV_ACCERR / BUS_ACCERR) on the armed trap page. SEGV_MAPERR and
    // software signals (SI_USER / SI_QUEUE / SI_TKILL) are never safepoints.
    if (siginfo != NULL &&
        HelixSynchronizer_IsAccessPermissionFault(sig, siginfo->si_code) &&
        isTrapFault(siginfo->si_addr, self)) {
        if (!scalanative_gc_safepoint_prepare_redirect(uap, self)) {
            Synchronizer_yield();
        }
        errno = old_errno;
        return;
    }

    struct sigaction *prev = previousHandlerFor(sig);
    if (prev != NULL && prev->sa_handler != NULL) {
        void *h = prev->sa_handler;
        if (h != SIG_DFL && h != SIG_IGN && h != SIG_ERR &&
            h != (void *)HelixSafepointTrapHandler) {
            if (prev->sa_flags & SA_SIGINFO) {
                void (*fn)(int, siginfo_t *, void *) =
                    (void (*)(int, siginfo_t *, void *))prev->sa_sigaction;
                fn(sig, siginfo, uap);
                return;
            } else {
                prev->sa_handler(sig);
                return;
            }
        }
        if (h == SIG_IGN) {
            errno = old_errno;
            return;
        }
    }

    bool stopping = atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                         memory_order_relaxed);
#ifdef HELIX_HAS_SHARED_SIGNAL_DIAGNOSTICS
    scalanative_signal_fatal(sig, siginfo, uap, self,
                             (const void *)scalanative_GC_yieldpoint_trap,
                             stopping);
#else
    helixSignalFatal(sig, siginfo, uap, self,
                     (const void *)scalanative_GC_yieldpoint_trap, stopping);
#endif
}
#endif

static void setupTrapHandler(void) {
#ifdef _WIN32
    if (AddVectoredExceptionHandler(1, &HelixSafepointTrapHandler) == NULL) {
        GC_LOG_ERROR("Helix GC: Cannot setup safepoint handler");
        exit(GetLastError());
    }
#else
    struct sigaction sa;
    memset(&sa, 0, sizeof(struct sigaction));
    sigemptyset(&sa.sa_mask);
    sa.sa_sigaction = &HelixSafepointTrapHandler;
    sa.sa_flags = SA_SIGINFO | SA_RESTART;
    if (sigaction(SIGSEGV, &sa, &previousSigsegvHandler) == -1) {
        GC_LOG_ERROR("Helix GC: Failed to install SIGSEGV trap handler: %s",
                     strerror(errno));
        exit(errno);
    }
#ifdef __APPLE__
    sigemptyset(&trapSignals);
    sigaddset(&trapSignals, SIGBUS);
    sigaddset(&trapSignals, SIGSEGV);
    if (sigaction(SIGBUS, &sa, &previousSigbusHandler) == -1) {
        GC_LOG_ERROR("Helix GC: Failed to install SIGBUS trap handler: %s",
                     strerror(errno));
        exit(errno);
    }
#endif
#endif
}

#if defined(__linux__) || (defined(__APPLE__) && !defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS))
static _Atomic(uint32_t) g_helixResumeEpoch = 0U;
static _Atomic(uint32_t) g_helixResumeWaiters = 0U;
#endif

static void waitForResumption(MutatorThread *selfThread) {
#ifdef _WIN32
    if (WAIT_OBJECT_0 != WaitForSingleObject(selfThread->wakeupEvent, INFINITE))
        _Exit((int)GetLastError());
#elif defined(__linux__)
    (void)selfThread;
    int savedErrno = errno;
    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        uint32_t epoch =
            atomic_load_explicit(&g_helixResumeEpoch, memory_order_acquire);
        atomic_fetch_add_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_seq_cst);
        if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                  memory_order_acquire) ||
            atomic_load_explicit(&g_helixResumeEpoch, memory_order_acquire) !=
                epoch) {
            atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                      memory_order_relaxed);
            continue;
        }
        syscall(SYS_futex, &g_helixResumeEpoch, FUTEX_WAIT_PRIVATE, (int)epoch,
                NULL, NULL, 0);
        atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_relaxed);
    }
    errno = savedErrno;
#else
    int oldCancelState;
    pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &oldCancelState);
    pthread_mutex_lock(&selfThread->wakeupLock);
    while (!selfThread->wakeupPending)
        pthread_cond_wait(&selfThread->wakeupCond, &selfThread->wakeupLock);
    selfThread->wakeupPending = false;
    pthread_mutex_unlock(&selfThread->wakeupLock);
    pthread_setcancelstate(oldCancelState, NULL);
#endif
}

#if !defined(__linux__)
static void resumeOneThread(MutatorThread *thread) {
#ifdef _WIN32
    SetEvent(thread->wakeupEvent);
#else
    pthread_mutex_lock(&thread->wakeupLock);
    thread->wakeupPending = true;
    pthread_cond_signal(&thread->wakeupCond);
    pthread_mutex_unlock(&thread->wakeupLock);
#endif
}
#endif

static void suspendThreads(void) {
    atomic_store_explicit(&HelixSynchronizer_stopThreads, true,
                          memory_order_release);
    YieldPointTrap_resetTaskMachBadAccessPorts();
#ifdef __APPLE__
    unblockTrapSignals();
#endif
    YieldPointTrap_arm(scalanative_GC_yieldpoint_trap);
}

#if !defined(__linux__)
static void resumeThreads(void) {
    YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
#if defined(__linux__)
    atomic_fetch_add_explicit(&g_helixResumeEpoch, 1U, memory_order_seq_cst);
    uint32_t waiters =
        atomic_load_explicit(&g_helixResumeWaiters, memory_order_seq_cst);
    if (waiters > 0U) {
        syscall(SYS_futex, &g_helixResumeEpoch, FUTEX_WAKE_PRIVATE, INT_MAX,
                NULL, NULL, 0);
    }
#else
    atomic_thread_fence(memory_order_seq_cst);
    HelixMutatorThreads_ForEach(thread) {
        if (atomic_load_explicit(&thread->suspended, memory_order_acquire)) {
            resumeOneThread(thread);
        }
    }
#endif
}
#endif

#else // !SCALANATIVE_GC_USE_YIELDPOINT_TRAPS

#ifdef _WIN32
static HANDLE threadSuspensionEvent;
#elif defined(__linux__) || defined(__APPLE__)
// Lock-free single-epoch wake primitive for flag-poll mode: Linux private futex
// or macOS XNU __ulock_wait/__ulock_wake. Avoids mprotect TLB shootdown IPIs
// on park and avoids pthread_cond_broadcast mutex contention on STW release.
#if defined(__APPLE__)
#define HELIX_UL_COMPARE_AND_WAIT 1U
#define HELIX_ULF_WAKE_ALL 0x00000100U
#define HELIX_ULF_NO_ERRNO 0x01000000U
extern int __ulock_wait(uint32_t operation, void *addr, uint64_t value,
                        uint32_t timeout);
extern int __ulock_wake(uint32_t operation, void *addr, uint64_t wake_value);
#endif
static _Atomic(uint32_t) g_helixResumeEpoch = 0;
static _Atomic(uint32_t) g_helixResumeWaiters = 0;
#else
static struct {
    pthread_mutex_t lock;
    pthread_cond_t resume;
} threadSuspension;
#endif

static void waitForResumption(MutatorThread *selfThread) {
    (void)selfThread;
#ifdef _WIN32
    WaitForSingleObject(threadSuspensionEvent, INFINITE);
#elif defined(__linux__) || defined(__APPLE__)
    int savedErrno = errno;
    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        uint32_t epoch =
            atomic_load_explicit(&g_helixResumeEpoch, memory_order_acquire);
        atomic_fetch_add_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_seq_cst);
        if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                  memory_order_acquire) ||
            atomic_load_explicit(&g_helixResumeEpoch, memory_order_acquire) !=
                epoch) {
            atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                      memory_order_relaxed);
            continue;
        }
#if defined(__linux__)
        syscall(SYS_futex, &g_helixResumeEpoch, FUTEX_WAIT_PRIVATE, (int)epoch,
                NULL, NULL, 0);
#else
        __ulock_wait(HELIX_UL_COMPARE_AND_WAIT | HELIX_ULF_NO_ERRNO,
                     (void *)&g_helixResumeEpoch, (uint64_t)epoch, 0U);
#endif
        atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_relaxed);
    }
    errno = savedErrno;
#else
    pthread_mutex_lock(&threadSuspension.lock);
    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        pthread_cond_wait(&threadSuspension.resume, &threadSuspension.lock);
    }
    pthread_mutex_unlock(&threadSuspension.lock);
#endif
}

static void suspendThreads(void) {
#ifdef _WIN32
    ResetEvent(threadSuspensionEvent);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, true,
                          memory_order_release);
#elif defined(__linux__) || defined(__APPLE__)
    atomic_store_explicit(&HelixSynchronizer_stopThreads, true,
                          memory_order_release);
#else
    pthread_mutex_lock(&threadSuspension.lock);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, true,
                          memory_order_release);
    pthread_mutex_unlock(&threadSuspension.lock);
#endif
}

__attribute__((unused)) static void resumeThreads(void) {
#ifdef _WIN32
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
    SetEvent(threadSuspensionEvent);
#elif defined(__linux__) || defined(__APPLE__)
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
    atomic_fetch_add_explicit(&g_helixResumeEpoch, 1U, memory_order_seq_cst);
    uint32_t waiters =
        atomic_load_explicit(&g_helixResumeWaiters, memory_order_seq_cst);
    if (waiters > 0U) {
#if defined(__linux__)
        syscall(SYS_futex, &g_helixResumeEpoch, FUTEX_WAKE_PRIVATE, INT_MAX,
                NULL, NULL, 0);
#else
        __ulock_wake(HELIX_UL_COMPARE_AND_WAIT | HELIX_ULF_WAKE_ALL |
                         HELIX_ULF_NO_ERRNO,
                     (void *)&g_helixResumeEpoch, 0U);
#endif
    }
#else
    pthread_mutex_lock(&threadSuspension.lock);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
    pthread_cond_broadcast(&threadSuspension.resume);
    pthread_mutex_unlock(&threadSuspension.lock);
#endif
}

#endif // SCALANATIVE_GC_USE_YIELDPOINT_TRAPS

#ifndef _WIN32
static void prepareFork(void) {
    // Intentionally avoid blocking on internal GC locks in prepare() because
    // the calling thread or a vanished sibling may already hold them.
    // afterForkChild() defensively reinitializes locks, clears active GC
    // flags/queues/csetTable/cyclePinned, and completes deferred reclamation.
}

static void afterForkParent(void) {}

static void afterForkChild(void) {
    mutex_init(&synchronizerLock);
    helixStwStatsAfterForkChild();
#if !defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS) && !defined(__linux__) && !defined(__APPLE__)
    pthread_mutex_init(&threadSuspension.lock, NULL);
    pthread_cond_init(&threadSuspension.resume, NULL);
#endif
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_relaxed);
#if defined(__linux__) || (defined(__APPLE__) && !defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS))
    atomic_store_explicit(&g_helixResumeWaiters, 0U, memory_order_relaxed);
#endif
    atomic_store_explicit(&HelixSynchronizer_lifecycleWaiters, 0,
                          memory_order_relaxed);
    HelixMutatorThreads_AfterForkChild();
    HelixHeap_AfterForkChild(&helixHeap);
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
#if defined(__linux__)
    atomic_store_explicit(&g_helixResumeWaiters, 0U, memory_order_relaxed);
#endif
    if (scalanative_GC_yieldpoint_trap != NULL)
        YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
#endif
#if defined(__linux__)
    // Re-verify process-private expedited membarrier registration in the
    // forked child using only async-signal-safe raw syscalls.
    if (atomic_load_explicit(&HelixSynchronizer_membarrier.enabled,
                             memory_order_relaxed)) {
        atomic_store_explicit(&HelixSynchronizer_membarrier.enabled,
                              helixProbeAndRegisterMembarrierSyscall(),
                              memory_order_release);
    }
#endif
}
#endif

static bool reapTerminated(MutatorThread *self) {
    bool reaped = false;
    for (;;) {
        MutatorThread *dead = NULL;
        HelixMutatorThreads_ForEach(it) {
            if (it != self && !HelixMutatorThread_IsAtSafepoint(it) &&
                HelixMutatorThread_HasTerminated(it)) {
                dead = it;
                break;
            }
        }
        if (dead == NULL)
            return reaped;
        HelixMutatorThreads_UnlockRead();
        HelixMutatorThread_Reap(dead);
        HelixMutatorThreads_LockRead();
        reaped = true;
    }
}

void HelixSynchronizer_Init(void) {
    mutex_init(&synchronizerLock);
    helixStwStatsInit();
#if defined(__linux__)
    bool mbEnabled = false;
    if (Parse_Env_Or_Default_Long("GC_HELIX_MEMBARRIER", 1L) != 0L) {
        mbEnabled = helixProbeAndRegisterMembarrierSyscall();
    }
    atomic_store_explicit(&HelixSynchronizer_membarrier.enabled, mbEnabled,
                          memory_order_release);
    GC_LOG_DEBUG("Helix GC: Linux private-expedited membarrier %s",
                 mbEnabled ? "enabled" : "disabled (symmetric seq_cst fence)");
#endif
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    cachedTrapPageSize = getPageSize();
    scalanative_GC_yieldpoint_trap = YieldPointTrap_init();
    if (scalanative_GC_yieldpoint_trap == NULL)
        exit(1);
    YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
    setupTrapHandler();
#else
#ifdef _WIN32
    threadSuspensionEvent = CreateEvent(NULL, true, false, NULL);
    if (threadSuspensionEvent == NULL)
        exit(1);
#elif !defined(__linux__) && !defined(__APPLE__)
    if (pthread_mutex_init(&threadSuspension.lock, NULL) != 0 ||
        pthread_cond_init(&threadSuspension.resume, NULL) != 0) {
        exit(1);
    }
#endif
#endif
#ifndef _WIN32
    pthread_atfork(prepareFork, afterForkParent, afterForkChild);
#endif
}

// Short bounded spin counts before falling back to OS sleep/yield:
// - HELIX_STW_RESUME_SPIN_ITERS: mutator spin before registering as a
//   futex/condvar waiter (~1-5 us), letting sub-10 us Init/Finish STW pauses
//   resume mutators without kernel wakeups while keeping 0% idle CPU on longer
//   pauses and avoiding coordinator starvation on 1-2 vCPU containers.
// - HELIX_STW_POLL_SPIN_ITERS: coordinator TTSP/lifecycle spin (~1-3 us) before
//   issuing Time_current_millis() + sched_yield().
#define HELIX_STW_RESUME_SPIN_ITERS 128U
#define HELIX_STW_POLL_SPIN_ITERS 64U

NOINLINE void Synchronizer_yield(void) {
    SpillCalleeSavedRegisters();
    MutatorThread *self = currentMutatorThread;
    if (self == NULL)
        return;
    if (atomic_load_explicit(&self->state, memory_order_relaxed) !=
        GC_MutatorThreadState_Unmanaged) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
    atomic_thread_fence(memory_order_seq_cst);

    atomic_fetch_add_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_relaxed);
    // Spin briefly BEFORE setting `isWaiting = true` or incrementing
    // `g_helixResumeWaiters` so a fast STW release completes without touching
    // wakeupLock/wakeupPending (macOS/Windows) or issuing FUTEX_WAKE_PRIVATE
    // (Linux). Observing `stopThreads == false` with acquire establishes the
    // exact happens-before edge with HelixSynchronizer_Release's release store.
    for (uint32_t spin = 0; spin < HELIX_STW_RESUME_SPIN_ITERS; spin++) {
        if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                  memory_order_acquire)) {
            goto resumed;
        }
        Helix_CpuPause();
    }

    atomic_store_explicit(&self->isWaiting, true, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);

    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        waitForResumption(self);
    }
    atomic_store_explicit(&self->isWaiting, false, memory_order_release);

resumed:
    HelixMutatorThread_Admit(self);
    atomic_fetch_sub_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
}

static void awaitLifecycleWaiters(void) {
    for (uint32_t spin = 0; spin < HELIX_STW_POLL_SPIN_ITERS; spin++) {
        if (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                                 memory_order_acquire) <= 0) {
            return;
        }
        Helix_CpuPause();
    }
    if (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                             memory_order_acquire) <= 0) {
        return;
    }
    uint64_t start = Time_current_millis();
    while (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                                memory_order_acquire) > 0 &&
           Time_current_millis() - start < 100) {
        thread_yield();
    }
}

static void acquireCommonLocked(bool callerIsMutator) {
    awaitLifecycleWaiters();
    bool stwCsvOn =
        atomic_load_explicit(&helixStwStatsEnabled, memory_order_acquire);
    bool stwPhaseOn = atomic_load_explicit(
        &HelixSynchronizer_stwPhaseStatsEnabled, memory_order_relaxed);
    uint64_t parkStartNs = 0ULL;
    if (UNLIKELY(stwCsvOn || stwPhaseOn)) {
        parkStartNs = Time_current_nanos();
        if (stwCsvOn) {
            helixCurStwRecording = true;
            helixCurStwStartNs = parkStartNs;
        } else {
            helixCurStwRecording = false;
        }
    } else {
        helixCurStwRecording = false;
    }
    HelixMutatorThreads_LockRead();
    suspendThreads();
    // Asymmetric Dekker handshake paired with HelixMutatorThread_Admit's
    // HelixSynchronizer_AsymmetricFastBarrier(): issues a single process-wide
    // MEMBARRIER_CMD_PRIVATE_EXPEDITED IPI barrier (or symmetric seq_cst fence)
    // once per STW after setting stopThreads=true, ordering every mutator's
    // pre-barrier stackTop tag before our safepoint reads and making
    // stopThreads=true visible to all subsequent fast-path admissions.
    HelixSynchronizer_AsymmetricHeavyBarrier();

    MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
    if (self != NULL) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }

    bool pollTimed = false;
    uint64_t startTime = 0;
    uint64_t lastWarn = 0;
    uint64_t lastReap = 0;
    uint32_t pollSpins = 0U;
    int activeThreads;

    do {
        activeThreads = 0;
        HelixMutatorThreads_ForEach(it) {
            if (it != self && !HelixMutatorThread_IsAtSafepoint(it)) {
                activeThreads++;
            }
        }
        if (activeThreads > 0) {
            if (pollSpins < HELIX_STW_POLL_SPIN_ITERS) {
                pollSpins++;
                Helix_CpuPause();

                continue;
            }
            uint64_t now = Time_current_millis();
            if (UNLIKELY(!pollTimed)) {
                pollTimed = true;
                startTime = now;
                lastWarn = now;
                lastReap = now;
            }
            uint64_t elapsed = now - startTime;
            uint64_t warnMs = SharedSettings_WarningIntervalMs();
            uint64_t reapMs = warnMs > 0 ? warnMs : 1000;
            if (now - lastReap >= reapMs) {
                lastReap = now;
                if (reapTerminated(self))
                    continue;
            }
            if (warnMs > 0 && now - lastWarn >= warnMs) {
                lastWarn = now;
                GC_LOG_WARN("Helix GC: waiting for %d mutator(s) to reach "
                            "safepoint (%.1fs)",
                            activeThreads, elapsed / 1000.0);
                diagnoseStuckThreads(self, activeThreads);
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
                YieldPointTrap_resetTaskMachBadAccessPorts();
#endif
            }
            if (SharedSettings_TimeoutMs() > 0 &&
                elapsed >= SharedSettings_TimeoutMs()) {
                GC_LOG_ERROR("Helix GC: Fatal safepoint timeout after %.1fs",
                             elapsed / 1000.0);
                abort();
            }
#if defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS) && defined(__APPLE__)
            unblockTrapSignals();
#endif
            thread_yield();
        }
    } while (activeThreads > 0);
    if (UNLIKELY(helixCurStwRecording || stwPhaseOn)) {
        uint64_t stoppedNs = Time_current_nanos();
        if (helixCurStwRecording) {
            helixCurStwStoppedNs = stoppedNs;
        }
        if (stwPhaseOn && stoppedNs >= parkStartNs) {
            HelixSynchronizer_RecordStwPhase(HELIX_STW_PHASE_PARK,
                                             stoppedNs - parkStartNs);
        }
    }
}

bool HelixSynchronizer_Acquire(void) {
    if (!mutex_tryLock(&synchronizerLock)) {
        Synchronizer_yield();
        return false;
    }
    acquireCommonLocked(true);
    return true;
}

void HelixSynchronizer_AcquireBlocking(bool callerIsMutator) {
    if (callerIsMutator) {
        while (!mutex_tryLock(&synchronizerLock)) {
            Synchronizer_yield();
        }
    } else {
        mutex_lock(&synchronizerLock);
    }
    acquireCommonLocked(callerIsMutator);
}

void HelixSynchronizer_Release(bool callerIsMutator) {
    MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
#ifdef GC_ASSERTIONS
    // PR #5766 invariant: no mutator may have entered Managed state while
    // HelixSynchronizer_stopThreads was true during this STW pause.
    HelixMutatorThreads_ForEach(it) {
        if (it != self) {
            assert(atomic_load_explicit(&it->state, memory_order_acquire) ==
                   GC_MutatorThreadState_Unmanaged);
        }
    }
#endif
#if defined(__linux__) || (defined(__APPLE__) && !defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS))
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
#endif
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
    atomic_fetch_add_explicit(&g_helixResumeEpoch, 1U, memory_order_seq_cst);
    uint32_t deferredFutexWaiters =
        atomic_load_explicit(&g_helixResumeWaiters, memory_order_seq_cst);
#else
    resumeThreads();
#endif
    if (self != NULL) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
    }
    HelixMutatorThreads_UnlockRead();
    HelixStwRecord flushBatch[HELIX_STW_STATS_BATCH];
    size_t flushCount = 0;
    if (UNLIKELY(helixCurStwRecording &&
                 atomic_load_explicit(&helixStwStatsEnabled,
                                      memory_order_acquire))) {
        uint64_t endNs = Time_current_nanos();
        uint64_t sNs = helixCurStwStartNs;
        uint64_t pNs = helixCurStwStoppedNs;
        HelixStwRecord rec;
        rec.startNs = sNs;
        rec.ttspNs = pNs >= sNs ? (pNs - sNs) : 0ULL;
        rec.workNs = endNs >= pNs ? (endNs - pNs) : 0ULL;
        rec.totalNs = endNs >= sNs ? (endNs - sNs) : 0ULL;
        rec.phase =
            atomic_load_explicit(&helixHeap.phase, memory_order_relaxed);
        rec.youngActive =
            atomic_load_explicit(&helixHeap.youngGcActive, memory_order_relaxed)
                ? 1U
                : 0U;
        rec.oldActive =
            atomic_load_explicit(&helixHeap.oldGcActive, memory_order_relaxed)
                ? 1U
                : 0U;
        helixStwBuf[helixStwBufCount++] = rec;
        if (helixStwBufCount >= HELIX_STW_STATS_BATCH) {
            memcpy(flushBatch, helixStwBuf,
                   helixStwBufCount * sizeof(HelixStwRecord));
            flushCount = helixStwBufCount;
            helixStwBufCount = 0;
        }
    }
    helixCurStwRecording = false;
    mutex_unlock(&synchronizerLock);
#if defined(__linux__) || (defined(__APPLE__) && !defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS))
    // Issue wake strictly after releasing both MutatorThreads read lock and
    // synchronizerLock so woken mutators never immediately block on locks still
    // held by a preempted GC thread.
    if (deferredFutexWaiters > 0U) {
#if defined(__linux__)
        syscall(SYS_futex, &g_helixResumeEpoch, FUTEX_WAKE_PRIVATE, INT_MAX,
                NULL, NULL, 0);
#else
        __ulock_wake(HELIX_UL_COMPARE_AND_WAIT | HELIX_ULF_WAKE_ALL |
                         HELIX_ULF_NO_ERRNO,
                     (void *)&g_helixResumeEpoch, 0U);
#endif
    }
#endif
    if (UNLIKELY(flushCount > 0)) {
        helixStwStatsWriteBatch(flushBatch, flushCount);
    }
}

#else // !SCALANATIVE_MULTITHREADING_ENABLED

void HelixSynchronizer_Init(void) {
    mutex_init(&synchronizerLock);
    helixStwStatsInit();
}

NOINLINE void Synchronizer_yield(void) {}

bool HelixSynchronizer_Acquire(void) {
    mutex_lock(&synchronizerLock);
    if (UNLIKELY(atomic_load_explicit(&helixStwStatsEnabled,
                                      memory_order_acquire))) {
        helixCurStwRecording = true;
        helixCurStwStartNs = Time_current_nanos();
        helixCurStwStoppedNs = helixCurStwStartNs;
    } else {
        helixCurStwRecording = false;
    }
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
    }
    return true;
}

void HelixSynchronizer_AcquireBlocking(bool callerIsMutator) {
    mutex_lock(&synchronizerLock);
    if (UNLIKELY(atomic_load_explicit(&helixStwStatsEnabled,
                                      memory_order_acquire))) {
        helixCurStwRecording = true;
        helixCurStwStartNs = Time_current_nanos();
        helixCurStwStoppedNs = helixCurStwStartNs;
    } else {
        helixCurStwRecording = false;
    }
    if (callerIsMutator && currentMutatorThread != NULL) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
    }
}

void HelixSynchronizer_Release(bool callerIsMutator) {
    if (callerIsMutator && currentMutatorThread != NULL) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Managed);
    }
    HelixStwRecord flushBatch[HELIX_STW_STATS_BATCH];
    size_t flushCount = 0;
    if (UNLIKELY(helixCurStwRecording &&
                 atomic_load_explicit(&helixStwStatsEnabled,
                                      memory_order_acquire))) {
        uint64_t endNs = Time_current_nanos();
        uint64_t sNs = helixCurStwStartNs;
        HelixStwRecord rec;
        rec.startNs = sNs;
        rec.ttspNs = 0ULL;
        rec.workNs = endNs >= sNs ? (endNs - sNs) : 0ULL;
        rec.totalNs = rec.workNs;
        rec.phase =
            atomic_load_explicit(&helixHeap.phase, memory_order_relaxed);
        rec.youngActive =
            atomic_load_explicit(&helixHeap.youngGcActive, memory_order_relaxed)
                ? 1U
                : 0U;
        rec.oldActive =
            atomic_load_explicit(&helixHeap.oldGcActive, memory_order_relaxed)
                ? 1U
                : 0U;
        helixStwBuf[helixStwBufCount++] = rec;
        if (helixStwBufCount >= HELIX_STW_STATS_BATCH) {
            memcpy(flushBatch, helixStwBuf,
                   helixStwBufCount * sizeof(HelixStwRecord));
            flushCount = helixStwBufCount;
            helixStwBufCount = 0;
        }
    }
    helixCurStwRecording = false;
    mutex_unlock(&synchronizerLock);
    if (UNLIKELY(flushCount > 0)) {
        helixStwStatsWriteBatch(flushBatch, flushCount);
    }
}

#endif // SCALANATIVE_MULTITHREADING_ENABLED

#endif // SCALANATIVE_GC_HELIX

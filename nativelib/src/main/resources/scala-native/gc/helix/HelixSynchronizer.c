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
#elif defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) ||   \
    defined(__DragonFly__)
// BSD libc headers expose full POSIX.1-2008 plus native BSD extensions
// (<sys/umtx.h>, <sys/futex.h>, ucontext_t) by default; forcing _XOPEN_SOURCE
// suppresses __BSD_VISIBLE / _NETBSD_SOURCE and hides those headers.
#else
#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#endif
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixStackWatermark.h"
#include "HelixSynchronizer.h"
#include "HelixMutator.h"
#include "HelixHeap.h"
#include "HelixRoots.h"
#include "HelixAllocProfile.h"
#include "HelixSwar.h"
#include "HelixTrace.h"
#include "HelixVerify.h"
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
#if defined(__has_include)
#if __has_include(<linux/futex.h>)
#include <linux/futex.h>
#endif
#else
#include <linux/futex.h>
#endif
#ifndef FUTEX_WAIT
#define FUTEX_WAIT 0
#endif
#ifndef FUTEX_WAKE
#define FUTEX_WAKE 1
#endif
#ifndef FUTEX_PRIVATE_FLAG
#define FUTEX_PRIVATE_FLAG 128
#endif
#ifndef FUTEX_WAIT_PRIVATE
#define FUTEX_WAIT_PRIVATE (FUTEX_WAIT | FUTEX_PRIVATE_FLAG)
#endif
#ifndef FUTEX_WAKE_PRIVATE
#define FUTEX_WAKE_PRIVATE (FUTEX_WAKE | FUTEX_PRIVATE_FLAG)
#endif
#include <sys/syscall.h>
#elif defined(__FreeBSD__)
#include <limits.h>
#include <sys/types.h>
#if defined(__has_include)
#if __has_include(<sys/umtx.h>)
#include <sys/umtx.h>
#if defined(UMTX_OP_WAIT_UINT_PRIVATE) && defined(UMTX_OP_WAKE_PRIVATE)
#define HELIX_FREEBSD_HAS_UMTX 1
#endif
#endif
#endif
#elif defined(__OpenBSD__)
#include <limits.h>
#include <sys/time.h>
#if defined(__has_include)
#if __has_include(<sys/futex.h>)
#include <sys/futex.h>
#if defined(FUTEX_WAIT) && defined(FUTEX_WAKE)
#define HELIX_OPENBSD_HAS_FUTEX 1
#endif
#endif
#endif
#elif defined(__APPLE__) && defined(__has_include)
#if __has_include(<os/os_sync_wait_on_address.h>)
#include <os/os_sync_wait_on_address.h>
#define HELIX_APPLE_HAS_OS_SYNC_WAIT 1
#endif
#endif
#if defined(__linux__) || defined(HELIX_FREEBSD_HAS_UMTX) ||                   \
    defined(HELIX_OPENBSD_HAS_FUTEX)
#define HELIX_SYNC_BUCKET_WAIT_ALWAYS 1
#endif
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS) ||                                  \
    defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
#define HELIX_SYNC_HAS_BUCKET_WAIT 1
#endif
#if defined(__linux__)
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
#if !defined(_WIN32) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
#include <pthread.h>
#include <unistd.h>
#endif

// Async-signal-safety iron law on BOTH 64-bit and 32-bit multithreaded targets:
// every atomic flag, futex word, and pointer read/written inside POSIX signal
// safepoint handlers (`HelixSafepointTrapHandler`, `Synchronizer_yield`,
// `HelixMutatorThread_SwitchState/Admit`, `afterForkChild`) MUST be hardware
// lock-free (never backed by libatomic spinlocks that deadlock signal
// handlers).
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
_Static_assert(ATOMIC_BOOL_LOCK_FREE == 2,
               "Helix safepoint boolean atomics must be always lock-free");
_Static_assert(ATOMIC_INT_LOCK_FREE == 2,
               "Helix 32-bit futex/lifecycle atomics must be always lock-free");
_Static_assert(ATOMIC_POINTER_LOCK_FREE == 2,
               "Helix stackTop/pointer atomics must be always lock-free");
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

static inline uintptr_t helixCrashStripPac(uintptr_t pc) {
#if defined(__aarch64__)
    // xpaclri is a hint instruction: no-op on cores without pointer auth.
    register uintptr_t x30 __asm__("x30") = pc;
    __asm__("hint #7" : "+r"(x30));
    return x30;
#else
    return pc;
#endif
}

NO_SANITIZE size_t HelixSynchronizer_WalkCrashFrames(uintptr_t pc, uintptr_t fp,
                                                     uintptr_t stackLow,
                                                     uintptr_t stackHigh,
                                                     uintptr_t *outIps,
                                                     size_t maxFrames) {
    if (outIps == NULL || maxFrames == 0U) {
        return 0U;
    }
    size_t count = 0U;
    uintptr_t cleanPc = helixCrashStripPac(pc);
    if (cleanPc != 0U) {
        outIps[count++] = cleanPc;
    }
    const size_t recordBytes = 2U * sizeof(uintptr_t);
    if (stackLow >= stackHigh || (stackHigh - stackLow) < recordBytes) {
        return count;
    }
    const uintptr_t maxValidFp = stackHigh - recordBytes;
    const uintptr_t alignMask = (uintptr_t)(sizeof(uintptr_t) - 1U);
    while (count < maxFrames && fp != 0U) {
        if ((fp & alignMask) != 0U || fp < stackLow || fp > maxValidFp) {
            break;
        }
        uintptr_t record[2];
        HELIX_NOSAN_LOAD_WORDS(record, (const void *)fp, 2U);
        uintptr_t nextFp = record[0];
        uintptr_t retAddr = helixCrashStripPac(record[1]);
        if (retAddr == 0U) {
            break;
        }
        outIps[count++] = retAddr;
        if (nextFp <= fp) {
            break;
        }
        fp = nextFp;
    }
    return count;
}
#endif

_Alignas(HELIX_CACHE_LINE_SIZE)
    atomic_bool HelixSynchronizer_stopThreads = false;
_Alignas(HELIX_CACHE_LINE_SIZE)
    atomic_bool HelixSynchronizer_ttspActive = false;
_Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t)
    HelixSynchronizer_safepointAction = 0U;
_Alignas(HELIX_CACHE_LINE_SIZE) static helix_mutex_t synchronizerLock;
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

// Wave K4: Zero-allocation always-on seqlock STW pause ring (64 entries x 10
// atomic uint64_t fields — strictly C11/TSan data-race-free for lock-free
// concurrent readers).
_Static_assert(HELIX_PAUSE_INFO_RING_CAP > 0U &&
                   (HELIX_PAUSE_INFO_RING_CAP &
                    (HELIX_PAUSE_INFO_RING_CAP - 1U)) == 0U,
               "HELIX_PAUSE_INFO_RING_CAP must be a non-zero power of two");

typedef struct HelixPauseInfoSlot {
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) seq;
    _Atomic(uint64_t) fields[HELIX_PAUSE_INFO_FIELD_COUNT];
} HelixPauseInfoSlot;

static HelixPauseInfoSlot helixPauseRing[HELIX_PAUSE_INFO_RING_CAP];
_Alignas(HELIX_CACHE_LINE_SIZE) static atomic_uint_fast64_t
    helixPauseRingCount = 0ULL;

static void helixResetSafepointActionBits(void) {
    // Clear transient STOP/SATB bits while keeping STRESS synchronized with
    // `helixHeap.stressMode` (`HelixHeap_Init` initializes it before
    // `HelixSynchronizer_Init`; `HelixHeap_AfterForkChild` resets it to
    // `HELIX_STRESS_NONE` before `afterForkChild` calls this helper).
    uint32_t initialAction =
        (atomic_load_explicit(&helixHeap.stressMode, memory_order_relaxed) ==
         (uint8_t)HELIX_STRESS_UNIQUE_STACK)
            ? HELIX_SP_ACTION_STRESS
            : 0U;
    atomic_store_explicit(&HelixSynchronizer_safepointAction, initialAction,
                          memory_order_release);
}

static void helixRecordPauseInfoLocked(const HelixStwRecord *rec)
    HELIX_REQUIRES(synchronizerLock) {
    uint64_t nextSeq =
        atomic_load_explicit(&helixPauseRingCount, memory_order_relaxed) + 1ULL;
    size_t idx = (size_t)((nextSeq - 1ULL) & (HELIX_PAUSE_INFO_RING_CAP - 1U));
    HelixPauseInfoSlot *slot = &helixPauseRing[idx];
    uint32_t s = atomic_load_explicit(&slot->seq, memory_order_relaxed);
    atomic_store_explicit(&slot->seq, s + 1U, memory_order_relaxed);
    atomic_thread_fence(memory_order_release);

    // Load `freeRegionCount` before `heapCommittedBytes` with acquire ordering
    // and clamp `freeBytes <= committedBytes` so concurrent heap expansion or
    // decay never produces an inverted snapshot.
    uint64_t freeBytes = (uint64_t)atomic_load_explicit(
                             &helixHeap.freeRegionCount, memory_order_acquire) *
                         (uint64_t)helixHeap.regionSize;
    uint64_t committedBytes = (uint64_t)atomic_load_explicit(
        &helixHeap.heapCommittedBytes, memory_order_acquire);
    if (freeBytes > committedBytes) {
        freeBytes = committedBytes;
    }
    uint64_t pinnedRegions = (uint64_t)atomic_load_explicit(
        &helixHeap.lastYoungPinnedRegions, memory_order_relaxed);
    uint64_t flags =
        (rec->youngActive ? 1ULL : 0ULL) | (rec->oldActive ? 2ULL : 0ULL);

    atomic_store_explicit(&slot->fields[0], nextSeq, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[1], rec->startNs, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[2], rec->ttspNs, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[3], rec->workNs, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[4], rec->totalNs, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[5], (uint64_t)(uint32_t)rec->phase,
                          memory_order_relaxed);
    atomic_store_explicit(&slot->fields[6], flags, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[7], freeBytes, memory_order_relaxed);
    atomic_store_explicit(&slot->fields[8], committedBytes,
                          memory_order_relaxed);
    atomic_store_explicit(&slot->fields[9], pinnedRegions,
                          memory_order_relaxed);

    atomic_store_explicit(&slot->seq, s + 2U, memory_order_release);
    atomic_store_explicit(&helixPauseRingCount, nextSeq, memory_order_release);
    HelixTrace_RecordHeapCounters(committedBytes - freeBytes, freeBytes,
                                  committedBytes, pinnedRegions);
    if (UNLIKELY(HelixTrace_IsRecording())) {
        uint64_t metaTotal = 0ULL;
        for (uint32_t c = (uint32_t)HELIX_BACKING_CAT_REGION_TABLE;
             c < (uint32_t)HELIX_BACKING_CAT_COUNT; c++) {
            metaTotal += atomic_load_explicit(
                &helixHeap.backingCategoryBytes[c], memory_order_relaxed);
        }
        uint64_t rSize = (uint64_t)helixHeap.regionSize;
        uint64_t muzzyBytes =
            (uint64_t)atomic_load_explicit(&helixHeap.freeMuzzyRegionCount,
                                           memory_order_relaxed) *
            rSize;
        uint64_t cleanBytes =
            (uint64_t)atomic_load_explicit(&helixHeap.freeCleanRegionCount,
                                           memory_order_relaxed) *
            rSize;
        if (muzzyBytes > freeBytes) {
            muzzyBytes = freeBytes;
        }
        if (cleanBytes > (freeBytes - muzzyBytes)) {
            cleanBytes = freeBytes - muzzyBytes;
        }
        HelixTrace_RecordNativeMemoryCounters(
            metaTotal, HelixFootprint_RuntimeCombinedCurrentBytes(),
            HelixFootprint_BucketCurrentBytes(
                HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS),
            muzzyBytes, cleanBytes);
    }
}

size_t HelixSynchronizer_GetPauseInfoCount(void) {
    uint64_t total =
        atomic_load_explicit(&helixPauseRingCount, memory_order_acquire);
    return (total > (uint64_t)SIZE_MAX) ? SIZE_MAX : (size_t)total;
}

bool HelixSynchronizer_GetPauseInfo(size_t recentIndex, uint64_t *outFields,
                                    size_t fieldCount) {
    if (outFields == NULL || fieldCount == 0U ||
        recentIndex >= HELIX_PAUSE_INFO_RING_CAP) {
        return false;
    }
    uint64_t total =
        atomic_load_explicit(&helixPauseRingCount, memory_order_acquire);
    if (total == 0ULL || (uint64_t)recentIndex >= total) {
        return false;
    }
    uint64_t targetSeq = total - (uint64_t)recentIndex;
    size_t idx =
        (size_t)((targetSeq - 1ULL) & (HELIX_PAUSE_INFO_RING_CAP - 1U));
    const HelixPauseInfoSlot *slot = &helixPauseRing[idx];
    uint64_t tmp[HELIX_PAUSE_INFO_FIELD_COUNT];
    for (int attempt = 0; attempt < 8; attempt++) {
        uint32_t s1 = atomic_load_explicit(&slot->seq, memory_order_acquire);
        if ((s1 & 1U) != 0U) {
            Helix_CpuPause();
            continue;
        }
        // C11/RC11 seqlock soundness: each payload load uses `acquire` so
        // reading any field written after the writer's `fence(release)`
        // establishes fence-atomic synchronization and guarantees `s2` observes
        // the odd sequence bump (zero extra cost on x86_64).
        for (size_t f = 0U; f < HELIX_PAUSE_INFO_FIELD_COUNT; f++) {
            tmp[f] =
                atomic_load_explicit(&slot->fields[f], memory_order_acquire);
        }
        uint32_t s2 = atomic_load_explicit(&slot->seq, memory_order_acquire);
        if (s1 == s2) {
            if (tmp[0] != targetSeq) {
                return false;
            }
            size_t n = fieldCount < HELIX_PAUSE_INFO_FIELD_COUNT
                           ? fieldCount
                           : HELIX_PAUSE_INFO_FIELD_COUNT;
            for (size_t f = 0U; f < n; f++) {
                outFields[f] = tmp[f];
            }
            for (size_t f = n; f < fieldCount; f++) {
                outFields[f] = 0ULL;
            }
            return true;
        }
    }
    return false;
}

void HelixSynchronizer_ResetPauseInfo(void) {
    atomic_store_explicit(&helixPauseRingCount, 0ULL, memory_order_relaxed);
    for (size_t i = 0U; i < HELIX_PAUSE_INFO_RING_CAP; i++) {
        atomic_store_explicit(&helixPauseRing[i].seq, 0U, memory_order_relaxed);
        for (size_t f = 0U; f < HELIX_PAUSE_INFO_FIELD_COUNT; f++) {
            atomic_store_explicit(&helixPauseRing[i].fields[f], 0ULL,
                                  memory_order_relaxed);
        }
    }
}

#define HELIX_STW_STATS_BATCH 32
#define HELIX_STW_STATS_FLUSH_INTERVAL_NS 250000000ULL
#define HELIX_STW_STATS_EXIT_WAIT_MS 200ULL
static atomic_bool helixStwStatsEnabled = false;
static atomic_size_t helixStwBufPending = 0U;
static helix_mutex_t helixStwStatsIoLock;
static bool
    helixStwStatsAtExitRegistered HELIX_GUARDED_BY(helixStwStatsIoLock) = false;
static FILE *helixStwStatsFile HELIX_GUARDED_BY(helixStwStatsIoLock) = NULL;
static HelixStwRecord
    helixStwBuf[HELIX_STW_STATS_BATCH] HELIX_GUARDED_BY(synchronizerLock);
static size_t helixStwBufCount HELIX_GUARDED_BY(synchronizerLock) = 0;
static uint64_t
    helixStwStatsLastFlushNs HELIX_GUARDED_BY(synchronizerLock) = 0ULL;
// Threads that took records out of `helixStwBuf` under synchronizerLock and
// have not written them yet. The exit flush waits for them before it closes
// the file, or their records would be lost.
static atomic_uint helixStwStatsWriters = 0U;
static uint64_t helixCurStwStartNs HELIX_GUARDED_BY(synchronizerLock) = 0;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static uint64_t helixCurStwStoppedNs HELIX_GUARDED_BY(synchronizerLock) = 0;
#endif
static uint64_t helixDiagSlowStwNs = 0ULL;
static uint64_t helixDiagSlowStallNs = 0ULL;
static bool helixCurTraceActive HELIX_GUARDED_BY(synchronizerLock) = false;
static uint64_t helixCurTraceSid HELIX_GUARDED_BY(synchronizerLock) = 0ULL;
static const char *
    helixCurTracePhaseName HELIX_GUARDED_BY(synchronizerLock) = "stw";
#ifdef SCALANATIVE_MULTITHREADING_ENABLED

typedef struct HelixStwDiagBreakdown {
    bool active;
    uint64_t lockNs;
    uint64_t suspendNs;
    uint64_t machResetNs;
    uint64_t armNs;
    uint64_t heavyNs;
    uint64_t pollNs;
    uint64_t maxTargetWaitNs;
    uint64_t stwJoinWaitNs;
    uint64_t ttspNs;
    uint64_t workNs;
    uint64_t preRelNs;
    uint64_t disarmNs;
    uint64_t wakeNs;
    uint64_t postNs;
    uint32_t firstActive;
    uint32_t mutatorCount;
    uint32_t pollYields;
    uint32_t wokeCount;
    uint32_t wokeBuckets;
    uint32_t stwWorkers;
    uint32_t reclaimDrains;
    uint32_t reclaimSteals;
    uint32_t freeRegions;
    uint32_t committedRegions;
    int concWorkers;
    int stalledMutators;
    int chasing;
    int phase;
    uint8_t youngActive;
    uint8_t oldActive;
} HelixStwDiagBreakdown;

static HelixStwDiagBreakdown helixCurDiag HELIX_GUARDED_BY(synchronizerLock) = {
    0};
#endif

uint64_t HelixSynchronizer_DiagSlowStwNs(void) { return helixDiagSlowStwNs; }
uint64_t HelixSynchronizer_DiagSlowStallNs(void) {
    return helixDiagSlowStallNs;
}

void HelixSynchronizer_ReloadDiagEnv(void) {
    long diagUs = Parse_Env_Or_Default_Long("GC_HELIX_DIAG_STW_US", 0L);
    if (diagUs > 0L) {
        uint64_t diagUsU = (uint64_t)diagUs;
        helixDiagSlowStwNs = (diagUsU > (UINT64_MAX / 1000ULL))
                                 ? UINT64_MAX
                                 : (diagUsU * 1000ULL);
    } else {
        helixDiagSlowStwNs = 0ULL;
    }
    long stallUs = Parse_Env_Or_Default_Long("GC_HELIX_DIAG_STALL_US", diagUs);
    if (stallUs > 0L) {
        uint64_t stallUsU = (uint64_t)stallUs;
        helixDiagSlowStallNs = (stallUsU > (UINT64_MAX / 1000ULL))
                                   ? UINT64_MAX
                                   : (stallUsU * 1000ULL);
    } else {
        helixDiagSlowStallNs = 0ULL;
    }
    if (helixHeap.initialized) {
        helixHeap.diagYcAll =
            (Parse_Env_Or_Default_Long("GC_HELIX_DIAG_YC_ALL", 0L) > 0L);
    }
}

static const char *helixStwPhaseName(int phase, bool youngActive,
                                     bool oldActive) {
    if (phase == HELIX_PHASE_FULL_STW)
        return "full_stw";
    if (youngActive)
        return "young_stw";
    if (phase == HELIX_PHASE_OLD_EVAC_GROUP)
        return "old_group_stw";
    if (phase == HELIX_PHASE_OLD_BUILD_RSET)
        return "old_crdt_stw";
    if (oldActive || phase == HELIX_PHASE_OLD_MARK)
        return "old_mark_stw";
    return "stw";
}

static const char *helixStwLabel(const HelixStwRecord *r) {
    return helixStwPhaseName(r->phase, r->youngActive != 0U,
                             r->oldActive != 0U);
}

void HelixSynchronizer_RecordConcurrentPhase(const char *phaseLabel,
                                             uint64_t startNs, uint64_t workNs,
                                             uint64_t totalNs) {
    if (LIKELY(!atomic_load_explicit(&helixStwStatsEnabled,
                                     memory_order_acquire)) ||
        phaseLabel == NULL) {
        return;
    }
    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        fprintf(helixStwStatsFile, "concurrent_phase,%s,%llu,0,%llu,%llu\n",
                phaseLabel, (unsigned long long)startNs,
                (unsigned long long)workNs, (unsigned long long)totalNs);
        fflush(helixStwStatsFile);
    }
    helix_mutex_unlock(&helixStwStatsIoLock);
}

void HelixSynchronizer_RecordAllocStall(const char *causeLabel,
                                        uint64_t startNs, uint64_t cpuNs,
                                        uint64_t assistNs, uint64_t wallNs) {
    if (LIKELY(!atomic_load_explicit(&helixStwStatsEnabled,
                                     memory_order_acquire))) {
        return;
    }
    const char *safeCause = (causeLabel != NULL && causeLabel[0] != '\0')
                                ? causeLabel
                                : "alloc_stall";
    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        fprintf(helixStwStatsFile, "alloc_stall,%s,%llu,%llu,%llu,%llu\n",
                safeCause, (unsigned long long)startNs,
                (unsigned long long)cpuNs, (unsigned long long)assistNs,
                (unsigned long long)wallNs);
        fflush(helixStwStatsFile);
    }
    helix_mutex_unlock(&helixStwStatsIoLock);
}

void HelixSynchronizer_RecordSatbFallback(uint64_t startNs, uint64_t unacked,
                                          uint64_t unmgdPending,
                                          uint64_t waitNs) {
    if (LIKELY(!atomic_load_explicit(&helixStwStatsEnabled,
                                     memory_order_acquire))) {
        return;
    }
    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        fprintf(helixStwStatsFile,
                "satb_fallback,old_mark_predrain,%llu,%llu,%llu,%llu\n",
                (unsigned long long)startNs, (unsigned long long)unacked,
                (unsigned long long)unmgdPending, (unsigned long long)waitNs);
        fflush(helixStwStatsFile);
    }
    helix_mutex_unlock(&helixStwStatsIoLock);
}

void HelixSynchronizer_RecordCrdtStats(uint64_t startNs, uint64_t activeCards,
                                       uint64_t crdt12Cards,
                                       uint64_t overflowCards) {
    if (LIKELY(!atomic_load_explicit(&helixStwStatsEnabled,
                                     memory_order_acquire))) {
        return;
    }
    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        fprintf(helixStwStatsFile,
                "crdt_stats,old_build_rset,%llu,%llu,%llu,%llu\n",
                (unsigned long long)startNs, (unsigned long long)activeCards,
                (unsigned long long)crdt12Cards,
                (unsigned long long)overflowCards);
        fflush(helixStwStatsFile);
    }
    helix_mutex_unlock(&helixStwStatsIoLock);
}

static void helixStwStatsWriteSummaryLocked(FILE *f)
    HELIX_REQUIRES(helixStwStatsIoLock) {
    if (f == NULL || !helixHeap.initialized) {
        return;
    }
    uint64_t ycCount =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_relaxed);
    uint64_t promoBytes = atomic_load_explicit(&helixHeap.totalPromotedBytes,
                                               memory_order_relaxed);
    uint64_t satbFallbacks = atomic_load_explicit(
        &helixHeap.satbRaggedFallbacks, memory_order_relaxed);
    fprintf(f, "gc_summary,young_gc,%llu,%llu,%llu,%llu\n",
            (unsigned long long)Time_current_nanos(),
            (unsigned long long)ycCount, (unsigned long long)promoBytes,
            (unsigned long long)satbFallbacks);
}

static void helixStwStatsWriteBatch(const HelixStwRecord *recs, size_t n) {
    if (n == 0)
        return;
    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        for (size_t i = 0; i < n; i++) {
            fprintf(helixStwStatsFile, "stw_pause,%s,%llu,%llu,%llu,%llu\n",
                    helixStwLabel(&recs[i]),
                    (unsigned long long)recs[i].startNs,
                    (unsigned long long)recs[i].ttspNs,
                    (unsigned long long)recs[i].workNs,
                    (unsigned long long)recs[i].totalNs);
        }
        helixStwStatsWriteSummaryLocked(helixStwStatsFile);
        fflush(helixStwStatsFile);
    }
    helix_mutex_unlock(&helixStwStatsIoLock);
}

// Call under synchronizerLock, with the records already out of the buffer.
static inline void helixStwStatsBeginWrite(void) {
    atomic_fetch_add_explicit(&helixStwStatsWriters, 1U, memory_order_relaxed);
}

static void helixStwStatsEndWrite(const HelixStwRecord *recs, size_t n) {
    helixStwStatsWriteBatch(recs, n);
    atomic_fetch_sub_explicit(&helixStwStatsWriters, 1U, memory_order_release);
}

bool HelixSynchronizer_HasPendingStats(void) {
    return UNLIKELY(atomic_load_explicit(&helixStwStatsEnabled,
                                         memory_order_acquire)) &&
           atomic_load_explicit(&helixStwBufPending, memory_order_acquire) > 0U;
}

static void helixStwStatsWaitWriters(uint64_t startMs) {
    // No writer needs this thread, so the wait is only for a slow one.
    while (atomic_load_explicit(&helixStwStatsWriters, memory_order_acquire) >
               0U &&
           (uint64_t)Time_current_millis() - startMs <
               HELIX_STW_STATS_EXIT_WAIT_MS) {
        thread_yield();
    }
}

void HelixSynchronizer_FlushStatsIfStale(uint64_t nowNs) {
    if (LIKELY(!HelixSynchronizer_HasPendingStats())) {
        return;
    }
    HelixStwRecord batch[HELIX_STW_STATS_BATCH];
    size_t count = 0U;
    if (!helix_mutex_tryLock(&synchronizerLock)) {
        return;
    }
    if (atomic_load_explicit(&helixStwStatsEnabled, memory_order_relaxed) &&
        helixStwBufCount > 0U &&
        (helixStwStatsLastFlushNs == 0ULL ||
         (nowNs >= helixStwStatsLastFlushNs &&
          (nowNs - helixStwStatsLastFlushNs) >=
              HELIX_STW_STATS_FLUSH_INTERVAL_NS))) {
        memcpy(batch, helixStwBuf, helixStwBufCount * sizeof(HelixStwRecord));
        count = helixStwBufCount;
        helixStwBufCount = 0U;
        helixStwStatsLastFlushNs = nowNs;
        helixStwStatsBeginWrite();
        atomic_store_explicit(&helixStwBufPending, 0U, memory_order_release);
    }
    helix_mutex_unlock(&synchronizerLock);
    if (count > 0U) {
        helixStwStatsEndWrite(batch, count);
    }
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
        if (helix_mutex_tryLock(&synchronizerLock)) {
            atomic_store_explicit(&helixStwStatsEnabled, false,
                                  memory_order_release);
            n = helixStwBufCount;
            if (n > 0) {
                memcpy(tail, helixStwBuf, n * sizeof(HelixStwRecord));
                helixStwBufCount = 0;
            }
            atomic_store_explicit(&helixStwBufPending, 0U,
                                  memory_order_release);
            helix_mutex_unlock(&synchronizerLock);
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
        helixStwStatsWriteBatch(tail, n);
    } else {
        // Pathological 3-way exit race (e.g. another Managed thread blocked on
        // libc's atexit lock while GC holds synchronizerLock): stop further
        // buffering without deadlocking process exit.
        atomic_store_explicit(&helixStwStatsEnabled, false,
                              memory_order_release);
    }

    helixStwStatsWaitWriters(startMs);

    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        helixStwStatsWriteSummaryLocked(helixStwStatsFile);
        fflush(helixStwStatsFile);
        fclose(helixStwStatsFile);
        helixStwStatsFile = NULL;
    }
    helix_mutex_unlock(&helixStwStatsIoLock);
}

static void lockSynchronizerSafely(void)
    HELIX_ACQUIRE(synchronizerLock) HELIX_NO_THREAD_SAFETY_ANALYSIS {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && !HelixMutatorThread_IsAtSafepoint(self)) {
        while (!helix_mutex_tryLock(&synchronizerLock)) {
            Synchronizer_yield();
        }
    } else {
        helix_mutex_lock(&synchronizerLock);
    }
#else
    helix_mutex_lock(&synchronizerLock);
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
        atomic_store_explicit(&helixStwBufPending, 0U, memory_order_release);
        helix_mutex_unlock(&synchronizerLock);
        helixStwStatsWriteBatch(prevTail, prevCount);
        helixStwStatsWaitWriters((uint64_t)Time_current_millis());
    }

    helix_mutex_lock(&helixStwStatsIoLock);
    if (helixStwStatsFile != NULL) {
        helixStwStatsWriteSummaryLocked(helixStwStatsFile);
        fflush(helixStwStatsFile);
        fclose(helixStwStatsFile);
    }
    helixStwStatsFile = f;
    bool needAtExit = !helixStwStatsAtExitRegistered;
    if (needAtExit) {
        helixStwStatsAtExitRegistered = true;
    }
    helix_mutex_unlock(&helixStwStatsIoLock);

    if (needAtExit) {
        atexit(HelixSynchronizer_FlushStatsOnExit);
    }

    lockSynchronizerSafely();
    helixStwBufCount = 0;
    helixStwStatsLastFlushNs = 0ULL;
    atomic_store_explicit(&helixStwBufPending, 0U, memory_order_release);
    atomic_store_explicit(&helixStwStatsEnabled, true, memory_order_release);
    helix_mutex_unlock(&synchronizerLock);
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
    helix_mutex_init(&helixStwStatsIoLock);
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

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
static void helixStwStatsAfterForkChild(void) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    helix_mutex_init(&helixStwStatsIoLock);
    atomic_store_explicit(&helixStwStatsEnabled, false, memory_order_release);
    atomic_store_explicit(&HelixSynchronizer_stwPhaseStatsEnabled, false,
                          memory_order_relaxed);
    atomic_store_explicit(&helixStwBufPending, 0U, memory_order_release);
    helixStwStatsFile = NULL;
    helixStwBufCount = 0;
    helixStwStatsLastFlushNs = 0ULL;
    atomic_store_explicit(&helixStwStatsWriters, 0U, memory_order_relaxed);
    helixCurTraceActive = false;
    helixCurTraceSid = 0ULL;
    helixCurTracePhaseName = "stw";
}
#endif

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

static void publishStopFlags(void);
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
static void armYieldPointTrap(uint64_t *outMachResetNs, uint64_t *outArmNs);
#endif
#if !defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
static void resumeThreads(bool disarmTrap, uint64_t *outDisarmNs,
                          uint64_t *outWakeNs, uint32_t *outWokeCount);
#endif
static void waitForResumption(MutatorThread *selfThread);

#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
#include "shared/YieldPointTrap.h"
#include "shared/SafepointPollTrampoline.h"
#include "stackOverflowGuards.h"
#ifdef _WIN32
#include "StackTrace.h"
#include <errhandlingapi.h>
#else
#include <pthread.h>
#include <ucontext.h>
#include <unistd.h>
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&                                   \
    (defined(__linux__) || defined(__APPLE__))
#include <dlfcn.h>
#define HELIX_HAS_DLADDR 1
#endif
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
#ifndef _WIN32
static _Atomic(uintptr_t) g_helixImageBase = 0U;
#endif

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
// SignalDiagnostics.c: zero heap allocation, zero stdio locks, zero libunwind;
// writes bounded header + raw-IP frame-pointer backtrace with cached image base
// directly to STDERR_FILENO, restores SIG_DFL, unblocks, and re-raises `sig`
// so the OS preserves the original signal exit status and core dump.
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

__attribute__((noreturn)) static NOINLINE void
helixSignalFatal(int sig, siginfo_t *info, void *context, const void *mutator,
                 const void *trap, bool stopping) {
    if (atomic_flag_test_and_set_explicit(&helixSignalReporting,
                                          memory_order_relaxed)) {
        _exit(128 + sig);
    }
    uintptr_t pc = 0, sp = 0, fp = 0;
    ucontext_t *uc = (ucontext_t *)context;
    if (uc != NULL) {
#if defined(__linux__) && defined(__x86_64__)
        pc = (uintptr_t)uc->uc_mcontext.gregs[REG_RIP];
        sp = (uintptr_t)uc->uc_mcontext.gregs[REG_RSP];
        fp = (uintptr_t)uc->uc_mcontext.gregs[REG_RBP];
#elif defined(__linux__) && defined(__i386__)
        pc = (uintptr_t)uc->uc_mcontext.gregs[REG_EIP];
        sp = (uintptr_t)uc->uc_mcontext.gregs[REG_ESP];
        fp = (uintptr_t)uc->uc_mcontext.gregs[REG_EBP];
#elif defined(__linux__) && defined(__aarch64__)
        pc = (uintptr_t)uc->uc_mcontext.pc;
        sp = (uintptr_t)uc->uc_mcontext.sp;
        fp = (uintptr_t)uc->uc_mcontext.regs[29];
#elif defined(__linux__) && defined(__arm__)
        pc = (uintptr_t)uc->uc_mcontext.arm_pc;
        sp = (uintptr_t)uc->uc_mcontext.arm_sp;
        fp = (uintptr_t)uc->uc_mcontext.arm_fp;
#elif defined(__APPLE__) && defined(__x86_64__)
        pc = (uintptr_t)uc->uc_mcontext->__ss.__rip;
        sp = (uintptr_t)uc->uc_mcontext->__ss.__rsp;
        fp = (uintptr_t)uc->uc_mcontext->__ss.__rbp;
#elif defined(__APPLE__) && defined(__aarch64__)
        pc = (uintptr_t)uc->uc_mcontext->__ss.__pc;
        sp = (uintptr_t)uc->uc_mcontext->__ss.__sp;
        fp = (uintptr_t)uc->uc_mcontext->__ss.__fp;
#endif
    }
    pc = helixCrashStripPac(pc);
    uintptr_t imageBase =
        atomic_load_explicit(&g_helixImageBase, memory_order_acquire);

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
    p = helixSigHexField(p, " image_base=", imageBase);
    p = helixSigHexField(p, " mutator=", (uintptr_t)mutator);
    p = helixSigHexField(p, " trap=", (uintptr_t)trap);
    p = helixSigNumber(helixSigText(p, " gc_stopping="), (uintptr_t)stopping,
                       10);
    p = helixSigText(p, "\n");
    ssize_t written = write(STDERR_FILENO, buffer, (size_t)(p - buffer));
    (void)written;

    // Emit bounded async-signal-safe raw-IP crash stack AFTER flushing the
    // header line so crash metadata survives even if the stack is corrupted.
    uintptr_t stackLow = 0U;
    uintptr_t stackHigh = 0U;
    const MutatorThread *m = (const MutatorThread *)mutator;
    if (m != NULL && sp != 0U) {
        uintptr_t mBottom = (uintptr_t)m->stackBottom;
        if (mBottom > sp && (mBottom - sp) <= (64U * 1024U * 1024U)) {
            stackLow = sp;
            stackHigh = mBottom;
        }
    }
    if (stackHigh > stackLow && info != NULL && code > 0 &&
        (sig == SIGSEGV || sig == SIGBUS)) {
        uintptr_t faultAddr = (uintptr_t)info->si_addr;
        uintptr_t pageSize =
            cachedTrapPageSize != 0U ? cachedTrapPageSize : (uintptr_t)4096U;
        if (faultAddr >= stackLow && faultAddr < stackHigh) {
            uintptr_t faultPageEnd = (faultAddr | (pageSize - 1U)) + 1U;
            if (faultPageEnd > stackLow && faultPageEnd < stackHigh) {
                stackLow = faultPageEnd;
            }
        }
    }
    uintptr_t crashIps[HELIX_CRASH_MAX_FRAMES];
    size_t frameCount = HelixSynchronizer_WalkCrashFrames(
        pc, fp, stackLow, stackHigh, crashIps, HELIX_CRASH_MAX_FRAMES);
    if (frameCount > 0U) {
        char hdr[128];
        char *hp = helixSigText(hdr, "ScalaNative: crash stack (");
        hp = helixSigNumber(hp, (uintptr_t)frameCount, 10);
        hp = helixSigText(hp, " frames");
        if (imageBase != 0U) {
            hp = helixSigHexField(hp, ", image_base=", imageBase);
        }
        hp = helixSigText(hp, "):\n");
        written = write(STDERR_FILENO, hdr, (size_t)(hp - hdr));
        (void)written;
        for (size_t fi = 0U; fi < frameCount; fi++) {
            char line[128];
            char *lp = helixSigText(line, "  #");
            lp = helixSigNumber(lp, (uintptr_t)fi, 10);
            lp = helixSigHexField(lp, " ", crashIps[fi]);
            if (imageBase != 0U && crashIps[fi] >= imageBase) {
                lp = helixSigHexField(lp, " (+", crashIps[fi] - imageBase);
                lp = helixSigText(lp, ")");
            }
            lp = helixSigText(lp, "\n");
            written = write(STDERR_FILENO, line, (size_t)(lp - line));
            (void)written;
        }
    }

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
    if (siginfo != NULL &&
        HelixSynchronizer_IsAccessPermissionFault(sig, siginfo->si_code) &&
        scalanative_StackOverflowGuards_isTrapFault(siginfo->si_addr) &&
        scalanative_gc_safepoint_handle_stack_overflow_poll(uap, self)) {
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
#ifdef HELIX_HAS_DLADDR
    {
        Dl_info dli;
        if (dladdr((const void *)&setupTrapHandler, &dli) != 0 &&
            dli.dli_fbase != NULL) {
            atomic_store_explicit(&g_helixImageBase, (uintptr_t)dli.dli_fbase,
                                  memory_order_release);
        }
    }
#endif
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
#endif // SCALANATIVE_GC_USE_YIELDPOINT_TRAPS

static MutatorThread *helixCurLastStraggler = NULL;

#if defined(HELIX_SYNC_HAS_BUCKET_WAIT)
#define HELIX_RESUME_BUCKETS 64U
#define HELIX_RESUME_BUCKET_MASK (HELIX_RESUME_BUCKETS - 1U)
// Per-CPU / per-thread STW resume buckets so `HelixSynchronizer_Release` wakes
// mutators parked on remote cores before mutators sharing the coordinator's
// own core. On Linux and FreeBSD 13.1+ (`sched_getcpu()`) this prevents the
// scheduler from migrating a same-CPU waiter onto an idle sibling core and
// stacking two mutators onto one core once the coordinator parks; on macOS
// 14.4+ and OpenBSD it removes global wait-queue contention and wakes the
// core-handoff straggler last.
_Alignas(HELIX_CACHE_LINE_SIZE) static _Atomic(uint32_t)
    g_helixResumeBucketEpoch[HELIX_RESUME_BUCKETS];
_Alignas(HELIX_CACHE_LINE_SIZE) static _Atomic(uint64_t)
    g_helixResumeBucketMask = 0ULL;
static _Atomic(uint32_t) g_helixResumeWaiters = 0U;

static inline uint32_t helixResumeBucketForThread(const MutatorThread *t) {
    int cpu = HelixHeap_CurrentCpuId();
    if (cpu >= 0) {
        return (uint32_t)cpu & HELIX_RESUME_BUCKET_MASK;
    }
    uintptr_t h = ((uintptr_t)t >> 6) * (uintptr_t)0x9E3779B9U;
    return (uint32_t)(h & HELIX_RESUME_BUCKET_MASK);
}
#endif

#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
static inline void helixSyncWaitWord32(_Atomic(uint32_t) *addr,
                                       uint32_t expected,
                                       const struct timespec *relTimeout) {
#if defined(__linux__)
    (void)syscall(SYS_futex, addr, FUTEX_WAIT_PRIVATE, expected, relTimeout,
                  NULL, 0);
#elif defined(HELIX_FREEBSD_HAS_UMTX)
    (void)_umtx_op(
        (void *)addr, UMTX_OP_WAIT_UINT_PRIVATE, (unsigned long)expected,
        relTimeout != NULL ? (void *)(uintptr_t)sizeof(*relTimeout) : NULL,
        (void *)(uintptr_t)relTimeout);
#elif defined(HELIX_OPENBSD_HAS_FUTEX)
    (void)futex((volatile uint32_t *)(void *)addr, FUTEX_WAIT, (int)expected,
                relTimeout, NULL);
#endif
}

static inline void helixSyncWakeWord32(_Atomic(uint32_t) *addr, int maxWake) {
#if defined(__linux__)
    (void)syscall(SYS_futex, addr, FUTEX_WAKE_PRIVATE, maxWake, NULL, NULL, 0);
#elif defined(HELIX_FREEBSD_HAS_UMTX)
    (void)_umtx_op((void *)addr, UMTX_OP_WAKE_PRIVATE,
                   (unsigned long)(unsigned int)maxWake, NULL, NULL);
#elif defined(HELIX_OPENBSD_HAS_FUTEX)
    (void)futex((volatile uint32_t *)(void *)addr, FUTEX_WAKE, maxWake, NULL,
                NULL);
#endif
}
#endif

#if defined(HELIX_SYNC_HAS_BUCKET_WAIT)
// Serialized by `synchronizerLock` (single active STW coordinator at a time).
// Target-One-Straggler Dekker handshake: coordinator publishes the exact
// `MutatorThread*` it is waiting on (`g_helixTtspTarget`), so all other
// arriving mutators park silently with zero kernel wakeups or preemptions.
_Alignas(HELIX_CACHE_LINE_SIZE) static _Atomic(uint32_t) g_helixTtspEpoch = 0U;
_Alignas(HELIX_CACHE_LINE_SIZE) static _Atomic(uintptr_t)
    g_helixTtspTarget = 0U;
_Static_assert(sizeof(g_helixTtspEpoch) == sizeof(uint32_t),
               "futex/umtx/os_sync TTSP epoch must be exact 32-bit");
#endif

static void waitForResumption(MutatorThread *selfThread) {
#ifdef _WIN32
    atomic_store_explicit(&selfThread->parkedCpu,
                          (int32_t)HelixHeap_CurrentCpuId(),
                          memory_order_relaxed);
    if (WAIT_OBJECT_0 != WaitForSingleObject(selfThread->wakeupEvent, INFINITE))
        _Exit((int)GetLastError());
#elif defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
    int savedErrno = errno;
    uint32_t bucket = helixResumeBucketForThread(selfThread);
    uint64_t bucketBit = 1ULL << bucket;
    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        uint32_t epoch = atomic_load_explicit(&g_helixResumeBucketEpoch[bucket],
                                              memory_order_seq_cst);
        atomic_fetch_add_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_relaxed);
        atomic_fetch_or_explicit(&g_helixResumeBucketMask, bucketBit,
                                 memory_order_seq_cst);
        if (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_seq_cst)) {
            helixSyncWaitWord32(&g_helixResumeBucketEpoch[bucket], epoch, NULL);
        }
        atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                  memory_order_relaxed);
    }
    errno = savedErrno;
#else
#if defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
    if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4, watchOS 10.4, *)) {
        int savedErrno = errno;
        uint32_t bucket = helixResumeBucketForThread(selfThread);
        uint64_t bucketBit = 1ULL << bucket;
        while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                    memory_order_acquire)) {
            uint32_t epoch = atomic_load_explicit(
                &g_helixResumeBucketEpoch[bucket], memory_order_seq_cst);
            atomic_fetch_add_explicit(&g_helixResumeWaiters, 1U,
                                      memory_order_relaxed);
            atomic_fetch_or_explicit(&g_helixResumeBucketMask, bucketBit,
                                     memory_order_seq_cst);
            if (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                     memory_order_seq_cst)) {
                (void)os_sync_wait_on_address(
                    (void *)&g_helixResumeBucketEpoch[bucket], (uint64_t)epoch,
                    sizeof(uint32_t), OS_SYNC_WAIT_ON_ADDRESS_NONE);
            }
            atomic_fetch_sub_explicit(&g_helixResumeWaiters, 1U,
                                      memory_order_relaxed);
        }
        errno = savedErrno;
        return;
    }
#endif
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

#if !defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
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

#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
static bool helixCurTrapArmed = false;
#endif

static void publishStopFlags(void) {
    atomic_store_explicit(&HelixSynchronizer_ttspActive, true,
                          memory_order_seq_cst);
    // Publish `HELIX_SP_ACTION_STOP` BEFORE `stopThreads = true` (and clear
    // it AFTER `stopThreads = false` on resume) so `STOP` is a strict
    // temporal superset of `stopThreads`: any mutator that observes
    // `stopThreads == true` is guaranteed to see non-zero `safepointAction`.
    HelixSynchronizer_SetActionBit(HELIX_SP_ACTION_STOP);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, true,
                          memory_order_seq_cst);
}

#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
static void armYieldPointTrap(uint64_t *outMachResetNs, uint64_t *outArmNs) {
    uint64_t t0 = outMachResetNs != NULL ? Time_current_nanos() : 0ULL;
#ifdef __APPLE__
    unblockTrapSignals();
#endif
    uint64_t t1 = outArmNs != NULL ? Time_current_nanos() : 0ULL;
    YieldPointTrap_arm(scalanative_GC_yieldpoint_trap);
    if (outMachResetNs != NULL && outArmNs != NULL) {
        uint64_t t2 = Time_current_nanos();
        *outMachResetNs = t1 >= t0 ? (t1 - t0) : 0ULL;
        *outArmNs = t2 >= t1 ? (t2 - t1) : 0ULL;
    }
}
#endif

#if !defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
static void resumeThreads(bool disarmTrap, uint64_t *outDisarmNs,
                          uint64_t *outWakeNs, uint32_t *outWokeCount) {
    uint64_t t0 = outDisarmNs != NULL ? Time_current_nanos() : 0ULL;
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    if (disarmTrap) {
        YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
    }
#else
    (void)disarmTrap;
#endif
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
    HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_STOP);
    atomic_thread_fence(memory_order_seq_cst);
    uint64_t t1 = outDisarmNs != NULL ? Time_current_nanos() : 0ULL;
    uint32_t woke = 0U;
    MutatorThread *deferStraggler = helixCurLastStraggler;
#ifdef _WIN32
    int32_t myCpu = (int32_t)HelixHeap_CurrentCpuId();
#endif
    bool deferredAny = false;
    // Pass 1: wake remote-CPU mutators first so the OS scheduler places them
    // back onto their idle home cores instead of displacing a same-CPU waiter.
    HelixMutatorThreads_ForEach(thread) {
        if (atomic_load_explicit(&thread->isWaiting, memory_order_acquire)) {
#ifdef _WIN32
            bool isSameCore =
                (myCpu >= 0)
                    ? (atomic_load_explicit(&thread->parkedCpu,
                                            memory_order_relaxed) == myCpu)
                    : (thread == deferStraggler);
#else
            bool isSameCore = (thread == deferStraggler);
#endif
            if (isSameCore) {
                deferredAny = true;
                continue;
            }
            resumeOneThread(thread);
            woke++;
        }
    }
    // Pass 2: wake mutators sharing the coordinator's core last.
    if (deferredAny) {
        HelixMutatorThreads_ForEach(thread) {
            if (atomic_load_explicit(&thread->isWaiting,
                                     memory_order_acquire)) {
#ifdef _WIN32
                bool isSameCore =
                    (myCpu >= 0)
                        ? (atomic_load_explicit(&thread->parkedCpu,
                                                memory_order_relaxed) == myCpu)
                        : (thread == deferStraggler);
#else
                bool isSameCore = (thread == deferStraggler);
#endif
                if (!isSameCore) {
                    continue;
                }
                resumeOneThread(thread);
                woke++;
            }
        }
    }
    if (outDisarmNs != NULL) {
        uint64_t t2 = Time_current_nanos();
        *outDisarmNs = t1 >= t0 ? (t1 - t0) : 0ULL;
        *outWakeNs = t2 >= t1 ? (t2 - t1) : 0ULL;
        *outWokeCount = woke;
    }
}
#endif

#ifndef _WIN32
static void prepareFork(void) {
    // Intentionally avoid blocking on internal GC locks in prepare() because
    // the calling thread or a vanished sibling may already hold them.
    // afterForkChild() defensively reinitializes locks, clears active GC
    // flags/queues/csetTable/cyclePinned, and completes deferred reclamation.
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_BeforeFork();
#endif
}

static void afterForkParent(void) {
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_AfterForkParent();
#endif
}

static void afterForkChild(void) {
    HelixLockdep_AfterForkChild();
    HelixSched_AfterForkChild();
    helix_mutex_init(&synchronizerLock);
    helixStwStatsAfterForkChild();
    HelixTrace_AfterForkChild();
    HelixAllocProfile_AfterForkChild();
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_relaxed);
    atomic_store_explicit(&HelixSynchronizer_ttspActive, false,
                          memory_order_relaxed);
    HelixSynchronizer_ResetPauseInfo();
    atomic_store_explicit(&HelixSynchronizer_lifecycleWaiters, 0,
                          memory_order_relaxed);
    HelixMutatorThreads_AfterForkChild();
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixRoots_AfterForkChild();
#endif
    HelixHeap_AfterForkChild(&helixHeap);
    // Synchronize safepoint action bits AFTER `HelixHeap_AfterForkChild` resets
    // `stressMode = HELIX_STRESS_NONE` so `HELIX_SP_ACTION_STRESS` cannot be
    // stranded in the forked child.
    helixResetSafepointActionBits();
#if defined(HELIX_SYNC_HAS_BUCKET_WAIT)
    atomic_store_explicit(&g_helixResumeBucketMask, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&g_helixResumeWaiters, 0U, memory_order_relaxed);
    atomic_store_explicit(&g_helixTtspTarget, 0U, memory_order_relaxed);
    atomic_store_explicit(&g_helixTtspEpoch, 0U, memory_order_relaxed);
#endif
    helixCurLastStraggler = NULL;
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    helixCurTrapArmed = false;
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
    helix_mutex_init(&synchronizerLock);
    helixResetSafepointActionBits();
    HelixSynchronizer_ResetPauseInfo();
    helixStwStatsInit();
    HelixTrace_Init();
    long diagUs = Parse_Env_Or_Default_Long("GC_HELIX_DIAG_STW_US", 0L);
    if (diagUs > 0L) {
        uint64_t diagUsU = (uint64_t)diagUs;
        helixDiagSlowStwNs = (diagUsU > (UINT64_MAX / 1000ULL))
                                 ? UINT64_MAX
                                 : (diagUsU * 1000ULL);
    } else {
        helixDiagSlowStwNs = 0ULL;
    }
    long stallUs = Parse_Env_Or_Default_Long("GC_HELIX_DIAG_STALL_US", diagUs);
    if (stallUs > 0L) {
        uint64_t stallUsU = (uint64_t)stallUs;
        helixDiagSlowStallNs = (stallUsU > (UINT64_MAX / 1000ULL))
                                   ? UINT64_MAX
                                   : (stallUsU * 1000ULL);
    } else {
        helixDiagSlowStallNs = 0ULL;
    }
#if defined(__linux__)
    bool mbEnabled = false;
#if HELIX_ADMIT_CAS_IMPLIES_SEQ_CST
    // On x86/x86_64, Admit's `lock cmpxchg` already supplies a free full
    // hardware StoreLoad barrier; default to symmetric `seq_cst` (zero
    // cross-CPU membarrier IPIs) unless explicitly forced via
    // `GC_HELIX_MEMBARRIER=2`.
    if (Parse_Env_Or_Default_Long("GC_HELIX_MEMBARRIER", 0L) > 1L) {
        mbEnabled = helixProbeAndRegisterMembarrierSyscall();
    }
#else
    if (Parse_Env_Or_Default_Long("GC_HELIX_MEMBARRIER", 1L) != 0L) {
        mbEnabled = helixProbeAndRegisterMembarrierSyscall();
    }
#endif
    atomic_store_explicit(&HelixSynchronizer_membarrier.enabled, mbEnabled,
                          memory_order_release);
    GC_LOG_DEBUG("Helix GC: Linux private-expedited membarrier %s",
                 mbEnabled ? "enabled" : "disabled (symmetric seq_cst fence)");
#endif
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    helixCurTrapArmed = false;
    cachedTrapPageSize = getPageSize();
    scalanative_GC_yieldpoint_trap = YieldPointTrap_init();
    if (scalanative_GC_yieldpoint_trap == NULL)
        exit(1);
    YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
    scalanative_StackOverflowGuards_setTrap(
        (char *)scalanative_GC_yieldpoint_trap +
        YIELDPOINT_TRAP_STACK_OVERFLOW_OFFSET);
    setupTrapHandler();
#endif
#ifndef _WIN32
    pthread_atfork(prepareFork, afterForkParent, afterForkChild);
#endif
}

// Bounded spin counts & microsecond backoff before OS sleep:
// All spin durations are scaled continuously by `effectiveCpuMilli` via
// `HelixPolicy_ComputeSpinBudgetNs` (Law 1 — Busy-Spin Elimination Without
// Parallel Partner):
//   - m_eff <= 1000 (0.25c..1.0c or severely oversubscribed): strictly 0 spin
//     (immediate targeted futex/umtx/os_sync_wait handover; zero CFS burn).
//   - 1000 < m_eff <= 2000: linear ramp `0 -> twoCoreBudget`.
//   - 2000 < m_eff < 4000: linear ramp `twoCoreBudget -> fullCoreBudget`.
//   - m_eff >= 4000: full strategy budget.
#define HELIX_STW_RESUME_SPIN_ITERS 512ULL
#define HELIX_STW_RESUME_SPIN_TWO_CORE_ITERS 32ULL
#define HELIX_STW_POLL_SPIN_TWO_CORE_NS 5000ULL
#define HELIX_STW_POLL_SPIN_TWO_CORE_TOTAL_CAP_NS 15000ULL
#define HELIX_STW_POLL_SPIN_LINUX_NS 15000ULL
#define HELIX_STW_POLL_SPIN_LINUX_TOTAL_CAP_NS 30000ULL
#define HELIX_STW_POLL_SPIN_NS 250000ULL
#define HELIX_STW_POLL_SPIN_MAX_ITERS 65536U
#define HELIX_STW_BACKOFF_SLEEP_NS 10000L

static inline uint32_t helixStwEffectiveCpuMilli(void) {
    if (!atomic_load_explicit(&helixHeap.threadCountsResolved,
                              memory_order_acquire)) {
        return HELIX_CPU_MILLI_PER_CORE;
    }
    return HelixMemoryControl_EffectiveCpuMilli(&helixHeap.memCtrl);
}

void HelixSynchronizer_NotifyMutatorSafepoint(const void *mutatorThread) {
#if defined(HELIX_SYNC_HAS_BUCKET_WAIT)
    // Dekker fence: pair with coordinator's `store(g_helixTtspTarget=target,
    // seq_cst)` + `fence(seq_cst)` -> `IsAtSafepoint(target)` check so the
    // targeted straggler can never miss waking a parked coordinator, while
    // non-targeted arriving mutators silently park with zero kernel wakeups.
    atomic_thread_fence(memory_order_seq_cst);
    uintptr_t target =
        atomic_load_explicit(&g_helixTtspTarget, memory_order_seq_cst);
    const void *who = mutatorThread != NULL
                          ? mutatorThread
                          : (const void *)currentMutatorThread;
    if (UNLIKELY(target != 0U && (target == (uintptr_t)who || who == NULL))) {
        atomic_fetch_add_explicit(&g_helixTtspEpoch, 1U, memory_order_seq_cst);
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
        int savedErrno = errno;
        helixSyncWakeWord32(&g_helixTtspEpoch, 1);
        errno = savedErrno;
#elif defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
        if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4,
                                watchOS 10.4, *)) {
            int savedErrno = errno;
            (void)os_sync_wake_by_address_all((void *)&g_helixTtspEpoch,
                                              sizeof(uint32_t),
                                              OS_SYNC_WAKE_BY_ADDRESS_NONE);
            errno = savedErrno;
        }
#endif
    }
#else
    (void)mutatorThread;
#endif
}

static inline void helixStwShortBackoff(uint32_t yieldCount) {
#if defined(__APPLE__)
    (void)yieldCount;
    struct timespec ts = {0, HELIX_STW_BACKOFF_SLEEP_NS};
    (void)nanosleep(&ts, NULL);
#elif defined(_WIN32)
    (void)yieldCount;
    thread_yield();
#else
    if (yieldCount < 16U) {
        thread_yield();
    } else {
        struct timespec ts = {0, HELIX_STW_BACKOFF_SLEEP_NS};
        (void)nanosleep(&ts, NULL);
    }
#endif
}

void HelixSynchronizer_YieldForPendingStw(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // If a Managed mutator thread ever hits a concurrent yield hook, yield
    // directly at the safepoint instead of sleeping while Managed (which would
    // block the very STW handshake we are yielding for).
    MutatorThread *self = currentMutatorThread;
    if (self != NULL &&
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        scalanative_GC_yield();
        return;
    }
    // Internal GC workers and Unmanaged GC coordinators vacate CPU cores for
    // the STW TTSP handshake (in 100 us slices, bounded to 4 ms) so P-core
    // high-QoS GC threads never preempt Managed mutators trying to reach the
    // safepoint trap, waking promptly as soon as `ttspActive` clears.
    for (uint32_t step = 0U; step < 40U; step++) {
        if (!atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                  memory_order_acquire)) {
            break;
        }
#if defined(_WIN32)
        thread_yield();
#else
        struct timespec ts = {0, 100000L};
        (void)nanosleep(&ts, NULL);
#endif
    }
#endif
}

void HelixSynchronizer_YieldWhileStwActive(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    MutatorThread *self = currentMutatorThread;
    if (self != NULL &&
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        scalanative_GC_yield();
        return;
    }
    // Non-STW background VM operations (e.g. physical-page decay `madvise`)
    // hold zero locks and pause briefly in 50 us slices (bounded to 4 ms)
    // while `stopThreads == true` so they do not contend on the OS kernel VM
    // lock against STW `YieldPointTrap_arm` / `YieldPointTrap_disarm`.
    for (uint32_t step = 0U; step < 80U; step++) {
        if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                  memory_order_acquire)) {
            break;
        }
#if defined(_WIN32)
        thread_yield();
#else
        struct timespec ts = {0, 50000L};
        (void)nanosleep(&ts, NULL);
#endif
    }
#endif
}

NOINLINE void Synchronizer_yield(void) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL)
        return;
    bool wasManaged =
        (atomic_load_explicit(&self->state, memory_order_relaxed) !=
         GC_MutatorThreadState_Unmanaged);
    if (wasManaged) {
        SpillCalleeSavedRegisters();
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    } else {
        atomic_thread_fence(memory_order_seq_cst);
        if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                          memory_order_relaxed))) {
            HelixSynchronizer_NotifyMutatorSafepoint(self);
        }
    }

    atomic_fetch_add_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_relaxed);
    // Skip pre-park busy-spin while TTSP is still in progress (STW work has
    // not even started yet, so spinning burns CPU cores starving straggler
    // mutators on low-core hosts). Once TTSP finishes, spin briefly (~1-5 us;
    // capped to 32 iters on <=2-vCPU hosts) BEFORE registering as a futex
    // waiter so ultra-short STW releases skip kernel wakeups. Observing
    // `stopThreads == false` with acquire establishes the exact happens-before
    // edge with HelixSynchronizer_Release's release store.
    if (!atomic_load_explicit(&HelixSynchronizer_ttspActive,
                              memory_order_relaxed)) {
        uint32_t spinIters = (uint32_t)HelixPolicy_ComputeSpinBudgetNs(
            helixStwEffectiveCpuMilli(), HELIX_STW_RESUME_SPIN_TWO_CORE_ITERS,
            HELIX_STW_RESUME_SPIN_ITERS);
        for (uint32_t spin = 0U; spin < spinIters; spin++) {
            if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire)) {
                goto resumed;
            }
            Helix_CpuPause();
        }
    }

    atomic_store_explicit(&self->isWaiting, true, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);

    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        if (UNLIKELY(!atomic_load_explicit(&self->isWaiting,
                                           memory_order_relaxed))) {
            atomic_store_explicit(&self->isWaiting, true, memory_order_release);
            atomic_thread_fence(memory_order_seq_cst);
            if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire)) {
                break;
            }
        }
        waitForResumption(self);
    }
    atomic_store_explicit(&self->isWaiting, false, memory_order_release);

resumed:
    if (wasManaged) {
        HelixMutatorThread_Admit(self);
    }
    atomic_fetch_sub_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
}

NOINLINE void HelixSynchronizer_WaitWhileStopped(void *mutatorThread) {
    MutatorThread *self = mutatorThread != NULL ? (MutatorThread *)mutatorThread
                                                : currentMutatorThread;
    if (self == NULL) {
        uint32_t nullYields = 0U;
        while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                    memory_order_acquire)) {
            helixStwShortBackoff(nullYields++);
        }
        return;
    }

    atomic_fetch_add_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_relaxed);
    if (!atomic_load_explicit(&HelixSynchronizer_ttspActive,
                              memory_order_relaxed)) {
        uint32_t spinIters = (uint32_t)HelixPolicy_ComputeSpinBudgetNs(
            helixStwEffectiveCpuMilli(), HELIX_STW_RESUME_SPIN_TWO_CORE_ITERS,
            HELIX_STW_RESUME_SPIN_ITERS);
        for (uint32_t spin = 0U; spin < spinIters; spin++) {
            if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire)) {
                goto wait_stopped_done;
            }
            Helix_CpuPause();
        }
    }

    atomic_store_explicit(&self->isWaiting, true, memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);

    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        if (UNLIKELY(!atomic_load_explicit(&self->isWaiting,
                                           memory_order_relaxed))) {
            atomic_store_explicit(&self->isWaiting, true, memory_order_release);
            atomic_thread_fence(memory_order_seq_cst);
            if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_acquire)) {
                break;
            }
        }
        waitForResumption(self);
    }
    atomic_store_explicit(&self->isWaiting, false, memory_order_release);

wait_stopped_done:
    atomic_fetch_sub_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
}

static inline uint64_t helixStwPollSpinLimitNs(uint32_t effCpuMilli) {
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
    uint64_t fullNs = HELIX_STW_POLL_SPIN_LINUX_NS;
#else
    uint64_t fullNs = HELIX_STW_POLL_SPIN_NS;
#endif
    return HelixPolicy_ComputeSpinBudgetNs(
        effCpuMilli, HELIX_STW_POLL_SPIN_TWO_CORE_NS, fullNs);
}

static void awaitLifecycleWaiters(void) {
    if (LIKELY(atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                                    memory_order_acquire) <= 0)) {
        return;
    }
    uint64_t spinLimitNs = helixStwPollSpinLimitNs(helixStwEffectiveCpuMilli());
    if (spinLimitNs > 0ULL) {
        uint64_t spinStartNs = Time_current_nanos();
        for (uint32_t spin = 0; spin < HELIX_STW_POLL_SPIN_MAX_ITERS; spin++) {
            if (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                                     memory_order_acquire) <= 0) {
                return;
            }
            if ((spin & 63U) == 63U &&
                (Time_current_nanos() - spinStartNs) >= spinLimitNs) {
                break;
            }
            Helix_CpuPause();
        }
    }
    if (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                             memory_order_acquire) <= 0) {
        return;
    }
    uint64_t start = Time_current_millis();
    uint32_t yields = 0U;
    while (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                                memory_order_acquire) > 0 &&
           Time_current_millis() - start < 100) {
        helixStwShortBackoff(yields++);
    }
}

static inline uintptr_t helixMutatorThreadHandle(const MutatorThread *t) {
    if (t == NULL) {
        return (uintptr_t)0U;
    }
#ifdef _WIN32
    return (uintptr_t)t->threadHandle;
#elif defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    if (t->kernelThreadId > 0) {
        return (uintptr_t)t->kernelThreadId;
    }
    return (uintptr_t)t->thread;
#else
    return (uintptr_t)t->thread;
#endif
}

static void acquireCommonLocked(bool callerIsMutator)
    HELIX_REQUIRES(synchronizerLock) {
    awaitLifecycleWaiters();
    bool traceEnabled = UNLIKELY(HelixTrace_IsRecording());
    if (UNLIKELY(traceEnabled)) {
        int tracePhase =
            atomic_load_explicit(&helixHeap.phase, memory_order_relaxed);
        bool traceYoung = atomic_load_explicit(&helixHeap.youngGcActive,
                                               memory_order_relaxed);
        bool traceOld =
            atomic_load_explicit(&helixHeap.oldGcActive, memory_order_relaxed);
        helixCurTracePhaseName =
            helixStwPhaseName(tracePhase, traceYoung, traceOld);
        helixCurTraceSid = HelixTrace_NextId();
        helixCurTraceActive = true;
        HelixTrace_StwBegin(helixCurTracePhaseName, helixCurTraceSid);
    } else {
        helixCurTraceActive = false;
        helixCurTraceSid = 0ULL;
        helixCurTracePhaseName = "stw";
    }
    bool diag = UNLIKELY(helixDiagSlowStwNs > 0ULL);
    bool trackStraggler = UNLIKELY(diag || traceEnabled);
    helixCurStwStartNs = Time_current_nanos();
    bool stwPhaseOn = atomic_load_explicit(
        &HelixSynchronizer_stwPhaseStatsEnabled, memory_order_relaxed);
    uint64_t dT0 = diag ? helixCurStwStartNs : 0ULL;
    HelixMutatorThreads_LockRead();
    uint64_t dT1 = diag ? Time_current_nanos() : 0ULL;
    uint64_t dMachNs = 0ULL;
    uint64_t dArmNs = 0ULL;
    publishStopFlags();
    uint64_t dT2 = diag ? Time_current_nanos() : 0ULL;
    // Asymmetric Dekker handshake paired with HelixMutatorThread_Admit's
    // fast barrier (or hardware seq_cst lock cmpxchg on x86/x86_64): orders
    // every mutator's pre-barrier stackTop tag before our safepoint reads and
    // makes stopThreads=true visible to all subsequent fast-path admissions.
    HelixSynchronizer_AsymmetricHeavyBarrier();
    uint64_t dT3 = diag ? Time_current_nanos() : 0ULL;

    MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
    if (self != NULL) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }

    bool pollTimed = false;
    uint64_t startTime = 0;
    uint64_t lastWarn = 0;
    uint64_t lastReap = 0;
    uint32_t pollSpins = 0U;
    uint32_t pollYields = 0U;
    uint32_t targetYields = 0U;
    uint32_t firstActive = 0U;
    uint32_t mutatorCount = 0U;
    uint64_t pollSpinStartNs = 0ULL;
    uint64_t totalSpinAccumNs = 0ULL;
    uint64_t curTargetStartNs = 0ULL;
    uint64_t maxTargetWaitNs = 0ULL;
    uintptr_t maxTargetHandle = (uintptr_t)0U;
    MutatorThread *timedTarget = NULL;
    int dConcW = 0;
    uint32_t dDrains = 0U;
    uint32_t dSteals = 0U;
    int dStalled = 0;
    int dChase = 0;
    uint32_t dFreeR = 0U;
    uint32_t dCommR = 0U;

    uint32_t effCpuMilli = helixStwEffectiveCpuMilli();
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
    uint64_t spinLimitNs = HelixPolicy_ComputeSpinBudgetNs(
        effCpuMilli, HELIX_STW_POLL_SPIN_TWO_CORE_NS,
        HELIX_STW_POLL_SPIN_LINUX_NS);
    uint64_t totalSpinCapNs = HelixPolicy_ComputeSpinBudgetNs(
        effCpuMilli, HELIX_STW_POLL_SPIN_TWO_CORE_TOTAL_CAP_NS,
        HELIX_STW_POLL_SPIN_LINUX_TOTAL_CAP_NS);
#else
    uint64_t spinLimitNs = HelixPolicy_ComputeSpinBudgetNs(
        effCpuMilli, HELIX_STW_POLL_SPIN_TWO_CORE_NS, HELIX_STW_POLL_SPIN_NS);
    uint64_t totalSpinCapNs = HelixPolicy_ComputeSpinBudgetNs(
        effCpuMilli, HELIX_STW_POLL_SPIN_TWO_CORE_TOTAL_CAP_NS,
        HELIX_STW_POLL_SPIN_NS);
#endif
    // Law 1: When `spinLimitNs == 0` (`m_eff <= 1000`, i.e. 0.25c..1.0c or
    // severely oversubscribed), start `pollSpins` saturated so the coordinator
    // yields immediately into targeted `futex_wait` / `umtx` / `os_sync_wait`
    // with strictly zero wasted busy-spin iterations.
    pollSpins = (spinLimitNs > 0ULL && totalSpinCapNs > 0ULL)
                    ? 0U
                    : HELIX_STW_POLL_SPIN_MAX_ITERS;
    atomic_store_explicit(&helixHeap.lastStwJoinWaitNs, 0ULL,
                          memory_order_relaxed);
    if (UNLIKELY(diag)) {
        dConcW = atomic_load_explicit(&helixHeap.runningWorkersHint,
                                      memory_order_relaxed);
        dDrains = (uint32_t)atomic_load_explicit(
            &helixHeap.reclaimDrainsInFlight, memory_order_relaxed);
        dSteals = (uint32_t)atomic_load_explicit(
            &helixHeap.reclaimStealsInFlight, memory_order_relaxed);
        dStalled = atomic_load_explicit(&helixHeap.stalledMutators,
                                        memory_order_relaxed);
        dChase =
            atomic_load_explicit(&helixHeap.chasingMode, memory_order_relaxed)
                ? 1
                : 0;
        dFreeR = atomic_load_explicit(&helixHeap.freeRegionCount,
                                      memory_order_relaxed);
        dCommR = HelixHeap_CommittedRegions(&helixHeap);
    }
    if (UNLIKELY(trackStraggler)) {
        HelixMutatorThreads_ForEach(it) {
            mutatorCount++;
            if (it != self && !HelixMutatorThread_IsAtSafepoint(it)) {
                firstActive++;
            }
        }
    }

    // Monotonic O(N) cursor scan with demand-armed trap page: once
    // `stopThreads == true` and the Dekker barrier complete under
    // `HelixMutatorThreads_LockRead()`, any mutator observed at a safepoint
    // cannot re-enter Managed. When every mutator is already parked (e.g.
    // blocked in @blocking I/O or allocation stall), we skip both
    // `YieldPointTrap_arm` (`mprotect(PROT_NONE)`) and `YieldPointTrap_disarm`,
    // eliminating kernel VM lock contention and cross-CPU TLB shootdown IPIs.
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    bool trapArmed = false;
    helixCurTrapArmed = false;
#endif
    helixCurLastStraggler = NULL;
    MutatorThread *scanCursor = helixMutatorThreads;
    while (scanCursor != NULL) {
        if (scanCursor == self ||
            HelixMutatorThread_IsAtSafepoint(scanCursor)) {
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
        cursor_at_safepoint:;
#endif
            if (UNLIKELY(trackStraggler && timedTarget == scanCursor &&
                         curTargetStartNs > 0ULL)) {
                uint64_t tDone = Time_current_nanos();
                uint64_t wNs = tDone >= curTargetStartNs
                                   ? (tDone - curTargetStartNs)
                                   : 0ULL;
                if (wNs > maxTargetWaitNs) {
                    maxTargetWaitNs = wNs;
                    maxTargetHandle = helixMutatorThreadHandle(scanCursor);
                }
                timedTarget = NULL;
                curTargetStartNs = 0ULL;
            }
            if (pollSpinStartNs > 0ULL) {
                uint64_t sEnd = Time_current_nanos();
                if (sEnd > pollSpinStartNs) {
                    totalSpinAccumNs += (sEnd - pollSpinStartNs);
                }
                pollSpinStartNs = 0ULL;
            }
            // Give each subsequent active straggler a fresh micro-spin window
            // (bounded by `totalSpinCapNs` across the STW handshake) so a 2nd
            // or 3rd straggler finishing within a few microseconds never pays
            // a cold kernel futex / XNU timer-coalescing penalty.
            pollSpins =
                (spinLimitNs > 0ULL && totalSpinAccumNs < totalSpinCapNs)
                    ? 0U
                    : HELIX_STW_POLL_SPIN_MAX_ITERS;
            targetYields = 0U;
            scanCursor = scanCursor->next;
            continue;
        }
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
        if (!trapArmed) {
            // Brief ~100ns grace before paying an OS
            // `mprotect`/`VirtualProtect` TLB shootdown IPI so mutators
            // mid-`Admit` rollback or exiting to Unmanaged finish without
            // touching kernel VM locks (skipped on <= 1.0 effective core where
            // no parallel peer is executing concurrently).
            if (spinLimitNs > 0ULL) {
                for (uint32_t g = 0U; g < 8U; g++) {
                    Helix_CpuPause();
                    if (HelixMutatorThread_IsAtSafepoint(scanCursor)) {
                        goto cursor_at_safepoint;
                    }
                }
            }
            armYieldPointTrap(diag ? &dMachNs : NULL, diag ? &dArmNs : NULL);
            trapArmed = true;
            helixCurTrapArmed = true;
            if (HelixMutatorThread_IsAtSafepoint(scanCursor)) {
                goto cursor_at_safepoint;
            }
        }
#endif
        helixCurLastStraggler = scanCursor;
        if (UNLIKELY(trackStraggler && timedTarget != scanCursor)) {
            timedTarget = scanCursor;
            curTargetStartNs = Time_current_nanos();
        }
        if (pollSpins < HELIX_STW_POLL_SPIN_MAX_ITERS) {
            if (pollSpins == 0U) {
                pollSpinStartNs = Time_current_nanos();
            } else if ((pollSpins & 63U) == 63U) {
                uint64_t nowSpinNs = Time_current_nanos();
                uint64_t curElapsedNs = nowSpinNs >= pollSpinStartNs
                                            ? (nowSpinNs - pollSpinStartNs)
                                            : 0ULL;
                if (curElapsedNs >= spinLimitNs ||
                    (totalSpinAccumNs + curElapsedNs) >= totalSpinCapNs) {
                    totalSpinAccumNs += curElapsedNs;
                    pollSpinStartNs = 0ULL;
                    pollSpins = HELIX_STW_POLL_SPIN_MAX_ITERS;
                    goto poll_backoff;
                }
            }
            pollSpins++;
            if (pollSpins >= HELIX_STW_POLL_SPIN_MAX_ITERS &&
                pollSpinStartNs > 0ULL) {
                uint64_t sEnd = Time_current_nanos();
                if (sEnd > pollSpinStartNs) {
                    totalSpinAccumNs += (sEnd - pollSpinStartNs);
                }
                pollSpinStartNs = 0ULL;
            }
            Helix_CpuPause();
            continue;
        }
    poll_backoff:;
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
            if (reapTerminated(self)) {
                // `reapTerminated` transiently drops `LockRead()` to unlink
                // dead nodes; re-establish the asymmetric heavy barrier before
                // restarting `scanCursor` from the list head so any newly
                // registered thread cannot race past `stopThreads = true`.
                HelixSynchronizer_AsymmetricHeavyBarrier();
                timedTarget = NULL;
                curTargetStartNs = 0ULL;
                targetYields = 0U;
                scanCursor = helixMutatorThreads;
                continue;
            }
        }
        if (warnMs > 0 && now - lastWarn >= warnMs) {
            lastWarn = now;
            int activeCount = 0;
            HelixMutatorThreads_ForEach(it) {
                if (it != self && !HelixMutatorThread_IsAtSafepoint(it)) {
                    activeCount++;
                }
            }
            GC_LOG_WARN("Helix GC: waiting for %d mutator(s) to reach "
                        "safepoint (%.1fs)",
                        activeCount, elapsed / 1000.0);
            diagnoseStuckThreads(self, activeCount);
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
#if defined(HELIX_SYNC_HAS_BUCKET_WAIT)
        {
            bool didEventWait = false;
#if defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
            bool canEventWait = false;
            if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4,
                                    watchOS 10.4, *)) {
                canEventWait = true;
            }
#else
            const bool canEventWait = true;
#endif
            if (canEventWait) {
                MutatorThread *target = scanCursor;
                uint32_t ttspEpoch = atomic_load_explicit(&g_helixTtspEpoch,
                                                          memory_order_seq_cst);
                atomic_store_explicit(&g_helixTtspTarget, (uintptr_t)target,
                                      memory_order_seq_cst);
                // Full StoreLoad barrier ordering `g_helixTtspTarget = target`
                // before `IsAtSafepoint(target)` acquire check (Dekker pair
                // with `HelixSynchronizer_NotifyMutatorSafepoint`).
                atomic_thread_fence(memory_order_seq_cst);
                if (HelixMutatorThread_IsAtSafepoint(target)) {
                    atomic_store_explicit(&g_helixTtspTarget, 0U,
                                          memory_order_relaxed);
                    if (UNLIKELY(trackStraggler && timedTarget == target &&
                                 curTargetStartNs > 0ULL)) {
                        uint64_t tDone = Time_current_nanos();
                        uint64_t wNs = tDone >= curTargetStartNs
                                           ? (tDone - curTargetStartNs)
                                           : 0ULL;
                        if (wNs > maxTargetWaitNs) {
                            maxTargetWaitNs = wNs;
                            maxTargetHandle = helixMutatorThreadHandle(target);
                        }
                        timedTarget = NULL;
                        curTargetStartNs = 0ULL;
                    }
                    if (pollSpinStartNs > 0ULL) {
                        uint64_t sEnd = Time_current_nanos();
                        if (sEnd > pollSpinStartNs) {
                            totalSpinAccumNs += (sEnd - pollSpinStartNs);
                        }
                        pollSpinStartNs = 0ULL;
                    }
                    pollSpins = (spinLimitNs > 0ULL &&
                                 totalSpinAccumNs < totalSpinCapNs)
                                    ? 0U
                                    : HELIX_STW_POLL_SPIN_MAX_ITERS;
                    targetYields = 0U;
                    scanCursor = target->next;
                    continue;
                }
                uint64_t waitTimeoutNs =
                    HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(
                        targetYields, effCpuMilli);
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
                struct timespec ts = {0, (long)waitTimeoutNs};
                int savedErrno = errno;
                helixSyncWaitWord32(&g_helixTtspEpoch, ttspEpoch, &ts);
                errno = savedErrno;
                didEventWait = true;
#elif defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
                if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4,
                                        watchOS 10.4, *)) {
                    int savedErrno = errno;
                    (void)os_sync_wait_on_address_with_timeout(
                        (void *)&g_helixTtspEpoch, (uint64_t)ttspEpoch,
                        sizeof(uint32_t), OS_SYNC_WAIT_ON_ADDRESS_NONE,
                        OS_CLOCK_MACH_ABSOLUTE_TIME, waitTimeoutNs);
                    errno = savedErrno;
                    didEventWait = true;
                }
#endif
                atomic_store_explicit(&g_helixTtspTarget, 0U,
                                      memory_order_relaxed);
            }
            if (didEventWait) {
                pollYields++;
                targetYields++;
            } else {
                helixStwShortBackoff(pollYields++);
            }
        }
#else
        (void)targetYields;
        helixStwShortBackoff(pollYields++);
#endif
    }
    atomic_store_explicit(&HelixSynchronizer_ttspActive, false,
                          memory_order_release);
    helixCurStwStoppedNs = Time_current_nanos();
    if (UNLIKELY(stwPhaseOn) &&
        helixCurStwStoppedNs >= helixCurStwStartNs) {
        HelixSynchronizer_RecordStwPhase(HELIX_STW_PHASE_PARK,
                                         helixCurStwStoppedNs -
                                             helixCurStwStartNs);
    }
    if (UNLIKELY(helixCurTraceActive)) {
        uint64_t ttspNs = helixCurStwStoppedNs >= helixCurStwStartNs
                              ? (helixCurStwStoppedNs - helixCurStwStartNs)
                              : 0ULL;
        uint64_t stragThreshNs = HelixTrace_StragglerThresholdNs();
        if (UNLIKELY(stragThreshNs > 0ULL &&
                     (ttspNs >= stragThreshNs ||
                      maxTargetWaitNs >= stragThreshNs))) {
            HelixTrace_TtspStraggler(helixCurTraceSid, helixCurTracePhaseName,
                                     ttspNs, maxTargetWaitNs, maxTargetHandle,
                                     firstActive, mutatorCount);
        }
        HelixTrace_StwStopped(helixCurTracePhaseName, helixCurTraceSid);
    }
    if (diag) {
        uint64_t rawPollNs =
            helixCurStwStoppedNs >= dT3 ? (helixCurStwStoppedNs - dT3) : 0ULL;
        uint64_t trapNs = dMachNs + dArmNs;
        helixCurDiag.active = true;
        helixCurDiag.lockNs = dT1 >= dT0 ? (dT1 - dT0) : 0ULL;
        helixCurDiag.suspendNs = (dT2 >= dT1 ? (dT2 - dT1) : 0ULL) + trapNs;
        helixCurDiag.machResetNs = dMachNs;
        helixCurDiag.armNs = dArmNs;
        helixCurDiag.heavyNs = dT3 >= dT2 ? (dT3 - dT2) : 0ULL;
        helixCurDiag.pollNs = rawPollNs >= trapNs ? (rawPollNs - trapNs) : 0ULL;
        helixCurDiag.maxTargetWaitNs = maxTargetWaitNs;
        helixCurDiag.firstActive = firstActive;
        helixCurDiag.mutatorCount = mutatorCount;
        helixCurDiag.pollYields = pollYields;
        helixCurDiag.concWorkers = dConcW;
        helixCurDiag.reclaimDrains = dDrains;
        helixCurDiag.reclaimSteals = dSteals;
        helixCurDiag.stalledMutators = dStalled;
        helixCurDiag.chasing = dChase;
        helixCurDiag.freeRegions = dFreeR;
        helixCurDiag.committedRegions = dCommR;
    } else {
        helixCurDiag.active = false;
    }
}

bool HelixSynchronizer_Acquire(void) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (!helix_mutex_tryLock(&synchronizerLock)) {
        Synchronizer_yield();
        return false;
    }
    acquireCommonLocked(true);
    return true;
}

void HelixSynchronizer_AcquireBlocking(bool callerIsMutator)
    HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (callerIsMutator) {
        while (!helix_mutex_tryLock(&synchronizerLock)) {
            Synchronizer_yield();
        }
    } else {
        helix_mutex_lock(&synchronizerLock);
    }
    acquireCommonLocked(callerIsMutator);
}

void HelixSynchronizer_Release(bool callerIsMutator)
    HELIX_NO_THREAD_SAFETY_ANALYSIS {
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
    bool diag = UNLIKELY(helixCurDiag.active);
    uint64_t rT0 = diag ? Time_current_nanos() : 0ULL;
    uint64_t dDisarmNs = 0ULL;
    uint64_t dWakeNs = 0ULL;
    uint32_t dWoke = 0U;
    uint32_t dWokeBuckets = 0U;
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    bool wasTrapArmed = helixCurTrapArmed;
    helixCurTrapArmed = false;
#else
    const bool wasTrapArmed = false;
#endif
#if defined(HELIX_SYNC_HAS_BUCKET_WAIT)
    MutatorThread *releaseLastStraggler = helixCurLastStraggler;
    uint32_t deferredStragglerBucket =
        releaseLastStraggler != NULL
            ? helixResumeBucketForThread(releaseLastStraggler)
            : 0U;
#endif
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    if (wasTrapArmed) {
        YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
    }
#else
    (void)wasTrapArmed;
#endif
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_seq_cst);
    HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_STOP);
    uint64_t deferredBucketMask = atomic_exchange_explicit(
        &g_helixResumeBucketMask, 0ULL, memory_order_seq_cst);
    uint32_t deferredFutexWaiters =
        atomic_load_explicit(&g_helixResumeWaiters, memory_order_relaxed);
    {
        uint64_t m = deferredBucketMask;
        while (m != 0ULL) {
            uint32_t b = (uint32_t)__builtin_ctzll(m);
            m &= (m - 1ULL);
            atomic_fetch_add_explicit(&g_helixResumeBucketEpoch[b], 1U,
                                      memory_order_seq_cst);
        }
    }
    if (diag) {
        dDisarmNs = Time_current_nanos() - rT0;
        dWoke = deferredFutexWaiters;
        dWokeBuckets = (uint32_t)__builtin_popcountll(deferredBucketMask);
    }
#else
#if defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
    bool usedAppleDeferredWake = false;
    uint64_t deferredAppleBucketMask = 0ULL;
    if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4, watchOS 10.4, *)) {
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
        if (wasTrapArmed) {
            YieldPointTrap_disarm(scalanative_GC_yieldpoint_trap);
        }
#endif
        atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                              memory_order_seq_cst);
        HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_STOP);
        deferredAppleBucketMask = atomic_exchange_explicit(
            &g_helixResumeBucketMask, 0ULL, memory_order_seq_cst);
        uint32_t deferredAppleWaiters =
            atomic_load_explicit(&g_helixResumeWaiters, memory_order_relaxed);
        uint64_t m = deferredAppleBucketMask;
        while (m != 0ULL) {
            uint32_t b = (uint32_t)__builtin_ctzll(m);
            m &= (m - 1ULL);
            atomic_fetch_add_explicit(&g_helixResumeBucketEpoch[b], 1U,
                                      memory_order_seq_cst);
        }
        usedAppleDeferredWake = true;
        if (diag) {
            dDisarmNs = Time_current_nanos() - rT0;
            dWoke = deferredAppleWaiters;
            dWokeBuckets =
                (uint32_t)__builtin_popcountll(deferredAppleBucketMask);
        }
    }
    if (!usedAppleDeferredWake)
#endif
    {
        resumeThreads(wasTrapArmed, diag ? &dDisarmNs : NULL,
                      diag ? &dWakeNs : NULL, diag ? &dWoke : NULL);
    }
#endif
    helixCurLastStraggler = NULL;
    // Sample the true STW end timestamp IMMEDIATELY after `resumeThreads()`
    // (disarm + stopThreads=false + any sleeper wakeup) and BEFORE unlocking
    // `MutatorThreads` / emitting trace markers so OS preemption after all
    // mutators have already resumed execution is never falsely charged to
    // STW `work_ns`.
    uint64_t stwEndNs = Time_current_nanos();
    if (self != NULL) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
    }
    HelixMutatorThreads_UnlockRead();
    HelixStwRecord flushBatch[HELIX_STW_STATS_BATCH];
    size_t flushCount = 0;
    HelixStwDiagBreakdown diagCopy = {0};
    bool statsActive =
        atomic_load_explicit(&helixStwStatsEnabled, memory_order_acquire);
    {
        uint64_t endNs = stwEndNs;
        uint64_t postNowNs = diag ? Time_current_nanos() : endNs;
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
        if (UNLIKELY(helixCurTraceActive)) {
            uint32_t freeReg = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                    memory_order_acquire);
            uint32_t commReg = HelixHeap_CommittedRegions(&helixHeap);
            if (freeReg > commReg) {
                freeReg = commReg;
            }
            uint32_t pinReg = atomic_load_explicit(
                &helixHeap.lastYoungPinnedRegions, memory_order_relaxed);
            // Use `helixStwLabel(&rec)` (post-work phase) so pauses that set
            // `HELIX_PHASE_FULL_STW` inside STW emit `"full_stw"` cleanly.
            HelixTrace_StwEnd(helixCurTraceSid, helixStwLabel(&rec), rec.ttspNs,
                              rec.workNs, freeReg, commReg, pinReg);
            helixCurTraceActive = false;
        }
        helixRecordPauseInfoLocked(&rec);
        if (UNLIKELY(helixCurDiag.active && helixDiagSlowStwNs > 0ULL &&
                     rec.totalNs >= helixDiagSlowStwNs)) {
            diagCopy = helixCurDiag;
            diagCopy.ttspNs = rec.ttspNs;
            diagCopy.workNs = rec.workNs;
            diagCopy.preRelNs = rT0 >= pNs ? (rT0 - pNs) : 0ULL;
            diagCopy.disarmNs = dDisarmNs;
            diagCopy.wakeNs = dWakeNs;
            diagCopy.postNs = postNowNs >= endNs ? (postNowNs - endNs) : 0ULL;
            diagCopy.wokeCount = dWoke;
            diagCopy.wokeBuckets = dWokeBuckets;
            diagCopy.stwWorkers = (uint32_t)atomic_load_explicit(
                &helixHeap.lastStwRootWorkers, memory_order_relaxed);
            diagCopy.stwJoinWaitNs = atomic_exchange_explicit(
                &helixHeap.lastStwJoinWaitNs, 0ULL, memory_order_relaxed);
            diagCopy.phase = rec.phase;
            diagCopy.youngActive = rec.youngActive;
            diagCopy.oldActive = rec.oldActive;
        }
        if (UNLIKELY(statsActive)) {
            helixStwBuf[helixStwBufCount++] = rec;
            bool shouldFlush = (helixStwBufCount >= HELIX_STW_STATS_BATCH) ||
                               (rec.phase == HELIX_PHASE_FULL_STW) ||
                               (helixStwStatsLastFlushNs == 0ULL) ||
                               (endNs >= helixStwStatsLastFlushNs &&
                                (endNs - helixStwStatsLastFlushNs) >=
                                    HELIX_STW_STATS_FLUSH_INTERVAL_NS);
            if (shouldFlush) {
                memcpy(flushBatch, helixStwBuf,
                       helixStwBufCount * sizeof(HelixStwRecord));
                flushCount = helixStwBufCount;
                helixStwBufCount = 0;
                helixStwStatsBeginWrite();
                helixStwStatsLastFlushNs = endNs;
            }
            atomic_store_explicit(&helixStwBufPending, helixStwBufCount,
                                  memory_order_release);
        }
    }
    helixCurDiag.active = false;
    helix_mutex_unlock(&synchronizerLock);
#if defined(HELIX_SYNC_BUCKET_WAIT_ALWAYS)
    // Issue per-bucket kernel wake strictly after releasing both
    // MutatorThreads read lock and synchronizerLock, waking remote-CPU buckets
    // before the coordinator's own CPU / straggler bucket so the OS scheduler
    // returns each mutator to its home core instead of stacking two mutators
    // onto one core.
    if (deferredBucketMask != 0ULL) {
        int myCpu = HelixHeap_CurrentCpuId();
        uint32_t myBucket = (myCpu >= 0)
                                ? ((uint32_t)myCpu & HELIX_RESUME_BUCKET_MASK)
                                : deferredStragglerBucket;
        uint64_t myBit = 1ULL << myBucket;
        uint64_t otherMask = deferredBucketMask & ~myBit;
        while (otherMask != 0ULL) {
            uint32_t b = (uint32_t)__builtin_ctzll(otherMask);
            otherMask &= (otherMask - 1ULL);
            helixSyncWakeWord32(&g_helixResumeBucketEpoch[b], INT_MAX);
        }
        if ((deferredBucketMask & myBit) != 0ULL) {
            helixSyncWakeWord32(&g_helixResumeBucketEpoch[myBucket], INT_MAX);
        }
    }
#elif defined(HELIX_APPLE_HAS_OS_SYNC_WAIT)
    // Mirror per-bucket futex/umtx wake: issue os_sync_wake_by_address_all
    // strictly after releasing both MutatorThreads read lock and
    // synchronizerLock, waking remote buckets before `deferredStragglerBucket`
    // (the mutator that just handed off its core to the STW coordinator).
    if (usedAppleDeferredWake && deferredAppleBucketMask != 0ULL) {
        if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4,
                                watchOS 10.4, *)) {
            uint64_t selfBit = 1ULL << deferredStragglerBucket;
            uint64_t otherMask = deferredAppleBucketMask & ~selfBit;
            while (otherMask != 0ULL) {
                uint32_t b = (uint32_t)__builtin_ctzll(otherMask);
                otherMask &= (otherMask - 1ULL);
                (void)os_sync_wake_by_address_all(
                    (void *)&g_helixResumeBucketEpoch[b], sizeof(uint32_t),
                    OS_SYNC_WAKE_BY_ADDRESS_NONE);
            }
            if ((deferredAppleBucketMask & selfBit) != 0ULL) {
                (void)os_sync_wake_by_address_all(
                    (void *)&g_helixResumeBucketEpoch[deferredStragglerBucket],
                    sizeof(uint32_t), OS_SYNC_WAKE_BY_ADDRESS_NONE);
            }
        }
    }
#endif
    if (UNLIKELY(diagCopy.active)) {
        HelixStwRecord fakeRec = {.startNs = 0ULL,
                                  .ttspNs = diagCopy.ttspNs,
                                  .workNs = diagCopy.workNs,
                                  .totalNs = diagCopy.ttspNs + diagCopy.workNs,
                                  .phase = diagCopy.phase,
                                  .youngActive = diagCopy.youngActive,
                                  .oldActive = diagCopy.oldActive};
        fprintf(stderr,
                "[HELIX_DIAG_STW] phase=%s total=%.3fms ttsp=%.3fms "
                "work=%.3fms (preRel=%.3f disarm=%.3f wake=%.3f post=%.3f "
                "woke=%u wBuckets=%u | lock=%.3f mach=%.3f arm=%.3f heavy=%.3f "
                "poll=%.3f firstAct=%u/%u yields=%u maxStrag=%.3f | "
                "stwW=%u join=%.3f concW=%d drains=%u steals=%u "
                "stalled=%d chase=%d free=%u/%u)\n",
                helixStwLabel(&fakeRec),
                (double)(diagCopy.ttspNs + diagCopy.workNs) / 1e6,
                (double)diagCopy.ttspNs / 1e6, (double)diagCopy.workNs / 1e6,
                (double)diagCopy.preRelNs / 1e6,
                (double)diagCopy.disarmNs / 1e6, (double)diagCopy.wakeNs / 1e6,
                (double)diagCopy.postNs / 1e6, diagCopy.wokeCount,
                diagCopy.wokeBuckets, (double)diagCopy.lockNs / 1e6,
                (double)diagCopy.machResetNs / 1e6,
                (double)diagCopy.armNs / 1e6, (double)diagCopy.heavyNs / 1e6,
                (double)diagCopy.pollNs / 1e6, diagCopy.firstActive,
                diagCopy.mutatorCount, diagCopy.pollYields,
                (double)diagCopy.maxTargetWaitNs / 1e6, diagCopy.stwWorkers,
                (double)diagCopy.stwJoinWaitNs / 1e6, diagCopy.concWorkers,
                diagCopy.reclaimDrains, diagCopy.reclaimSteals,
                diagCopy.stalledMutators, diagCopy.chasing,
                diagCopy.freeRegions, diagCopy.committedRegions);
    }
    if (UNLIKELY(flushCount > 0)) {
        helixStwStatsEndWrite(flushBatch, flushCount);
    }
}

#else // !SCALANATIVE_MULTITHREADING_ENABLED

void HelixSynchronizer_Init(void) {
    helix_mutex_init(&synchronizerLock);
    helixResetSafepointActionBits();
    HelixSynchronizer_ResetPauseInfo();
    helixStwStatsInit();
    HelixTrace_Init();
    long diagUs = Parse_Env_Or_Default_Long("GC_HELIX_DIAG_STW_US", 0L);
    if (diagUs > 0L) {
        uint64_t diagUsU = (uint64_t)diagUs;
        helixDiagSlowStwNs = (diagUsU > (UINT64_MAX / 1000ULL))
                                 ? UINT64_MAX
                                 : (diagUsU * 1000ULL);
    } else {
        helixDiagSlowStwNs = 0ULL;
    }
    long stallUs = Parse_Env_Or_Default_Long("GC_HELIX_DIAG_STALL_US", diagUs);
    if (stallUs > 0L) {
        uint64_t stallUsU = (uint64_t)stallUs;
        helixDiagSlowStallNs = (stallUsU > (UINT64_MAX / 1000ULL))
                                   ? UINT64_MAX
                                   : (stallUsU * 1000ULL);
    } else {
        helixDiagSlowStallNs = 0ULL;
    }
}

NOINLINE void Synchronizer_yield(void) {}
void HelixSynchronizer_WaitWhileStopped(void *mutatorThread) {
    (void)mutatorThread;
}
void HelixSynchronizer_NotifyMutatorSafepoint(const void *mutatorThread) {
    (void)mutatorThread;
}
void HelixSynchronizer_YieldForPendingStw(void) {}
void HelixSynchronizer_YieldWhileStwActive(void) {}

static void stAcquireTraceBeginLocked(void) HELIX_REQUIRES(synchronizerLock) {
    if (UNLIKELY(HelixTrace_IsRecording())) {
        int tracePhase =
            atomic_load_explicit(&helixHeap.phase, memory_order_relaxed);
        bool traceYoung = atomic_load_explicit(&helixHeap.youngGcActive,
                                               memory_order_relaxed);
        bool traceOld =
            atomic_load_explicit(&helixHeap.oldGcActive, memory_order_relaxed);
        helixCurTracePhaseName =
            helixStwPhaseName(tracePhase, traceYoung, traceOld);
        helixCurTraceSid = HelixTrace_NextId();
        helixCurTraceActive = true;
        HelixTrace_StwBegin(helixCurTracePhaseName, helixCurTraceSid);
        HelixTrace_StwStopped(helixCurTracePhaseName, helixCurTraceSid);
    } else {
        helixCurTraceActive = false;
        helixCurTraceSid = 0ULL;
        helixCurTracePhaseName = "stw";
    }
}

bool HelixSynchronizer_Acquire(void) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    helix_mutex_lock(&synchronizerLock);
    stAcquireTraceBeginLocked();
    helixCurStwStartNs = Time_current_nanos();
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
    }
    return true;
}

void HelixSynchronizer_AcquireBlocking(bool callerIsMutator)
    HELIX_NO_THREAD_SAFETY_ANALYSIS {
    helix_mutex_lock(&synchronizerLock);
    stAcquireTraceBeginLocked();
    helixCurStwStartNs = Time_current_nanos();
    if (callerIsMutator && currentMutatorThread != NULL) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
    }
}

void HelixSynchronizer_Release(bool callerIsMutator)
    HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (callerIsMutator && currentMutatorThread != NULL) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Managed);
    }
    HelixStwRecord flushBatch[HELIX_STW_STATS_BATCH];
    size_t flushCount = 0;
    {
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
        if (UNLIKELY(helixCurTraceActive)) {
            uint32_t freeReg = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                    memory_order_acquire);
            uint32_t commReg = HelixHeap_CommittedRegions(&helixHeap);
            if (freeReg > commReg) {
                freeReg = commReg;
            }
            uint32_t pinReg = atomic_load_explicit(
                &helixHeap.lastYoungPinnedRegions, memory_order_relaxed);
            HelixTrace_StwEnd(helixCurTraceSid, helixStwLabel(&rec), rec.ttspNs,
                              rec.workNs, freeReg, commReg, pinReg);
            helixCurTraceActive = false;
        }
        helixRecordPauseInfoLocked(&rec);
        if (UNLIKELY(atomic_load_explicit(&helixStwStatsEnabled,
                                          memory_order_acquire))) {
            helixStwBuf[helixStwBufCount++] = rec;
            bool shouldFlush = (helixStwBufCount >= HELIX_STW_STATS_BATCH) ||
                               (rec.phase == HELIX_PHASE_FULL_STW) ||
                               (helixStwStatsLastFlushNs == 0ULL) ||
                               (endNs >= helixStwStatsLastFlushNs &&
                                (endNs - helixStwStatsLastFlushNs) >=
                                    HELIX_STW_STATS_FLUSH_INTERVAL_NS);
            if (shouldFlush) {
                memcpy(flushBatch, helixStwBuf,
                       helixStwBufCount * sizeof(HelixStwRecord));
                flushCount = helixStwBufCount;
                helixStwBufCount = 0;
                helixStwStatsBeginWrite();
                helixStwStatsLastFlushNs = endNs;
            }
            atomic_store_explicit(&helixStwBufPending, helixStwBufCount,
                                  memory_order_release);
        }
    }
    helix_mutex_unlock(&synchronizerLock);
    if (UNLIKELY(flushCount > 0)) {
        helixStwStatsEndWrite(flushBatch, flushCount);
    }
}

#endif // SCALANATIVE_MULTITHREADING_ENABLED

#endif // SCALANATIVE_GC_HELIX

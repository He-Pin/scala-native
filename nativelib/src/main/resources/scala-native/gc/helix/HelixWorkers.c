#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollector.h"
#include "HelixHeap.h"
#include "HelixMutator.h"
#include "HelixSynchronizer.h"
#include "nativeMemory.h"
#include "shared/GCConfig.h"
#include "shared/Log.h"
#include "shared/ThreadUtil.h"
#include "shared/Time.h"
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <signal.h>
#include <unistd.h>
#endif
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <stdio.h>
#include <sys/prctl.h>
#endif
#if defined(__APPLE__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
#include <pthread/qos.h>
#include <sys/sysctl.h>
#endif

#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
static cpu_set_t helixStartupAffinity;
static bool helixHasStartupAffinity = false;
static cpu_set_t helixPerfCpuMask;
static bool helixHasPerfCpuMask = false;

HELIX_INTERNAL void helix_saveStartupAffinity(void) {
    helixHasStartupAffinity =
        (sched_getaffinity(0, sizeof(cpu_set_t), &helixStartupAffinity) == 0);
}

static bool helixReadSysfsText(const char *path, char *buf, size_t bufSize) {
    if (bufSize < 2U) {
        return false;
    }
    int fd;
    do {
        fd = open(path, O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return false;
    }
    ssize_t n;
    do {
        n = read(fd, buf, bufSize - 1U);
    } while (n < 0 && errno == EINTR);
    close(fd);
    if (n <= 0) {
        return false;
    }
    buf[n] = '\0';
    return true;
}

static bool helixReadSysfsUint64(const char *path, uint64_t *outVal) {
    char buf[64];
    if (!helixReadSysfsText(path, buf, sizeof(buf))) {
        return false;
    }
    const char *p = buf;
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') {
        p++;
    }
    if (*p < '0' || *p > '9') {
        return false;
    }
    char *end = NULL;
    unsigned long long v = strtoull(p, &end, 10);
    if (end == p) {
        return false;
    }
    *outVal = (uint64_t)v;
    return true;
}

// Detect heterogeneous Performance/Big cluster on Linux & Android multi-cluster
// CPUs (Intel Hybrid `/sys/devices/cpu_core/cpus` and ARM64 big.LITTLE / 3-tier
// Prime+Big+Little `/sys/devices/system/cpu/cpu<N>/cpu_capacity` or
// `cpufreq/cpuinfo_max_freq`). Strictly intersected with `helixStartupAffinity`
// so container/taskset pins are never violated; pure homogeneous servers
// (EPYC/Xeon/Graviton) cleanly return `logicalProcs` with zero pinning.
static int helixDetectLinuxPerfCores(int logicalProcs) {
    if (logicalProcs <= 2) {
        return logicalProcs;
    }
    cpu_set_t perfSet;
    CPU_ZERO(&perfSet);

    // 1) Intel 12th-15th Gen Hybrid x86 P-core cpulist (e.g. "0-15" or "0-7").
    char cpuList[256];
    if (helixReadSysfsText("/sys/devices/cpu_core/cpus", cpuList,
                           sizeof(cpuList))) {
        const char *p = cpuList;
        while (*p != '\0') {
            while (*p == ' ' || *p == ',' || *p == '\n' || *p == '\r') {
                p++;
            }
            if (*p < '0' || *p > '9') {
                break;
            }
            char *end = NULL;
            long lo = strtol(p, &end, 10);
            if (end == p) {
                break;
            }
            long hi = lo;
            p = end;
            if (*p == '-') {
                p++;
                hi = strtol(p, &end, 10);
                if (end == p) {
                    break;
                }
                p = end;
            }
            for (long c = lo; c <= hi && c < CPU_SETSIZE; c++) {
                if (c >= 0 && (!helixHasStartupAffinity ||
                               CPU_ISSET((int)c, &helixStartupAffinity))) {
                    CPU_SET((int)c, &perfSet);
                }
            }
        }
        int cnt = CPU_COUNT(&perfSet);
        if (cnt >= 1 && cnt < logicalProcs) {
            helixPerfCpuMask = perfSet;
            helixHasPerfCpuMask = true;
            return cnt;
        }
        return logicalProcs;
    }

    // 2) Android / Linux ARM64 multi-cluster (Prime+Big vs Little): inspect
    //    `cpu_capacity` (55% threshold keeps Prime 1024 + Big 600-850 while
    //    excluding 4-6x slower Little 250-450), falling back to max frequency.
    long onlineMax = sysconf(_SC_NPROCESSORS_CONF);
    if (onlineMax <= 0) {
        onlineMax = logicalProcs;
    }
    if (onlineMax > CPU_SETSIZE) {
        onlineMax = CPU_SETSIZE;
    }
    if (onlineMax > 256) {
        onlineMax = 256;
    }
    uint64_t metrics[256];
    bool valid[256];
    memset(valid, 0, sizeof(valid));
    uint64_t maxMetric = 0ULL;
    uint64_t minMetric = UINT64_MAX;
    int seenCount = 0;
    bool usingCap = true;

    for (int pass = 0; pass < 2 && seenCount == 0; pass++) {
        usingCap = (pass == 0);
        maxMetric = 0ULL;
        minMetric = UINT64_MAX;
        for (int cpu = 0; cpu < (int)onlineMax; cpu++) {
            if (helixHasStartupAffinity &&
                !CPU_ISSET(cpu, &helixStartupAffinity)) {
                continue;
            }
            char path[128];
            if (usingCap) {
                snprintf(path, sizeof(path),
                         "/sys/devices/system/cpu/cpu%d/cpu_capacity", cpu);
            } else {
                snprintf(
                    path, sizeof(path),
                    "/sys/devices/system/cpu/cpu%d/cpufreq/cpuinfo_max_freq",
                    cpu);
            }
            uint64_t val = 0ULL;
            if (helixReadSysfsUint64(path, &val) && val > 0ULL) {
                metrics[cpu] = val;
                valid[cpu] = true;
                seenCount++;
                if (val > maxMetric) {
                    maxMetric = val;
                }
                if (val < minMetric) {
                    minMetric = val;
                }
            }
        }
    }
    if (seenCount >= 2 && maxMetric > 0ULL && minMetric < maxMetric) {
        uint64_t pct = usingCap ? 55ULL : 70ULL;
        uint64_t thresh = (maxMetric * pct) / 100ULL;
        CPU_ZERO(&perfSet);
        for (int cpu = 0; cpu < (int)onlineMax; cpu++) {
            if (valid[cpu] && metrics[cpu] >= thresh) {
                CPU_SET(cpu, &perfSet);
            }
        }
        int cnt = CPU_COUNT(&perfSet);
        if (cnt >= 1 && cnt < logicalProcs) {
            helixPerfCpuMask = perfSet;
            helixHasPerfCpuMask = true;
            return cnt;
        }
    }
    return logicalProcs;
}
#endif

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static int getHostOnlineProcs(void) {
#ifdef SCALANATIVE_GC_HELIX_NO_MMU
    return 1;
#elif defined(_WIN32)
    int n = 0;
#ifdef ALL_PROCESSOR_GROUPS
    DWORD activeProcs = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
    if (activeProcs > 0U) {
        n = (int)activeProcs;
    }
#endif
    if (n <= 0) {
        SYSTEM_INFO sysinfo;
        GetSystemInfo(&sysinfo);
        n = (int)sysinfo.dwNumberOfProcessors;
    }
    if (n < 1) {
        n = 1;
    }
    if (n > HELIX_MAX_GC_THREADS) {
        n = HELIX_MAX_GC_THREADS;
    }
    return n;
#else
    long nLong = sysconf(_SC_NPROCESSORS_ONLN);
    int n = (nLong > 0) ? (int)nLong : 1;
    if (n < 1) {
        n = 1;
    }
    if (n > HELIX_MAX_GC_THREADS) {
        n = HELIX_MAX_GC_THREADS;
    }
    return n;
#endif
}
#endif

int HelixWorkers_ProbeLiveAffinityProcs(void) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) ||                            \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
    return 1;
#else
    int n = getHostOnlineProcs();
#ifdef _WIN32
    DWORD_PTR procMask = 0;
    DWORD_PTR sysMask = 0;
    if (GetProcessAffinityMask(GetCurrentProcess(), &procMask, &sysMask) &&
        procMask != 0 && sysMask != 0 && procMask != sysMask) {
        int aff = 0;
        DWORD_PTR m = procMask;
        while (m != 0) {
            m &= (m - 1);
            aff++;
        }
        if (aff > 0 && aff < n) {
            n = aff;
        }
    }
#elif defined(__linux__)
    cpu_set_t liveAff;
    CPU_ZERO(&liveAff);
    if (sched_getaffinity(0, sizeof(cpu_set_t), &liveAff) == 0) {
        if (helixHasPerfCpuMask && CPU_EQUAL(&liveAff, &helixPerfCpuMask)) {
            cpu_set_t procAff;
            CPU_ZERO(&procAff);
            if (sched_getaffinity(getpid(), sizeof(cpu_set_t), &procAff) == 0) {
                liveAff = procAff;
            } else if (helixHasStartupAffinity) {
                liveAff = helixStartupAffinity;
            }
        }
        int aff = CPU_COUNT(&liveAff);
        if (aff > 0 && aff < n) {
            n = aff;
        }
    } else if (helixHasStartupAffinity) {
        int aff = CPU_COUNT(&helixStartupAffinity);
        if (aff > 0 && aff < n) {
            n = aff;
        }
    }
#endif
    if (n < 1) {
        n = 1;
    }
    if (n > HELIX_MAX_GC_THREADS) {
        n = HELIX_MAX_GC_THREADS;
    }
    return n;
#endif
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static int getProcessorCount(void) {
    return HelixWorkers_ProbeLiveAffinityProcs();
}

// =============================================================================
// Lazy Worker Thread Pool & Background Coordinator Thread (PR #5792)
// =============================================================================
static void setupInternalGCThread(const HelixHeap *heap, bool preferPerfCluster,
                                  const char *threadName) {
    HelixMutator_MarkInternalGCThread();
    bool isEco = (heap != NULL && heap->powerMode == HELIX_POWER_MODE_ECO);
    (void)isEco;
#ifndef _WIN32
    // Background GC workers are internal C pthreads (not managed mutators).
    // Block all JVM shutdown signals (SIGINT, SIGTERM, SIGHUP, see PR #5809)
    // so the kernel always delivers process signals to mutator threads.
    sigset_t set;
    sigemptyset(&set);
    sigaddset(&set, SIGINT);
    sigaddset(&set, SIGTERM);
#ifdef SIGHUP
    sigaddset(&set, SIGHUP);
#endif
    pthread_sigmask(SIG_BLOCK, &set, NULL);
#endif
#ifdef __APPLE__
    if (threadName != NULL && threadName[0] != '\0') {
        (void)pthread_setname_np(threadName);
    }
    // Performance mode hints XNU onto Performance cores (`USER_INITIATED`) to
    // avoid asymmetric multi-core straggler skew; Eco mode uses `DEFAULT` so
    // XNU runs concurrent GC energy-efficiently without `UTILITY`-class STW
    // background throttling.
    if (heap == NULL || heap->platform == NULL || heap->platform->useAppleQos) {
        (void)pthread_set_qos_class_self_np(
            isEco ? QOS_CLASS_DEFAULT : QOS_CLASS_USER_INITIATED, 0);
    }
#elif defined(__linux__)
    if (threadName != NULL && threadName[0] != '\0') {
        // Linux kernel `TASK_COMM_LEN` is 16 bytes (15 chars + NUL); all Helix
        // GC thread names stay <= 13 chars so `perf`/`ftrace`/`top -H`/Perfetto
        // display them without truncation.
        (void)prctl(PR_SET_NAME, threadName, 0, 0, 0);
    }
    // On platforms whose strategy enables Performance/Big cluster pinning in
    // Performance mode (desktop/server Linux hybrid, Android Performance mode),
    // pin normal GC workers onto Performance/Big cores intersected with the
    // thread's CURRENT live cpuset (never overwriting an expanded container
    // cpuset with a stale startup mask). When spawning non-pinned chasing
    // workers from a P-core-pinned coordinator, unpin back to startup affinity
    // only if the inherited mask is literally `helixPerfCpuMask`.
    bool pinPerf = !isEco && preferPerfCluster && helixHasPerfCpuMask &&
                   (heap == NULL || heap->platform == NULL ||
                    heap->platform->pinPerfClusterInPerfMode);
    cpu_set_t liveAff;
    CPU_ZERO(&liveAff);
    bool hasLiveAff = (sched_getaffinity(0, sizeof(cpu_set_t), &liveAff) == 0);
    bool cpusetExpanded =
        hasLiveAff && helixHasStartupAffinity &&
        CPU_COUNT(&liveAff) > CPU_COUNT(&helixStartupAffinity);
    if (pinPerf && !cpusetExpanded) {
        cpu_set_t targetMask;
        CPU_ZERO(&targetMask);
        if (hasLiveAff) {
            CPU_AND(&targetMask, &helixPerfCpuMask, &liveAff);
        } else {
            targetMask = helixPerfCpuMask;
        }
        if (CPU_COUNT(&targetMask) > 0) {
            (void)sched_setaffinity(0, sizeof(cpu_set_t), &targetMask);
        }
    } else if (!pinPerf && helixHasStartupAffinity && helixHasPerfCpuMask &&
               hasLiveAff && CPU_EQUAL(&liveAff, &helixPerfCpuMask)) {
        (void)sched_setaffinity(0, sizeof(cpu_set_t), &helixStartupAffinity);
    }
#else
    (void)preferPerfCluster;
    (void)threadName;
#endif
}
#endif // SCALANATIVE_MULTITHREADING_ENABLED

int HelixHeap_ComputeDefaultNormalThreads(int nprocs) {
    return HelixPlatform_ComputeBaseNormalThreads(nprocs);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static int getPerformanceCoreCount(int logicalProcs) {
#ifdef __APPLE__
    uint32_t perfCpus = 0U;
    size_t perfLen = sizeof(perfCpus);
    if (sysctlbyname("hw.perflevel0.logicalcpu", &perfCpus, &perfLen, NULL,
                     0) == 0 &&
        perfCpus >= 1U && (int)perfCpus < logicalProcs) {
        return (int)perfCpus;
    }
#elif defined(__linux__)
    return helixDetectLinuxPerfCores(logicalProcs);
#endif
    return logicalProcs;
}
#endif // SCALANATIVE_MULTITHREADING_ENABLED

int HelixHeap_ComputeNormalThreadsForTopology(int nprocs, int perfProcs,
                                              bool isEco) {
    int normal = 1;
    HelixPlatform_ComputeThreadBudget(HelixPlatform_CurrentStrategy(), nprocs,
                                      perfProcs, isEco, 0, 0, &normal, NULL);
    return normal;
}

static void resolveThreadCountsLocked(HelixHeap *heap) {
    if (atomic_load_explicit(&heap->threadCountsResolved,
                             memory_order_relaxed)) {
        return;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    int rawProcs = getProcessorCount();
    int onlineProcs = getHostOnlineProcs();
    int nprocs = HelixMemoryControl_ResolveEffectiveProcsLocked(heap, rawProcs);
    // Explicit `GC_HELIX_THREADS` overrides `GC_NPROCS`; only apply
    // `envNprocsCap` when no explicit `GC_HELIX_THREADS` was configured.
    if (heap->envGcThreads == 0 && heap->envNprocsCap > 0 &&
        heap->envNprocsCap < nprocs) {
        nprocs = heap->envNprocsCap;
        HelixMemoryControl_ApplyNprocsCapLocked(heap, heap->envNprocsCap);
    }
    int hostPerfProcs = getPerformanceCoreCount(onlineProcs);
    if (hostPerfProcs < 1) {
        hostPerfProcs = 1;
    }
    // Preserve unclamped host P-core topology so a container starting at 0.25c
    // recovers true P-core headroom when vertically scaled up later.
    heap->hostPerfCoreCount = hostPerfProcs;
    int perfProcs = hostPerfProcs > nprocs ? nprocs : hostPerfProcs;
    atomic_store_explicit(&heap->resolvedNprocs, nprocs, memory_order_relaxed);
    atomic_store_explicit(&heap->perfCoreCount, perfProcs,
                          memory_order_relaxed);
    bool isEco = (heap->powerMode == HELIX_POWER_MODE_ECO);
#ifdef SCALANATIVE_GC_CONFIG_THREADS
    int compileThreads = SCALANATIVE_GC_CONFIG_THREADS;
#else
    int compileThreads = 0;
#endif
    // Continuous CPU-capacity thread budgeting (Law 0): derive normal/chasing
    // ceilings from continuous `quotaCpuMilli` (50..64000 mCPU) so 0.25c..1.0c
    // containers spawn 0 helper threads while multi-core hosts scale smoothly.
    uint32_t quotaCpuMilli = HelixMemoryControl_QuotaCpuMilli(&heap->memCtrl);
    int initNormal = 1;
    int initChasing = 1;
    HelixPlatform_ComputeThreadBudgetForCpuMilli(
        heap->platform, quotaCpuMilli, hostPerfProcs, isEco, heap->envGcThreads,
        compileThreads, &initNormal, &initChasing);
    atomic_store_explicit(&heap->normalGcThreads, initNormal,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->chasingGcThreads, initChasing,
                          memory_order_relaxed);
#else
    heap->hostPerfCoreCount = 1;
    atomic_store_explicit(&heap->resolvedNprocs, 1, memory_order_relaxed);
    atomic_store_explicit(&heap->perfCoreCount, 1, memory_order_relaxed);
    atomic_store_explicit(&heap->normalGcThreads, 1, memory_order_relaxed);
    atomic_store_explicit(&heap->chasingGcThreads, 1, memory_order_relaxed);
#endif
    atomic_store_explicit(&heap->threadCountsResolved, true,
                          memory_order_release);
}

bool HelixWorkers_SyncLiveThreadBudgetLocked(HelixHeap *heap,
                                             uint32_t quotaCpuMilli,
                                             uint32_t *ioScaleUpStreak) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) ||                            \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)heap;
    (void)quotaCpuMilli;
    if (ioScaleUpStreak != NULL) {
        *ioScaleUpStreak = 0U;
    }
    return false;
#else
    if (heap == NULL ||
        !atomic_load_explicit(&heap->threadCountsResolved,
                              memory_order_acquire) ||
        (heap->backingStore != NULL &&
         !heap->backingStore->supportsVirtualOvercommit)) {
        return false;
    }
    uint32_t clampedQ = quotaCpuMilli;
    if (clampedQ < HELIX_CPU_MILLI_MIN) {
        clampedQ = HELIX_CPU_MILLI_MIN;
    } else if (clampedQ > HELIX_CPU_MILLI_MAX) {
        clampedQ = HELIX_CPU_MILLI_MAX;
    }
    int targetProcs = (int)((clampedQ + (HELIX_CPU_MILLI_PER_CORE - 1U)) /
                            HELIX_CPU_MILLI_PER_CORE);
    if (targetProcs < 1) {
        targetProcs = 1;
    } else if (targetProcs > HELIX_MAX_GC_THREADS) {
        targetProcs = HELIX_MAX_GC_THREADS;
    }
    int hostPerf = heap->hostPerfCoreCount > 0 ? heap->hostPerfCoreCount : 1;
    bool isEco = (heap->powerMode == HELIX_POWER_MODE_ECO);
#ifdef SCALANATIVE_GC_CONFIG_THREADS
    int compileThreads = SCALANATIVE_GC_CONFIG_THREADS;
#else
    int compileThreads = 0;
#endif
    int targetNormal = 1;
    int targetChasing = 1;
    HelixPlatform_ComputeThreadBudgetForCpuMilli(
        heap->platform, clampedQ, hostPerf, isEco, heap->envGcThreads,
        compileThreads, &targetNormal, &targetChasing);
    HelixLiveThreadBudget cur = {
        .resolvedNprocs = HelixHeap_LiveResolvedNprocs(heap),
        .normalGcThreads = HelixHeap_LiveNormalGcThreads(heap),
        .chasingGcThreads = HelixHeap_LiveChasingGcThreads(heap),
        .perfCoreCount = HelixHeap_LivePerfCoreCount(heap),
    };
    HelixLiveThreadBudget tgt = {
        .resolvedNprocs = targetProcs,
        .normalGcThreads = targetNormal,
        .chasingGcThreads = targetChasing,
        .perfCoreCount = hostPerf < targetProcs ? hostPerf : targetProcs,
    };
    HelixLiveThreadBudget next = cur;
    bool scaledUp =
        HelixPolicy_StepLiveThreadBudget(&cur, &tgt, ioScaleUpStreak, &next);
    atomic_store_explicit(&heap->resolvedNprocs, next.resolvedNprocs,
                          memory_order_release);
    atomic_store_explicit(&heap->perfCoreCount, next.perfCoreCount,
                          memory_order_release);
    atomic_store_explicit(&heap->normalGcThreads, next.normalGcThreads,
                          memory_order_release);
    atomic_store_explicit(&heap->chasingGcThreads, next.chasingGcThreads,
                          memory_order_release);
    if (scaledUp) {
        // Clear any prior transient `thread_create` failure cooldown so the
        // next concurrent phase (strictly outside STW) can spawn helpers.
        atomic_store_explicit(&heap->workerSpawnRetryAfterNs, 0ULL,
                              memory_order_release);
        atomic_store_explicit(&heap->workerSpawnFailed, false,
                              memory_order_release);
    }
    return scaledUp;
#endif
}

static void ensureThreadCountsResolved(HelixHeap *heap) {
    if (LIKELY(atomic_load_explicit(&heap->threadCountsResolved,
                                    memory_order_acquire))) {
        return;
    }
    mutex_lock(&heap->workerSpawnLock);
    resolveThreadCountsLocked(heap);
    mutex_unlock(&heap->workerSpawnLock);
}

void HelixHeap_EnsureThreadCountsResolved(HelixHeap *heap) {
    ensureThreadCountsResolved(heap);
}

// OWST/Rayon bounded spin-park iteration safety caps (actual nanosecond caps
// come from `HelixPlatform_WorkerSpinParkNsForCpuMilli` and
// `HelixPlatform_StwJoinSpinNsForCpuMilli`).
// Keep iteration caps large enough (`65536`) that 1-cycle ARM64 `yield` NOPs
// are governed by the nanosecond wall-clock caps rather than terminating
// prematurely after ~0.5 us.
#define HELIX_WORKER_SPIN_PARK_MAX_ITERS 65536U
#define HELIX_STW_JOIN_SPIN_MAX_ITERS 65536U

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static ThreadRoutineReturnType WINAPI helixWorkerLoop(void *rawArg) {
    HelixWorkerSlot *slot = (HelixWorkerSlot *)rawArg;
    HelixHeap *heap = slot->heap;
    int id = slot->id;
    char workerName[16] = "helix-gc-w";
    int namePos = 10;
    int safeId = id < 0 ? 0 : (id > 99 ? 99 : id);
    if (safeId >= 10) {
        workerName[namePos++] = (char)('0' + (safeId / 10));
    }
    workerName[namePos++] = (char)('0' + (safeId % 10));
    workerName[namePos] = '\0';
    setupInternalGCThread(heap, id < HelixHeap_LiveNormalGcThreads(heap) - 1,
                          workerName);
#ifdef __APPLE__
    bool curEcoInteractiveQoS = false;
#endif

    uint64_t seenEpoch = 0;
    for (;;) {
        bool ecoMode = (heap->powerMode == HELIX_POWER_MODE_ECO);
        bool ecoBoost = ecoMode && HelixHeap_IsEcoInteractiveBoostActive(
                                       heap, Time_current_nanos());
        // Law 1: Gate worker spin-park continuously by live effective CPU
        // capacity (strictly 0 ns when effective capacity <= 2.0 cores, linear
        // ramp on (2.0c, 4.0c), full strategy budget at >= 4.0c).
        uint32_t effCpuMilli =
            HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
        uint64_t spinBudgetNs =
            seenEpoch > 0ULL
                ? HelixPlatform_WorkerSpinParkNsForCpuMilli(
                      heap->platform, ecoMode, ecoBoost, id,
                      HelixHeap_LiveNormalGcThreads(heap),
                      HelixHeap_LiveChasingGcThreads(heap), effCpuMilli)
                : 0ULL;
        if (spinBudgetNs > 0ULL) {
            uint64_t spinStartNs = Time_current_nanos();
            for (uint32_t iter = 0U; iter < HELIX_WORKER_SPIN_PARK_MAX_ITERS;
                 iter++) {
                if (atomic_load_explicit(&heap->workerSignalEpoch,
                                         memory_order_acquire) != seenEpoch ||
                    atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                         memory_order_relaxed) ||
                    atomic_load_explicit(&heap->workersShutdown,
                                         memory_order_acquire)) {
                    break;
                }
                if ((iter & 63U) == 63U &&
                    (Time_current_nanos() - spinStartNs) >= spinBudgetNs) {
                    break;
                }
                Helix_CpuPause();
            }
        }
#ifdef __APPLE__
        if (ecoMode && curEcoInteractiveQoS &&
            (heap->platform == NULL || heap->platform->useAppleQos) &&
            !HelixHeap_IsEcoInteractiveBoostActive(heap,
                                                   Time_current_nanos())) {
            (void)pthread_set_qos_class_self_np(QOS_CLASS_DEFAULT, 0);
            curEcoInteractiveQoS = false;
        }
#endif
        helix_mutex_lock(&heap->workerLock);
        while (!atomic_load_explicit(&heap->workersShutdown,
                                     memory_order_acquire) &&
               (heap->activeTask == HELIX_TASK_NONE ||
                heap->taskEpoch == seenEpoch ||
                id >= heap->targetWorkersForTask)) {
            helix_cond_wait(&heap->workerWakeCond, &heap->workerLock);
        }
        if (atomic_load_explicit(&heap->workersShutdown,
                                 memory_order_acquire)) {
            helix_mutex_unlock(&heap->workerLock);
            break;
        }
        seenEpoch = heap->taskEpoch;
        HelixWorkerTask task = (HelixWorkerTask)heap->activeTask;
        heap->runningWorkersForTask++;
        atomic_store_explicit(&heap->runningWorkersHint,
                              heap->runningWorkersForTask,
                              memory_order_release);
        helix_mutex_unlock(&heap->workerLock);

#ifdef __APPLE__
        if (ecoMode &&
            (heap->platform == NULL || heap->platform->useAppleQos)) {
            bool wantBoost = HelixHeap_IsEcoInteractiveBoostActive(
                heap, Time_current_nanos());
            if (wantBoost != curEcoInteractiveQoS) {
                (void)pthread_set_qos_class_self_np(
                    wantBoost ? QOS_CLASS_USER_INITIATED : QOS_CLASS_DEFAULT,
                    0);
                curEcoInteractiveQoS = wantBoost;
            }
        }
#endif

        uint64_t cpuT0 = HelixMemoryControl_ThreadCpuTimeNs();
        HelixCollector_ExecuteWorkerTask(heap, id, task);
        uint64_t cpuT1 = HelixMemoryControl_ThreadCpuTimeNs();
        if (cpuT1 > cpuT0) {
            HelixMemoryControl_AddGcCpuTimeNs(&heap->memCtrl, cpuT1 - cpuT0);
        }

        helix_mutex_lock(&heap->workerLock);
        heap->runningWorkersForTask--;
        heap->completedWorkersForTask++;
        atomic_store_explicit(&heap->runningWorkersHint,
                              heap->runningWorkersForTask,
                              memory_order_release);
        if (heap->runningWorkersForTask == 0) {
            helix_cond_signal(&heap->workerDoneCond);
        }
        helix_mutex_unlock(&heap->workerLock);
    }
    return (ThreadRoutineReturnType)0;
}
#endif // SCALANATIVE_MULTITHREADING_ENABLED

#define HELIX_WORKER_SPAWN_RETRY_COOLDOWN_NS (5ULL * 1000000000ULL)

static void ensureBgWorkers(HelixHeap *heap, int targetBgHelpers) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    ensureThreadCountsResolved(heap);
    int maxHelpers = HelixHeap_LiveChasingGcThreads(heap) - 1;
    if (maxHelpers < 0)
        maxHelpers = 0;
    if (maxHelpers > HELIX_MAX_GC_THREADS - 1)
        maxHelpers = HELIX_MAX_GC_THREADS - 1;
    if (targetBgHelpers > maxHelpers)
        targetBgHelpers = maxHelpers;
    if (targetBgHelpers <= 0)
        return;

    if (LIKELY(atomic_load_explicit(&heap->totalWorkerCount,
                                    memory_order_acquire) >= targetBgHelpers)) {
        return;
    }
    if (UNLIKELY(atomic_load_explicit(&heap->workerSpawnFailed,
                                      memory_order_acquire))) {
        uint64_t retryAfter = atomic_load_explicit(
            &heap->workerSpawnRetryAfterNs, memory_order_acquire);
        if (retryAfter == 0ULL || (uint64_t)Time_current_nanos() < retryAfter) {
            return;
        }
    }

    mutex_lock(&heap->workerSpawnLock);
    bool canSpawn =
        !atomic_load_explicit(&heap->workersShutdown, memory_order_acquire);
    if (canSpawn &&
        atomic_load_explicit(&heap->workerSpawnFailed, memory_order_acquire)) {
        uint64_t retryAfter = atomic_load_explicit(
            &heap->workerSpawnRetryAfterNs, memory_order_acquire);
        if (retryAfter != 0ULL &&
            (uint64_t)Time_current_nanos() >= retryAfter) {
            atomic_store_explicit(&heap->workerSpawnFailed, false,
                                  memory_order_release);
            atomic_store_explicit(&heap->workerSpawnRetryAfterNs, 0ULL,
                                  memory_order_release);
        } else {
            canSpawn = false;
        }
    }
    if (canSpawn) {
        int curMaxHelpers = HelixHeap_LiveChasingGcThreads(heap) - 1;
        if (curMaxHelpers < 0)
            curMaxHelpers = 0;
        if (curMaxHelpers > HELIX_MAX_GC_THREADS - 1)
            curMaxHelpers = HELIX_MAX_GC_THREADS - 1;
        if (targetBgHelpers > curMaxHelpers)
            targetBgHelpers = curMaxHelpers;
        for (int i = heap->spawnedWorkerCount; i < targetBgHelpers; i++) {
            heap->workerSlots[i].heap = heap;
            heap->workerSlots[i].id = i;
            if (!thread_create(&heap->workerThreads[i],
                               (routine_fn)helixWorkerLoop,
                               &heap->workerSlots[i])) {
                GC_LOG_WARN("Helix GC: continuing with %d of %d background "
                            "workers after thread_create failure",
                            i, targetBgHelpers);
                atomic_store_explicit(&heap->workerSpawnRetryAfterNs,
                                      Time_current_nanos() +
                                          HELIX_WORKER_SPAWN_RETRY_COOLDOWN_NS,
                                      memory_order_release);
                atomic_store_explicit(&heap->workerSpawnFailed, true,
                                      memory_order_release);
                break;
            }
            heap->spawnedWorkerCount = i + 1;
            atomic_store_explicit(&heap->totalWorkerCount, i + 1,
                                  memory_order_release);
        }
    }
    mutex_unlock(&heap->workerSpawnLock);
#else
    (void)heap;
    (void)targetBgHelpers;
#endif
}

void HelixHeap_EnsureWorkersForTask(HelixHeap *heap, bool useChasingThreads) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    ensureThreadCountsResolved(heap);
    bool isEcoMode = (heap->powerMode == HELIX_POWER_MODE_ECO);
    bool hasFrameLoop = atomic_load_explicit(&heap->frameLoopActiveUntilNs,
                                             memory_order_relaxed) != 0ULL;
    uint64_t dispatchNowNs =
        (isEcoMode || hasFrameLoop) ? Time_current_nanos() : 0ULL;
    bool ecoInteractive =
        isEcoMode && HelixHeap_IsEcoInteractiveBoostActive(heap, dispatchNowNs);
    bool genuineChasing =
        useChasingThreads ||
        atomic_load_explicit(&heap->chasingMode, memory_order_acquire);
    int desired = (genuineChasing || ecoInteractive)
                      ? HelixHeap_LiveChasingGcThreads(heap)
                      : HelixHeap_LiveNormalGcThreads(heap);
#ifdef SCALANATIVE_GC_CONFIG_THREADS
    bool hasExplicitOverride =
        ((SCALANATIVE_GC_CONFIG_THREADS) > 0) || (heap->envGcThreads > 0);
#else
    bool hasExplicitOverride = (heap->envGcThreads > 0);
#endif
    bool frameActive =
        hasFrameLoop && HelixFramePacing_IsActive(heap, dispatchNowNs);
    desired = HelixFramePacing_ApplyRenderCoreReservation(
        desired, HelixHeap_LivePerfCoreCount(heap), frameActive, genuineChasing,
        hasExplicitOverride);
    if (desired > 1) {
        ensureBgWorkers(heap, desired - 1);
    }
#else
    (void)heap;
    (void)useChasingThreads;
#endif
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static bool HelixHeap_EnsureOldBgCoordinator(HelixHeap *heap);

static inline void helixBgPacerArmWaitLocked(HelixHeap *heap, uint64_t waitNs)
    HELIX_REQUIRES(&heap->bgLock) {
    long long rawSleepNs = Time_current_nanos();
    uint64_t sleepNowNs = (rawSleepNs > 0LL) ? (uint64_t)rawSleepNs : 0ULL;
    uint64_t wakeAt =
        (waitNs > UINT64_MAX - sleepNowNs) ? UINT64_MAX : (sleepNowNs + waitNs);
    heap->idleDecayPacer.nextFireNs = (wakeAt == 0ULL) ? 1ULL : wakeAt;
}

static inline bool helixBgPacerHasPendingLocked(const HelixHeap *heap)
    HELIX_REQUIRES(&heap->bgLock) {
    return heap->idleDecayPacer.nextFireNs != 0ULL;
}

static ThreadRoutineReturnType WINAPI helixBackgroundCoordinator(void *rawArg) {
    HelixHeap *heap = (HelixHeap *)rawArg;
    ensureThreadCountsResolved(heap);
    setupInternalGCThread(heap, true, "helix-gc-bg");
    // Pre-map cardSnapshot and fan out normal worker threads off the mutator
    // path before the first collection is even requested.
    HelixHeap_EnsureYoungMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, false);
    if (atomic_load_explicit(&heap->periodicGcIntervalNs,
                             memory_order_acquire) > 0ULL) {
        HelixHeap_EnsureOldBgCoordinator(heap);
    }

    bool bgPrezeroPending = false;
    for (;;) {
        bool doBgPrezero = false;
        helix_mutex_lock(&heap->bgLock);
        while (!atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
            bool reqYoung = atomic_load_explicit(&heap->bgRequestYoung,
                                                 memory_order_acquire);
            bool youngBlocked = atomic_load_explicit(&heap->youngGcBlocked,
                                                     memory_order_acquire);
            bool reqOldFallback =
                !heap->oldBgThreadStarted &&
                atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire);
            if ((reqYoung && !youngBlocked) || reqOldFallback) {
                break;
            }
            if (reqYoung && youngBlocked) {
                if (atomic_load_explicit(&heap->oldPhase4Preemptible,
                                         memory_order_acquire) &&
                    HelixHeap_HasUnreservedYoungRoom(heap)) {
                    atomic_store_explicit(&heap->oldPhase4PreemptRequested,
                                          true, memory_order_release);
                }
                helix_cond_wait(&heap->bgDoneCond, &heap->bgLock);
            } else if (bgPrezeroPending &&
                       atomic_load_explicit(&heap->oldBgInitState,
                                            memory_order_acquire) !=
                           HELIX_BG_RUNNING) {
                // PITFALL: Do NOT call `HelixHeap_HasWarmDirtyPrezeroWork()`
                // (which takes `regionLock`) unconditionally on every Young GC
                // loop iteration here; contending on `regionLock` during tight
                // bursts spikes Young `ttspP99` ~3x and `alloc_stall young_gc`
                // ~10x. Instead arm a single clock-aligned quiescent wake
                // (~134.2 ms) via lockless `bgPrezeroPending`; if another Young
                // GC wakes us early, we service it with zero extra overhead,
                // and only a genuine >= 134 ms quiet valley runs one pre-zero
                // sweep before returning to infinite 0%-CPU sleep.
                atomic_fetch_add_explicit(&heap->clockAlignedWaits, 1ULL,
                                          memory_order_relaxed);
                helix_cond_timedwait_aligned_ns(&heap->bgWakeCond,
                                                &heap->bgLock, 134217728ULL,
                                                HELIX_CLOCK_ALIGN_PERF_SHIFT);
                if (!atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestYoung,
                                          memory_order_acquire) &&
                    !(!heap->oldBgThreadStarted &&
                      atomic_load_explicit(&heap->bgRequestOld,
                                           memory_order_acquire))) {
                    bgPrezeroPending = false;
                    doBgPrezero = true;
                    break;
                }
            } else {
                helix_cond_wait(&heap->bgWakeCond, &heap->bgLock);
            }
        }
        if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
            helix_mutex_unlock(&heap->bgLock);
            break;
        }
        // Publish `bgYoungRunning`/`bgOldRunning` BEFORE clearing
        // `bgRequestYoung`/`bgRequestOld` so lock-free readers checking
        // `bgRequest*` (acquire) then `bg*Running` (acquire) never observe a
        // gap where neither flag is true during handoff.
        bool doYoung = false;
        if (!atomic_load_explicit(&heap->youngGcBlocked,
                                  memory_order_acquire) &&
            atomic_load_explicit(&heap->bgRequestYoung, memory_order_acquire)) {
            atomic_store_explicit(&heap->bgYoungRunning, true,
                                  memory_order_release);
            doYoung = atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                               memory_order_acq_rel);
            if (!doYoung) {
                atomic_store_explicit(&heap->bgYoungRunning, false,
                                      memory_order_release);
            }
        }
        bool doOldFallback = false;
        if (!heap->oldBgThreadStarted &&
            atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire)) {
            atomic_store_explicit(&heap->bgOldRunning, true,
                                  memory_order_release);
            doOldFallback = atomic_exchange_explicit(&heap->bgRequestOld, false,
                                                     memory_order_acq_rel);
            if (!doOldFallback) {
                atomic_store_explicit(&heap->bgOldRunning, false,
                                      memory_order_release);
            }
        }
        helix_mutex_unlock(&heap->bgLock);

        if (!doYoung && !doOldFallback && doBgPrezero) {
            // Refresh live host/cgroup RAM, PSI, and CPU capacity outside
            // `regionLock` so idle pre-zeroing never acts on stale pressure
            // telemetry when `oldBgThread` is inactive.
            (void)HelixMemoryControl_QueryFreeHostMemPermille(heap);
            HelixMemoryControl_RefreshCpuCapacity(heap, true);
            if (!atomic_load_explicit(&heap->bgShutdown,
                                      memory_order_acquire) &&
                !atomic_load_explicit(&heap->bgRequestYoung,
                                      memory_order_acquire) &&
                !atomic_load_explicit(&heap->bgRequestOld,
                                      memory_order_acquire) &&
                !atomic_load_explicit(&heap->youngGcActive,
                                      memory_order_acquire) &&
                !atomic_load_explicit(&heap->oldGcActive,
                                      memory_order_acquire) &&
                HelixHeap_HasWarmDirtyPrezeroWork(heap) &&
                mutex_tryLock(&heap->gcCycleLock)) {
                (void)HelixHeap_IdlePrezeroWarmStep(heap, 16U);
                mutex_unlock(&heap->gcCycleLock);
            }
            HelixSynchronizer_FlushStatsIfStale((uint64_t)Time_current_nanos());
            continue;
        }

        if (doYoung) {
            uint32_t bgComm = HelixHeap_CommittedRegions(heap);
            uint32_t bgYoung = atomic_load_explicit(&heap->youngRegionCount,
                                                    memory_order_acquire) +
                               HelixHeap_YoungEagerLeafRegions(heap);
            uint32_t bgFree = atomic_load_explicit(&heap->freeRegionCount,
                                                   memory_order_acquire);
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap) &&
                !HelixCollector_IsSparseSurvivorPingPong(heap, bgComm, bgYoung,
                                                         bgFree) &&
                !HelixCollector_ShouldSuppressProactiveTinyYoung(
                    heap, bgComm, bgYoung, bgFree)) {
                HelixCollector_CollectYoung(heap, false);
                bgPrezeroPending = true;
            }
            bool hasDecayableAfterYoung =
                HelixHeap_HasDecayableFreeRegions(heap);
            uint32_t postYoungComm = HelixHeap_CommittedRegions(heap);
            uint32_t postYoungSoftCeil =
                HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl);
            uint32_t postYoungMaxEff =
                (postYoungSoftCeil > 0U && postYoungSoftCeil < heap->maxRegions)
                    ? postYoungSoftCeil
                    : heap->maxRegions;
            uint32_t postYoungFree = atomic_load_explicit(
                &heap->freeRegionCount, memory_order_relaxed);
            uint32_t postYoungReserve = HelixHeap_MinFreeReserveRegions(heap);
            bool needRedlineWake =
                !HelixMemoryControl_IsEpsilon(&heap->memCtrl) &&
                !atomic_load_explicit(&heap->redlineReliefLatched,
                                      memory_order_relaxed) &&
                HelixPolicy_ComputeMemoryPressurePermille(
                    postYoungComm, postYoungMaxEff, postYoungFree,
                    postYoungReserve) >= 900U;
            if (hasDecayableAfterYoung || needRedlineWake) {
                if (atomic_load_explicit(&heap->oldBgInitState,
                                         memory_order_acquire) ==
                        HELIX_BG_RUNNING ||
                    HelixHeap_EnsureOldBgCoordinator(heap)) {
                    helix_mutex_lock(&heap->bgLock);
                    long long rawWakeNs = Time_current_nanos();
                    uint64_t wakeNowNs =
                        (rawWakeNs > 0LL) ? (uint64_t)rawWakeNs : 0ULL;
                    uint64_t pacerTolNs =
                        (heap->powerMode == HELIX_POWER_MODE_ECO &&
                         !HelixHeap_IsEcoInteractiveBoostActive(heap,
                                                                wakeNowNs))
                            ? HELIX_PACER_ECO_TOLERANCE_NS
                            : HELIX_PACER_PERF_TOLERANCE_NS;
                    bool oldBgBusy =
                        atomic_load_explicit(&heap->bgOldRunning,
                                             memory_order_acquire) ||
                        atomic_load_explicit(&heap->bgRequestOld,
                                             memory_order_acquire);
                    uint64_t redlineDeadlineNs =
                        (wakeNowNs <= UINT64_MAX - 250000000ULL)
                            ? (wakeNowNs + 250000000ULL)
                            : UINT64_MAX;
                    bool redlineNeedsArm =
                        needRedlineWake && !oldBgBusy &&
                        (!helixBgPacerHasPendingLocked(heap) ||
                         heap->idleDecayPacer.nextFireNs > redlineDeadlineNs);
                    if (redlineNeedsArm ||
                        (hasDecayableAfterYoung &&
                         HelixPacer_ShouldSignal(
                             &heap->idleDecayPacer, wakeNowNs,
                             HELIX_IDLE_DECAY_INTERVAL_NS, pacerTolNs, NULL))) {
                        helix_cond_signal(&heap->oldBgWakeCond);
                    } else if (hasDecayableAfterYoung) {
                        atomic_fetch_add_explicit(&heap->pacerCoalescedWakeups,
                                                  1ULL, memory_order_relaxed);
                    }
                    helix_mutex_unlock(&heap->bgLock);
                } else if (hasDecayableAfterYoung &&
                           mutex_tryLock(&heap->gcCycleLock)) {
                    // Fallback when oldBgThread creation failed under OS
                    // thread pressure so excess committed pages still decay
                    // without racing against Full GC / HeapDump.
                    HelixHeap_DecayFreeRegionsMode(heap, false);
                    mutex_unlock(&heap->gcCycleLock);
                }
            }
        }
        if (doYoung) {
            atomic_store_explicit(&heap->bgYoungRunning, false,
                                  memory_order_release);
        }
        if (doOldFallback) {
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                HelixCollector_CollectOld(heap, false);
                if (atomic_load_explicit(&heap->oldDecayDueNs,
                                         memory_order_acquire) == 0ULL) {
                    HelixHeap_DecayFreeRegionsMode(heap, true);
                }
            }
            atomic_store_explicit(&heap->bgOldRunning, false,
                                  memory_order_release);
        }

        HelixHeap_NotifyGcProgress(heap);
    }
    return (ThreadRoutineReturnType)0;
}

static uint64_t helixSnapshotAllocFingerprint(const HelixHeap *heap) {
    uint64_t fp = 0x9E3779B97F4A7C15ULL;
    fp ^= atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed) *
          0xBF58476D1CE4E5B9ULL;
    fp ^= atomic_load_explicit(&heap->oldGcCount, memory_order_relaxed) *
          0x94D049BB133111EBULL;
    fp ^= atomic_load_explicit(&heap->fullGcCount, memory_order_relaxed) *
          0xD6E8FEB86659FD93ULL;
    fp ^= ((uint64_t)atomic_load_explicit(&heap->youngRegionCount,
                                          memory_order_relaxed)
           << 32) ^
          ((uint64_t)atomic_load_explicit(&heap->oldRegionCount,
                                          memory_order_relaxed)
           << 16) ^
          (uint64_t)atomic_load_explicit(&heap->humongousRegionCount,
                                         memory_order_relaxed);
    HelixMutatorThreads_LockRead();
    HelixMutatorThreads_ForEach(t) {
        uint64_t ab =
            atomic_load_explicit(&t->allocatedBytes, memory_order_relaxed);
        uintptr_t cur = __atomic_load_n(&t->tlab.cursor, __ATOMIC_RELAXED);
        fp ^= (ab + (uint64_t)cur) * 0x9E3779B97F4A7C15ULL;
        fp = (fp << 13) | (fp >> 51);
    }
    HelixMutatorThreads_UnlockRead();
    return fp;
}

#define HELIX_REDLINE_RELIEF_ENTER_PERMILLE 900U
#define HELIX_REDLINE_RELIEF_EXIT_PERMILLE 750U
#define HELIX_REDLINE_RELIEF_MAX_ATTEMPTS 3U

static uint64_t helixRedlineReliefDelayNs(uint32_t attempt) {
    if (attempt == 0U) {
        return 250000000ULL;
    }
    if (attempt == 1U) {
        return 1000000000ULL;
    }
    return 2000000000ULL;
}

static uint32_t helixCurrentPressurePermille(HelixHeap *heap) {
    if (HelixMemoryControl_IsEpsilon(&heap->memCtrl) || !heap->initialized ||
        heap->maxRegions == 0U) {
        return 0U;
    }
    uint32_t comm = HelixHeap_CommittedRegions(heap);
    uint32_t softCeil = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl);
    uint32_t maxEff = (softCeil > 0U && softCeil < heap->maxRegions)
                          ? softCeil
                          : heap->maxRegions;
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    return HelixPolicy_ComputeMemoryPressurePermille(comm, maxEff, freeR,
                                                     reserveR);
}

static bool helixNeedsRedlineQuiescentRelief(HelixHeap *heap, uint64_t *outFp) {
    uint32_t pressPm = helixCurrentPressurePermille(heap);
    if (pressPm < HELIX_REDLINE_RELIEF_ENTER_PERMILLE) {
        if (atomic_load_explicit(&heap->redlineReliefLatched,
                                 memory_order_relaxed)) {
            atomic_store_explicit(&heap->redlineReliefLatched, false,
                                  memory_order_relaxed);
        }
        return false;
    }
    uint32_t yR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
    uint32_t oR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed);
    uint32_t hR =
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    if (yR == 0U && oR == 0U && hR == 0U) {
        return false;
    }
    uint64_t curFp = helixSnapshotAllocFingerprint(heap);
    if (outFp != NULL) {
        *outFp = curFp;
    }
    if (atomic_load_explicit(&heap->redlineReliefLatched,
                             memory_order_acquire) &&
        curFp == atomic_load_explicit(&heap->redlineReliefAllocFingerprint,
                                      memory_order_acquire)) {
        return false;
    }
    return true;
}

static ThreadRoutineReturnType WINAPI
helixOldBackgroundCoordinator(void *rawArg) {
    HelixHeap *heap = (HelixHeap *)rawArg;
    ensureThreadCountsResolved(heap);
    setupInternalGCThread(heap, true, "helix-gc-old");
    HelixHeap_EnsureOldMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, false);

    uint64_t redlineQuietFp = 0ULL;
    uint64_t redlineQuietSinceNs = 0ULL;
    uint32_t redlineAttempts = 0U;

    for (;;) {
        bool doIdleDecay = false;
        bool doPeriodicGc = false;
        bool hasDecayable = HelixHeap_HasDecayableFreeRegions(heap);
        bool hasPretouch =
            HelixMemoryControl_HasPendingPretouch(&heap->memCtrl);
        bool hasContractiblePools =
            HelixActivePool_HasContractibleStripes(&heap->activeYoungPool) ||
            HelixActivePool_HasContractibleStripes(
                &heap->activeYoungLeafPool) ||
            HelixActivePool_HasContractibleStripes(&heap->activeOldCopyPool) ||
            HelixActivePool_HasContractibleStripes(
                &heap->activeOldLeafCopyPool) ||
            HelixActivePool_HasContractibleStripes(
                &heap->activeSurvivorCopyPool) ||
            HelixActivePool_HasContractibleStripes(&heap->activeRawPtrPool);
        uint64_t redlineCurFp = 0ULL;
        bool hasRedlineRelief =
            helixNeedsRedlineQuiescentRelief(heap, &redlineCurFp);
        uint64_t redlineTargetDelayNs =
            helixRedlineReliefDelayNs(redlineAttempts);
        uint64_t redlineWaitNs = redlineTargetDelayNs;
        if (!hasRedlineRelief) {
            redlineQuietFp = 0ULL;
            redlineQuietSinceNs = 0ULL;
            if (helixCurrentPressurePermille(heap) <
                HELIX_REDLINE_RELIEF_ENTER_PERMILLE) {
                redlineAttempts = 0U;
            }
        } else {
            long long rawRlNs = Time_current_nanos();
            uint64_t rlNowNs = (rawRlNs > 0LL) ? (uint64_t)rawRlNs : 0ULL;
            if (redlineQuietSinceNs == 0ULL || redlineCurFp != redlineQuietFp) {
                if (redlineQuietSinceNs != 0ULL &&
                    redlineCurFp != redlineQuietFp) {
                    redlineAttempts = 0U;
                    redlineTargetDelayNs = helixRedlineReliefDelayNs(0U);
                }
                redlineQuietFp = redlineCurFp;
                redlineQuietSinceNs = rlNowNs;
                redlineWaitNs = redlineTargetDelayNs;
            } else {
                uint64_t quietElapsedNs = (rlNowNs >= redlineQuietSinceNs)
                                              ? (rlNowNs - redlineQuietSinceNs)
                                              : 0ULL;
                redlineWaitNs = (quietElapsedNs >= redlineTargetDelayNs)
                                    ? 1000000ULL
                                    : (redlineTargetDelayNs - quietElapsedNs);
            }
        }
        uint64_t oldDecayDueNs =
            atomic_load_explicit(&heap->oldDecayDueNs, memory_order_acquire);
        bool hasPrezero =
            !atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestYoung,
                                  memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire) &&
            HelixHeap_HasWarmDirtyPrezeroWork(heap);
        // PITFALL: Include `pulseHoldTicks > 0` in `hasIdleWork`; otherwise, if
        // all free regions are already CLEAN and active pools are already
        // contracted after a burst (and periodic GC is disabled), the
        // coordinator enters unbounded `cond_wait` and freezes `pulseHoldTicks`
        // indefinitely, pinning post-burst headroom until the next GC.
        bool hasPulseHold = atomic_load_explicit(&heap->memCtrl.pulseHoldTicks,
                                                 memory_order_relaxed) > 0U;
        bool hasPendingStats = HelixSynchronizer_HasPendingStats();
        bool hasIdleWork = hasDecayable || hasPretouch ||
                           hasContractiblePools || hasRedlineRelief ||
                           hasPrezero || hasPulseHold || hasPendingStats ||
                           oldDecayDueNs != 0ULL;
        uint64_t idleWaitNs = HELIX_IDLE_DECAY_INTERVAL_NS;
        if (hasDecayable || hasContractiblePools) {
            long long rawIdleNs = Time_current_nanos();
            uint64_t idleNowNs = (rawIdleNs > 0LL) ? (uint64_t)rawIdleNs : 0ULL;
            if (hasDecayable) {
                uint64_t wheelDelayNs =
                    HelixHeap_NextDecayDelayNs(heap, idleNowNs);
                if (wheelDelayNs != UINT64_MAX) {
                    idleWaitNs = wheelDelayNs;
                }
            }
            if (heap->powerMode == HELIX_POWER_MODE_ECO &&
                !HelixHeap_IsEcoInteractiveBoostActive(heap, idleNowNs) &&
                idleWaitNs < HELIX_PACER_ECO_TOLERANCE_NS) {
                idleWaitNs = HELIX_PACER_ECO_TOLERANCE_NS;
            }
        }
        if (oldDecayDueNs != 0ULL &&
            idleWaitNs > HELIX_IDLE_DECAY_INTERVAL_NS) {
            // Look at the scheduled release and at the free memory of the host.
            idleWaitNs = HELIX_IDLE_DECAY_INTERVAL_NS;
        }
        if (hasRedlineRelief && idleWaitNs > redlineWaitNs) {
            // Bounded quiescent Redline reducer (250 ms -> 1 s -> 2 s ->
            // latch): if mutators pause allocation under memory-pressure
            // admission shedding while dead burst garbage keeps pressure >= 900
            // permille, drive pressure back below the 750 permille hysteresis
            // exit band via Young + Old reclamation, then hard-latch at 0% idle
            // CPU if the live working set genuinely remains >= 90%.
            idleWaitNs = redlineWaitNs;
        }
        const uint64_t prezeroWaitNs = 134217728ULL;    // 2^27 ns (~134.2 ms)
        const uint64_t statsFlushWaitNs = 268435456ULL; // 2^28 ns (~268.4 ms)
        bool prezeroOnlyWake = false;
        if (hasPendingStats && idleWaitNs > statsFlushWaitNs) {
            idleWaitNs = statsFlushWaitNs;
        }
        if (hasPrezero && !hasRedlineRelief && idleWaitNs > prezeroWaitNs) {
            idleWaitNs = prezeroWaitNs;
            prezeroOnlyWake = true;
        }
        helix_mutex_lock(&heap->bgLock);
        while (
            !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire)) {
            uint64_t periodicNs = atomic_load_explicit(
                &heap->periodicGcIntervalNs, memory_order_acquire);
            uint64_t waitNs = 0ULL;
            bool hasTimer = false;
            if (hasIdleWork) {
                waitNs = idleWaitNs;
                hasTimer = true;
            }
            if (periodicNs > 0ULL) {
                uint64_t nowNs = Time_current_nanos();
                uint64_t lastNs = atomic_load_explicit(&heap->lastAnyGcEndNs,
                                                       memory_order_acquire);
                uint64_t elapsedNs = (nowNs > lastNs) ? (nowNs - lastNs) : 0ULL;
                if (elapsedNs >= periodicNs) {
                    doPeriodicGc = true;
                    break;
                }
                uint64_t remPeriodicNs = periodicNs - elapsedNs;
                if (!hasTimer || remPeriodicNs < waitNs) {
                    waitNs = remPeriodicNs;
                    hasTimer = true;
                }
            }
            // Dekker-style check under `bgLock` hoisted ABOVE `if (hasTimer)`
            // so even when `periodicGcIntervalNs > 0` (e.g. 60s-3600s), an
            // idle-decay wake armed by `bgThread` between our lockless
            // `hasDecayable == false` check and acquiring `bgLock` is consumed
            // immediately instead of sleeping for `remPeriodicNs`.
            if (!hasIdleWork && helixBgPacerHasPendingLocked(heap)) {
                doIdleDecay = true;
                break;
            }
            if (hasTimer) {
                // Quantize idle timer wakeups onto power-of-2 monotonic clock
                // boundaries (`2^26 ns ~= 67.1 ms` in Performance, `2^28 ns ~=
                // 268.4 ms` in Eco) with `<= 25%` bounded leeway so OS kernel
                // timers coalesce across threads and services. Arm
                // `idleDecayPacer.nextFireNs` with the aligned wait so
                // concurrent Young GC bursts coalesce cleanly without waking
                // `oldBgThread` early.
                long long rawAlignNs = Time_current_nanos();
                uint64_t alignNowNs =
                    (rawAlignNs > 0LL) ? (uint64_t)rawAlignNs : 0ULL;
                bool ecoUnboosted =
                    (heap->powerMode == HELIX_POWER_MODE_ECO) &&
                    !HelixHeap_IsEcoInteractiveBoostActive(heap, alignNowNs);
                uint32_t alignShift = ecoUnboosted
                                          ? HELIX_CLOCK_ALIGN_ECO_SHIFT
                                          : HELIX_CLOCK_ALIGN_PERF_SHIFT;
                uint64_t alignedDeadlineNs =
                    HelixPolicy_AlignMonotonicDeadlineNs(alignNowNs, waitNs,
                                                         alignShift);
                uint64_t alignedWaitNs = (alignedDeadlineNs > alignNowNs)
                                             ? (alignedDeadlineNs - alignNowNs)
                                             : waitNs;
                if (hasIdleWork) {
                    helixBgPacerArmWaitLocked(heap, alignedWaitNs);
                }
                if (waitNs >= HELIX_CLOCK_ALIGN_MIN_WAIT_NS) {
                    atomic_fetch_add_explicit(&heap->clockAlignedWaits, 1ULL,
                                              memory_order_relaxed);
                }
                // Time-driven idle physical-page decay, warm pre-zeroing,
                // and/or optional GC_HELIX_PERIODIC_GC_SEC wake; falls back to
                // infinite cond_wait (0 CPU) whenever all are inactive.
                helix_cond_timedwait_aligned_ns(
                    &heap->oldBgWakeCond, &heap->bgLock, waitNs, alignShift);
                if (!atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestOld,
                                          memory_order_acquire)) {
                    uint64_t curPeriodicNs = atomic_load_explicit(
                        &heap->periodicGcIntervalNs, memory_order_acquire);
                    if (curPeriodicNs > 0ULL) {
                        uint64_t nowNs = Time_current_nanos();
                        uint64_t lastNs = atomic_load_explicit(
                            &heap->lastAnyGcEndNs, memory_order_acquire);
                        if (nowNs > lastNs &&
                            (nowNs - lastNs) >= curPeriodicNs) {
                            doPeriodicGc = true;
                            break;
                        }
                    }
                    // Always break to re-check decayability outside bgLock
                    // (avoiding stale `hasDecayable == false` after a Young
                    // burst signals `oldBgWakeCond` mid-periodic-wait).
                    doIdleDecay = true;
                    break;
                }
            } else {
                helix_cond_wait(&heap->oldBgWakeCond, &heap->bgLock);
                hasIdleWork = false;
                if (!atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestOld,
                                          memory_order_acquire)) {
                    // Signaled by Young coordinator after burst or periodic
                    // interval change; re-evaluate outside bgLock.
                    doIdleDecay = true;
                    break;
                }
            }
        }
        if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
            HelixPacer_Cancel(&heap->idleDecayPacer);
            helix_mutex_unlock(&heap->bgLock);
            break;
        }
        // Publish `bgOldRunning = true` before clearing `bgRequestOld` so
        // stalling mutators reading `bgRequestOld` then `bgOldRunning` never
        // observe a gap during async Old-GC handoff.
        bool doOld = false;
        if (atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire)) {
            atomic_store_explicit(&heap->bgOldRunning, true,
                                  memory_order_release);
            doOld = atomic_exchange_explicit(&heap->bgRequestOld, false,
                                             memory_order_acq_rel);
            if (!doOld) {
                atomic_store_explicit(&heap->bgOldRunning, false,
                                      memory_order_release);
            }
        }
        if (!doOld && doPeriodicGc) {
            atomic_store_explicit(&heap->periodicGcRunning, true,
                                  memory_order_release);
        }
        if (doOld || doPeriodicGc || doIdleDecay) {
            HelixPacer_Cancel(&heap->idleDecayPacer);
        }
        helix_mutex_unlock(&heap->bgLock);

        if (doOld) {
            redlineQuietFp = 0ULL;
            redlineQuietSinceNs = 0ULL;
            redlineAttempts = 0U;
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                HelixCollector_CollectOld(heap, false);
                if (atomic_load_explicit(&heap->oldDecayDueNs,
                                         memory_order_acquire) == 0ULL) {
                    HelixHeap_DecayFreeRegionsMode(heap, true);
                }
            }
            atomic_store_explicit(&heap->bgOldRunning, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
        } else if (doPeriodicGc) {
            redlineQuietFp = 0ULL;
            redlineQuietSinceNs = 0ULL;
            redlineAttempts = 0U;
            if (!HelixMemoryControl_IsEpsilon(&heap->memCtrl) &&
                !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                uint64_t curFp = helixSnapshotAllocFingerprint(heap);
                bool alreadyClean =
                    atomic_load_explicit(&heap->periodicIdleClean,
                                         memory_order_acquire) &&
                    !HelixHeap_HasDecayableFreeRegions(heap) &&
                    curFp == atomic_load_explicit(
                                 &heap->periodicCleanAllocFingerprint,
                                 memory_order_acquire);
                if (alreadyClean) {
                    atomic_fetch_add_explicit(&heap->periodicGcIdleSkipped,
                                              1ULL, memory_order_relaxed);
                } else {
                    bool ranGc = false;
                    uint32_t yR = atomic_load_explicit(&heap->youngRegionCount,
                                                       memory_order_relaxed) +
                                  HelixHeap_YoungEagerLeafRegions(heap);
                    if (yR > 0U &&
                        !atomic_load_explicit(&heap->bgShutdown,
                                              memory_order_acquire) &&
                        atomic_load_explicit(&heap->periodicGcIntervalNs,
                                             memory_order_acquire) > 0ULL) {
                        ranGc |= HelixCollector_CollectYoung(heap, false);
                    }
                    uint32_t oR = atomic_load_explicit(&heap->oldRegionCount,
                                                       memory_order_relaxed);
                    uint32_t hR = atomic_load_explicit(
                        &heap->humongousRegionCount, memory_order_relaxed);
                    if ((oR > 0U || hR > 0U) &&
                        !atomic_load_explicit(&heap->bgShutdown,
                                              memory_order_acquire) &&
                        atomic_load_explicit(&heap->periodicGcIntervalNs,
                                             memory_order_acquire) > 0ULL) {
                        ranGc |= HelixCollector_CollectOld(heap, false);
                    }
                    if (ranGc || HelixHeap_HasDecayableFreeRegions(heap)) {
                        HelixHeap_DecayFreeRegionsMode(heap, true);
                    }
                    if (!atomic_load_explicit(&heap->bgShutdown,
                                              memory_order_acquire)) {
                        uint64_t cleanFp = helixSnapshotAllocFingerprint(heap);
                        atomic_store_explicit(
                            &heap->periodicCleanAllocFingerprint, cleanFp,
                            memory_order_release);
                        atomic_store_explicit(&heap->periodicIdleClean, true,
                                              memory_order_release);
                    }
                }
            }
            // Always advance lastAnyGcEndNs so empty-heap or skipped cycles
            // wait a full periodicGcIntervalNs before re-checking (zero spin).
            atomic_store_explicit(&heap->lastAnyGcEndNs, Time_current_nanos(),
                                  memory_order_release);
            atomic_store_explicit(&heap->periodicGcRunning, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
        } else if (doIdleDecay) {
            uint64_t postWaitFp = 0ULL;
            long long rawPostNs = Time_current_nanos();
            uint64_t postNowNs = (rawPostNs > 0LL) ? (uint64_t)rawPostNs : 0ULL;
            uint64_t minElapsedNs = (redlineTargetDelayNs > 15000000ULL)
                                        ? (redlineTargetDelayNs - 15000000ULL)
                                        : redlineTargetDelayNs;
            if (hasRedlineRelief && redlineQuietSinceNs != 0ULL &&
                postNowNs >= redlineQuietSinceNs &&
                (postNowNs - redlineQuietSinceNs) >= minElapsedNs &&
                helixNeedsRedlineQuiescentRelief(heap, &postWaitFp) &&
                postWaitFp == redlineQuietFp &&
                !atomic_load_explicit(&heap->bgShutdown,
                                      memory_order_acquire)) {
                uint32_t freeBefore = atomic_load_explicit(
                    &heap->freeRegionCount, memory_order_acquire);
                uint32_t yR = atomic_load_explicit(&heap->youngRegionCount,
                                                   memory_order_relaxed) +
                              HelixHeap_YoungEagerLeafRegions(heap);
                if (yR > 0U && !atomic_load_explicit(&heap->bgShutdown,
                                                     memory_order_acquire)) {
                    (void)HelixCollector_CollectYoung(heap, false);
                }
                // Hysteresis exit band (750 permille): never stop after a Young
                // sweep that only dips 906 -> 898 permille while Old burst
                // garbage still pins the heap near the shedding cliff.
                if (helixCurrentPressurePermille(heap) >=
                        HELIX_REDLINE_RELIEF_EXIT_PERMILLE &&
                    !atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire)) {
                    uint32_t oR = atomic_load_explicit(&heap->oldRegionCount,
                                                       memory_order_relaxed);
                    uint32_t hR = atomic_load_explicit(
                        &heap->humongousRegionCount, memory_order_relaxed);
                    if (oR > 0U || hR > 0U) {
                        (void)HelixCollector_CollectOld(heap, false);
                    }
                }
                if (!atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire)) {
                    uint32_t pressAfter = helixCurrentPressurePermille(heap);
                    uint32_t freeAfter = atomic_load_explicit(
                        &heap->freeRegionCount, memory_order_acquire);
                    if (pressAfter < HELIX_REDLINE_RELIEF_ENTER_PERMILLE) {
                        redlineAttempts = 0U;
                        atomic_store_explicit(&heap->redlineReliefLatched,
                                              false, memory_order_release);
                    } else {
                        if (freeAfter > freeBefore + 1U) {
                            redlineAttempts = 1U;
                        } else if (redlineAttempts <
                                   HELIX_REDLINE_RELIEF_MAX_ATTEMPTS) {
                            redlineAttempts++;
                        }
                        if (redlineAttempts >=
                            HELIX_REDLINE_RELIEF_MAX_ATTEMPTS) {
                            // Before hard-latching quiescent Redline shedding
                            // at 0% idle CPU, run one last-resort Full STW
                            // compaction: on fixed-cap heaps where
                            // `free + grow < 2` (or `<= oldPlabSlack`) caused
                            // concurrent Old Phase 4 to early-exit despite
                            // partially dead Old regions, Full STW borrows
                            // `emergencyRegionId` if needed and compacts
                            // sparse regions out of Redline. Only latch if
                            // pressure still remains >= 900 permille afterward.
                            uint32_t activeNonFree =
                                atomic_load_explicit(&heap->youngRegionCount,
                                                     memory_order_relaxed) +
                                atomic_load_explicit(&heap->oldRegionCount,
                                                     memory_order_relaxed) +
                                atomic_load_explicit(
                                    &heap->humongousRegionCount,
                                    memory_order_relaxed);
                            if (activeNonFree > 0U &&
                                !atomic_load_explicit(&heap->bgShutdown,
                                                      memory_order_acquire)) {
                                (void)HelixCollector_CollectFullSTW(heap, false,
                                                                    false);
                                pressAfter = helixCurrentPressurePermille(heap);
                            }
                            if (pressAfter <
                                HELIX_REDLINE_RELIEF_ENTER_PERMILLE) {
                                redlineAttempts = 0U;
                                atomic_store_explicit(
                                    &heap->redlineReliefLatched, false,
                                    memory_order_release);
                            } else {
                                uint64_t doneFp =
                                    helixSnapshotAllocFingerprint(heap);
                                atomic_store_explicit(
                                    &heap->redlineReliefAllocFingerprint,
                                    doneFp, memory_order_release);
                                atomic_store_explicit(
                                    &heap->redlineReliefLatched, true,
                                    memory_order_release);
                            }
                        }
                    }
                }
                redlineQuietFp = 0ULL;
                redlineQuietSinceNs = 0ULL;
                HelixHeap_NotifyGcProgress(heap);
            }
            HelixSynchronizer_FlushStatsIfStale((uint64_t)Time_current_nanos());
            if (mutex_tryLock(&heap->gcCycleLock)) {
                if (!prezeroOnlyWake) {
                    HelixMemoryControl_OnIdleTick(heap);
                } else {
                    // Refresh CFS throttling / oversubscription telemetry
                    // before evaluating idle pre-zeroing pressure gating.
                    HelixMemoryControl_RefreshCpuCapacity(heap, true);
                }
                // Law 8 (Background Overhead Deferral): when free RAM is
                // healthy (>= 35%), defer non-urgent idle decay while the
                // container is actively CFS-throttled or severely
                // oversubscribed, or while a Young GC is concurrently active on
                // <= 1.0 effective core (avoiding madvise mmap_lock / CFS
                // contention with STW pauses). Under real memory pressure,
                // decay always runs immediately.
                uint32_t effCpuMilli =
                    HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
                uint32_t freePm =
                    HelixMemoryControl_QueryFreeHostMemPermille(heap);
                bool deferIdleDecay = HelixPolicy_ShouldDeferBackgroundOverhead(
                    HelixMemoryControl_CfsThrottlePermille(&heap->memCtrl),
                    HelixMemoryControl_OversubPenaltyPermille(&heap->memCtrl),
                    freePm, HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE);
                if (!deferIdleDecay &&
                    effCpuMilli <= HELIX_CPU_MILLI_PER_CORE &&
                    freePm >= HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE &&
                    atomic_load_explicit(&heap->youngGcActive,
                                         memory_order_acquire)) {
                    deferIdleDecay = true;
                }
                uint64_t dueNs = atomic_load_explicit(&heap->oldDecayDueNs,
                                                      memory_order_acquire);
                // A release scheduled by an old GC happens once per schedule,
                // so throttling doesn't put it off.
                bool releaseDue =
                    dueNs != 0ULL &&
                    ((uint64_t)Time_current_nanos() >= dueNs ||
                     freePm < HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE);
                if (!prezeroOnlyWake && !releaseDue && !deferIdleDecay &&
                    HelixHeap_HasDecayableFreeRegions(heap)) {
                    HelixHeap_DecayFreeRegionsMode(heap, false);
                }
                if (!prezeroOnlyWake && !deferIdleDecay) {
                    (void)scalanative_direct_memory_purge_idle(false);
                }
                if (!releaseDue) {
                    (void)HelixMemoryControl_PretouchStep(heap, 2U);
                }
                bool runOldThpCollapse = false;
                if (!releaseDue && !deferIdleDecay &&
                    !atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestYoung,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestOld,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->youngGcActive,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->oldGcActive,
                                          memory_order_acquire)) {
                    uint64_t pzNowNs = Time_current_nanos();
                    uint64_t pzLastGcNs = atomic_load_explicit(
                        &heap->lastAnyGcEndNs, memory_order_acquire);
                    if (pzNowNs > pzLastGcNs &&
                        (pzNowNs - pzLastGcNs) >= 100000000ULL) {
                        (void)HelixHeap_IdlePrezeroWarmStep(heap, 16U);
                        runOldThpCollapse = true;
                    }
                }
                mutex_unlock(&heap->gcCycleLock);
                if (releaseDue) {
                    // Can take a while, so not under `gcCycleLock`: a mutator
                    // may need a collection meanwhile. Clears `oldDecayDueNs`
                    // once it has run to the end.
                    bool keepFixedWarm =
                        (heap->minHeapSize >= heap->maxHeapSize) &&
                        (heap->powerMode != HELIX_POWER_MODE_ECO) &&
                        (freePm >= HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE);
                    if (keepFixedWarm) {
                        HelixHeap_DecayScheduledSoft(heap);
                    } else {
                        HelixHeap_DecayFreeRegionsMode(heap, true);
                    }
                } else if (runOldThpCollapse) {
                    // PITFALL: Run progressive `MADV_COLLAPSE` strictly
                    // outside `gcCycleLock` on the background coordinator so
                    // mutator Young/Old GC requests never stall behind kernel
                    // hugepage compaction.
                    (void)HelixMemoryControl_IdleCollapseOldStep(heap, 2U);
                }
            }
        }
    }
    return (ThreadRoutineReturnType)0;
}
#endif // SCALANATIVE_MULTITHREADING_ENABLED

void HelixHeap_SetPeriodicGcIntervalNs(HelixHeap *heap, uint64_t intervalNs) {
    if (intervalNs > 0ULL) {
        if (intervalNs < HELIX_PERIODIC_GC_MIN_NS) {
            intervalNs = HELIX_PERIODIC_GC_MIN_NS;
        } else if (intervalNs > HELIX_PERIODIC_GC_MAX_NS) {
            intervalNs = HELIX_PERIODIC_GC_MAX_NS;
        }
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (intervalNs > 0ULL) {
        HelixHeap_EnsureOldBgCoordinator(heap);
    }
    // Publish interval updates under `bgLock` so disabling (`intervalNs == 0`)
    // is serialized against `helixOldBackgroundCoordinator`'s `doPeriodicGc ->
    // periodicGcRunning = true` handoff: once `SetPeriodicGcIntervalNs(0)`
    // returns, no *new* periodic tick can start, while any already-in-flight
    // tick remains observable via `heap->periodicGcRunning == true` (non-
    // blocking so mutator callers never deadlock against an in-flight STW).
    helix_mutex_lock(&heap->bgLock);
    uint64_t prevInterval =
        atomic_load_explicit(&heap->periodicGcIntervalNs, memory_order_relaxed);
    if (intervalNs > 0ULL && prevInterval != intervalNs) {
        atomic_store_explicit(&heap->lastAnyGcEndNs, Time_current_nanos(),
                              memory_order_release);
    }
    atomic_store_explicit(&heap->periodicIdleClean, false,
                          memory_order_release);
    atomic_store_explicit(&heap->periodicGcIntervalNs, intervalNs,
                          memory_order_release);
    if (atomic_load_explicit(&heap->oldBgInitState, memory_order_acquire) ==
        HELIX_BG_RUNNING) {
        HelixPacer_Cancel(&heap->idleDecayPacer);
        helix_cond_signal(&heap->oldBgWakeCond);
    }
    helix_mutex_unlock(&heap->bgLock);
#else
    uint64_t prevInterval =
        atomic_load_explicit(&heap->periodicGcIntervalNs, memory_order_relaxed);
    if (intervalNs > 0ULL && prevInterval != intervalNs) {
        atomic_store_explicit(&heap->lastAnyGcEndNs, Time_current_nanos(),
                              memory_order_release);
    }
    atomic_store_explicit(&heap->periodicIdleClean, false,
                          memory_order_release);
    atomic_store_explicit(&heap->periodicGcIntervalNs, intervalNs,
                          memory_order_release);
#endif
}

static NOINLINE HELIX_CALLS_CHECKED bool
HelixHeap_EnsureOldBgCoordinator(HelixHeap *heap) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    uint_fast8_t st =
        atomic_load_explicit(&heap->oldBgInitState, memory_order_acquire);
    if (LIKELY(st == HELIX_BG_RUNNING))
        return true;
    if (UNLIKELY(st == HELIX_BG_FAILED))
        return false;

    helix_mutex_lock(&heap->bgLock);
    st = atomic_load_explicit(&heap->oldBgInitState, memory_order_relaxed);
    if (st == HELIX_BG_UNINIT &&
        !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
        ensureThreadCountsResolved(heap);
        if (thread_create(&heap->oldBgThread,
                          (routine_fn)helixOldBackgroundCoordinator, heap)) {
            heap->oldBgThreadStarted = true;
            st = HELIX_BG_RUNNING;
        } else {
            GC_LOG_WARN(
                "Helix GC: old background coordinator thread_create failed; "
                "falling back to shared background coordinator");
            st = HELIX_BG_FAILED;
        }
        atomic_store_explicit(&heap->oldBgInitState, st, memory_order_release);
    }
    helix_mutex_unlock(&heap->bgLock);
    return st == HELIX_BG_RUNNING;
#else
    (void)heap;
    return false;
#endif
}

void HelixHeap_NotifyGcProgress(HelixHeap *heap) {
    if (!heap->initialized)
        return;
    helix_mutex_lock(&heap->bgLock);
    helix_cond_broadcast(&heap->bgDoneCond);
    helix_mutex_unlock(&heap->bgLock);
}

HELIX_CALLS_CHECKED bool HelixHeap_EnsureBgCoordinator(HelixHeap *heap) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    uint_fast8_t st =
        atomic_load_explicit(&heap->bgInitState, memory_order_acquire);
    if (LIKELY(st == HELIX_BG_RUNNING))
        return true;
    if (UNLIKELY(st == HELIX_BG_FAILED))
        return false;

    helix_mutex_lock(&heap->bgLock);
    st = atomic_load_explicit(&heap->bgInitState, memory_order_relaxed);
    if (st == HELIX_BG_UNINIT &&
        !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
        ensureThreadCountsResolved(heap);
        if (thread_create(&heap->bgThread,
                          (routine_fn)helixBackgroundCoordinator, heap)) {
            heap->bgThreadStarted = true;
            st = HELIX_BG_RUNNING;
        } else {
            GC_LOG_WARN(
                "Helix GC: background coordinator thread_create failed; "
                "continuing with synchronous collection");
            st = HELIX_BG_FAILED;
        }
        atomic_store_explicit(&heap->bgInitState, st, memory_order_release);
    }
    helix_mutex_unlock(&heap->bgLock);
    return st == HELIX_BG_RUNNING;
#else
    (void)heap;
    return false;
#endif
}

void HelixHeap_RequestAsyncGC(HelixHeap *heap, bool needYoung, bool needOld) {
    if (HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
        return;
    }
    if (!HelixHeap_EnsureBgCoordinator(heap))
        return;
    bool notifyYoung = false;
    bool notifyOld = false;
    if (needYoung &&
        !atomic_load_explicit(&heap->youngGcActive, memory_order_acquire)) {
        atomic_store_explicit(&heap->bgRequestYoung, true,
                              memory_order_seq_cst);
        if (atomic_load_explicit(&heap->oldMarkPreemptible,
                                 memory_order_seq_cst)) {
            atomic_store_explicit(&heap->oldMarkPreemptRequested, true,
                                  memory_order_release);
        }
        if (atomic_load_explicit(&heap->oldPhase4Preemptible,
                                 memory_order_acquire) &&
            atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire) &&
            HelixHeap_HasUnreservedYoungRoom(heap)) {
            atomic_store_explicit(&heap->oldPhase4PreemptRequested, true,
                                  memory_order_release);
        }
        notifyYoung = true;
    }
    if (needOld &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        bool hasOldCoord = HelixHeap_EnsureOldBgCoordinator(heap);
        atomic_store_explicit(&heap->bgRequestOld, true, memory_order_release);
        if (hasOldCoord) {
            notifyOld = true;
        } else {
            notifyYoung = true;
        }
    }
    if (notifyYoung || notifyOld) {
        helix_mutex_lock(&heap->bgLock);
        if (notifyYoung) {
            helix_cond_signal(&heap->bgWakeCond);
        }
        if (notifyOld) {
            HelixPacer_Cancel(&heap->idleDecayPacer);
            helix_cond_signal(&heap->oldBgWakeCond);
        }
        helix_mutex_unlock(&heap->bgLock);
    }
}

void HelixHeap_EnterChasingMode(HelixHeap *heap)
    HELIX_EXCLUDES(heap->workerLock) {
    HelixHeap_NoteEcoActivity(heap, Time_current_nanos(), 0ULL, true);
    // On-demand burst: ensure all chasing worker threads exist outside STW.
    HelixHeap_EnsureWorkersForTask(heap, true);
    int availHelpers =
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire);
    // Serialize chasingMode transitions with HelixHeap_LeaveChasingMode under
    // workerLock so an exiting mutator cannot clear chasingMode concurrently
    // with a newly stalled mutator entering it.
    helix_mutex_lock(&heap->workerLock);
    bool prev = atomic_exchange_explicit(&heap->chasingMode, true,
                                         memory_order_acq_rel);
    // Wake idle workers immediately if a parallel task is currently running,
    // staying within BOTH the active task's Roofline useful-thread ceiling AND
    // the live container CPU chasing ceiling (so pod scale-down never wakes
    // excess previously-spawned helpers).
    if (heap->activeTask != HELIX_TASK_NONE) {
        int liveChasing = HelixHeap_LiveChasingGcThreads(heap);
        int maxLiveHelpers = liveChasing > 1 ? (liveChasing - 1) : 0;
        int cappedHelpers = availHelpers;
        if (cappedHelpers > maxLiveHelpers) {
            cappedHelpers = maxLiveHelpers;
        }
        if (cappedHelpers > heap->maxTargetWorkersForTask) {
            cappedHelpers = heap->maxTargetWorkersForTask;
        }
        if (heap->targetWorkersForTask < cappedHelpers) {
            heap->targetWorkersForTask = cappedHelpers;
            helix_cond_broadcast(&heap->workerWakeCond);
        }
    }
    helix_mutex_unlock(&heap->workerLock);
    if (!prev && GC_Log_GetLevel() <= GC_LOG_LEVEL_DEBUG) {
        MutatorThread *self = currentMutatorThread;
        bool wasManaged =
            (self != NULL && currentThreadInfo.isInitialized &&
             atomic_load_explicit(&self->state, memory_order_relaxed) ==
                 GC_MutatorThreadState_Managed);
        if (wasManaged) {
            HelixMutatorThread_PreFlushBeforeUnmanaged(self);
            HelixMutatorThread_SwitchState(self,
                                           GC_MutatorThreadState_Unmanaged);
        }
        GC_LOG_DEBUG("Helix GC: entering chasing mode (%d -> %d threads)",
                     HelixHeap_LiveNormalGcThreads(heap),
                     HelixHeap_LiveChasingGcThreads(heap));
        if (wasManaged) {
            HelixMutatorThread_Admit(self);
        }
    }
}

void HelixHeap_LeaveChasingMode(HelixHeap *heap)
    HELIX_EXCLUDES(heap->workerLock) {
    helix_mutex_lock(&heap->workerLock);
    if (atomic_load_explicit(&heap->stalledMutators, memory_order_acquire) ==
        0U) {
        atomic_store_explicit(&heap->chasingMode, false, memory_order_release);
    }
    helix_mutex_unlock(&heap->workerLock);
}

static uint32_t helixCountScannableOldRegions(const HelixHeap *heap,
                                              uint32_t committed) {
    if (heap->scannableRegionBitmap == NULL ||
        heap->youngRegionBitmap == NULL || committed == 0U) {
        return committed;
    }
    uint32_t words = (committed + 63U) >> 6;
    uint32_t tailBits = committed & 63U;
    uint64_t tailMask = tailBits != 0U ? ((1ULL << tailBits) - 1ULL) : ~0ULL;
    uint32_t scanOldR = 0U;
    for (uint32_t w = 0U; w < words; w++) {
        uint64_t sb = atomic_load_explicit(&heap->scannableRegionBitmap[w],
                                           memory_order_relaxed);
        uint64_t yb = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                           memory_order_relaxed);
        uint64_t liveMask = sb & ~yb;
        if (w + 1U == words) {
            liveMask &= tailMask;
        }
        scanOldR += (uint32_t)__builtin_popcountll(liveMask);
    }
    return scanOldR;
}

static size_t helixCountScannableOldCardsWithTams(const HelixHeap *heap,
                                                  uint32_t committed) {
    if (heap->scannableRegionBitmap == NULL ||
        heap->youngRegionBitmap == NULL || committed == 0U) {
        return ((size_t)committed) << (heap->regionShift - HELIX_CARD_SHIFT);
    }
    const size_t cardsPerRegion = (size_t)1U
                                  << (heap->regionShift - HELIX_CARD_SHIFT);
    uint32_t words = (committed + 63U) >> 6;
    uint32_t tailBits = committed & 63U;
    uint64_t tailMask = tailBits != 0U ? ((1ULL << tailBits) - 1ULL) : ~0ULL;
    size_t activeCards = 0U;
    for (uint32_t w = 0U; w < words; w++) {
        uint64_t sb = atomic_load_explicit(&heap->scannableRegionBitmap[w],
                                           memory_order_relaxed);
        uint64_t yb = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                           memory_order_relaxed);
        uint64_t liveMask = sb & ~yb;
        if (w + 1U == words) {
            liveMask &= tailMask;
        }
        while (liveMask != 0ULL) {
            uint32_t rId = (w << 6) + (uint32_t)HelixSwar_Ctz64(liveMask);
            liveMask = HelixSwar_ClearLowestBit64(liveMask);
            const HelixRegion *r = &heap->regions[rId];
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rId);
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            if (tams <= base) {
                continue;
            }
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st == HELIX_REGION_HUMONGOUS_START ||
                st == HELIX_REGION_HUMONGOUS_CONT) {
                activeCards += cardsPerRegion;
            } else {
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                uintptr_t lim = top < tams ? top : tams;
                if (lim > base) {
                    size_t used = (size_t)(lim - base);
                    size_t c =
                        (used + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
                    activeCards += c < cardsPerRegion ? c : cardsPerRegion;
                }
            }
        }
    }
    return activeCards;
}

static int clampUsefulThreads(size_t units) {
    if (units == 0)
        return 1;
    return units > (size_t)HELIX_MAX_GC_THREADS ? HELIX_MAX_GC_THREADS
                                                : (int)units;
}

static inline int helixScaleBwCapForNuma(const HelixHeap *heap, int t,
                                         int singleNodeCap) {
    if (LIKELY(heap->numaNodeCount <= 1U)) {
        return singleNodeCap;
    }
    uint32_t scaled = (uint32_t)16U * heap->numaNodeCount;
    if (scaled > (uint32_t)HELIX_MAX_GC_THREADS) {
        scaled = (uint32_t)HELIX_MAX_GC_THREADS;
    }
    return t > (int)scaled ? (int)scaled : t;
}

static int maxUsefulThreadsForTask(HelixHeap *heap, HelixWorkerTask task,
                                   size_t workUnits) {
    switch (task) {
    case HELIX_TASK_OLD_EVAC_GROUP: {
        // Each work unit is a 64 KiB chunk: require >= 8 chunks (512 KiB) and
        // >= 512 KiB of live copy bytes per worker so sparse compact groups run
        // on 1-2 threads with zero condvar wakeup latency, and cap compact
        // (<= 64 MiB) heaps to 4 homogeneous P-cores.
        size_t chunkUnits = workUnits > 0U ? ((workUnits + 7U) / 8U) : 1U;
        size_t units = chunkUnits;
        int gIdx =
            atomic_load_explicit(&heap->currentOldGroup, memory_order_acquire);
        if (gIdx >= 0 && (uint32_t)gIdx < heap->groupPlan.groupCount) {
            size_t liveBytes = heap->groupPlan.groups[gIdx].totalLiveBytes;
            size_t liveUnits =
                liveBytes > 0U
                    ? ((liveBytes + (512U * 1024U) - 1U) / (512U * 1024U))
                    : 1U;
            if (liveUnits < units) {
                units = liveUnits;
            }
        }
        int t = clampUsefulThreads(units);
        size_t commBytes = (size_t)HelixHeap_CommittedRegions(heap)
                           << heap->regionShift;
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (commBytes <= ((size_t)64U << 20) && t > compactCap) {
            t = compactCap;
        }
        return t;
    }
    case HELIX_TASK_OLD_BUILD_RSET: {
        // Roofline-calibrated BW-bound SIMD CRDT scan (4B/card, ~40 GB/s) plus
        // overflow-weighted precise card scans (`HELIX_CRDT_OVERFLOW` = 64x
        // clean card cost): bound clean cards strictly by active
        // `[base, min(tams,top))` cards of scannable non-leaf Old/Humongous
        // regions, stay single-threaded when weighted work <= 524,288 cards
        // (preserving the exact 2 MiB clean SIMD floor), and ramp smoothly
        // `1 -> 2 -> 3 -> ...` at 262,144 weighted cards/worker capped at 16
        // DRAM-BW threads (zero 1 -> 3 discontinuity at 524,289).
        size_t effCards = workUnits;
        uint32_t committed = HelixHeap_CommittedRegions(heap);
        size_t scannableCards =
            helixCountScannableOldCardsWithTams(heap, committed);
        if (scannableCards < effCards) {
            effCards = scannableCards;
        }
        uint64_t overflowCards = atomic_load_explicit(&heap->crdtOverflowCards,
                                                      memory_order_relaxed);
        if (overflowCards > (uint64_t)effCards) {
            overflowCards = (uint64_t)effCards;
        }
        uint64_t weightedCards =
            (uint64_t)effCards +
            overflowCards * (uint64_t)(HELIX_CRDT_OVERFLOW_CARD_WEIGHT - 1U);
        if (weightedCards <= 524288ULL) {
            return 1;
        }
        uint64_t rampCards = weightedCards - 262144ULL;
        uint64_t units64 = (rampCards + 262143U) / 262144U;
        if (units64 > (uint64_t)HELIX_MAX_GC_THREADS) {
            units64 = (uint64_t)HELIX_MAX_GC_THREADS;
        }
        int t = clampUsefulThreads((size_t)units64);
        size_t commBytes = (size_t)committed << heap->regionShift;
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (commBytes <= ((size_t)64U << 20) && t > compactCap) {
            t = compactCap;
        }
        return helixScaleBwCapForNuma(heap, t, t > 16 ? 16 : t);
    }
    case HELIX_TASK_OLD_UPDATE_REFS: {
        // Roofline-calibrated dirty-card pointer update fanout: 64B SIMD
        // clean-card skipping sweeps 16,384 cards (8 MiB scannable Old+Young)
        // in ~30-50 us on 1 core (matching OS condvar wakeup latency), bounded
        // by scannable non-leaf Old/Humongous + Young cards so `OLD_LEAF`-heavy
        // heaps never wake excess helpers for tiny card sets, and capped at 2
        // workers on <= 32 MiB heaps and 4 homogeneous P-cores on 64 MiB heaps.
        uint32_t committed = HelixHeap_CommittedRegions(heap);
        size_t effCards = workUnits;
        if (heap->scannableRegionBitmap != NULL &&
            heap->youngRegionBitmap != NULL && committed > 0U) {
            uint32_t scanOldR = helixCountScannableOldRegions(heap, committed);
            uint32_t youngR = atomic_load_explicit(&heap->youngRegionCount,
                                                   memory_order_relaxed);
            size_t boundCards = ((size_t)scanOldR + (size_t)youngR)
                                << (heap->regionShift - HELIX_CARD_SHIFT);
            if (boundCards < effCards) {
                effCards = boundCards;
            }
        }
        if (effCards <= 16384U) {
            return 1;
        }
        int t = clampUsefulThreads(
            effCards > 0U ? ((effCards + 16383U) / 16384U) : 1U);
        size_t commBytes = (size_t)committed << heap->regionShift;
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (commBytes <= ((size_t)64U << 20) && t > compactCap) {
            t = compactCap;
        }
        return t;
    }
    case HELIX_TASK_OLD_MERGE_CARDS: {
        // Roofline-calibrated pure DRAM-bandwidth phase (3B/card SIMD scan):
        // stay single-threaded when scannable non-leaf cards <= 524,288
        // (1.5 MiB sequential 3-table SIMD = ~38 us on 1 core) so condvar
        // wakeup overhead never produces 1-vs-N skew on OLD_LEAF-rich heaps,
        // and scale at 262,144 cards (128 MiB scannable heap = 768 KiB read)
        // per worker capped at 16 DRAM-BW threads.
        size_t effCards = workUnits;
        uint32_t committed = HelixHeap_CommittedRegions(heap);
        uint32_t scanOldR = helixCountScannableOldRegions(heap, committed);
        uint32_t youngR =
            atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
        size_t scannableCards = ((size_t)scanOldR + (size_t)youngR)
                                << (heap->regionShift - HELIX_CARD_SHIFT);
        if (scannableCards < effCards) {
            effCards = scannableCards;
        }
        if (effCards <= 524288U) {
            return 1;
        }
        int t = clampUsefulThreads(
            effCards > 0U ? ((effCards + 262143U) / 262144U) : 1U);
        return helixScaleBwCapForNuma(heap, t, t > 16 ? 16 : t);
    }
    case HELIX_TASK_OLD_DRAIN_LVB_COPIES: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->oldLvbCopyQueue);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->oldMarkRawYoungRoots);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_RECLAIM_REGIONS: {
        // Roofline-calibrated pure DRAM write-BW metadata zeroing
        // (~58 KiB metadata per MiB heap => ~127 us per 64 MiB on 30 GB/s):
        // 64 MiB/worker (> 5x condvar wakeup) capped at 16 threads where DRAM
        // write bandwidth saturates on 64-core server hardware.
        size_t reclaimBytes = workUnits << heap->regionShift;
        const size_t stepBytes = (size_t)64U * 1024U * 1024U;
        int t = clampUsefulThreads(
            reclaimBytes > 0U ? ((reclaimBytes + stepBytes - 1U) / stepBytes)
                              : 1U);
        return helixScaleBwCapForNuma(heap, t, t > 16 ? 16 : t);
    }
    case HELIX_TASK_YOUNG_EVAC: {
        // Scale worker count with Young CSet + pinned regions + queued root
        // chunks plus a 2 MiB/worker (4,096 committed cards) floor so
        // concentrated dirty Humongous arrays fan out across all workers, while
        // keeping zero-survival single-Old-region pure-Eden cycles (e.g. CLI
        // compute workloads) single-threaded to avoid condvar wakeup latency
        // and capping compact (<= 64 MiB) heaps to 4 homogeneous P-core workers
        // so chasing mode never wakes slow E-cores on tiny card sets.
        size_t regionUnits = (size_t)heap->youngEvacWorkUnits;
        size_t qChunks =
            HelixWorkQueue_ChunkCount(&heap->youngWorkQueue) +
            HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue) +
            (HelixChunkDequePool_HasWork(heap->youngWorkDeque) ? 1U : 0U);
        uint32_t committed = HelixHeap_CommittedRegions(heap);
        size_t effYoungCards = workUnits;
        if (heap->scannableRegionBitmap != NULL &&
            heap->youngRegionBitmap != NULL && committed > 0U) {
            uint32_t scanOldR = helixCountScannableOldRegions(heap, committed);
            size_t boundCards = ((size_t)scanOldR + regionUnits)
                                << (heap->regionShift - HELIX_CARD_SHIFT);
            if (boundCards < effYoungCards) {
                effYoungCards = boundCards;
            }
        }
        size_t cardUnits =
            effYoungCards > 0U ? ((effYoungCards + 4095U) / 4096U) : 0U;
        uint64_t yDone =
            atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed);
        uint64_t ySurv = atomic_load_explicit(&heap->youngSurvivalPermille,
                                              memory_order_relaxed);
        uint32_t nonYoungScanR =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
            atomic_load_explicit(&heap->humongousRegionCount,
                                 memory_order_relaxed) +
            atomic_load_explicit(&heap->lastYoungPinnedRegions,
                                 memory_order_relaxed);
        if (yDone > 0ULL && ySurv == 0ULL && qChunks == 0U &&
            regionUnits <= 4U && nonYoungScanR <= 2U &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed)) {
            return 1;
        }
        // Sub-quantum empirical fast path: when recent Young cycles had tiny
        // dirty-card & copy volume (<= 512 cards, <= 256 KiB copied, < 2.5%
        // survival, <= 1 queued chunk, <= 128 MiB effective card span), finish
        // directly on the already-running coordinator thread instead of waking
        // sleeping helper workers that can stall at join behind mutators under
        // OS scheduler contention.
        size_t lastCards = atomic_load_explicit(
            &heap->lastYoungCycleCardsScanned, memory_order_relaxed);
        uint64_t lastCopied = atomic_load_explicit(&heap->lastYoungCopiedBytes,
                                                   memory_order_relaxed);
        if (yDone >= 2ULL && ySurv < 25ULL && lastCards <= 512U &&
            lastCopied <= ((uint64_t)256U << 10) && qChunks <= 1U &&
            effYoungCards <= 262144U &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed) &&
            !atomic_load_explicit(&heap->chasingMode, memory_order_relaxed) &&
            !atomic_load_explicit(&heap->stressEvacEnabled,
                                  memory_order_relaxed) &&
            !atomic_load_explicit(&heap->raceJitterEnabled,
                                  memory_order_relaxed)) {
            return 1;
        }
        size_t units = regionUnits + qChunks;
        if (cardUnits > units)
            units = cardUnits;
        int t = clampUsefulThreads(units);
        // Hot-core-first gating: short concurrent Young sweeps (< 16,384 cards
        // per normal worker, ~8 MiB/core scanned in < 40 us) stay strictly on
        // the already-spinning P-core / normal workers instead of waking cold
        // E-core or cross-NUMA chasing threads.
        int normT = HelixHeap_LiveNormalGcThreads(heap);
        if (effYoungCards < (size_t)normT * 16384U && t > normT) {
            t = normT;
        }
        size_t commBytes = (size_t)HelixHeap_CommittedRegions(heap)
                           << heap->regionShift;
        int compactCap = 4;
        if (commBytes <= ((size_t)32U << 20)) {
            compactCap = atomic_load_explicit(&heap->humongousRegionCount,
                                              memory_order_relaxed) == 0U
                             ? 2
                             : 3;
        }
        if (commBytes <= ((size_t)64U << 20) && t > compactCap) {
            t = compactCap;
        }
        return t;
    }
    case HELIX_TASK_OLD_MARK:
    case HELIX_TASK_FULL_MARK: {
        if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) == 0U &&
            HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) == 0U &&
            !HelixSpanRingPool_HasWork(heap->oldSpanRing) &&
            HelixArraySliceQueue_Count(&heap->oldMarkArraySliceQueue) == 0U &&
            !HelixChunkDequePool_HasWork(heap->oldMarkDeque) &&
            HelixWorkQueue_ChunkCount(&heap->satbQueue) == 0U)
            return 1;
        // Scale marking threads by committed footprint (~4 MiB/thread): avoids
        // waking 10+ chasing threads on sub-16 MiB heaps where OS condvar
        // wakeup latency exceeds mark work, while saturating all cores on
        // >= 256 MiB server heaps (where a single root chunk fans out into a
        // large live graph). Cap concurrent OldMark on compact <= 32 MiB heaps
        // to 2 workers and 64 MiB heaps to 4 P-cores while allowing Full STW
        // mark to burst all cores.
        size_t commBytes = (size_t)HelixHeap_CommittedRegions(heap)
                           << heap->regionShift;
        size_t markUnits =
            (commBytes + (4U * 1024U * 1024U) - 1U) / (4U * 1024U * 1024U);
        int t = clampUsefulThreads(markUnits);
        int normT = HelixHeap_LiveNormalGcThreads(heap);
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (task == HELIX_TASK_OLD_MARK && commBytes <= ((size_t)64U << 20) &&
            t > compactCap) {
            t = compactCap;
        } else if (task == HELIX_TASK_OLD_MARK &&
                   commBytes < ((size_t)256U << 20) && t > normT) {
            t = normT;
        }
        return t;
    }
    case HELIX_TASK_YOUNG_WEAK_PROC: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->youngWeakRefQueue);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_OLD_WEAK_PROC: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->oldWeakRefQueue);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_STW_SCAN_ROOTS:
    case HELIX_TASK_STW_TRACE_VT_STACKS:
    case HELIX_TASK_STW_FINAL_MARK:
    case HELIX_TASK_STW_RESCUE_PINNED:
    case HELIX_TASK_STW_SCRUB_PINNED:
    case HELIX_TASK_STW_PRUNE_SPECIALS:
    case HELIX_TASK_STW_FINAL_MARK_REGIONS:
    case HELIX_TASK_STW_YOUNG_DRAIN:
    case HELIX_TASK_STW_OLD_DRAIN_LVB:
    case HELIX_TASK_STW_PRUNE_PINNED_F2A:
        return clampUsefulThreads(workUnits);
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES: {
        // Post-Final-Mark pre-TAMS `allocBitmap &= liveBitmap` pruning across
        // Old + surviving Young/Survivor regions + sequential SIMD
        // liveBitmap/header-size sweep over OLD_LEAF regions with LEAF_HIT:
        // Old bitmap traffic is ~32 KiB/MiB (256 MiB/worker), whereas
        // `ANCHORS_ONLY` Young header materialization chases 16B-32B object
        // headers in DRAM (weighted 4x => 64 MiB/worker), capped at 16 threads.
#if SIZE_MAX > UINT32_MAX
        uint32_t maxUnits =
            (workUnits > (size_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)workUnits;
#else
        uint32_t maxUnits = (uint32_t)workUnits;
#endif
        uint32_t oldR =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed);
        uint32_t youngR =
            atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
        if (youngR > maxUnits) {
            youngR = maxUnits;
        }
        uint32_t remUnits = maxUnits - youngR;
        if (oldR > remUnits) {
            oldR = remUnits;
        }
        uint64_t oldBytes = (uint64_t)oldR << heap->regionShift;
        uint64_t youngBytes = (uint64_t)youngR << heap->regionShift;
        uint64_t weightedBytes = oldBytes + (youngBytes * 4ULL);
        const uint64_t stepBytes = 256ULL << 20;
        if (weightedBytes <= (stepBytes << 1)) {
            return 1;
        }
        size_t needed = (size_t)(1ULL + ((weightedBytes - 1ULL) / stepBytes));
        int t = clampUsefulThreads(needed);
        return helixScaleBwCapForNuma(heap, t, t > 16 ? 16 : t);
    }
    case HELIX_TASK_OLD_PRECLEAR_METADATA: {
        // Roofline-calibrated pure DRAM write-BW Old metadata zeroing
        // (~48.25 KiB metadata per MiB heap => ~200 us per 128 MiB on 30 GB/s):
        // stay single-threaded on <= 256 MiB heaps (zero cold-condvar wakeup
        // overhead), and scale at 128 MiB/worker capped at 16 DRAM-BW threads
        // on 512M..128G+ server heaps.
        size_t clearBytes = workUnits << heap->regionShift;
        const size_t stepBytes = (size_t)128U * 1024U * 1024U;
        if (clearBytes <= (stepBytes << 1)) {
            return 1;
        }
        int t = clampUsefulThreads((clearBytes + stepBytes - 1U) / stepBytes);
        return helixScaleBwCapForNuma(heap, t, t > 16 ? 16 : t);
    }
    default:
        return HELIX_MAX_GC_THREADS;
    }
}

int HelixWorkers_ComputeOldBuildRSetThreadsForTest(HelixHeap *heap,
                                                   size_t workUnits) {
    return maxUsefulThreadsForTask(heap, HELIX_TASK_OLD_BUILD_RSET, workUnits);
}

static const char *helix_taskName(HelixWorkerTask task) {
    switch (task) {
    case HELIX_TASK_YOUNG_EVAC:
        return "YoungEvac";
    case HELIX_TASK_OLD_MARK:
        return "OldMark";
    case HELIX_TASK_OLD_BUILD_RSET:
        return "OldBuildRSet";
    case HELIX_TASK_OLD_EVAC_GROUP:
        return "OldEvacGroup";
    case HELIX_TASK_OLD_UPDATE_REFS:
        return "OldUpdateRefs";
    case HELIX_TASK_FULL_MARK:
        return "FullMark";
    case HELIX_TASK_RECLAIM_REGIONS:
        return "ReclaimRegions";
    case HELIX_TASK_OLD_MERGE_CARDS:
        return "OldMergeCards";
    case HELIX_TASK_STW_SCAN_ROOTS:
        return "StwScanRoots";
    case HELIX_TASK_STW_TRACE_VT_STACKS:
        return "StwTraceVtStacks";
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES:
        return "OldAccountLeafBytes";
    case HELIX_TASK_STW_FINAL_MARK:
        return "StwFinalMark";
    case HELIX_TASK_STW_RESCUE_PINNED:
        return "StwRescuePinned";
    case HELIX_TASK_STW_SCRUB_PINNED:
        return "StwScrubPinned";
    case HELIX_TASK_OLD_PRECLEAR_METADATA:
        return "OldPreclearMetadata";
    case HELIX_TASK_STW_PRUNE_SPECIALS:
        return "StwPruneSpecials";
    case HELIX_TASK_STW_FINAL_MARK_REGIONS:
        return "StwFinalMarkRegions";
    case HELIX_TASK_STW_YOUNG_DRAIN:
        return "StwYoungDrain";
    case HELIX_TASK_STW_OLD_DRAIN_LVB:
        return "StwOldDrainLvb";
    case HELIX_TASK_STW_PRUNE_PINNED_F2A:
        return "StwPrunePinnedF2a";
    default:
        return "Other";
    }
}

static uint64_t helix_minWorkForSkewCheck(const HelixHeap *heap,
                                          HelixWorkerTask task, int workers) {
    uint64_t p = (uint64_t)workers;
    switch (task) {
    case HELIX_TASK_YOUNG_EVAC:
        return p * 4ULL * (uint64_t)HELIX_CARD_FINE_BATCH;
    case HELIX_TASK_OLD_BUILD_RSET:
    case HELIX_TASK_OLD_UPDATE_REFS: {
        uint64_t perWorker = 16ULL * (uint64_t)HELIX_CARD_FINE_BATCH;
        if (atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                 memory_order_relaxed) > 0ULL) {
            uint64_t medCards =
                (8ULL * (uint64_t)heap->regionSize) >> HELIX_CARD_SHIFT;
            if (medCards > perWorker) {
                perWorker = medCards;
            }
        }
        return p * perWorker;
    }
    case HELIX_TASK_OLD_MERGE_CARDS:
        return p * 16384ULL;
    case HELIX_TASK_OLD_MARK:
    case HELIX_TASK_FULL_MARK:
        return p * 256ULL;
    case HELIX_TASK_OLD_EVAC_GROUP:
        return p * 16ULL;
    case HELIX_TASK_RECLAIM_REGIONS: {
        // Match `helix_minBytesForSkewCheck`'s 1 GiB/worker span floor in
        // region units (floored at 8 regions/worker) so sub-ms 2-4 MiB region
        // metadata sweeps under cold-worker wakeup jitter never false-alarm
        // `workIF` while `bytesIF` is 1.00.
        uint64_t bwRegions = (1024ULL << 20) >> heap->regionShift;
        uint64_t perWorker = bwRegions > 8ULL ? bwRegions : 8ULL;
        return p * perWorker;
    }
    case HELIX_TASK_STW_SCAN_ROOTS:
        return p * 32ULL;
    case HELIX_TASK_STW_TRACE_VT_STACKS:
        return p * 128ULL;
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES:
    case HELIX_TASK_OLD_PRECLEAR_METADATA: {
        uint64_t bwRegions = (512ULL << 20) >> heap->regionShift;
        uint64_t perWorker = bwRegions > 8ULL ? bwRegions : 8ULL;
        return p * perWorker;
    }
    default:
        return UINT64_MAX;
    }
}

static uint64_t helix_minBytesForSkewCheck(const HelixHeap *heap,
                                           HelixWorkerTask task, int workers) {
    uint64_t p = (uint64_t)workers;
    switch (task) {
    case HELIX_TASK_YOUNG_EVAC: {
        size_t halfReg = heap->regionSize >> 1;
        uint64_t perWorker =
            halfReg > (256U * 1024U) ? (uint64_t)halfReg : (256ULL * 1024ULL);
        return p * perWorker;
    }
    case HELIX_TASK_OLD_MARK:
    case HELIX_TASK_FULL_MARK: {
        uint64_t perWorker = 32ULL * (uint64_t)HELIX_SPAN_SIZE;
        if (atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                 memory_order_relaxed) > 0ULL) {
            uint64_t medFloor = 8ULL * (uint64_t)heap->regionSize;
            if (medFloor > perWorker) {
                perWorker = medFloor;
            }
        }
        return p * perWorker;
    }
    case HELIX_TASK_OLD_EVAC_GROUP: {
        uint64_t perWorker = 8ULL * (uint64_t)HELIX_OLD_EVAC_CHUNK_SIZE;
        if (atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                 memory_order_relaxed) > 0ULL) {
            // Indivisible `(0.5R, 2R]` objects in 4x Medium Super-Regions start
            // in one 64 KiB chunk; require >= 4 max-size medium objects per
            // worker before checking `bytesIF` so perfect chunk balance
            // (`workIF == 1.00`) never triggers a false byte-skew warning.
            uint64_t medFloor = 8ULL * (uint64_t)heap->regionSize;
            if (medFloor > perWorker) {
                perWorker = medFloor;
            }
        }
        return p * perWorker;
    }
    case HELIX_TASK_OLD_BUILD_RSET:
    case HELIX_TASK_OLD_UPDATE_REFS: {
        uint64_t perWorker =
            16ULL * (uint64_t)HELIX_CARD_FINE_BATCH * (uint64_t)HELIX_CARD_SIZE;
        if (atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                 memory_order_relaxed) > 0ULL) {
            uint64_t medFloor = 8ULL * (uint64_t)heap->regionSize;
            if (medFloor > perWorker) {
                perWorker = medFloor;
            }
        }
        return p * perWorker;
    }
    case HELIX_TASK_OLD_MERGE_CARDS:
        return p * 16384ULL * (uint64_t)HELIX_CARD_SIZE;
    case HELIX_TASK_RECLAIM_REGIONS: {
        // Metadata-only zeroing touches ~1.2%..5.7% of heap span (384 KiB..1.7
        // MiB per 32 MiB region); require >= 1 GiB heap span per worker
        // alongside the 8-region floor (matching `OLD_PRECLEAR_METADATA`) so
        // sub-ms cold-wakeup jitter under CPU contention never false-alarms.
        uint64_t regFloor = p * 8ULL * (uint64_t)heap->regionSize;
        uint64_t bwFloor = p * (1024ULL << 20);
        return regFloor > bwFloor ? regFloor : bwFloor;
    }
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES:
    case HELIX_TASK_OLD_PRECLEAR_METADATA: {
        // Metadata-only sweeps touch only 1.56% (`OLD_ACCOUNT_LEAF_BYTES`) to
        // 4.71% (`OLD_PRECLEAR_METADATA`) of heap span; require >= 512 MiB
        // heap span per worker (>= 8..24 MiB real DRAM traffic per worker)
        // before emitting a skew alarm so cold-condvar wakeup noise on sub-1ms
        // sweeps under CPU oversubscription never false-alarms.
        uint64_t regFloor = p * 8ULL * (uint64_t)heap->regionSize;
        uint64_t bwFloor = p * (512ULL << 20);
        return regFloor > bwFloor ? regFloor : bwFloor;
    }
    default:
        return UINT64_MAX;
    }
}

static uint32_t helix_computeImbalancePermille(int workers, uint64_t maxVal,
                                               uint64_t totalVal,
                                               uint64_t minTotal) {
    if (workers < 2 || totalVal == 0ULL || totalVal < minTotal) {
        return 1000U;
    }
#if defined(__SIZEOF_INT128__)
    __uint128_t num = (__uint128_t)(uint64_t)workers * (__uint128_t)maxVal *
                      (__uint128_t)1000U;
    __uint128_t scaled = num / (__uint128_t)totalVal;
    return scaled > (__uint128_t)UINT32_MAX ? UINT32_MAX : (uint32_t)scaled;
#else
    // MSVC x64 fallback (GCC/Clang on 64-bit targets use __uint128_t above).
    double scaled =
        ((double)workers * (double)maxVal * 1000.0) / (double)totalVal;
    return scaled > (double)UINT32_MAX ? UINT32_MAX : (uint32_t)scaled;
#endif
}

static void helix_aggregateTaskSkewReport(HelixHeap *heap, HelixWorkerTask task,
                                          int workers, int bgWorkers,
                                          int coordId, bool midTaskChasingBoost,
                                          HelixTaskSkewWarn *outWarn) {
    if (outWarn != NULL) {
        outWarn->pending = false;
        outWarn->midTaskChasingBoost = midTaskChasingBoost;
    }
    if ((int)task <= (int)HELIX_TASK_NONE ||
        (int)task >= (int)HELIX_TASK_COUNT) {
        return;
    }
    uint64_t totalWork = 0ULL;
    uint64_t maxWork = 0ULL;
    uint64_t totalBytes = 0ULL;
    uint64_t maxBytes = 0ULL;
    uint64_t totalStalls = 0ULL;

    for (int w = 0; w < bgWorkers; w++) {
        uint64_t wu = heap->workerMetrics[w].workUnits;
        uint64_t bp = heap->workerMetrics[w].bytesProcessed;
        uint64_t sp = heap->workerMetrics[w].stallSpins;
        totalWork += wu;
        if (wu > maxWork)
            maxWork = wu;
        totalBytes += bp;
        if (bp > maxBytes)
            maxBytes = bp;
        totalStalls += sp;
    }
    if (coordId >= 0 && coordId <= HELIX_MAX_GC_THREADS) {
        uint64_t wu = heap->workerMetrics[coordId].workUnits;
        uint64_t bp = heap->workerMetrics[coordId].bytesProcessed;
        uint64_t sp = heap->workerMetrics[coordId].stallSpins;
        totalWork += wu;
        if (wu > maxWork)
            maxWork = wu;
        totalBytes += bp;
        if (bp > maxBytes)
            maxBytes = bp;
        totalStalls += sp;
    }

    HelixTaskSkewReport *rep = &heap->taskSkewReports[task];
    bool wasPreempted =
        atomic_load_explicit(&heap->taskSlicePreempted, memory_order_acquire);
    // Preserve the primary phase report when a resumed Phase-4 tail slice,
    // mid-slice preemption yield, or empty drain performs truncated/zero work.
    if ((wasPreempted || (totalWork == 0ULL && totalBytes == 0ULL)) &&
        atomic_load_explicit(&rep->lastWorkTotal, memory_order_relaxed) >
            0ULL) {
        return;
    }

    uint64_t minBytes = helix_minBytesForSkewCheck(heap, task, workers);
    uint32_t workIF = helix_computeImbalancePermille(
        workers, maxWork, totalWork,
        helix_minWorkForSkewCheck(heap, task, workers));
    uint32_t bytesIF =
        helix_computeImbalancePermille(workers, maxBytes, totalBytes, minBytes);

    atomic_store_explicit(&rep->lastWorkTotal, totalWork, memory_order_release);
    atomic_store_explicit(&rep->lastBytesTotal, totalBytes,
                          memory_order_release);
    atomic_store_explicit(&rep->lastStallSpins, totalStalls,
                          memory_order_release);
    atomic_store_explicit(&rep->lastWorkerCount, (uint32_t)workers,
                          memory_order_release);
    atomic_store_explicit(&rep->lastBytesImbalancePermille, bytesIF,
                          memory_order_release);
    atomic_store_explicit(&rep->lastWorkImbalancePermille, workIF,
                          memory_order_release);

    // For mark (`OLD_MARK` / `FULL_MARK`), group-evac (`OLD_EVAC_GROUP`), and
    // card-sweep (`OLD_BUILD_RSET` / `OLD_UPDATE_REFS`) tasks, require
    // `totalBytes >= minBytes` before firing on `workIF` so a tiny root chunk
    // or sparse mostly-empty chunk sweep (where `bytesIF == 1.00`) never emits
    // a spurious skew alarm.
    // Similarly, for `STW_SCAN_ROOTS` / `STW_TRACE_VT_STACKS`, O(1) zero-byte
    // dormant-VT skipping finishes 500+ entries in ~1-8 us before OS helper
    // wakeup; only warn on `workIF` when substantial root/stack bytes
    // (>= 64 KiB/worker) were actually scanned.
    bool warnWorkIF =
        (workIF > 2500U && task != HELIX_TASK_YOUNG_EVAC &&
         ((task != HELIX_TASK_OLD_MARK && task != HELIX_TASK_FULL_MARK &&
           task != HELIX_TASK_OLD_EVAC_GROUP &&
           task != HELIX_TASK_OLD_BUILD_RSET &&
           task != HELIX_TASK_OLD_UPDATE_REFS &&
           task != HELIX_TASK_OLD_PRECLEAR_METADATA &&
           task != HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES) ||
          totalBytes >= minBytes) &&
         ((task != HELIX_TASK_STW_SCAN_ROOTS &&
           task != HELIX_TASK_STW_TRACE_VT_STACKS &&
           task != HELIX_TASK_STW_PRUNE_SPECIALS &&
           task != HELIX_TASK_STW_FINAL_MARK_REGIONS &&
           task != HELIX_TASK_STW_YOUNG_DRAIN &&
           task != HELIX_TASK_STW_OLD_DRAIN_LVB) ||
          totalBytes >= ((uint64_t)workers * 64ULL * 1024ULL)));
    // Suppress asymmetric P-vs-E work-ratio warnings strictly during
    // heterogeneous multi-cluster chasing bursts (`workers > perfCoreCount`),
    // where faster P-cores stealing 2-3x more work than E-cores is optimal.
    int livePerf = HelixHeap_LivePerfCoreCount(heap);
    bool heteroBurst =
        (heap->powerMode == HELIX_POWER_MODE_ECO) || (workers > livePerf);
    if (UNLIKELY(!wasPreempted && !midTaskChasingBoost && !heteroBurst &&
                 (bytesIF > 2500U || warnWorkIF))) {
        if (outWarn != NULL) {
            outWarn->pending = true;
            outWarn->task = task;
            outWarn->workIF = workIF;
            outWarn->bytesIF = bytesIF;
            outWarn->workers = workers;
            outWarn->totalWork = totalWork;
            outWarn->totalBytes = totalBytes;
            outWarn->totalStalls = totalStalls;
        }
    }
}

HELIX_INTERNAL void helix_emitTaskSkewWarnSafe(const HelixTaskSkewWarn *warn) {
    if (LIKELY(warn == NULL || !warn->pending ||
               GC_Log_GetLevel() > GC_LOG_LEVEL_WARN)) {
        return;
    }
    MutatorThread *self = currentMutatorThread;
    bool wasManaged =
        (self != NULL && currentThreadInfo.isInitialized &&
         atomic_load_explicit(&self->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed);
    if (wasManaged) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
    GC_LOG_WARN(
        "Helix GC: %s parallel skew detected (workIF=%.2f, bytesIF=%.2f, "
        "workers=%d, work=%llu, bytes=%llu, stalls=%llu)",
        helix_taskName(warn->task), (double)warn->workIF / 1000.0,
        (double)warn->bytesIF / 1000.0, warn->workers,
        (unsigned long long)warn->totalWork,
        (unsigned long long)warn->totalBytes,
        (unsigned long long)warn->totalStalls);
    if (wasManaged) {
        HelixMutatorThread_Admit(self);
    }
}

HELIX_INTERNAL void helix_dispatchTaskLocked(HelixHeap *heap,
                                             HelixWorkerTask task,
                                             size_t workUnits,
                                             bool useChasingThreads,
                                             HelixTaskSkewWarn *outWarn) {
    if (outWarn != NULL) {
        outWarn->pending = false;
        outWarn->midTaskChasingBoost = false;
    }
    atomic_store_explicit(&heap->taskSlicePreempted, false,
                          memory_order_release);
    ensureThreadCountsResolved(heap);
    bool isEcoMode = (heap->powerMode == HELIX_POWER_MODE_ECO);
    bool hasFrameLoop = atomic_load_explicit(&heap->frameLoopActiveUntilNs,
                                             memory_order_relaxed) != 0ULL;
    uint64_t dispatchNowNs =
        (isEcoMode || hasFrameLoop) ? Time_current_nanos() : 0ULL;
    bool ecoInteractive =
        isEcoMode && HelixHeap_IsEcoInteractiveBoostActive(heap, dispatchNowNs);
    bool genuineChasing =
        useChasingThreads ||
        atomic_load_explicit(&heap->chasingMode, memory_order_acquire);
    int liveNormal = HelixHeap_LiveNormalGcThreads(heap);
    int liveChasing = HelixHeap_LiveChasingGcThreads(heap);
    int livePerf = HelixHeap_LivePerfCoreCount(heap);
    int desired = (genuineChasing || ecoInteractive) ? liveChasing : liveNormal;
#ifdef SCALANATIVE_GC_CONFIG_THREADS
    int compileThreads = SCALANATIVE_GC_CONFIG_THREADS;
    bool hasExplicitOverride =
        ((SCALANATIVE_GC_CONFIG_THREADS) > 0) || (heap->envGcThreads > 0);
#else
    int compileThreads = 0;
    bool hasExplicitOverride = (heap->envGcThreads > 0);
#endif
    // Law 0 (Live Dynamic CPU-Capacity Attenuation): if container CPU quota
    // shrinks in-place (e.g. Kubernetes vertical pod resize) or severe
    // oversubscription reduces `effectiveCpuMilli`, bound automatic worker
    // dispatch dynamically without tearing down spawned threads. Quiet
    // personal machines observe `effectiveCpuMilli == quotaCpuMilli` (no-op).
    if (!hasExplicitOverride &&
        atomic_load_explicit(&heap->memCtrl.quotaCpuMilli,
                             memory_order_relaxed) >= HELIX_CPU_MILLI_MIN) {
        int dynNormal = liveNormal;
        int dynChasing = liveChasing;
        uint32_t effCpuMilli =
            HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
        HelixPlatform_ComputeThreadBudgetForCpuMilli(
            heap->platform, effCpuMilli, livePerf, isEcoMode,
            heap->envGcThreads, compileThreads, &dynNormal, &dynChasing);
        int dynDesired =
            (genuineChasing || ecoInteractive) ? dynChasing : dynNormal;
        if (dynDesired < desired) {
            desired = dynDesired;
        }
    }
    bool frameActive =
        hasFrameLoop && HelixFramePacing_IsActive(heap, dispatchNowNs);
    desired = HelixFramePacing_ApplyRenderCoreReservation(
        desired, livePerf, frameActive, genuineChasing, hasExplicitOverride);
    int maxUseful = maxUsefulThreadsForTask(heap, task, workUnits);
    if (desired > maxUseful)
        desired = maxUseful;

    if (desired <= 1) {
        heap->lastTaskWorkerCount = 1;
        atomic_store_explicit(&heap->taskHasHelpers, false,
                              memory_order_release);
        memset(&heap->workerMetrics[HELIX_WORKER_ID_COORDINATOR], 0,
               sizeof(HelixWorkerMetrics));
        uint64_t wallT0 = Time_current_nanos();
        uint64_t cpuT0 = HelixMemoryControl_ThreadCpuTimeNs();
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR,
                                         task);
        uint64_t cpuT1 = HelixMemoryControl_ThreadCpuTimeNs();
        uint64_t wallT1 = Time_current_nanos();
        uint64_t cpuDelta = cpuT1 > cpuT0 ? (cpuT1 - cpuT0) : 0ULL;
        if (cpuDelta > 0ULL) {
            HelixMemoryControl_AddGcCpuTimeNs(&heap->memCtrl, cpuDelta);
        }
        if (wallT1 > wallT0) {
            HelixMemoryControl_ObservePhaseEfficiency(heap, wallT1 - wallT0,
                                                      cpuDelta, 1);
        }
        helix_aggregateTaskSkewReport(
            heap, task, 1, 0, HELIX_WORKER_ID_COORDINATOR, false, outWarn);
        return;
    }

    ensureBgWorkers(heap, desired - 1);
    int availHelpers =
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire);
    int bgWorkers = desired - 1;
    if (bgWorkers > availHelpers)
        bgWorkers = availHelpers;

    if (bgWorkers <= 0) {
        heap->lastTaskWorkerCount = 1;
        atomic_store_explicit(&heap->taskHasHelpers, false,
                              memory_order_release);
        memset(&heap->workerMetrics[HELIX_WORKER_ID_COORDINATOR], 0,
               sizeof(HelixWorkerMetrics));
        uint64_t wallT0 = Time_current_nanos();
        uint64_t cpuT0 = HelixMemoryControl_ThreadCpuTimeNs();
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR,
                                         task);
        uint64_t cpuT1 = HelixMemoryControl_ThreadCpuTimeNs();
        uint64_t wallT1 = Time_current_nanos();
        uint64_t cpuDelta = cpuT1 > cpuT0 ? (cpuT1 - cpuT0) : 0ULL;
        if (cpuDelta > 0ULL) {
            HelixMemoryControl_AddGcCpuTimeNs(&heap->memCtrl, cpuDelta);
        }
        if (wallT1 > wallT0) {
            HelixMemoryControl_ObservePhaseEfficiency(heap, wallT1 - wallT0,
                                                      cpuDelta, 1);
        }
        helix_aggregateTaskSkewReport(
            heap, task, 1, 0, HELIX_WORKER_ID_COORDINATOR, false, outWarn);
        return;
    }

    int maxBgForTask = maxUseful > 1 ? (maxUseful - 1) : 0;
    if (maxBgForTask > HELIX_MAX_GC_THREADS - 1) {
        maxBgForTask = HELIX_MAX_GC_THREADS - 1;
    }

    // Clear all worker metric slots BEFORE arming `activeTask` so any helper
    // spawned/woken mid-task by `HelixHeap_EnterChasingMode` writes into a
    // clean, cache-line-isolated slot disjoint from
    // HELIX_WORKER_ID_COORDINATOR.
    memset(heap->workerMetrics, 0, sizeof(heap->workerMetrics));
    atomic_store_explicit(&heap->taskHasHelpers, true, memory_order_release);

    helix_mutex_lock(&heap->workerLock);
    heap->activeTask = (int)task;
    heap->targetWorkersForTask = bgWorkers;
    heap->maxTargetWorkersForTask = maxBgForTask;
    heap->runningWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    atomic_store_explicit(&heap->runningWorkersHint, 0, memory_order_relaxed);
    heap->taskEpoch++;
    atomic_store_explicit(&heap->workerSignalEpoch, heap->taskEpoch,
                          memory_order_release);
    helix_cond_broadcast(&heap->workerWakeCond);
    helix_mutex_unlock(&heap->workerLock);

    // Calling thread uses dedicated slot HELIX_WORKER_ID_COORDINATOR (64),
    // never colliding with helper worker IDs 0..HELIX_MAX_GC_THREADS-1.
    uint64_t coordCpuT0 = HelixMemoryControl_ThreadCpuTimeNs();
    HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR, task);
    uint64_t coordCpuT1 = HelixMemoryControl_ThreadCpuTimeNs();
    if (coordCpuT1 > coordCpuT0) {
        HelixMemoryControl_AddGcCpuTimeNs(&heap->memCtrl,
                                          coordCpuT1 - coordCpuT0);
    }

    // Wait for all dispatched (and chasing-boosted) workers to finish.
    // Scan `0..scanBgWorkers-1` to capture every slot a chasing-boosted helper
    // could have written, while passing exact `actualWorkers` (helpers that
    // actually executed + coordinator) as `P` so late chasing wakeups that
    // saw HELIX_TASK_NONE never inflate IF or lastTaskWorkerCount.
    helix_mutex_lock(&heap->workerLock);
    while (heap->runningWorkersForTask > 0) {
        helix_cond_wait(&heap->workerDoneCond, &heap->workerLock);
    }
    int scanBgWorkers = heap->targetWorkersForTask;
    int actualWorkers = heap->completedWorkersForTask + 1;
    bool midTaskChasingBoost = (scanBgWorkers > bgWorkers);
    heap->activeTask = HELIX_TASK_NONE;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    helix_mutex_unlock(&heap->workerLock);

    heap->lastTaskWorkerCount = actualWorkers;
    helix_aggregateTaskSkewReport(heap, task, actualWorkers, scanBgWorkers,
                                  HELIX_WORKER_ID_COORDINATOR,
                                  midTaskChasingBoost, outWarn);
}

void HelixHeap_RunStwParallelTask(HelixHeap *heap, HelixWorkerTask task,
                                  size_t workUnits, bool useChasingThreads) {
    // STW safety invariant: NEVER call `ensureBgWorkers` (pthread_create),
    // `resolveThreadCountsLocked` (sysconf), or blocking `mutex_lock` on
    // `taskDispatchLock` inside STW. Wake ONLY already-spawned helper workers
    // when `taskDispatchLock` is immediately uncontended.
    if (!mutex_tryLock(&heap->taskDispatchLock)) {
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_FALLBACK, task);
        atomic_store_explicit(&heap->lastStwRootWorkers, 1U,
                              memory_order_release);
        return;
    }

    HelixTaskSkewWarn skewWarn = {0};
    atomic_store_explicit(&heap->taskSlicePreempted, false,
                          memory_order_release);
    int availHelpers =
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire);
    int bgWorkers = 0;
    if (availHelpers > 0 && workUnits > 1U) {
        int desired = availHelpers + 1;
        if (atomic_load_explicit(&heap->threadCountsResolved,
                                 memory_order_acquire)) {
            // Law 7 (STW Helper Wakeup Gating): derive parallel STW helper
            // eligibility from continuous `effectiveCpuMilli` (never a
            // hardcoded core constant) so fractional/single-core and heavily
            // oversubscribed containers never block STW in `cond_wait` on a
            // preempted helper.
            bool heavyStwWork = ((task == HELIX_TASK_STW_SCAN_ROOTS ||
                                  task == HELIX_TASK_STW_TRACE_VT_STACKS ||
                                  task == HELIX_TASK_STW_FINAL_MARK ||
                                  task == HELIX_TASK_STW_RESCUE_PINNED ||
                                  task == HELIX_TASK_STW_SCRUB_PINNED ||
                                  task == HELIX_TASK_STW_PRUNE_SPECIALS ||
                                  task == HELIX_TASK_STW_FINAL_MARK_REGIONS ||
                                  task == HELIX_TASK_STW_YOUNG_DRAIN ||
                                  task == HELIX_TASK_STW_OLD_DRAIN_LVB ||
                                  task == HELIX_TASK_STW_PRUNE_PINNED_F2A) &&
                                 workUnits >= 4U);
            uint32_t effCpuMilli =
                HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
            int liveNormal = HelixHeap_LiveNormalGcThreads(heap);
            int liveChasing = HelixHeap_LiveChasingGcThreads(heap);
            bool allowStwParallel = HelixPolicy_ShouldRunStwParallelHelpers(
                effCpuMilli, liveNormal, heap->envGcThreads, heavyStwWork);
            if (!allowStwParallel) {
                desired = 1;
            } else {
                desired = (useChasingThreads ||
                           atomic_load_explicit(&heap->chasingMode,
                                                memory_order_acquire))
                              ? liveChasing
                              : liveNormal;
            }
        }
        int maxUseful = maxUsefulThreadsForTask(heap, task, workUnits);
        if (desired > maxUseful) {
            desired = maxUseful;
        }
        bgWorkers = desired - 1;
        if (bgWorkers > availHelpers) {
            bgWorkers = availHelpers;
        }
    }
    if (bgWorkers <= 0) {
        atomic_store_explicit(&heap->taskHasHelpers, false,
                              memory_order_release);
        memset(&heap->workerMetrics[HELIX_WORKER_ID_COORDINATOR], 0,
               sizeof(HelixWorkerMetrics));
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR,
                                         task);
        helix_aggregateTaskSkewReport(
            heap, task, 1, 0, HELIX_WORKER_ID_COORDINATOR, false, &skewWarn);
        atomic_store_explicit(&heap->lastStwRootWorkers, 1U,
                              memory_order_release);
        mutex_unlock(&heap->taskDispatchLock);
        helix_emitTaskSkewWarnSafe(&skewWarn);
        return;
    }

    // Clear workerMetrics before waking helpers (taskDispatchLock is held, so
    // no other parallel phase can write workerMetrics concurrently).
    memset(heap->workerMetrics, 0, sizeof(heap->workerMetrics));
    atomic_store_explicit(&heap->taskHasHelpers, true, memory_order_release);

    helix_mutex_lock(&heap->workerLock);
    heap->activeTask = (int)task;
    heap->targetWorkersForTask = bgWorkers;
    heap->maxTargetWorkersForTask = bgWorkers;
    heap->runningWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    atomic_store_explicit(&heap->runningWorkersHint, 0, memory_order_relaxed);
    heap->taskEpoch++;
    atomic_store_explicit(&heap->workerSignalEpoch, heap->taskEpoch,
                          memory_order_release);
    helix_cond_broadcast(&heap->workerWakeCond);
    helix_mutex_unlock(&heap->workerLock);

    HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR, task);

    bool diagJoin = UNLIKELY(HelixSynchronizer_DiagSlowStwNs() > 0ULL);
    uint64_t diagJoinStartNs = 0ULL;
    // Bounded spin-join outside workerLock so sub-30us STW helper completions
    // join immediately without kernel condvar wakeup latency.
    // Law 1: Strictly 0 ns spin when `effectiveCpuMilli <= 1000`.
    if (atomic_load_explicit(&heap->runningWorkersHint, memory_order_acquire) >
        0) {
        uint64_t joinStartNs = Time_current_nanos();
        if (diagJoin) {
            diagJoinStartNs = joinStartNs;
        }
        bool ecoMode = (heap->powerMode == HELIX_POWER_MODE_ECO);
        bool ecoBoost =
            ecoMode && HelixHeap_IsEcoInteractiveBoostActive(heap, joinStartNs);
        uint32_t joinEffCpuMilli =
            HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl);
        uint64_t joinSpinNs = HelixPlatform_StwJoinSpinNsForCpuMilli(
            heap->platform, ecoMode, ecoBoost, joinEffCpuMilli);
        for (uint32_t iter = 0U;
             joinSpinNs > 0ULL && iter < HELIX_STW_JOIN_SPIN_MAX_ITERS;
             iter++) {
            if (atomic_load_explicit(&heap->runningWorkersHint,
                                     memory_order_acquire) == 0) {
                break;
            }
            if ((iter & 63U) == 63U) {
                uint64_t nowJoinNs = Time_current_nanos();
                if (ecoMode && !ecoBoost &&
                    HelixHeap_IsEcoInteractiveBoostActive(heap, nowJoinNs)) {
                    ecoBoost = true;
                    joinSpinNs = HelixPlatform_StwJoinSpinNsForCpuMilli(
                        heap->platform, ecoMode, true, joinEffCpuMilli);
                }
                if ((nowJoinNs - joinStartNs) >= joinSpinNs) {
                    break;
                }
            }
            Helix_CpuPause();
        }
    }

    helix_mutex_lock(&heap->workerLock);
    if (UNLIKELY(diagJoin && diagJoinStartNs == 0ULL &&
                 heap->runningWorkersForTask > 0)) {
        diagJoinStartNs = Time_current_nanos();
    }
    while (heap->runningWorkersForTask > 0) {
        helix_cond_wait(&heap->workerDoneCond, &heap->workerLock);
    }
    uint64_t diagJoinEndNs = UNLIKELY(diagJoin && diagJoinStartNs > 0ULL)
                                 ? Time_current_nanos()
                                 : 0ULL;
    int actualWorkers = heap->completedWorkersForTask + 1;
    heap->activeTask = HELIX_TASK_NONE;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    helix_mutex_unlock(&heap->workerLock);
    if (UNLIKELY(diagJoinEndNs > diagJoinStartNs)) {
        atomic_fetch_add_explicit(&heap->lastStwJoinWaitNs,
                                  diagJoinEndNs - diagJoinStartNs,
                                  memory_order_relaxed);
    }

    helix_aggregateTaskSkewReport(heap, task, actualWorkers, bgWorkers,
                                  HELIX_WORKER_ID_COORDINATOR, false,
                                  &skewWarn);
    atomic_store_explicit(&heap->lastStwRootWorkers, (uint32_t)actualWorkers,
                          memory_order_release);
    mutex_unlock(&heap->taskDispatchLock);
    helix_emitTaskSkewWarnSafe(&skewWarn);
}

void HelixHeap_RunParallelTask(HelixHeap *heap, HelixWorkerTask task,
                               size_t workUnits, bool useChasingThreads) {
    HelixTaskSkewWarn skewWarn = {0};
    mutex_lock(&heap->taskDispatchLock);
    atomic_store_explicit(&heap->taskCursor, 0, memory_order_release);
    if (task == HELIX_TASK_OLD_MARK || task == HELIX_TASK_FULL_MARK) {
        atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                              memory_order_release);
        HelixChunkDequePool_ResetMetadata(heap->oldMarkDeque);
        HelixSpanRingPool_ResetDomains(heap->oldSpanRing);
    }
    if (task == HELIX_TASK_OLD_BUILD_RSET ||
        task == HELIX_TASK_OLD_MERGE_CARDS) {
        HelixFjPool_Reset(&heap->fjPool);
    }
    heap->taskLimit = workUnits;
    helix_dispatchTaskLocked(heap, task, workUnits, useChasingThreads,
                             &skewWarn);
    mutex_unlock(&heap->taskDispatchLock);
    helix_emitTaskSkewWarnSafe(&skewWarn);
}

void HelixHeap_RunParallelTaskResumable(HelixHeap *heap, HelixWorkerTask task,
                                        size_t workUnits, size_t remainingUnits,
                                        bool useChasingThreads) {
    HelixTaskSkewWarn skewWarn = {0};
    mutex_lock(&heap->taskDispatchLock);
    heap->taskLimit = workUnits;
    helix_dispatchTaskLocked(heap, task, remainingUnits, useChasingThreads,
                             &skewWarn);
    mutex_unlock(&heap->taskDispatchLock);
    helix_emitTaskSkewWarnSafe(&skewWarn);
}

static bool tryLockDispatchForYoung(HelixHeap *heap) {
    if (mutex_tryLock(&heap->taskDispatchLock)) {
        return true;
    }
    if (atomic_load_explicit(&heap->oldMarkPauseRequested,
                             memory_order_acquire) ||
        !atomic_load_explicit(&heap->oldMarkPreemptible,
                              memory_order_acquire)) {
        return false;
    }
    // Phase 1 OldMark owns taskDispatchLock and is preemptible: signal
    // preemption and wait up to 2 ms (typically < 30 us) so Young GC runs
    // full-core parallel instead of falling back to a single thread.
    atomic_store_explicit(&heap->oldMarkPreemptRequested, true,
                          memory_order_release);
    uint64_t deadlineNs = Time_current_nanos() + 2000000ULL;
    for (uint32_t spin = 0U;; spin++) {
        if (mutex_tryLock(&heap->taskDispatchLock)) {
            return true;
        }
        if (atomic_load_explicit(&heap->oldMarkPauseRequested,
                                 memory_order_acquire) ||
            !atomic_load_explicit(&heap->oldMarkPreemptible,
                                  memory_order_acquire)) {
            return mutex_tryLock(&heap->taskDispatchLock);
        }
        if ((spin & 31U) == 31U) {
            if ((uint64_t)Time_current_nanos() >= deadlineNs) {
                return false;
            }
            // Safepoint-friendly wait outside all locks so a Managed mutator
            // never inflates TTSP while waiting for a concurrent STW handshake.
            HelixMutator_SafeYieldBackoff(currentMutatorThread != NULL);
        } else {
            Helix_CpuPause();
        }
    }
}

void HelixHeap_RunYoungEvacTaskEx(HelixHeap *heap, size_t snapshotCards,
                                  uint32_t csetCount, uint32_t pinnedYoungCount,
                                  bool resumeCursors, size_t preScannedCards) {
    heap->youngCardLimit = snapshotCards;
    heap->youngEvacWorkUnits = csetCount + pinnedYoungCount;
    if (!resumeCursors) {
        atomic_store_explicit(&heap->youngPinnedRootCursor, 0U,
                              memory_order_release);
        atomic_store_explicit(&heap->youngCardCursor, 0, memory_order_release);
    }
    if (tryLockDispatchForYoung(heap)) {
        HelixTaskSkewWarn skewWarn = {0};
        atomic_store_explicit(&heap->youngEvacWorkingWorkers, 0,
                              memory_order_release);
        HelixFjPool_Reset(&heap->fjPool);
        HelixChunkDequePool_ResetMetadata(heap->youngWorkDeque);
        for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
            atomic_store_explicit(&heap->youngWorkerCardsScanned[w], 0U,
                                  memory_order_relaxed);
        }
        helix_dispatchTaskLocked(heap, HELIX_TASK_YOUNG_EVAC, snapshotCards,
                                 false, &skewWarn);
        int workers = heap->lastTaskWorkerCount;
        size_t totalDirty = 0U;
        size_t maxDirty = 0U;
        for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
            size_t scanned = atomic_load_explicit(
                &heap->youngWorkerCardsScanned[w], memory_order_acquire);
            totalDirty += scanned;
            if (scanned > maxDirty) {
                maxDirty = scanned;
            }
        }
        atomic_store_explicit(&heap->lastYoungCardTotalScanned, totalDirty,
                              memory_order_release);
        atomic_store_explicit(&heap->lastYoungCycleCardsScanned,
                              totalDirty + preScannedCards,
                              memory_order_release);
        uint32_t imbalancePermille = 1000U;
        if (workers >= 2 &&
            totalDirty >= (size_t)workers * 4U * HELIX_CARD_FINE_BATCH) {
            uint64_t scaled =
                ((uint64_t)workers * (uint64_t)maxDirty * 1000ULL) /
                (uint64_t)totalDirty;
            imbalancePermille =
                scaled > UINT32_MAX ? UINT32_MAX : (uint32_t)scaled;
        }
        atomic_store_explicit(&heap->lastYoungCardImbalancePermille,
                              imbalancePermille, memory_order_release);
        mutex_unlock(&heap->taskDispatchLock);
        helix_emitTaskSkewWarnSafe(&skewWarn);
        int livePerfY = HelixHeap_LivePerfCoreCount(heap);
        bool heteroYoungBurst =
            (heap->powerMode == HELIX_POWER_MODE_ECO) || (workers > livePerfY);
        if (UNLIKELY(!skewWarn.midTaskChasingBoost && !heteroYoungBurst &&
                     totalDirty >=
                         (size_t)workers * 32U * HELIX_CARD_FINE_BATCH &&
                     imbalancePermille > 2500U &&
                     GC_Log_GetLevel() <= GC_LOG_LEVEL_WARN)) {
            MutatorThread *self = currentMutatorThread;
            bool wasManaged =
                (self != NULL && currentThreadInfo.isInitialized &&
                 atomic_load_explicit(&self->state, memory_order_relaxed) ==
                     GC_MutatorThreadState_Managed);
            if (wasManaged) {
                HelixMutatorThread_PreFlushBeforeUnmanaged(self);
                HelixMutatorThread_SwitchState(self,
                                               GC_MutatorThreadState_Unmanaged);
            }
            GC_LOG_WARN(
                "Helix GC: Young card-scan work skew detected "
                "(IF=%.2f, workers=%d, maxWorkerCards=%zu, totalCards=%zu)",
                (double)imbalancePermille / 1000.0, workers, maxDirty,
                totalDirty);
            if (wasManaged) {
                HelixMutatorThread_Admit(self);
            }
        }
    } else {
        // Old GC Phase 1/3 currently holds the background worker pool; run
        // Young evacuation directly on the calling thread without touching
        // shared `workerMetrics[]`.
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_FALLBACK,
                                         HELIX_TASK_YOUNG_EVAC);
        if (preScannedCards > 0U) {
            atomic_fetch_add_explicit(&heap->lastYoungCycleCardsScanned,
                                      preScannedCards, memory_order_release);
        }
    }
}

void HelixHeap_RunYoungEvacTask(HelixHeap *heap, size_t snapshotCards,
                                uint32_t csetCount, uint32_t pinnedYoungCount) {
    HelixHeap_RunYoungEvacTaskEx(heap, snapshotCards, csetCount,
                                 pinnedYoungCount, false, 0U);
}

void HelixHeap_RunYoungWeakProcTask(HelixHeap *heap) {
    if (mutex_tryLock(&heap->taskDispatchLock)) {
        HelixTaskSkewWarn skewWarn = {0};
        helix_dispatchTaskLocked(heap, HELIX_TASK_YOUNG_WEAK_PROC, 1, false,
                                 &skewWarn);
        mutex_unlock(&heap->taskDispatchLock);
        helix_emitTaskSkewWarnSafe(&skewWarn);
    } else {
        // Old GC Phase 3 currently holds the background worker pool; drain
        // Young weak references directly on the calling thread without
        // touching shared `workerMetrics[]`.
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_FALLBACK,
                                         HELIX_TASK_YOUNG_WEAK_PROC);
    }
}

#endif // defined(SCALANATIVE_GC_HELIX)

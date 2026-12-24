#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixCollector.h"
#include "HelixHeap.h"
#include "HelixMutator.h"
#include "HelixSynchronizer.h"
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
#ifdef __linux__
#include <sched.h>
#endif
#ifdef __APPLE__
#include <pthread/qos.h>
#endif

#ifdef __linux__
static cpu_set_t helixStartupAffinity;
static bool helixHasStartupAffinity = false;

HELIX_INTERNAL void helix_saveStartupAffinity(void) {
    helixHasStartupAffinity =
        (sched_getaffinity(0, sizeof(cpu_set_t), &helixStartupAffinity) == 0);
}
#endif

static int getProcessorCount(void) {
#ifdef _WIN32
    SYSTEM_INFO sysinfo;
    GetSystemInfo(&sysinfo);
    int n = (int)sysinfo.dwNumberOfProcessors;
#else
    long nLong = sysconf(_SC_NPROCESSORS_ONLN);
    int n = (nLong > 0) ? (int)nLong : 1;
#ifdef __linux__
    if (helixHasStartupAffinity) {
        int aff = CPU_COUNT(&helixStartupAffinity);
        if (aff > 0 && aff < n) {
            n = aff;
        }
    }
#endif
#endif
    if (n < 1)
        n = 1;
    if (n > HELIX_MAX_GC_THREADS)
        n = HELIX_MAX_GC_THREADS;
    return n;
}

// =============================================================================
// Lazy Worker Thread Pool & Background Coordinator Thread (PR #5792)
// =============================================================================
static void setupInternalGCThread(void) {
    HelixMutator_MarkInternalGCThread();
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
    // Hint XNU to schedule STW & parallel GC worker threads onto Performance
    // cores (P-cores) on Apple Silicon instead of Efficiency cores, avoiding
    // asymmetric multi-core straggler skew during STW root stealing & evac.
    (void)pthread_set_qos_class_self_np(QOS_CLASS_USER_INITIATED, 0);
#endif
#ifdef __linux__
    // Restore process startup CPU affinity mask so lazily-spawned GC threads
    // never inherit a single-core pin from whichever mutator triggered GC #1.
    if (helixHasStartupAffinity) {
        sched_setaffinity(0, sizeof(cpu_set_t), &helixStartupAffinity);
    }
#endif
}

int HelixHeap_ComputeDefaultNormalThreads(int nprocs) {
    if (nprocs <= 2) {
        return 1;
    }
    if (nprocs <= 8) {
        return nprocs / 2;
    }
    if (nprocs <= 16) {
        return 4;
    }
    // Scale smoothly on 24-64+ core servers at ~25% of cores capped at 16
    // (matching Roofline DRAM bandwidth saturation without starving mutators;
    // chasing mode still bursts up to all `nprocs` cores on allocation stalls).
    int scaled = nprocs / 4;
    if (scaled < 4) {
        scaled = 4;
    }
    if (scaled > 16) {
        scaled = 16;
    }
    return scaled;
}

static void resolveThreadCountsLocked(HelixHeap *heap) {
    if (atomic_load_explicit(&heap->threadCountsResolved,
                             memory_order_relaxed)) {
        return;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    int nprocs = HelixMemoryControl_ResolveEffectiveProcsLocked(
        heap, getProcessorCount());
    int defaultThreads = HelixHeap_ComputeDefaultNormalThreads(nprocs);
#ifdef SCALANATIVE_GC_CONFIG_THREADS
    defaultThreads = SCALANATIVE_GC_CONFIG_THREADS;
#endif
    int chosen = heap->envGcThreads > 0 ? heap->envGcThreads : defaultThreads;
    if (chosen < 1)
        chosen = 1;
    if (chosen > nprocs)
        chosen = nprocs;
    heap->normalGcThreads = chosen;
    // Chasing mode scales the worker pool to all available CPU cores.
    heap->chasingGcThreads = nprocs >= chosen ? nprocs : chosen;
#else
    heap->normalGcThreads = 1;
    heap->chasingGcThreads = 1;
#endif
    atomic_store_explicit(&heap->threadCountsResolved, true,
                          memory_order_release);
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

// OWST/Rayon bounded spin-park window for normal GC workers between
// consecutive parallel GC phases (~50 us max, disabled on <= 2-core hosts so
// tiny containers never burn CPU spinning; falls back cleanly to 0% CPU
// `helix_cond_wait` on idle). Keep iteration caps large enough (`65536`) that
// 1-cycle ARM64 `yield` NOPs are governed by the nanosecond wall-clock caps
// rather than terminating prematurely after ~0.5 us.
#define HELIX_WORKER_SPIN_PARK_NS 50000ULL
#define HELIX_WORKER_SPIN_PARK_MAX_ITERS 65536U
#define HELIX_STW_JOIN_SPIN_NS 30000ULL
#define HELIX_STW_JOIN_SPIN_MAX_ITERS 65536U

static ThreadRoutineReturnType WINAPI helixWorkerLoop(void *rawArg) {
    HelixWorkerSlot *slot = (HelixWorkerSlot *)rawArg;
    HelixHeap *heap = slot->heap;
    int id = slot->id;
    setupInternalGCThread();

    uint64_t seenEpoch = 0;
    for (;;) {
        if (seenEpoch > 0ULL && id < heap->normalGcThreads - 1 &&
            heap->chasingGcThreads > 2) {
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
                    (Time_current_nanos() - spinStartNs) >=
                        HELIX_WORKER_SPIN_PARK_NS) {
                    break;
                }
                Helix_CpuPause();
            }
        }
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

static void ensureBgWorkers(HelixHeap *heap, int targetBgHelpers) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    ensureThreadCountsResolved(heap);
    int maxHelpers = heap->chasingGcThreads - 1;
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
                                      memory_order_relaxed))) {
        return;
    }

    mutex_lock(&heap->workerSpawnLock);
    if (!atomic_load_explicit(&heap->workersShutdown, memory_order_acquire) &&
        !atomic_load_explicit(&heap->workerSpawnFailed, memory_order_relaxed)) {
        for (int i = heap->spawnedWorkerCount; i < targetBgHelpers; i++) {
            heap->workerSlots[i].heap = heap;
            heap->workerSlots[i].id = i;
            if (!thread_create(&heap->workerThreads[i], helixWorkerLoop,
                               &heap->workerSlots[i])) {
                GC_LOG_WARN("Helix GC: continuing with %d of %d background "
                            "workers after thread_create failure",
                            i, targetBgHelpers);
                atomic_store_explicit(&heap->workerSpawnFailed, true,
                                      memory_order_relaxed);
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
    int desired =
        (useChasingThreads ||
         atomic_load_explicit(&heap->chasingMode, memory_order_acquire))
            ? heap->chasingGcThreads
            : heap->normalGcThreads;
    if (desired > 1) {
        ensureBgWorkers(heap, desired - 1);
    }
#else
    (void)heap;
    (void)useChasingThreads;
#endif
}

static bool HelixHeap_EnsureOldBgCoordinator(HelixHeap *heap);

static ThreadRoutineReturnType WINAPI helixBackgroundCoordinator(void *rawArg) {
    HelixHeap *heap = (HelixHeap *)rawArg;
    setupInternalGCThread();
    // Pre-map cardSnapshot and fan out normal worker threads off the mutator
    // path before the first collection is even requested.
    HelixHeap_EnsureYoungMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, false);
    if (atomic_load_explicit(&heap->periodicGcIntervalNs,
                             memory_order_acquire) > 0ULL) {
        HelixHeap_EnsureOldBgCoordinator(heap);
    }

    for (;;) {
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
                                         memory_order_acquire)) {
                    atomic_store_explicit(&heap->oldPhase4PreemptRequested,
                                          true, memory_order_release);
                }
                helix_cond_wait(&heap->bgDoneCond, &heap->bgLock);
            } else {
                helix_cond_wait(&heap->bgWakeCond, &heap->bgLock);
            }
        }
        if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
            helix_mutex_unlock(&heap->bgLock);
            break;
        }
        bool doYoung = false;
        if (!atomic_load_explicit(&heap->youngGcBlocked,
                                  memory_order_acquire)) {
            doYoung = atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                               memory_order_acq_rel);
        }
        bool doOldFallback = false;
        if (!heap->oldBgThreadStarted) {
            doOldFallback = atomic_exchange_explicit(&heap->bgRequestOld, false,
                                                     memory_order_acq_rel);
        }
        helix_mutex_unlock(&heap->bgLock);

        if (doYoung) {
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                HelixCollector_CollectYoung(heap, false);
            }
            uint32_t committedNow = HelixHeap_CommittedRegions(heap);
            uint32_t minKeep =
                (uint32_t)(heap->minHeapSize >> heap->regionShift);
            if (HelixHeap_HasDecayableFreeRegions(heap)) {
                if (atomic_load_explicit(&heap->oldBgInitState,
                                         memory_order_acquire) ==
                        HELIX_BG_RUNNING ||
                    (committedNow > minKeep &&
                     HelixHeap_EnsureOldBgCoordinator(heap))) {
                    helix_mutex_lock(&heap->bgLock);
                    helix_cond_signal(&heap->oldBgWakeCond);
                    helix_mutex_unlock(&heap->bgLock);
                } else if (committedNow > minKeep) {
                    // Fallback when oldBgThread creation failed under OS
                    // thread pressure so excess committed pages still decay.
                    HelixHeap_DecayFreeRegionsMode(heap, false);
                }
            }
        }
        if (doOldFallback && !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
            HelixCollector_CollectOld(heap, false);
            HelixHeap_DecayFreeRegionsMode(heap, true);
        }

        HelixHeap_NotifyGcProgress(heap);
    }
    return (ThreadRoutineReturnType)0;
}

static ThreadRoutineReturnType WINAPI
helixOldBackgroundCoordinator(void *rawArg) {
    HelixHeap *heap = (HelixHeap *)rawArg;
    setupInternalGCThread();
    HelixHeap_EnsureOldMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, false);

    for (;;) {
        bool doIdleDecay = false;
        bool doPeriodicGc = false;
        bool hasIdleWork =
            HelixHeap_HasDecayableFreeRegions(heap) ||
            HelixMemoryControl_HasPendingPretouch(&heap->memCtrl);
        helix_mutex_lock(&heap->bgLock);
        while (
            !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire)) {
            uint64_t periodicNs = atomic_load_explicit(
                &heap->periodicGcIntervalNs, memory_order_acquire);
            uint64_t waitNs = 0ULL;
            bool hasTimer = false;
            if (hasIdleWork) {
                waitNs = HELIX_IDLE_DECAY_INTERVAL_NS;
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
            if (hasTimer) {
                // Time-driven idle physical-page decay and/or optional
                // GC_HELIX_PERIODIC_GC_SEC wake; falls back to infinite
                // cond_wait (0 CPU) whenever both are inactive.
                helix_cond_timedwait_ns(&heap->oldBgWakeCond, &heap->bgLock,
                                        waitNs);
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
            helix_mutex_unlock(&heap->bgLock);
            break;
        }
        bool doOld = atomic_exchange_explicit(&heap->bgRequestOld, false,
                                              memory_order_acq_rel);
        if (!doOld && doPeriodicGc) {
            atomic_store_explicit(&heap->periodicGcRunning, true,
                                  memory_order_release);
        }
        helix_mutex_unlock(&heap->bgLock);

        if (doOld) {
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                HelixCollector_CollectOld(heap, false);
                HelixHeap_DecayFreeRegionsMode(heap, true);
            }
            HelixHeap_NotifyGcProgress(heap);
        } else if (doPeriodicGc) {
            if (!HelixMemoryControl_IsEpsilon(&heap->memCtrl) &&
                !HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                bool ranGc = false;
                uint32_t yR = atomic_load_explicit(&heap->youngRegionCount,
                                                   memory_order_relaxed);
                if (yR > 0U &&
                    !atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    atomic_load_explicit(&heap->periodicGcIntervalNs,
                                         memory_order_acquire) > 0ULL) {
                    ranGc |= HelixCollector_CollectYoung(heap, false);
                }
                uint32_t oR = atomic_load_explicit(&heap->oldRegionCount,
                                                   memory_order_relaxed);
                uint32_t hR = atomic_load_explicit(&heap->humongousRegionCount,
                                                   memory_order_relaxed);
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
            }
            // Always advance lastAnyGcEndNs so empty-heap or skipped cycles
            // wait a full periodicGcIntervalNs before re-checking (zero spin).
            atomic_store_explicit(&heap->lastAnyGcEndNs, Time_current_nanos(),
                                  memory_order_release);
            atomic_store_explicit(&heap->periodicGcRunning, false,
                                  memory_order_release);
            HelixHeap_NotifyGcProgress(heap);
        } else if (doIdleDecay) {
            HelixMemoryControl_OnIdleTick(heap);
            if (HelixHeap_HasDecayableFreeRegions(heap)) {
                HelixHeap_DecayFreeRegionsMode(heap, false);
            }
            (void)HelixMemoryControl_PretouchStep(heap, 2U);
        }
    }
    return (ThreadRoutineReturnType)0;
}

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
    atomic_store_explicit(&heap->periodicGcIntervalNs, intervalNs,
                          memory_order_release);
    if (atomic_load_explicit(&heap->oldBgInitState, memory_order_acquire) ==
        HELIX_BG_RUNNING) {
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
    atomic_store_explicit(&heap->periodicGcIntervalNs, intervalNs,
                          memory_order_release);
#endif
}

static bool HelixHeap_EnsureOldBgCoordinator(HelixHeap *heap) {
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
        if (thread_create(&heap->oldBgThread, helixOldBackgroundCoordinator,
                          heap)) {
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

bool HelixHeap_EnsureBgCoordinator(HelixHeap *heap) {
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
        if (thread_create(&heap->bgThread, helixBackgroundCoordinator, heap)) {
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
            atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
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
            helix_cond_signal(&heap->oldBgWakeCond);
        }
        helix_mutex_unlock(&heap->bgLock);
    }
}

void HelixHeap_EnterChasingMode(HelixHeap *heap)
    HELIX_EXCLUDES(heap->workerLock) {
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
    // staying within the active task's Roofline useful-thread ceiling.
    if (heap->activeTask != HELIX_TASK_NONE) {
        int cappedHelpers = availHelpers;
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
            HelixMutatorThread_SwitchState(self,
                                           GC_MutatorThreadState_Unmanaged);
        }
        GC_LOG_DEBUG("Helix GC: entering chasing mode (%d -> %d threads)",
                     heap->normalGcThreads, heap->chasingGcThreads);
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

static int clampUsefulThreads(size_t units) {
    if (units == 0)
        return 1;
    return units > (size_t)HELIX_MAX_GC_THREADS ? HELIX_MAX_GC_THREADS
                                                : (int)units;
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
        // Roofline-calibrated BW-bound CRDT scan (4B/card, ~0.24 ms/GB):
        // 16,384 cards (8 MiB heap) per worker, capped at 16 threads where
        // DRAM bandwidth saturates on 64-core server hardware (and <= 4 on
        // compact <= 64 MiB heaps to avoid heterogeneous E-core skew).
        int t = clampUsefulThreads(
            workUnits > 0U ? ((workUnits + 16383U) / 16384U) : 1U);
        size_t commBytes = (size_t)HelixHeap_CommittedRegions(heap)
                           << heap->regionShift;
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (commBytes <= ((size_t)64U << 20) && t > compactCap) {
            t = compactCap;
        }
        return t > 16 ? 16 : t;
    }
    case HELIX_TASK_OLD_UPDATE_REFS: {
        // Match Young card-scan 2 MiB/worker (4,096 cards) floor for
        // latency-bound dirty-card pointer updates, capped at 2 workers on
        // <= 32 MiB heaps and 4 homogeneous P-cores on 64 MiB heaps.
        int t = clampUsefulThreads(
            workUnits > 0U ? ((workUnits + 4095U) / 4096U) : 1U);
        size_t commBytes = (size_t)HelixHeap_CommittedRegions(heap)
                           << heap->regionShift;
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (commBytes <= ((size_t)64U << 20) && t > compactCap) {
            t = compactCap;
        }
        return t;
    }
    case HELIX_TASK_OLD_MERGE_CARDS: {
        // Roofline-calibrated pure DRAM-bandwidth phase (3B/card SIMD scan):
        // 131,072 cards (64 MiB heap = 384 KiB read) per worker, capped at 16
        // threads where DRAM bandwidth saturates on server hardware. On <= 128
        // MiB heaps (<= 262,144 cards = 768 KiB sequential SIMD = ~25 us on 1
        // core), stay single-threaded to avoid OS condvar wakeup overhead &
        // heterogeneous P/E-core skew.
        if (workUnits <= 262144U) {
            return 1;
        }
        int t = clampUsefulThreads(
            workUnits > 0U ? ((workUnits + 131071U) / 131072U) : 1U);
        return t > 16 ? 16 : t;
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
        return t > 16 ? 16 : t;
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
        size_t cardUnits = workUnits > 0U ? ((workUnits + 4095U) / 4096U) : 0U;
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
        size_t units = regionUnits + qChunks;
        if (cardUnits > units)
            units = cardUnits;
        int t = clampUsefulThreads(units);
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
        int compactCap = (commBytes <= ((size_t)32U << 20)) ? 2 : 4;
        if (task == HELIX_TASK_OLD_MARK && commBytes <= ((size_t)64U << 20) &&
            t > compactCap) {
            t = compactCap;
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
        return clampUsefulThreads(workUnits);
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES: {
        // Sequential liveBitmap + header-size sweep over OLD_LEAF regions with
        // LEAF_HIT: 4 regions per worker, capped at 16 DRAM-BW threads.
        int t =
            clampUsefulThreads(workUnits > 0U ? ((workUnits + 3U) / 4U) : 1U);
        return t > 16 ? 16 : t;
    }
    default:
        return HELIX_MAX_GC_THREADS;
    }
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
    default:
        return "Other";
    }
}

static uint64_t helix_minWorkForSkewCheck(HelixWorkerTask task, int workers) {
    uint64_t p = (uint64_t)workers;
    switch (task) {
    case HELIX_TASK_YOUNG_EVAC:
        return p * 4ULL * (uint64_t)HELIX_CARD_FINE_BATCH;
    case HELIX_TASK_OLD_BUILD_RSET:
    case HELIX_TASK_OLD_UPDATE_REFS:
        return p * 16ULL * (uint64_t)HELIX_CARD_FINE_BATCH;
    case HELIX_TASK_OLD_MERGE_CARDS:
        return p * 16384ULL;
    case HELIX_TASK_OLD_MARK:
    case HELIX_TASK_FULL_MARK:
        return p * 64ULL;
    case HELIX_TASK_OLD_EVAC_GROUP:
        return p * 8ULL;
    case HELIX_TASK_RECLAIM_REGIONS:
        return p * 8ULL;
    case HELIX_TASK_STW_SCAN_ROOTS:
        return p * 32ULL;
    case HELIX_TASK_STW_TRACE_VT_STACKS:
        return p * 128ULL;
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES:
        return p * 8ULL;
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
    case HELIX_TASK_FULL_MARK:
        return p * 32ULL * (uint64_t)HELIX_SPAN_SIZE;
    case HELIX_TASK_OLD_EVAC_GROUP:
        return p * 8ULL * (uint64_t)HELIX_OLD_EVAC_CHUNK_SIZE;
    case HELIX_TASK_OLD_BUILD_RSET:
    case HELIX_TASK_OLD_UPDATE_REFS:
        return p * 16ULL * (uint64_t)HELIX_CARD_FINE_BATCH *
               (uint64_t)HELIX_CARD_SIZE;
    case HELIX_TASK_OLD_MERGE_CARDS:
        return p * 16384ULL * (uint64_t)HELIX_CARD_SIZE;
    case HELIX_TASK_RECLAIM_REGIONS:
        return p * 8ULL * (uint64_t)heap->regionSize;
    case HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES:
        return p * 8ULL * (uint64_t)heap->regionSize;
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
        workers, maxWork, totalWork, helix_minWorkForSkewCheck(task, workers));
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

    // For mark tasks (`OLD_MARK` / `FULL_MARK`), require `totalBytes >=
    // minBytes` before firing on `workIF` so a single tiny root chunk (~24 KiB)
    // never emits a spurious 1-worker skew alarm while genuine >= 1 MiB mark
    // skews still warn on both `workIF` and `bytesIF`.
    // Similarly, for `STW_SCAN_ROOTS` / `STW_TRACE_VT_STACKS`, O(1) zero-byte
    // dormant-VT skipping finishes 500+ entries in ~1-8 us before OS helper
    // wakeup; only warn on `workIF` when substantial root/stack bytes
    // (>= 64 KiB/worker) were actually scanned.
    bool warnWorkIF =
        (workIF > 2500U && task != HELIX_TASK_YOUNG_EVAC &&
         ((task != HELIX_TASK_OLD_MARK && task != HELIX_TASK_FULL_MARK) ||
          totalBytes >= minBytes) &&
         ((task != HELIX_TASK_STW_SCAN_ROOTS &&
           task != HELIX_TASK_STW_TRACE_VT_STACKS) ||
          totalBytes >= ((uint64_t)workers * 64ULL * 1024ULL)));
    if (UNLIKELY(!wasPreempted && !midTaskChasingBoost &&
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
    int desired =
        (useChasingThreads ||
         atomic_load_explicit(&heap->chasingMode, memory_order_acquire))
            ? heap->chasingGcThreads
            : heap->normalGcThreads;
    int maxUseful = maxUsefulThreadsForTask(heap, task, workUnits);
    if (desired > maxUseful)
        desired = maxUseful;

    if (desired <= 1) {
        heap->lastTaskWorkerCount = 1;
        atomic_store_explicit(&heap->taskHasHelpers, false,
                              memory_order_release);
        memset(&heap->workerMetrics[HELIX_WORKER_ID_COORDINATOR], 0,
               sizeof(HelixWorkerMetrics));
        uint64_t cpuT0 = HelixMemoryControl_ThreadCpuTimeNs();
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR,
                                         task);
        uint64_t cpuT1 = HelixMemoryControl_ThreadCpuTimeNs();
        if (cpuT1 > cpuT0) {
            HelixMemoryControl_AddGcCpuTimeNs(&heap->memCtrl, cpuT1 - cpuT0);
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
        uint64_t cpuT0 = HelixMemoryControl_ThreadCpuTimeNs();
        HelixCollector_ExecuteWorkerTask(heap, HELIX_WORKER_ID_COORDINATOR,
                                         task);
        uint64_t cpuT1 = HelixMemoryControl_ThreadCpuTimeNs();
        if (cpuT1 > cpuT0) {
            HelixMemoryControl_AddGcCpuTimeNs(&heap->memCtrl, cpuT1 - cpuT0);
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
            desired =
                (useChasingThreads ||
                 atomic_load_explicit(&heap->chasingMode, memory_order_acquire))
                    ? heap->chasingGcThreads
                    : heap->normalGcThreads;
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

    // Bounded spin-join outside workerLock so sub-30us STW helper completions
    // join immediately without kernel condvar wakeup latency.
    if (atomic_load_explicit(&heap->runningWorkersHint, memory_order_acquire) >
        0) {
        uint64_t joinStartNs = Time_current_nanos();
        for (uint32_t iter = 0U; iter < HELIX_STW_JOIN_SPIN_MAX_ITERS; iter++) {
            if (atomic_load_explicit(&heap->runningWorkersHint,
                                     memory_order_acquire) == 0) {
                break;
            }
            if ((iter & 63U) == 63U && (Time_current_nanos() - joinStartNs) >=
                                           HELIX_STW_JOIN_SPIN_NS) {
                break;
            }
            Helix_CpuPause();
        }
    }

    helix_mutex_lock(&heap->workerLock);
    while (heap->runningWorkersForTask > 0) {
        helix_cond_wait(&heap->workerDoneCond, &heap->workerLock);
    }
    int actualWorkers = heap->completedWorkersForTask + 1;
    heap->activeTask = HELIX_TASK_NONE;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    helix_mutex_unlock(&heap->workerLock);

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
    if (task == HELIX_TASK_OLD_BUILD_RSET) {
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
            if (Time_current_nanos() >= deadlineNs) {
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

void HelixHeap_RunYoungEvacTask(HelixHeap *heap, size_t snapshotCards,
                                uint32_t csetCount, uint32_t pinnedYoungCount) {
    heap->youngCardLimit = snapshotCards;
    heap->youngEvacWorkUnits = csetCount + pinnedYoungCount;
    atomic_store_explicit(&heap->youngCardCursor, 0, memory_order_release);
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
        if (UNLIKELY(!skewWarn.midTaskChasingBoost &&
                     imbalancePermille > 2500U &&
                     GC_Log_GetLevel() <= GC_LOG_LEVEL_WARN)) {
            MutatorThread *self = currentMutatorThread;
            bool wasManaged =
                (self != NULL && currentThreadInfo.isInitialized &&
                 atomic_load_explicit(&self->state, memory_order_relaxed) ==
                     GC_MutatorThreadState_Managed);
            if (wasManaged) {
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
    }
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

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

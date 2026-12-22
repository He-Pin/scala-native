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
#include <stdbool.h>
#include <stdlib.h>
#ifndef _WIN32
#include <signal.h>
#include <unistd.h>
#endif
#ifdef __linux__
#include <sched.h>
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
#ifdef __linux__
    // Restore process startup CPU affinity mask so lazily-spawned GC threads
    // never inherit a single-core pin from whichever mutator triggered GC #1.
    if (helixHasStartupAffinity) {
        sched_setaffinity(0, sizeof(cpu_set_t), &helixStartupAffinity);
    }
#endif
}

static void resolveThreadCountsLocked(HelixHeap *heap) {
    if (atomic_load_explicit(&heap->threadCountsResolved,
                             memory_order_relaxed)) {
        return;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    int nprocs = getProcessorCount();
    int defaultThreads = nprocs > 2 ? (nprocs / 2) : 1;
    if (defaultThreads > 4)
        defaultThreads = 4;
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

static ThreadRoutineReturnType WINAPI helixWorkerLoop(void *rawArg) {
    HelixWorkerSlot *slot = (HelixWorkerSlot *)rawArg;
    HelixHeap *heap = slot->heap;
    int id = slot->id;
    setupInternalGCThread();

    uint64_t seenEpoch = 0;
    for (;;) {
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
        helix_mutex_unlock(&heap->workerLock);

        HelixCollector_ExecuteWorkerTask(heap, id, task);

        helix_mutex_lock(&heap->workerLock);
        heap->runningWorkersForTask--;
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
    if (maxHelpers > HELIX_MAX_GC_THREADS)
        maxHelpers = HELIX_MAX_GC_THREADS;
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

static ThreadRoutineReturnType WINAPI helixBackgroundCoordinator(void *rawArg) {
    HelixHeap *heap = (HelixHeap *)rawArg;
    setupInternalGCThread();
    // Pre-map cardSnapshot and fan out normal worker threads off the mutator
    // path before the first collection is even requested.
    HelixHeap_EnsureYoungMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, false);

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
            if (HelixHeap_HasDecayableFreeRegions(heap)) {
                if (heap->oldBgThreadStarted) {
                    helix_mutex_lock(&heap->bgLock);
                    helix_cond_signal(&heap->oldBgWakeCond);
                    helix_mutex_unlock(&heap->bgLock);
                } else {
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
        bool hasDecayable = HelixHeap_HasDecayableFreeRegions(heap);
        helix_mutex_lock(&heap->bgLock);
        while (
            !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire)) {
            if (hasDecayable) {
                // Time-driven idle physical-page decay (jemalloc-style): wake
                // every 1.5s only while excess DIRTY/MUZZY free regions exist;
                // once fully decayed, fall back to infinite cond_wait (0 CPU).
                helix_cond_timedwait_ns(&heap->oldBgWakeCond, &heap->bgLock,
                                        1500000000L);
                if (!atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestOld,
                                          memory_order_acquire)) {
                    doIdleDecay = true;
                    break;
                }
            } else {
                helix_cond_wait(&heap->oldBgWakeCond, &heap->bgLock);
                hasDecayable = false;
                if (!atomic_load_explicit(&heap->bgShutdown,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&heap->bgRequestOld,
                                          memory_order_acquire)) {
                    // Signaled by Young coordinator after burst; re-check
                    // decayability outside bgLock to keep lock graph acyclic.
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
        helix_mutex_unlock(&heap->bgLock);

        if (doOld) {
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
                HelixCollector_CollectOld(heap, false);
                HelixHeap_DecayFreeRegionsMode(heap, true);
            }
            HelixHeap_NotifyGcProgress(heap);
        } else if (doIdleDecay && HelixHeap_HasDecayableFreeRegions(heap)) {
            HelixHeap_DecayFreeRegionsMode(heap, false);
        }
    }
    return (ThreadRoutineReturnType)0;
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
    if (heap->bgThreadStarted) {
        helix_mutex_lock(&heap->bgLock);
        helix_cond_broadcast(&heap->bgDoneCond);
        helix_mutex_unlock(&heap->bgLock);
    }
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
                              memory_order_release);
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

void HelixHeap_EnterChasingMode(HelixHeap *heap) {
    bool prev = atomic_exchange_explicit(&heap->chasingMode, true,
                                         memory_order_acq_rel);
    // On-demand burst: ensure all chasing worker threads exist outside STW.
    HelixHeap_EnsureWorkersForTask(heap, true);
    if (!prev) {
        GC_LOG_DEBUG("Helix GC: entering chasing mode (%d -> %d threads)",
                     heap->normalGcThreads, heap->chasingGcThreads);
    }
    int availHelpers =
        atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire);
    // Wake idle workers immediately if a parallel task is currently running.
    helix_mutex_lock(&heap->workerLock);
    if (heap->activeTask != HELIX_TASK_NONE &&
        heap->targetWorkersForTask < availHelpers) {
        heap->targetWorkersForTask = availHelpers;
        helix_cond_broadcast(&heap->workerWakeCond);
    }
    helix_mutex_unlock(&heap->workerLock);
}

void HelixHeap_LeaveChasingMode(HelixHeap *heap) {
    atomic_store_explicit(&heap->chasingMode, false, memory_order_release);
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
    case HELIX_TASK_OLD_EVAC_GROUP:
        return clampUsefulThreads(workUnits);
    case HELIX_TASK_OLD_BUILD_RSET:
    case HELIX_TASK_OLD_UPDATE_REFS:
    case HELIX_TASK_OLD_MERGE_CARDS:
        return clampUsefulThreads(workUnits > 0 ? ((workUnits + 127U) / 128U)
                                                : 1U);
    case HELIX_TASK_OLD_DRAIN_LVB_COPIES: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->oldLvbCopyQueue);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_OLD_RESOLVE_YOUNG_ROOTS: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->oldMarkRawYoungRoots);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_RECLAIM_REGIONS:
        return clampUsefulThreads(workUnits > 0 ? ((workUnits + 7U) / 8U) : 1U);
    case HELIX_TASK_YOUNG_EVAC: {
        // Scale worker count with actual Young work (cset + pinned Young
        // regions + queued root chunks) plus a 2 MiB/worker (4096 cards) floor
        // so concentrated dirty Humongous arrays fan out across all workers.
        size_t regionUnits = (size_t)heap->youngEvacWorkUnits;
        size_t qChunks = HelixWorkQueue_ChunkCount(&heap->youngWorkQueue);
        size_t cardUnits = workUnits > 0U ? ((workUnits + 4095U) / 4096U) : 0U;
        size_t units = regionUnits + qChunks;
        if (cardUnits > units)
            units = cardUnits;
        return clampUsefulThreads(units);
    }
    case HELIX_TASK_OLD_MARK:
    case HELIX_TASK_FULL_MARK:
        if (HelixWorkQueue_ChunkCount(&heap->oldMarkQueue) == 0U &&
            HelixWorkQueue_ChunkCount(&heap->oldMarkYoungQueue) == 0U &&
            HelixSpanQueue_ChunkCount(&heap->oldSpanQueue) == 0U &&
            HelixWorkQueue_ChunkCount(&heap->satbQueue) == 0U)
            return 1;
        return HELIX_MAX_GC_THREADS;
    case HELIX_TASK_YOUNG_WEAK_PROC: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->youngWeakRefQueue);
        return clampUsefulThreads(chunks);
    }
    case HELIX_TASK_OLD_WEAK_PROC: {
        size_t chunks = HelixWorkQueue_ChunkCount(&heap->oldWeakRefQueue);
        return clampUsefulThreads(chunks);
    }
    default:
        return HELIX_MAX_GC_THREADS;
    }
}

HELIX_INTERNAL void helix_dispatchTaskLocked(HelixHeap *heap,
                                             HelixWorkerTask task,
                                             size_t workUnits,
                                             bool useChasingThreads) {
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
        HelixCollector_ExecuteWorkerTask(heap, 0, task);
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
        HelixCollector_ExecuteWorkerTask(heap, 0, task);
        return;
    }

    heap->lastTaskWorkerCount = bgWorkers + 1;
    helix_mutex_lock(&heap->workerLock);
    heap->activeTask = (int)task;
    heap->targetWorkersForTask = bgWorkers;
    heap->runningWorkersForTask = 0;
    heap->taskEpoch++;
    helix_cond_broadcast(&heap->workerWakeCond);
    helix_mutex_unlock(&heap->workerLock);

    // Calling thread participates alongside background helpers.
    HelixCollector_ExecuteWorkerTask(heap, availHelpers, task);

    // Wait for all dispatched workers to complete this phase.
    helix_mutex_lock(&heap->workerLock);
    while (heap->runningWorkersForTask > 0) {
        helix_cond_wait(&heap->workerDoneCond, &heap->workerLock);
    }
    heap->activeTask = HELIX_TASK_NONE;
    heap->targetWorkersForTask = 0;
    helix_mutex_unlock(&heap->workerLock);
}

void HelixHeap_RunParallelTask(HelixHeap *heap, HelixWorkerTask task,
                               size_t workUnits, bool useChasingThreads) {
    mutex_lock(&heap->taskDispatchLock);
    atomic_store_explicit(&heap->taskCursor, 0, memory_order_release);
    if (task == HELIX_TASK_OLD_MARK || task == HELIX_TASK_FULL_MARK) {
        atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                              memory_order_release);
    }
    heap->taskLimit = workUnits;
    helix_dispatchTaskLocked(heap, task, workUnits, useChasingThreads);
    mutex_unlock(&heap->taskDispatchLock);
}

void HelixHeap_RunParallelTaskResumable(HelixHeap *heap, HelixWorkerTask task,
                                        size_t workUnits, size_t remainingUnits,
                                        bool useChasingThreads) {
    mutex_lock(&heap->taskDispatchLock);
    heap->taskLimit = workUnits;
    helix_dispatchTaskLocked(heap, task, remainingUnits, useChasingThreads);
    mutex_unlock(&heap->taskDispatchLock);
}

void HelixHeap_RunYoungEvacTask(HelixHeap *heap, size_t snapshotCards,
                                uint32_t csetCount, uint32_t pinnedYoungCount) {
    heap->youngCardLimit = snapshotCards;
    heap->youngEvacWorkUnits = csetCount + pinnedYoungCount;
    atomic_store_explicit(&heap->youngCardCursor, 0, memory_order_release);
    if (mutex_tryLock(&heap->taskDispatchLock)) {
        for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
            atomic_store_explicit(&heap->youngWorkerCardsScanned[w], 0U,
                                  memory_order_relaxed);
        }
        helix_dispatchTaskLocked(heap, HELIX_TASK_YOUNG_EVAC, snapshotCards,
                                 false);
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
            if (UNLIKELY(imbalancePermille > 2500U)) {
                GC_LOG_WARN(
                    "Helix GC: Young card-scan work skew detected "
                    "(IF=%.2f, workers=%d, maxWorkerCards=%zu, totalCards=%zu)",
                    (double)imbalancePermille / 1000.0, workers, maxDirty,
                    totalDirty);
            }
        }
        atomic_store_explicit(&heap->lastYoungCardImbalancePermille,
                              imbalancePermille, memory_order_release);
        mutex_unlock(&heap->taskDispatchLock);
    } else {
        // Old GC Phase 1/3 currently holds the background worker pool; run
        // Young evacuation directly on the calling thread without blocking.
        HelixCollector_ExecuteWorkerTask(heap, 0, HELIX_TASK_YOUNG_EVAC);
    }
}

void HelixHeap_RunYoungWeakProcTask(HelixHeap *heap) {
    if (mutex_tryLock(&heap->taskDispatchLock)) {
        helix_dispatchTaskLocked(heap, HELIX_TASK_YOUNG_WEAK_PROC, 1, false);
        mutex_unlock(&heap->taskDispatchLock);
    } else {
        // Old GC Phase 3 currently holds the background worker pool; drain
        // Young weak references directly on the calling thread without
        // blocking.
        HelixCollector_ExecuteWorkerTask(heap, 0, HELIX_TASK_YOUNG_WEAK_PROC);
    }
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

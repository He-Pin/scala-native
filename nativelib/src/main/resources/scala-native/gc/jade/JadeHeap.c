#if defined(SCALANATIVE_GC_JADE)

#include "JadeHeap.h"
#include "JadeBarrier.h"
#include "JadeCollector.h"
#include "JadeObject.h"
#include "JadeSynchronizer.h"
#include "shared/GCConfig.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/MemoryMap.h"
#include "shared/MemoryPools.h"
#include "shared/Parsing.h"
#include "shared/Settings.h"
#include "shared/Time.h"
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <signal.h>
#include <sys/mman.h>
#include <unistd.h>
#endif

JadeHeap jadeHeap;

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
    if (n > JADE_MAX_GC_THREADS)
        n = JADE_MAX_GC_THREADS;
    return n;
}

static size_t getMemoryLimit(void) {
    size_t mem = getMemorySize();
    if (mem == 0) {
        return (size_t)2ULL * 1024 * 1024 * 1024;
    }
    return mem;
}

static uint32_t chooseRegionShift(size_t maxHeapBytes) {
    size_t envRegionSize = Parse_Env_Or_Default("GC_JADE_REGION_SIZE", 0);
    uint32_t shift;
    if (envRegionSize >= ((size_t)1 << JADE_MIN_REGION_SHIFT)) {
        shift = JADE_MIN_REGION_SHIFT;
        while (shift < JADE_MAX_REGION_SHIFT &&
               ((size_t)1 << shift) < envRegionSize) {
            shift++;
        }
    } else if (maxHeapBytes <= (size_t)256 * 1024 * 1024) {
        shift = 18; // 256 KB
    } else if (maxHeapBytes <= (size_t)16ULL * 1024 * 1024 * 1024) {
        shift = 20; // 1 MB
    } else {
        shift = 22; // 4 MB
    }

    // Ensure maxRegions fits comfortably within 16-bit CRDT region IDs.
    while (shift < JADE_MAX_REGION_SHIFT &&
           (maxHeapBytes >> shift) > JADE_CRDT_MAX_REGIONS) {
        shift++;
    }
    return shift;
}

static void *mapAlignedOrExit(size_t size, size_t alignment, const char *what) {
    size_t allocSize = size + alignment;
    void *raw = (void *)memoryMap(allocSize);
    if (raw == NULL) {
        GC_LOG_ERROR("Jade GC: failed to map %zu bytes for %s", size, what);
        exit(1);
    }
    uintptr_t rawAddr = (uintptr_t)raw;
    uintptr_t aligned = (rawAddr + alignment - 1) & ~(alignment - 1);
#ifndef _WIN32
    size_t prefix = (size_t)(aligned - rawAddr);
    size_t suffix = allocSize - prefix - size;
    if (prefix > 0)
        munmap((void *)rawAddr, prefix);
    if (suffix > 0)
        munmap((void *)(aligned + size), suffix);
#endif
    return (void *)aligned;
}

// =============================================================================
// Worker Thread Pool & Background Coordinator Thread
// =============================================================================
typedef struct WorkerArg {
    JadeHeap *heap;
    int id;
} WorkerArg;

static void blockShutdownSignalsOnGCThread(void) {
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
}

static ThreadRoutineReturnType WINAPI jadeWorkerLoop(void *rawArg) {
    WorkerArg *arg = (WorkerArg *)rawArg;
    JadeHeap *heap = arg->heap;
    int id = arg->id;
    free(arg);
    JadeMutator_MarkInternalGCThread();
    blockShutdownSignalsOnGCThread();

    uint64_t seenEpoch = 0;
    for (;;) {
        pthread_mutex_lock(&heap->workerLock);
        while (!atomic_load_explicit(&heap->workersShutdown,
                                     memory_order_acquire) &&
               (heap->taskEpoch == seenEpoch ||
                id >= heap->targetWorkersForTask)) {
            pthread_cond_wait(&heap->workerWakeCond, &heap->workerLock);
        }
        if (atomic_load_explicit(&heap->workersShutdown,
                                 memory_order_acquire)) {
            pthread_mutex_unlock(&heap->workerLock);
            break;
        }
        seenEpoch = heap->taskEpoch;
        JadeWorkerTask task = (JadeWorkerTask)heap->activeTask;
        heap->runningWorkersForTask++;
        pthread_mutex_unlock(&heap->workerLock);

        JadeCollector_ExecuteWorkerTask(heap, id, task);

        pthread_mutex_lock(&heap->workerLock);
        heap->runningWorkersForTask--;
        if (heap->runningWorkersForTask == 0) {
            pthread_cond_signal(&heap->workerDoneCond);
        }
        pthread_mutex_unlock(&heap->workerLock);
    }
    return (ThreadRoutineReturnType)0;
}

static ThreadRoutineReturnType WINAPI jadeBackgroundCoordinator(void *rawArg) {
    JadeHeap *heap = (JadeHeap *)rawArg;
    JadeMutator_MarkInternalGCThread();
    blockShutdownSignalsOnGCThread();

    for (;;) {
        pthread_mutex_lock(&heap->bgLock);
        while (
            !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestYoung,
                                  memory_order_acquire) &&
            !atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire)) {
            pthread_cond_wait(&heap->bgWakeCond, &heap->bgLock);
        }
        if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire)) {
            pthread_mutex_unlock(&heap->bgLock);
            break;
        }
        bool doYoung = atomic_exchange_explicit(&heap->bgRequestYoung, false,
                                                memory_order_acq_rel);
        bool doOld = atomic_exchange_explicit(&heap->bgRequestOld, false,
                                              memory_order_acq_rel);
        pthread_mutex_unlock(&heap->bgLock);

        if (doYoung) {
            JadeCollector_CollectYoung(heap, false);
        }
        if (doOld) {
            JadeCollector_CollectOld(heap, false);
        }

        pthread_mutex_lock(&heap->bgLock);
        pthread_cond_broadcast(&heap->bgDoneCond);
        pthread_mutex_unlock(&heap->bgLock);
    }
    return (ThreadRoutineReturnType)0;
}

void JadeHeap_RequestAsyncGC(JadeHeap *heap, bool needYoung, bool needOld) {
    if (!heap->bgThreadStarted)
        return;
    bool notify = false;
    if (needYoung &&
        !atomic_load_explicit(&heap->youngGcActive, memory_order_acquire)) {
        atomic_store_explicit(&heap->bgRequestYoung, true,
                              memory_order_release);
        notify = true;
    }
    if (needOld &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        atomic_store_explicit(&heap->bgRequestOld, true, memory_order_release);
        notify = true;
    }
    if (notify) {
        pthread_mutex_lock(&heap->bgLock);
        pthread_cond_signal(&heap->bgWakeCond);
        pthread_mutex_unlock(&heap->bgLock);
    }
}

void JadeHeap_EnterChasingMode(JadeHeap *heap) {
    bool prev = atomic_exchange_explicit(&heap->chasingMode, true,
                                         memory_order_acq_rel);
    if (!prev) {
        GC_LOG_DEBUG("Jade GC: entering chasing mode (%d -> %d workers)",
                     heap->normalGcThreads, heap->chasingGcThreads);
    }
    // Wake idle workers immediately if a parallel task is currently running.
    pthread_mutex_lock(&heap->workerLock);
    if (heap->activeTask != JADE_TASK_NONE &&
        heap->targetWorkersForTask < heap->chasingGcThreads) {
        heap->targetWorkersForTask = heap->chasingGcThreads;
        pthread_cond_broadcast(&heap->workerWakeCond);
    }
    pthread_mutex_unlock(&heap->workerLock);
}

void JadeHeap_LeaveChasingMode(JadeHeap *heap) {
    atomic_store_explicit(&heap->chasingMode, false, memory_order_release);
}

void JadeHeap_RunParallelTask(JadeHeap *heap, JadeWorkerTask task,
                              uint32_t workUnits, bool useChasingThreads) {
    mutex_lock(&heap->taskDispatchLock);
    atomic_store_explicit(&heap->taskCursor, 0, memory_order_release);
    heap->taskLimit = workUnits;

    int desired =
        (useChasingThreads ||
         atomic_load_explicit(&heap->chasingMode, memory_order_acquire))
            ? heap->chasingGcThreads
            : heap->normalGcThreads;
    if (desired > heap->totalWorkerCount)
        desired = heap->totalWorkerCount;

    if (desired <= 1 || heap->totalWorkerCount == 0) {
        JadeCollector_ExecuteWorkerTask(heap, 0, task);
        mutex_unlock(&heap->taskDispatchLock);
        return;
    }

    int bgWorkers = desired - 1;
    pthread_mutex_lock(&heap->workerLock);
    heap->activeTask = (int)task;
    heap->targetWorkersForTask = bgWorkers;
    heap->runningWorkersForTask = 0;
    heap->taskEpoch++;
    pthread_cond_broadcast(&heap->workerWakeCond);
    pthread_mutex_unlock(&heap->workerLock);

    // Calling thread participates as worker id = totalWorkerCount.
    JadeCollector_ExecuteWorkerTask(heap, heap->totalWorkerCount, task);

    // Wait for all dispatched workers to complete this phase.
    pthread_mutex_lock(&heap->workerLock);
    while (heap->runningWorkersForTask > 0) {
        pthread_cond_wait(&heap->workerDoneCond, &heap->workerLock);
    }
    // Note: some workers might not have woken yet if the task finished quickly;
    // bumping activeTask = NONE prevents late wakeups from running stale work.
    heap->activeTask = JADE_TASK_NONE;
    heap->targetWorkersForTask = 0;
    pthread_mutex_unlock(&heap->workerLock);
    mutex_unlock(&heap->taskDispatchLock);
}

// =============================================================================
// Heap Initialization & Shutdown
// =============================================================================
static double parseDoubleEnv(const char *name, double defVal) {
    const char *env = getenv(name);
    if (env == NULL || env[0] == '\0')
        return defVal;
    char *end = NULL;
    double v = strtod(env, &end);
    if (end == env || v <= 0.0 || v >= 1.0)
        return defVal;
    return v;
}

void JadeHeap_Init(JadeHeap *heap, size_t minHeapSize, size_t maxHeapSize) {
    memset(heap, 0, sizeof(JadeHeap));

    size_t memLimit = getMemoryLimit();
    if (maxHeapSize == 0 || maxHeapSize > memLimit) {
        maxHeapSize = memLimit;
    }
    if (maxHeapSize < JADE_MIN_HEAP_SIZE) {
        maxHeapSize = JADE_MIN_HEAP_SIZE;
    }
    if (minHeapSize < JADE_MIN_HEAP_SIZE) {
        minHeapSize = JADE_MIN_HEAP_SIZE;
    }
    if (minHeapSize > maxHeapSize) {
        minHeapSize = maxHeapSize;
    }

    uint32_t regionShift = chooseRegionShift(maxHeapSize);
    size_t regionSize = (size_t)1 << regionShift;

    // Align sizes to whole regions.
    maxHeapSize = (maxHeapSize / regionSize) * regionSize;
    if (maxHeapSize < 4 * regionSize) {
        maxHeapSize = 4 * regionSize;
    }
    minHeapSize = ((minHeapSize + regionSize - 1) / regionSize) * regionSize;
    if (minHeapSize < 4 * regionSize) {
        minHeapSize = 4 * regionSize;
    }
    if (minHeapSize > maxHeapSize) {
        minHeapSize = maxHeapSize;
    }

    uint32_t maxRegions = (uint32_t)(maxHeapSize >> regionShift);
    uint32_t initRegions = (uint32_t)(minHeapSize >> regionShift);
    size_t granuleCount = maxHeapSize >> JADE_BITMAP_GRANULARITY_SHIFT;
    size_t cardCount = maxHeapSize >> JADE_CARD_SHIFT;

    heap->regionShift = regionShift;
    heap->regionSize = regionSize;
    heap->maxRegions = maxRegions;
    atomic_init(&heap->committedRegions, initRegions);
    heap->heapMaxBytes = maxHeapSize;
    atomic_init(&heap->heapCommittedBytes, minHeapSize);
    heap->minHeapSize = minHeapSize;
    heap->maxHeapSize = maxHeapSize;
    heap->cardCount = cardCount;

    // Configurable Jade ratios (Paper Section 3.2 & 4.2 defaults).
    heap->liveThreshold =
        parseDoubleEnv("GC_JADE_LIVE_THRESHOLD", JADE_DEFAULT_LIVE_THRESHOLD);
    heap->youngRatio =
        parseDoubleEnv("GC_JADE_YOUNG_RATIO", JADE_DEFAULT_YOUNG_RATIO);
    heap->oldTriggerRatio = parseDoubleEnv("GC_JADE_OLD_TRIGGER_RATIO",
                                           JADE_DEFAULT_OLD_TRIGGER_RATIO);
    heap->youngTriggerRatio = parseDoubleEnv("GC_JADE_YOUNG_TRIGGER_RATIO",
                                             JADE_DEFAULT_YOUNG_TRIGGER_RATIO);
    heap->maxGroups = (uint32_t)Parse_Env_Or_Default_Long("GC_JADE_MAX_GROUPS",
                                                          JADE_MAX_GROUPS);
    if (heap->maxGroups == 0 || heap->maxGroups > JADE_MAX_GROUPS) {
        heap->maxGroups = JADE_MAX_GROUPS;
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    int nprocs = getProcessorCount();
    int defaultThreads = nprocs > 2 ? (nprocs / 2) : 1;
    if (defaultThreads > 4)
        defaultThreads = 4;
#ifdef SCALANATIVE_GC_CONFIG_THREADS
    defaultThreads = SCALANATIVE_GC_CONFIG_THREADS;
#endif
    int envThreads =
        (int)Parse_Env_Or_Default_Long("GC_NPROCS", defaultThreads);
    if (envThreads < 1)
        envThreads = 1;
    if (envThreads > nprocs)
        envThreads = nprocs;
    heap->normalGcThreads = envThreads;
    // Paper Section 4.3: Chasing mode uses all available CPU cores.
    heap->chasingGcThreads = nprocs;
    if (heap->chasingGcThreads < heap->normalGcThreads) {
        heap->chasingGcThreads = heap->normalGcThreads;
    }
#else
    // Single-threaded build (`SN_ThreadLocal` is non-TLS global storage): run
    // all GC work inline on the single thread with zero background pthreads.
    heap->normalGcThreads = 1;
    heap->chasingGcThreads = 1;
#endif

    // Reserve main region-aligned heap virtual address space.
    heap->heapBase =
        (uintptr_t)mapAlignedOrExit(maxHeapSize, regionSize, "jade heap");
#ifdef _WIN32
    if (!memoryCommit((void *)heap->heapBase, minHeapSize)) {
        GC_LOG_ERROR("Jade GC: failed to commit initial heap");
        exit(1);
    }
#endif

    // Allocate region descriptors and fast-path byte tables.
    heap->regions = (JadeRegion *)calloc(maxRegions, sizeof(JadeRegion));
    heap->csetTable =
        (uint8_t *)mapAlignedOrExit(maxRegions, getPageSize(), "cset table");
    heap->cardTable =
        (uint8_t *)mapAlignedOrExit(cardCount, getPageSize(), "card table");
    heap->cardSnapshot =
        (uint8_t *)mapAlignedOrExit(cardCount, getPageSize(), "card snapshot");
    heap->oldDeltaCards = (uint8_t *)mapAlignedOrExit(cardCount, getPageSize(),
                                                      "old delta cards");

    // Allocate bitmaps & CRDT.
    size_t objBitmapBytes = JadeBitmap_RequiredBytes(granuleCount);
    void *allocBmMem =
        mapAlignedOrExit(objBitmapBytes, getPageSize(), "alloc bitmap");
    void *liveBmMem =
        mapAlignedOrExit(objBitmapBytes, getPageSize(), "live bitmap");
    void *pinBmMem =
        mapAlignedOrExit(objBitmapBytes, getPageSize(), "pin bitmap");
    JadeBitmap_Init(&heap->allocBitmap, allocBmMem, granuleCount);
    JadeBitmap_Init(&heap->liveBitmap, liveBmMem, granuleCount);
    JadeBitmap_Init(&heap->pinBitmap, pinBmMem, granuleCount);

    size_t rsetBytes = JadeBitmap_RequiredBytes(cardCount);
    for (uint32_t g = 0; g < JADE_MAX_GROUPS; g++) {
        void *rsetMem =
            mapAlignedOrExit(rsetBytes, getPageSize(), "group rset");
        JadeBitmap_Init(&heap->groupRSets[g], rsetMem, cardCount);
    }

    size_t crdtBytes = JadeCRDT_RequiredBytes(cardCount);
    void *crdtMem = mapAlignedOrExit(crdtBytes, getPageSize(), "CRDT");
    JadeCRDT_Init(&heap->crdt, crdtMem, cardCount);

    // Initialize region metadata and free list for initially committed regions.
    mutex_init(&heap->regionLock);
    mutex_init(&heap->gcCycleLock);
    mutex_init(&heap->taskDispatchLock);
    mutex_init(&heap->specialObjectsLock);
    mutex_init(&heap->customRoots.lock);
    atomic_flag_clear(&heap->weakSlotsLock);

    heap->freeListHead = UINT32_MAX;
    for (uint32_t i = 0; i < maxRegions; i++) {
        JadeRegion *r = &heap->regions[i];
        r->id = i;
        atomic_init(&r->state, JADE_REGION_FREE);
        uintptr_t base = JadeRegion_Base(heap->heapBase, regionShift, i);
        atomic_init(&r->top, base);
        atomic_init(&r->tams, base);
        atomic_init(&r->liveBytes, 0);
        atomic_init(&r->permanentPinCount, 0);
        atomic_init(&r->cyclePinned, 0);
        r->age = 0;
        r->groupId = -1;
        r->humongousSpan = 1;
        r->nextFree = UINT32_MAX;
    }
    // Link committed regions [0 .. initRegions - 1] onto the free list in
    // ascending order.
    for (int64_t i = (int64_t)initRegions - 1; i >= 0; i--) {
        heap->regions[i].nextFree = heap->freeListHead;
        heap->freeListHead = (uint32_t)i;
    }
    atomic_init(&heap->freeRegionCount, initRegions);
    atomic_init(&heap->youngRegionCount, 0);
    atomic_init(&heap->oldRegionCount, 0);
    atomic_init(&heap->humongousRegionCount, 0);

    atomic_init(&heap->phase, JADE_PHASE_IDLE);
    atomic_init(&heap->youngGcActive, false);
    atomic_init(&heap->oldGcActive, false);
    atomic_init(&heap->oldMarkingActive, false);
    atomic_init(&heap->oldGroupEvacActive, false);
    atomic_init(&heap->chasingMode, false);
    atomic_init(&heap->currentOldGroup, -1);
    atomic_init(&heap->youngGcCount, 0);
    atomic_init(&heap->oldGcCount, 0);
    atomic_init(&heap->fullGcCount, 0);
    atomic_init(&heap->stalledMutators, 0);
    atomic_init(&heap->youngPromotedBytes, 0);
    atomic_init(&heap->youngEvacCopiedBytes, 0);
    atomic_init(&heap->weakRefsCollectedPending, false);
    atomic_init(&heap->clearSoftReferences, false);

    JadeWorkQueue_Init(&heap->youngWorkQueue);
    JadeWorkQueue_Init(&heap->oldMarkQueue);
    JadeWorkQueue_Init(&heap->satbQueue);
    JadeWorkQueue_Init(&heap->youngWeakRefQueue);
    JadeWorkQueue_Init(&heap->oldWeakRefQueue);
    JadeGroupPlan_Init(&heap->groupPlan);

    heap->promotionRateBytesPerSec = 0.0;
    heap->estimatedOldGcTimeSec = 0.05;
    heap->lastYoungGcTimeNs = Time_current_nanos();

    // Publish barrier fast-path globals before any mutator code executes.
    JadeBarrier_Init(heap);

    // Start GC worker threads (up to chasingGcThreads - 1 background helpers).
    atomic_init(&heap->workersShutdown, false);
    pthread_mutex_init(&heap->workerLock, NULL);
    pthread_cond_init(&heap->workerWakeCond, NULL);
    pthread_cond_init(&heap->workerDoneCond, NULL);
    heap->activeTask = JADE_TASK_NONE;
    heap->taskEpoch = 0;
    heap->targetWorkersForTask = 0;
    heap->runningWorkersForTask = 0;
    atomic_init(&heap->taskCursor, 0);

    int bgHelpers = heap->chasingGcThreads - 1;
    if (bgHelpers < 0)
        bgHelpers = 0;
    if (bgHelpers > JADE_MAX_GC_THREADS)
        bgHelpers = JADE_MAX_GC_THREADS;
    heap->totalWorkerCount = bgHelpers;
    for (int i = 0; i < bgHelpers; i++) {
        WorkerArg *arg = (WorkerArg *)malloc(sizeof(WorkerArg));
        arg->heap = heap;
        arg->id = i;
        if (!thread_create(&heap->workerThreads[i], jadeWorkerLoop, arg)) {
            free(arg);
            heap->totalWorkerCount = i;
            break;
        }
    }

    // Start asynchronous background GC coordinator when multithreading is
    // enabled.
    atomic_init(&heap->bgShutdown, false);
    atomic_init(&heap->bgRequestYoung, false);
    atomic_init(&heap->bgRequestOld, false);
    pthread_mutex_init(&heap->bgLock, NULL);
    pthread_cond_init(&heap->bgWakeCond, NULL);
    pthread_cond_init(&heap->bgDoneCond, NULL);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (thread_create(&heap->bgThread, jadeBackgroundCoordinator, heap)) {
        heap->bgThreadStarted = true;
    }
#endif

    heap->initialized = true;
    GC_LOG_INFO("Jade GC initialized: init=%zuMB max=%zuMB region=%zuKB "
                "regions=%u/%u workers=%d (chasing=%d)",
                minHeapSize / (1024 * 1024), maxHeapSize / (1024 * 1024),
                regionSize / 1024, initRegions, maxRegions,
                heap->normalGcThreads, heap->chasingGcThreads);
}

void JadeHeap_Shutdown(JadeHeap *heap) {
    if (!heap->initialized)
        return;
    heap->initialized = false;

    if (heap->bgThreadStarted) {
        pthread_mutex_lock(&heap->bgLock);
        atomic_store_explicit(&heap->bgShutdown, true, memory_order_release);
        pthread_cond_broadcast(&heap->bgWakeCond);
        pthread_mutex_unlock(&heap->bgLock);
        pthread_join(heap->bgThread, NULL);
        heap->bgThreadStarted = false;
    }

    pthread_mutex_lock(&heap->workerLock);
    atomic_store_explicit(&heap->workersShutdown, true, memory_order_release);
    pthread_cond_broadcast(&heap->workerWakeCond);
    pthread_mutex_unlock(&heap->workerLock);
    for (int i = 0; i < heap->totalWorkerCount; i++) {
        pthread_join(heap->workerThreads[i], NULL);
    }
    JadeGroupPlan_Destroy(&heap->groupPlan);
}

// =============================================================================
// Region Pool Operations & Heap Growth
// =============================================================================
bool JadeHeap_TryGrow(JadeHeap *heap, uint32_t additionalRegions) {
    mutex_lock(&heap->regionLock);
    uint32_t cur =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (cur >= heap->maxRegions) {
        mutex_unlock(&heap->regionLock);
        return false;
    }
    uint32_t add = additionalRegions;
    if (cur + add > heap->maxRegions) {
        add = heap->maxRegions - cur;
    }
    if (add == 0) {
        mutex_unlock(&heap->regionLock);
        return false;
    }
#ifdef _WIN32
    uintptr_t commitStart =
        JadeRegion_Base(heap->heapBase, heap->regionShift, cur);
    if (!memoryCommit((void *)commitStart, (size_t)add * heap->regionSize)) {
        mutex_unlock(&heap->regionLock);
        return false;
    }
#endif
    for (int64_t i = (int64_t)(cur + add) - 1; i >= (int64_t)cur; i--) {
        JadeRegion *r = &heap->regions[i];
        atomic_store_explicit(&r->state, JADE_REGION_FREE,
                              memory_order_relaxed);
        r->nextFree = heap->freeListHead;
        heap->freeListHead = (uint32_t)i;
    }
    uint32_t nextCommitted = cur + add;
    size_t nextBytes = (size_t)nextCommitted * heap->regionSize;
    atomic_store_explicit(&heap->heapCommittedBytes, nextBytes,
                          memory_order_release);
    atomic_store_explicit(&heap->committedRegions, nextCommitted,
                          memory_order_release);
    atomic_fetch_add_explicit(&heap->freeRegionCount, add,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
    GC_LOG_DEBUG("Jade GC: grew heap by %u regions (committed=%zuMB)", add,
                 nextBytes / (1024 * 1024));
    return true;
}

static void accountRegionStateChange(JadeHeap *heap, JadeRegionState oldState,
                                     JadeRegionState newState) {
    if (oldState == JADE_REGION_YOUNG || oldState == JADE_REGION_YOUNG_SURVIVOR)
        atomic_fetch_sub_explicit(&heap->youngRegionCount, 1,
                                  memory_order_relaxed);
    else if (oldState == JADE_REGION_OLD)
        atomic_fetch_sub_explicit(&heap->oldRegionCount, 1,
                                  memory_order_relaxed);
    else if (oldState == JADE_REGION_HUMONGOUS_START ||
             oldState == JADE_REGION_HUMONGOUS_CONT)
        atomic_fetch_sub_explicit(&heap->humongousRegionCount, 1,
                                  memory_order_relaxed);

    if (newState == JADE_REGION_YOUNG || newState == JADE_REGION_YOUNG_SURVIVOR)
        atomic_fetch_add_explicit(&heap->youngRegionCount, 1,
                                  memory_order_relaxed);
    else if (newState == JADE_REGION_OLD)
        atomic_fetch_add_explicit(&heap->oldRegionCount, 1,
                                  memory_order_relaxed);
    else if (newState == JADE_REGION_HUMONGOUS_START ||
             newState == JADE_REGION_HUMONGOUS_CONT)
        atomic_fetch_add_explicit(&heap->humongousRegionCount, 1,
                                  memory_order_relaxed);
}

JadeRegion *JadeHeap_AllocRegion(JadeHeap *heap, JadeRegionState newState,
                                 uint8_t age, bool allowReserve) {
    mutex_lock(&heap->regionLock);
    uint32_t freeCount =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t minFree = allowReserve ? 0U : JADE_MIN_FREE_RESERVE_REGIONS;
    if (freeCount <= minFree || heap->freeListHead == UINT32_MAX) {
        mutex_unlock(&heap->regionLock);
        // Attempt heap growth before giving up.
        uint32_t growBy = JadeHeap_CommittedRegions(heap) / 4;
        if (growBy < 4)
            growBy = 4;
        if (JadeHeap_TryGrow(heap, growBy)) {
            mutex_lock(&heap->regionLock);
            freeCount = atomic_load_explicit(&heap->freeRegionCount,
                                             memory_order_relaxed);
            if (freeCount <= minFree || heap->freeListHead == UINT32_MAX) {
                mutex_unlock(&heap->regionLock);
                return NULL;
            }
        } else {
            return NULL;
        }
    }

    uint32_t id = heap->freeListHead;
    JadeRegion *r = &heap->regions[id];
    heap->freeListHead = r->nextFree;
    r->nextFree = UINT32_MAX;
    atomic_fetch_sub_explicit(&heap->freeRegionCount, 1, memory_order_relaxed);

    uintptr_t base = JadeRegion_Base(heap->heapBase, heap->regionShift, id);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    // Allocate-black during concurrent old marking: TAMS = base so every object
    // allocated into this fresh region is >= TAMS and treated as live.
    atomic_store_explicit(&r->tams, base, memory_order_relaxed);
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    r->age = age;
    r->groupId = -1;
    r->humongousSpan = 1;
    atomic_store_explicit(&r->state, (int)newState, memory_order_release);
    accountRegionStateChange(heap, JADE_REGION_FREE, newState);

    mutex_unlock(&heap->regionLock);
    return r;
}

static bool removeRangeFromFreeListLocked(JadeHeap *heap, uint32_t startId,
                                          uint32_t span) {
    uint32_t endId = startId + span;
    uint32_t removed = 0;
    uint32_t *link = &heap->freeListHead;
    while (*link != UINT32_MAX) {
        uint32_t id = *link;
        if (id >= startId && id < endId) {
            *link = heap->regions[id].nextFree;
            heap->regions[id].nextFree = UINT32_MAX;
            removed++;
        } else {
            link = &heap->regions[id].nextFree;
        }
    }
    assert(removed == span);
    atomic_fetch_sub_explicit(&heap->freeRegionCount, removed,
                              memory_order_relaxed);
    return removed == span;
}

JadeRegion *JadeHeap_AllocHumongousRegions(JadeHeap *heap, uint32_t span) {
    if (span == 0 || span > heap->maxRegions)
        return NULL;

    for (int attempt = 0; attempt < 2; attempt++) {
        mutex_lock(&heap->regionLock);
        uint32_t runStart = 0;
        uint32_t runLen = 0;
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        for (uint32_t i = 0; i < committed; i++) {
            if (atomic_load_explicit(&heap->regions[i].state,
                                     memory_order_relaxed) ==
                JADE_REGION_FREE) {
                if (runLen == 0)
                    runStart = i;
                runLen++;
                if (runLen == span) {
                    removeRangeFromFreeListLocked(heap, runStart, span);
                    for (uint32_t k = 0; k < span; k++) {
                        JadeRegion *r = &heap->regions[runStart + k];
                        uintptr_t base = JadeRegion_Base(
                            heap->heapBase, heap->regionShift, r->id);
                        JadeRegionState st = (k == 0)
                                                 ? JADE_REGION_HUMONGOUS_START
                                                 : JADE_REGION_HUMONGOUS_CONT;
                        atomic_store_explicit(&r->top, base + heap->regionSize,
                                              memory_order_relaxed);
                        atomic_store_explicit(&r->tams, base,
                                              memory_order_relaxed);
                        atomic_store_explicit(&r->liveBytes, 0,
                                              memory_order_relaxed);
                        atomic_store_explicit(&r->permanentPinCount, 0,
                                              memory_order_relaxed);
                        atomic_store_explicit(&r->cyclePinned, 0,
                                              memory_order_relaxed);
                        r->age = 0;
                        r->groupId = -1;
                        r->humongousSpan = (k == 0) ? span : 0;
                        atomic_store_explicit(&r->state, (int)st,
                                              memory_order_release);
                        accountRegionStateChange(heap, JADE_REGION_FREE, st);
                    }
                    JadeRegion *head = &heap->regions[runStart];
                    mutex_unlock(&heap->regionLock);
                    return head;
                }
            } else {
                runLen = 0;
            }
        }
        mutex_unlock(&heap->regionLock);

        uint32_t growBy = span > 4 ? span : 4;
        if (!JadeHeap_TryGrow(heap, growBy)) {
            return NULL;
        }
    }
    return NULL;
}

void JadeHeap_FreeRegion(JadeHeap *heap, uint32_t regionId) {
    JadeRegion *r = &heap->regions[regionId];
    uintptr_t base =
        JadeRegion_Base(heap->heapBase, heap->regionShift, regionId);
    size_t startGranule = JadeHeap_GranuleIndex(heap, base);
    size_t granulesPerRegion =
        heap->regionSize >> JADE_BITMAP_GRANULARITY_SHIFT;
    size_t startCard = JadeHeap_CardIndex(heap, base);
    size_t cardsPerRegion = heap->regionSize >> JADE_CARD_SHIFT;

    // Clear metadata slices for this region before returning it to the free
    // pool.
    JadeBitmap_ClearAlignedRange(&heap->allocBitmap, startGranule,
                                 startGranule + granulesPerRegion);
    JadeBitmap_ClearAlignedRange(&heap->liveBitmap, startGranule,
                                 startGranule + granulesPerRegion);
    JadeBitmap_ClearAlignedRange(&heap->pinBitmap, startGranule,
                                 startGranule + granulesPerRegion);
    memset(&heap->cardTable[startCard], 0, cardsPerRegion);
    memset(&heap->oldDeltaCards[startCard], 0, cardsPerRegion);
    JadeCRDT_ClearCardRange(&heap->crdt, startCard, startCard + cardsPerRegion);
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                          JADE_CSET_NONE, memory_order_release);

    // Zero region backing memory so fresh allocations see clean zeroed fields.
    // On POSIX, madvise(MADV_DONTNEED) returns physical pages on Linux (and
    // hints macOS), while explicit memset guarantees zeroed memory everywhere.
#if defined(__linux__)
    madvise((void *)base, heap->regionSize, MADV_DONTNEED);
#else
    memset((void *)base, 0, heap->regionSize);
#endif

    mutex_lock(&heap->regionLock);
    JadeRegionState prevState =
        (JadeRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_relaxed);
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    r->age = 0;
    r->groupId = -1;
    r->humongousSpan = 1;
    atomic_store_explicit(&r->state, JADE_REGION_FREE, memory_order_release);
    accountRegionStateChange(heap, prevState, JADE_REGION_FREE);
    r->nextFree = heap->freeListHead;
    heap->freeListHead = regionId;
    atomic_fetch_add_explicit(&heap->freeRegionCount, 1, memory_order_release);
    mutex_unlock(&heap->regionLock);
}

void JadeHeap_FreeHumongous(JadeHeap *heap, uint32_t startRegionId) {
    uint32_t span = heap->regions[startRegionId].humongousSpan;
    if (span == 0)
        span = 1;
    for (uint32_t i = 0; i < span; i++) {
        JadeHeap_FreeRegion(heap, startRegionId + i);
    }
}

// =============================================================================
// Fast TLAB / Copy PLAB Allocation & Rollback
// =============================================================================
static bool refillBufferFromRegion(JadeHeap *heap, JadeAllocBuffer *buf,
                                   JadeRegion *r, size_t chunkSize) {
    uintptr_t end = JadeRegion_End(heap->heapBase, heap->regionShift, r->id);
    uintptr_t cur = atomic_load_explicit(&r->top, memory_order_relaxed);
    for (;;) {
        if (cur >= end)
            return false;
        size_t avail = (size_t)(end - cur);
        size_t take = avail < chunkSize ? avail : chunkSize;
        if (atomic_compare_exchange_weak_explicit(&r->top, &cur, cur + take,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed)) {
            buf->cursor = cur;
            buf->limit = cur + take;
            buf->regionId = r->id;
            return true;
        }
    }
}

static void *allocFromBufferOrNewRegion(JadeHeap *heap, JadeAllocBuffer *buf,
                                        JadeRegionState targetState,
                                        uint8_t targetAge, size_t alignedSize,
                                        size_t refillSize, bool allowReserve) {
    if (buf != NULL && buf->cursor + alignedSize <= buf->limit) {
        uintptr_t ptr = buf->cursor;
        buf->cursor += alignedSize;
        return (void *)ptr;
    }

    size_t want = alignedSize > refillSize ? alignedSize : refillSize;
    if (want > heap->regionSize) {
        return NULL;
    }

    JadeRegion *r =
        JadeHeap_AllocRegion(heap, targetState, targetAge, allowReserve);
    if (r == NULL) {
        return NULL;
    }

    if (buf != NULL) {
        if (refillBufferFromRegion(heap, buf, r, want)) {
            uintptr_t ptr = buf->cursor;
            buf->cursor += alignedSize;
            return (void *)ptr;
        }
    } else {
        uintptr_t base =
            JadeRegion_Base(heap->heapBase, heap->regionShift, r->id);
        atomic_store_explicit(&r->top, base + alignedSize,
                              memory_order_release);
        return (void *)base;
    }
    return NULL;
}

void *JadeHeap_AllocCopy(JadeHeap *heap, JadeAllocBuffer *plab,
                         JadeRegionState targetState, uint8_t targetAge,
                         size_t alignedSize, bool allowReserve) {
    if (plab != NULL && plab->regionId != UINT32_MAX) {
        // Verify PLAB still belongs to a compatible non-CSet region of
        // targetState & age.
        JadeRegion *curR = &heap->regions[plab->regionId];
        if (atomic_load_explicit(&curR->state, memory_order_acquire) !=
                (int)targetState ||
            curR->age != targetAge ||
            atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[plab->regionId],
                memory_order_acquire) != JADE_CSET_NONE) {
            plab->cursor = 0;
            plab->limit = 0;
            plab->regionId = UINT32_MAX;
        } else if (plab->cursor + alignedSize <= plab->limit) {
            uintptr_t ptr = plab->cursor;
            plab->cursor += alignedSize;
            return (void *)ptr;
        } else if (refillBufferFromRegion(heap, plab, curR,
                                          alignedSize > JADE_PLAB_SIZE
                                              ? alignedSize
                                              : JADE_PLAB_SIZE)) {
            if (plab->cursor + alignedSize <= plab->limit) {
                uintptr_t ptr = plab->cursor;
                plab->cursor += alignedSize;
                return (void *)ptr;
            }
        }
    }

    return allocFromBufferOrNewRegion(heap, plab, targetState, targetAge,
                                      alignedSize, JADE_PLAB_SIZE,
                                      allowReserve);
}

void JadeHeap_UndoCopy(JadeHeap *heap, JadeAllocBuffer *plab, void *copy,
                       size_t alignedSize) {
    (void)heap;
    if (copy == NULL)
        return;
    memset(copy, 0, alignedSize);
    if (plab != NULL && plab->cursor == (uintptr_t)copy + alignedSize) {
        plab->cursor = (uintptr_t)copy;
    }
}

static void recordAllocationPublish(JadeHeap *heap, MutatorThread *self,
                                    Object *obj, Rtti *rtti,
                                    size_t alignedSize) {
    Object_SetRtti(obj, rtti);
    // Ensure object header & zeroed body are visible before publishing in
    // allocBitmap.
    atomic_thread_fence(memory_order_release);
    JadeBitmap_SetAtomic(&heap->allocBitmap,
                         JadeHeap_GranuleIndex(heap, (uintptr_t)obj));

    if (UNLIKELY(JadeObject_IsIntrinsicPinned(rtti))) {
        uint32_t rIdx = JadeHeap_RegionIndex(heap, (uintptr_t)obj);
        if (JadeBitmap_SetAtomic(&heap->pinBitmap,
                                 JadeHeap_GranuleIndex(heap, (uintptr_t)obj))) {
            JadeRegion_AddPermanentPin(&heap->regions[rIdx]);
        }
    }
    if (UNLIKELY(JadeObject_IsSpecialTracked(rtti))) {
        JadeHeap_RegisterSpecialObject(heap, obj);
    }

    if (self != NULL) {
        atomic_fetch_add_explicit(&self->allocatedBytes, alignedSize,
                                  memory_order_relaxed);
    }
}

static void handleAllocationStall(JadeHeap *heap) {
    // Paper Section 4.3: Mutator stall triggers Chasing Mode to burst GC
    // workers across all CPU cores.
    atomic_fetch_add_explicit(&heap->stalledMutators, 1, memory_order_acq_rel);
    JadeHeap_EnterChasingMode(heap);

    if (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        // Let background concurrent GC finish with full CPU core burst.
        if (heap->bgThreadStarted) {
            MutatorThread *self = currentMutatorThread;
            if (self != NULL) {
                JadeMutatorThread_SwitchState(self,
                                              GC_MutatorThreadState_Unmanaged);
            }
            pthread_mutex_lock(&heap->bgLock);
            struct timespec ts;
            clock_gettime(CLOCK_REALTIME, &ts);
            ts.tv_nsec += 5000000L; // 5ms bounded wait
            if (ts.tv_nsec >= 1000000000L) {
                ts.tv_sec += 1;
                ts.tv_nsec -= 1000000000L;
            }
            pthread_cond_timedwait(&heap->bgDoneCond, &heap->bgLock, &ts);
            pthread_mutex_unlock(&heap->bgLock);
            if (self != NULL) {
                JadeMutatorThread_Admit(self);
            }
        } else {
            thread_yield();
        }
    } else {
        // No concurrent cycle running -> run synchronous Young GC first, then
        // Old GC or Fallback STW Full GC if still out of free regions.
        JadeCollector_CollectYoung(heap, true);
        if (atomic_load_explicit(&heap->freeRegionCount,
                                 memory_order_acquire) <=
            JADE_MIN_FREE_RESERVE_REGIONS) {
            JadeCollector_CollectOld(heap, true);
        }
        if (atomic_load_explicit(&heap->freeRegionCount,
                                 memory_order_acquire) <=
            JADE_MIN_FREE_RESERVE_REGIONS) {
            JadeCollector_CollectFullSTW(heap, true, true);
        }
    }

    if (atomic_fetch_sub_explicit(&heap->stalledMutators, 1,
                                  memory_order_acq_rel) == 1) {
        JadeHeap_LeaveChasingMode(heap);
    }
}

static void *allocRawMemory(JadeHeap *heap, size_t alignedSize) {
    if (alignedSize > heap->regionSize / 2) {
        uint32_t span = (uint32_t)((alignedSize + heap->regionSize - 1) >>
                                   heap->regionShift);
        JadeCollector_CheckTriggers(heap);
        for (int attempt = 0; attempt < 5; attempt++) {
            JadeRegion *head = JadeHeap_AllocHumongousRegions(heap, span);
            if (head != NULL) {
                return (void *)JadeRegion_Base(heap->heapBase,
                                               heap->regionShift, head->id);
            }
            if (attempt < 3) {
                handleAllocationStall(heap);
            } else {
                JadeCollector_CollectFullSTW(heap, true, true);
            }
        }
        GC_LOG_ERROR("Jade GC: OutOfMemoryError allocating large object %zu "
                     "bytes (%u regions)",
                     alignedSize, span);
        exit(1);
    }

    MutatorThread *self = currentMutatorThread;
    JadeAllocBuffer *tlab = self ? &self->tlab : NULL;

    // Fast path: bump pointer inside current thread-local Young TLAB.
    if (LIKELY(tlab != NULL && tlab->regionId != UINT32_MAX &&
               tlab->cursor + alignedSize <= tlab->limit)) {
        if (LIKELY(atomic_load_explicit(
                       (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                       memory_order_relaxed) == JADE_CSET_NONE)) {
            uintptr_t ptr = tlab->cursor;
            tlab->cursor += alignedSize;
            return (void *)ptr;
        }
        tlab->cursor = 0;
        tlab->limit = 0;
        tlab->regionId = UINT32_MAX;
    }

    JadeCollector_CheckTriggers(heap);

    size_t refillSize =
        alignedSize > JADE_TLAB_MAX_REFILL ? alignedSize : JADE_TLAB_MAX_REFILL;
    if (refillSize > heap->regionSize)
        refillSize = heap->regionSize;

    for (int attempt = 0; attempt < 6; attempt++) {
        if (tlab != NULL && tlab->regionId != UINT32_MAX) {
            JadeRegion *r = &heap->regions[tlab->regionId];
            if (atomic_load_explicit(&r->state, memory_order_acquire) ==
                    JADE_REGION_YOUNG &&
                atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                    memory_order_acquire) == JADE_CSET_NONE &&
                refillBufferFromRegion(heap, tlab, r, refillSize)) {
                if (tlab->cursor + alignedSize <= tlab->limit) {
                    uintptr_t ptr = tlab->cursor;
                    tlab->cursor += alignedSize;
                    return (void *)ptr;
                }
            }
            tlab->cursor = 0;
            tlab->limit = 0;
            tlab->regionId = UINT32_MAX;
        }

        void *mem =
            allocFromBufferOrNewRegion(heap, tlab, JADE_REGION_YOUNG, 0,
                                       alignedSize, refillSize, attempt >= 3);
        if (mem != NULL) {
            return mem;
        }

        if (attempt < 4) {
            handleAllocationStall(heap);
        } else {
            JadeCollector_CollectFullSTW(heap, true, true);
        }
    }

    GC_LOG_ERROR("Jade GC: OutOfMemoryError allocating %zu bytes (maxHeap=%zu)",
                 alignedSize, heap->heapMaxBytes);
    exit(1);
}

void *JadeHeap_AllocSmall(JadeHeap *heap, Rtti *rtti, size_t alignedSize) {
    volatile Object *obj = (Object *)allocRawMemory(heap, alignedSize);
    recordAllocationPublish(heap, currentMutatorThread, (Object *)obj, rtti,
                            alignedSize);
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        JadeCollector_InvokePendingWeakRefCallback(heap, true);
    }
    return (void *)obj;
}

void *JadeHeap_AllocLarge(JadeHeap *heap, Rtti *rtti, size_t alignedSize) {
    volatile Object *obj = (Object *)allocRawMemory(heap, alignedSize);
    recordAllocationPublish(heap, currentMutatorThread, (Object *)obj, rtti,
                            alignedSize);
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        JadeCollector_InvokePendingWeakRefCallback(heap, true);
    }
    return (void *)obj;
}

void *JadeHeap_AllocArray(JadeHeap *heap, Rtti *rtti, size_t length,
                          size_t stride, size_t alignedSize) {
    volatile ArrayHeader *arr =
        (ArrayHeader *)allocRawMemory(heap, alignedSize);
    // Write length and stride BEFORE publishing in allocBitmap so concurrent GC
    // threads always observe valid array dimensions.
    ((ArrayHeader *)arr)->length = (int32_t)length;
    ((ArrayHeader *)arr)->stride = (int32_t)stride;
    recordAllocationPublish(heap, currentMutatorThread, (Object *)arr, rtti,
                            alignedSize);
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        JadeCollector_InvokePendingWeakRefCallback(heap, true);
    }
    return (void *)arr;
}

// =============================================================================
// Exact Object Lookup via AllocBitmap (supports conservative interior pointers)
// =============================================================================
Object *JadeHeap_FindObjectContaining(JadeHeap *heap, uintptr_t addr) {
    if (!JadeHeap_ContainsAddr(heap, addr))
        return NULL;

    uint32_t rIdx = JadeHeap_RegionIndex(heap, addr);
    if (rIdx >= JadeHeap_CommittedRegions(heap))
        return NULL;

    JadeRegion *r = &heap->regions[rIdx];
    JadeRegionState st =
        (JadeRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (st == JADE_REGION_FREE) {
        return NULL;
    }

    if (st == JADE_REGION_HUMONGOUS_START || st == JADE_REGION_HUMONGOUS_CONT) {
        uint32_t startIdx = rIdx;
        while (startIdx > 0 &&
               atomic_load_explicit(&heap->regions[startIdx].state,
                                    memory_order_acquire) ==
                   JADE_REGION_HUMONGOUS_CONT) {
            startIdx--;
        }
        if (atomic_load_explicit(&heap->regions[startIdx].state,
                                 memory_order_acquire) !=
            JADE_REGION_HUMONGOUS_START) {
            return NULL;
        }
        uintptr_t base =
            JadeRegion_Base(heap->heapBase, heap->regionShift, startIdx);
        size_t g = JadeHeap_GranuleIndex(heap, base);
        if (!JadeBitmap_Test(&heap->allocBitmap, g))
            return NULL;
        Object *obj = (Object *)base;
        uintptr_t h = JadeObject_LoadHeaderAcquire(obj);
        if (JadeObject_IsForwardedWord(h))
            return obj;
        size_t size = JadeObject_SizeFromHeader(obj, h);
        return (addr < base + size) ? obj : NULL;
    }

    uintptr_t regionBase =
        JadeRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t regionTop = atomic_load_explicit(&r->top, memory_order_acquire);
    if (addr < regionBase || addr >= regionTop) {
        return NULL;
    }

    uintptr_t alignedAddr = addr & JADE_ALLOC_ALIGNMENT_MASK;
    size_t minGranule = JadeHeap_GranuleIndex(heap, regionBase);
    size_t startGranule = JadeHeap_GranuleIndex(heap, alignedAddr);
    size_t foundGranule = 0;

    if (!JadeBitmap_FindPrevSet(&heap->allocBitmap, minGranule, startGranule,
                                &foundGranule)) {
        return NULL;
    }

    uintptr_t objAddr = JadeHeap_AddrForGranule(heap, foundGranule);
    Object *obj = (Object *)objAddr;
    uintptr_t h = JadeObject_LoadHeaderAcquire(obj);
    size_t size;
    if (JadeObject_IsForwardedWord(h)) {
        Object *fwd = JadeObject_ForwardedAddr(h);
        uintptr_t fh = JadeObject_LoadHeaderAcquire(fwd);
        size = JadeObject_SizeFromHeader(fwd, fh);
    } else {
        size = JadeObject_SizeFromHeader(obj, h);
    }

    return (addr < objAddr + size) ? obj : NULL;
}

void JadeHeap_RegisterSpecialObject(JadeHeap *heap, Object *obj) {
    mutex_lock(&heap->specialObjectsLock);
    if (heap->specialObjectCount == heap->specialObjectCap) {
        size_t newCap =
            heap->specialObjectCap == 0 ? 32 : heap->specialObjectCap * 2;
        Object **items =
            (Object **)realloc(heap->specialObjects, newCap * sizeof(Object *));
        if (items == NULL)
            abort();
        heap->specialObjects = items;
        heap->specialObjectCap = newCap;
    }
    heap->specialObjects[heap->specialObjectCount++] = obj;
    mutex_unlock(&heap->specialObjectsLock);
}

// =============================================================================
// Custom Roots, WeakSlots, ObjectTracer, and MemoryPools (JMX)
// =============================================================================
bool JadeHeap_AddCustomRoots(JadeHeap *heap, void *low, void *high) {
    JadeRootNode *node = (JadeRootNode *)malloc(sizeof(JadeRootNode));
    if (node == NULL)
        return false;
    node->low = low;
    node->high = high;
    mutex_lock(&heap->customRoots.lock);
    node->next = heap->customRoots.head;
    heap->customRoots.head = node;
    mutex_unlock(&heap->customRoots.lock);
    return true;
}

void JadeHeap_RemoveCustomRoots(JadeHeap *heap, void *low, void *high) {
    mutex_lock(&heap->customRoots.lock);
    JadeRootNode **link = &heap->customRoots.head;
    while (*link != NULL) {
        JadeRootNode *cur = *link;
        if ((uintptr_t)cur->low >= (uintptr_t)low &&
            (uintptr_t)cur->high <= (uintptr_t)high) {
            *link = cur->next;
            free(cur);
        } else {
            link = &cur->next;
        }
    }
    mutex_unlock(&heap->customRoots.lock);
}

static inline void lockWeakSlots(JadeHeap *heap) {
    while (atomic_flag_test_and_set_explicit(&heap->weakSlotsLock,
                                             memory_order_acquire)) {
        thread_yield();
    }
}

static inline void unlockWeakSlots(JadeHeap *heap) {
    atomic_flag_clear_explicit(&heap->weakSlotsLock, memory_order_release);
}

bool JadeHeap_RegisterWeakSlots(JadeHeap *heap, void **slots, size_t count) {
    lockWeakSlots(heap);
    if (heap->weakSlotRegionCount == heap->weakSlotRegionCap) {
        size_t newCap =
            heap->weakSlotRegionCap == 0 ? 4 : heap->weakSlotRegionCap * 2;
        JadeWeakSlotRegion *items = (JadeWeakSlotRegion *)realloc(
            heap->weakSlotRegions, newCap * sizeof(JadeWeakSlotRegion));
        if (items == NULL) {
            unlockWeakSlots(heap);
            return false;
        }
        heap->weakSlotRegions = items;
        heap->weakSlotRegionCap = newCap;
    }
    heap->weakSlotRegions[heap->weakSlotRegionCount++] =
        (JadeWeakSlotRegion){slots, count};
    unlockWeakSlots(heap);
    return true;
}

void JadeHeap_UnregisterWeakSlots(JadeHeap *heap, void **slots) {
    lockWeakSlots(heap);
    for (size_t i = 0; i < heap->weakSlotRegionCount; i++) {
        if (heap->weakSlotRegions[i].slots == slots) {
            heap->weakSlotRegions[i] =
                heap->weakSlotRegions[--heap->weakSlotRegionCount];
            break;
        }
    }
    unlockWeakSlots(heap);
}

void **scalanative_GC_trace_owned(void *owner, GC_ObjectTracerFn *ownerTracer,
                                  GC_ObjectTracerFn *anchorTracer) {
    (void)anchorTracer;
    if (!Rtti_HasFlag(JadeObject_SafeRtti((Object *)owner),
                      RTTI_FLAG_HAS_OBJECT_TRACER)) {
        fprintf(stderr, "Jade GC: class of owner is not flagged for tracer\n");
        abort();
    }
    GC_ObjectTracerFn *cur = NULL;
    if (!atomic_compare_exchange_strong(&jadeHeap.objectTracer, &cur,
                                        ownerTracer) &&
        cur != ownerTracer) {
        fprintf(stderr, "Jade GC: only one object tracer is supported\n");
        abort();
    }
    return NULL;
}

int MemoryPools_count(void) { return 2; }

const char *MemoryPools_name(int pool) {
    switch (pool) {
    case 0:
        return "Jade Young Generation";
    case 1:
        return "Jade Old Generation";
    default:
        return NULL;
    }
}

void MemoryPools_measure(PoolUsage *usage, bool lock) {
    (void)lock;
    uint64_t youngRegions =
        atomic_load_explicit(&jadeHeap.youngRegionCount, memory_order_relaxed);
    uint64_t oldRegions =
        atomic_load_explicit(&jadeHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&jadeHeap.humongousRegionCount,
                             memory_order_relaxed);
    uint64_t freeRegions =
        atomic_load_explicit(&jadeHeap.freeRegionCount, memory_order_relaxed);

    usage[0].used = youngRegions * jadeHeap.regionSize;
    usage[0].committed = (youngRegions + freeRegions / 2) * jadeHeap.regionSize;
    usage[1].used = oldRegions * jadeHeap.regionSize;
    usage[1].committed =
        (oldRegions + (freeRegions - freeRegions / 2)) * jadeHeap.regionSize;
}

void MemoryPools_startCollection(void) {}
void MemoryPools_endCollection(void) {}

void MemoryPools_collectionUsage(PoolUsage *usage) {
    MemoryPools_measure(usage, false);
}

#endif // SCALANATIVE_GC_JADE

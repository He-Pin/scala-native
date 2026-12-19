#ifndef JADE_HEAP_H
#define JADE_HEAP_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/ThreadUtil.h"
#include "shared/GCHooks.h"
#include "objectHeader.h"
#include "JadeConstants.h"
#include "JadeBitmap.h"
#include "JadeCRDT.h"
#include "JadeRegion.h"
#include "JadeGrouping.h"
#include "JadeWorkQueue.h"
#include "JadeMutator.h"

// Custom roots (compatible with scalanative_GC_add_roots / remove_roots).
typedef struct JadeRootNode {
    void *low;
    void *high;
    struct JadeRootNode *next;
} JadeRootNode;

typedef struct JadeCustomRoots {
    mutex_t lock;
    JadeRootNode *head;
} JadeCustomRoots;

// WeakSlots regions registered outside the heap (e.g. GC.WeakSlots).
typedef struct JadeWeakSlotRegion {
    void **slots;
    size_t count;
} JadeWeakSlotRegion;

// GC phase state machine.
typedef enum JadeGCPhase {
    JADE_PHASE_IDLE = 0,
    JADE_PHASE_YOUNG_EVAC = 1,
    JADE_PHASE_OLD_MARK = 2,
    JADE_PHASE_OLD_BUILD_RSET = 3,
    JADE_PHASE_OLD_EVAC_GROUP = 4,
    JADE_PHASE_FULL_STW = 5
} JadeGCPhase;

// Parallel worker task kind dispatched to the Jade GC worker pool.
typedef enum JadeWorkerTask {
    JADE_TASK_NONE = 0,
    JADE_TASK_YOUNG_EVAC = 1,
    JADE_TASK_OLD_MARK = 2,
    JADE_TASK_OLD_BUILD_RSET = 3,
    JADE_TASK_OLD_EVAC_GROUP = 4,
    JADE_TASK_OLD_UPDATE_REFS = 5,
    JADE_TASK_FULL_MARK = 6
} JadeWorkerTask;

// Per-region young evacuation state flag in cset_table:
// 0 = not in CSet
// 1 = in Young CSet (evacuate to Survivor or promote to Old)
// 2 = in Old Group CSet (evacuate to Old)
#define JADE_CSET_NONE ((uint8_t)0)
#define JADE_CSET_YOUNG ((uint8_t)1)
#define JADE_CSET_OLD ((uint8_t)2)

typedef struct JadeHeap {
    // Contiguous virtual address space for all regions.
    uintptr_t heapBase;
    size_t heapMaxBytes;
    _Atomic(size_t) heapCommittedBytes;

    uint32_t regionShift;
    size_t regionSize;
    uint32_t maxRegions;
    _Atomic(uint32_t) committedRegions;

    // Metadata tables (contiguous virtual mappings).
    JadeRegion *regions;
    // Fast-path CSet byte table indexed by region ID (exported to LLVM LVB).
    uint8_t *csetTable;
    // Fast-path 512B dirty card table (exported to LLVM post-write barrier).
    // Doubles as old-to-young RSet and incremental cross-group write tracker.
    uint8_t *cardTable;
    // Snapshot of dirty cards taken at cycle start for concurrent scanning.
    uint8_t *cardSnapshot;
    // Accumulated incremental dirty cards during multi-round old evacuation
    // (captures mutator writes occurring between old mark end and group k
    // evac).
    uint8_t *oldDeltaCards;
    size_t cardCount;

    // Object-start bitmap: 1 bit per 8-byte granule (1.56% of heap).
    // Set on every published object; enables exact interior pointer resolution,
    // exact card object iteration, and zero-garbage CAS-loss rollback.
    JadeBitmap allocBitmap;
    // Live bitmap for Old concurrent marking: 1 bit per 8-byte granule (1.56%).
    JadeBitmap liveBitmap;
    // Permanent object pin bitmap: 1 bit per 8-byte granule.
    JadeBitmap pinBitmap;
    // Group-wise remembered sets: JADE_MAX_GROUPS x (1 bit per 512B card =
    // 0.39%).
    JadeBitmap groupRSets[JADE_MAX_GROUPS];
    // Global Cross-Region Discover Table: 4 bytes per 512B card = 0.78%.
    JadeCRDT crdt;

    // Region pool lock & free list.
    mutex_t regionLock;
    uint32_t freeListHead;
    atomic_uint_fast32_t freeRegionCount;
    atomic_uint_fast32_t youngRegionCount;
    atomic_uint_fast32_t oldRegionCount;
    atomic_uint_fast32_t humongousRegionCount;

    // Active GC phase & concurrency controls.
    mutex_t gcCycleLock;
    atomic_int phase;
    atomic_bool youngGcActive;
    atomic_bool oldGcActive;
    atomic_bool oldMarkingActive;
    atomic_bool oldGroupEvacActive;
    atomic_bool chasingMode;
    atomic_int currentOldGroup;
    atomic_uint_fast64_t youngGcCount;
    atomic_uint_fast64_t oldGcCount;
    atomic_uint_fast64_t fullGcCount;
    atomic_uint_fast64_t stalledMutators;

    // Parallel work queues.
    JadeWorkQueue youngWorkQueue;
    JadeWorkQueue oldMarkQueue;
    JadeWorkQueue satbQueue;
    JadeWorkQueue youngWeakRefQueue;
    JadeWorkQueue oldWeakRefQueue;

    // Conservative/unbarriered objects list (BlobArrays & ObjectTracer owners)
    // tracked so minor cycles always scan old blob arrays / tracers.
    mutex_t specialObjectsLock;
    Object **specialObjects;
    size_t specialObjectCount;
    size_t specialObjectCap;

    // Grouping plan for current Old GC cycle.
    JadeGroupPlan groupPlan;

    // Historical metrics for Algorithm 2 (free space estimation).
    double promotionRateBytesPerSec;
    double estimatedOldGcTimeSec;
    uint64_t lastYoungGcTimeNs;
    atomic_uint_fast64_t youngPromotedBytes;
    atomic_uint_fast64_t youngEvacCopiedBytes;

    // Configuration parameters (from GarbageCollectorConfig & env vars).
    size_t minHeapSize;
    size_t maxHeapSize;
    double liveThreshold;
    double youngRatio;
    double oldTriggerRatio;
    double youngTriggerRatio;
    uint32_t maxGroups;
    int normalGcThreads;
    int chasingGcThreads;

    // Worker pool (supports normal concurrency + chasing mode core burst).
    int totalWorkerCount;
    atomic_bool workersShutdown;
    mutex_t taskDispatchLock;
    pthread_mutex_t workerLock;
    pthread_cond_t workerWakeCond;
    pthread_cond_t workerDoneCond;
    int activeTask;
    uint64_t taskEpoch;
    int targetWorkersForTask;
    int runningWorkersForTask;
    atomic_uint_fast32_t taskCursor;
    uint32_t taskLimit;
    thread_t workerThreads[JADE_MAX_GC_THREADS];

    // Background coordinator thread for asynchronous concurrent GC cycles.
    bool bgThreadStarted;
    atomic_bool bgShutdown;
    atomic_bool bgRequestYoung;
    atomic_bool bgRequestOld;
    pthread_mutex_t bgLock;
    pthread_cond_t bgWakeCond;
    pthread_cond_t bgDoneCond;
    thread_t bgThread;

    // Custom roots & weak slots & object tracer hook.
    JadeCustomRoots customRoots;
    atomic_flag weakSlotsLock;
    JadeWeakSlotRegion *weakSlotRegions;
    size_t weakSlotRegionCount;
    size_t weakSlotRegionCap;
    _Atomic(GC_ObjectTracerFn *) objectTracer;

    // Weak reference collected callback.
    _Atomic(WeakReferencesCollectedCallback) weakRefCallback;
    atomic_bool weakRefsCollectedPending;
    atomic_bool clearSoftReferences;

    // Cycle counters for statistics & JMX.
    bool initialized;
} JadeHeap;

extern JadeHeap jadeHeap;

// LLVM barrier fast-path exported globals (defined in JadeBarrier.c).
extern uintptr_t scalanative_GC_jade_heap_base;
extern size_t scalanative_GC_jade_heap_size;
extern uint8_t *scalanative_GC_jade_cset_table;
extern uint8_t *scalanative_GC_jade_card_table;
extern size_t scalanative_GC_jade_region_shift;
extern uint8_t scalanative_GC_jade_marking_active;

// Inline address helpers.
static inline bool JadeHeap_ContainsAddr(const JadeHeap *heap, uintptr_t addr) {
    return (addr - heap->heapBase) < heap->heapMaxBytes;
}

static inline bool JadeHeap_ContainsPtr(const JadeHeap *heap, const void *ptr) {
    return JadeHeap_ContainsAddr(heap, (uintptr_t)ptr);
}

static inline uint32_t JadeHeap_RegionIndex(const JadeHeap *heap,
                                            uintptr_t addr) {
    return (uint32_t)((addr - heap->heapBase) >> heap->regionShift);
}

static inline JadeRegion *JadeHeap_RegionForAddr(JadeHeap *heap,
                                                 uintptr_t addr) {
    return &heap->regions[JadeHeap_RegionIndex(heap, addr)];
}

static inline size_t JadeHeap_GranuleIndex(const JadeHeap *heap,
                                           uintptr_t addr) {
    return (size_t)((addr - heap->heapBase) >> JADE_BITMAP_GRANULARITY_SHIFT);
}

static inline size_t JadeHeap_CardIndex(const JadeHeap *heap, uintptr_t addr) {
    return (size_t)((addr - heap->heapBase) >> JADE_CARD_SHIFT);
}

static inline uintptr_t JadeHeap_AddrForGranule(const JadeHeap *heap,
                                                size_t granule) {
    return heap->heapBase + (granule << JADE_BITMAP_GRANULARITY_SHIFT);
}

static inline uintptr_t JadeHeap_AddrForCard(const JadeHeap *heap,
                                             size_t cardIdx) {
    return heap->heapBase + (cardIdx << JADE_CARD_SHIFT);
}

static inline uint32_t JadeHeap_CommittedRegions(const JadeHeap *heap) {
    return atomic_load_explicit(&heap->committedRegions, memory_order_acquire);
}

static inline size_t JadeHeap_CommittedCards(const JadeHeap *heap) {
    return ((size_t)JadeHeap_CommittedRegions(heap))
           << (heap->regionShift - JADE_CARD_SHIFT);
}

static inline size_t JadeHeap_CommittedGranules(const JadeHeap *heap) {
    return ((size_t)JadeHeap_CommittedRegions(heap))
           << (heap->regionShift - JADE_BITMAP_GRANULARITY_SHIFT);
}

// Heap lifecycle & region management (implemented in JadeHeap.c).
void JadeHeap_Init(JadeHeap *heap, size_t minHeapSize, size_t maxHeapSize);
void JadeHeap_Shutdown(JadeHeap *heap);
JadeRegion *JadeHeap_AllocRegion(JadeHeap *heap, JadeRegionState newState,
                                 uint8_t age, bool allowReserve);
JadeRegion *JadeHeap_AllocHumongousRegions(JadeHeap *heap, uint32_t span);
void JadeHeap_FreeRegion(JadeHeap *heap, uint32_t regionId);
void JadeHeap_FreeHumongous(JadeHeap *heap, uint32_t startRegionId);
bool JadeHeap_TryGrow(JadeHeap *heap, uint32_t additionalRegions);

// Object allocation APIs.
void *JadeHeap_AllocSmall(JadeHeap *heap, Rtti *rtti, size_t alignedSize);
void *JadeHeap_AllocLarge(JadeHeap *heap, Rtti *rtti, size_t alignedSize);
void *JadeHeap_AllocArray(JadeHeap *heap, Rtti *rtti, size_t length,
                          size_t stride, size_t alignedSize);
void *JadeHeap_AllocCopy(JadeHeap *heap, JadeAllocBuffer *plab,
                         JadeRegionState targetState, uint8_t targetAge,
                         size_t alignedSize, bool allowReserve);
void JadeHeap_UndoCopy(JadeHeap *heap, JadeAllocBuffer *plab, void *copy,
                       size_t alignedSize);

// Exact object lookup via allocBitmap (supports interior pointers).
Object *JadeHeap_FindObjectContaining(JadeHeap *heap, uintptr_t addr);
void JadeHeap_RegisterSpecialObject(JadeHeap *heap, Object *obj);

// Custom roots & weak slots.
bool JadeHeap_AddCustomRoots(JadeHeap *heap, void *low, void *high);
void JadeHeap_RemoveCustomRoots(JadeHeap *heap, void *low, void *high);
bool JadeHeap_RegisterWeakSlots(JadeHeap *heap, void **slots, size_t count);
void JadeHeap_UnregisterWeakSlots(JadeHeap *heap, void **slots);

// Parallel worker dispatch (supports chasing mode dynamic burst).
void JadeHeap_RunParallelTask(JadeHeap *heap, JadeWorkerTask task,
                              uint32_t workUnits, bool useChasingThreads);
void JadeHeap_EnterChasingMode(JadeHeap *heap);
void JadeHeap_LeaveChasingMode(JadeHeap *heap);
void JadeHeap_RequestAsyncGC(JadeHeap *heap, bool needYoung, bool needOld);

#endif // JADE_HEAP_H

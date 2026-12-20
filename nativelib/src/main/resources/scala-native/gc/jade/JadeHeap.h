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
    JADE_TASK_FULL_MARK = 6,
    JADE_TASK_YOUNG_WEAK_PROC = 7,
    JADE_TASK_OLD_WEAK_PROC = 8
} JadeWorkerTask;

// Concurrent WeakReference processing bitmask flags (Paper Section 4.4).
// 2-bit independent flags ensure Young and Old weak processing never clobber
// each other and allow scalanative_GC_jade_weak_ref_get / refers_to to prevent
// resurrection of unmarked/unforwarded dying referents outside STW.
#define JADE_WEAK_PROC_NONE ((uint8_t)0)
#define JADE_WEAK_PROC_YOUNG ((uint8_t)1)
#define JADE_WEAK_PROC_OLD ((uint8_t)2)

// Per-region young evacuation state flag in cset_table:
// 0 = not in CSet
// 1 = in Young CSet (evacuate to Survivor or promote to Old)
// 2 = in Old Group CSet (evacuate to Old)
#define JADE_CSET_NONE ((uint8_t)0)
#define JADE_CSET_YOUNG ((uint8_t)1)
#define JADE_CSET_OLD ((uint8_t)2)

struct JadeHeap;

typedef struct JadeWorkerSlot {
    struct JadeHeap *heap;
    int id;
} JadeWorkerSlot;

typedef struct JadeHeap {
    // -------------------------------------------------------------------------
    // Startup-immutable geometry & fast-path barrier/lookup tables
    // -------------------------------------------------------------------------
    uintptr_t heapBase;
    size_t heapMaxBytes;
    uint32_t regionShift;
    size_t regionSize;
    uint32_t maxRegions;
    size_t granuleCount;
    size_t cardCount;

    JadeRegion *regions;
    // Fast-path CSet byte table indexed by region ID (exported to LLVM LVB).
    uint8_t *csetTable;
    // Fast-path 512B dirty card table (exported to LLVM post-write barrier).
    // Doubles as old-to-young RSet and incremental cross-group write tracker.
    uint8_t *cardTable;
    // Object-start bitmap: 1 bit per 8-byte granule (1.56% of heap).
    // Set on every published object; enables exact interior pointer resolution,
    // exact card object iteration, and zero-garbage CAS-loss rollback.
    JadeBitmap allocBitmap;
    // Permanent object pin bitmap: 1 bit per 8-byte granule.
    JadeBitmap pinBitmap;

    // Configuration parameters (from GarbageCollectorConfig & env vars).
    size_t minHeapSize;
    size_t maxHeapSize;
    double liveThreshold;
    double youngRatio;
    double oldTriggerRatio;
    double youngTriggerRatio;
    bool youngTriggerExplicit;
    uint32_t maxGroups;

    // Lazily mapped GC-only auxiliary tables (deferred out of
    // scalanative_GC_init so short-lived / young-only workloads avoid
    // unnecessary mmaps and faults).
    mutex_t metadataLock;
    atomic_bool youngMetadataReady;
    atomic_bool oldMetadataReady;
    // Snapshot of dirty cards taken at Young GC start for concurrent scanning.
    uint8_t *cardSnapshot;
    // Accumulated incremental dirty cards during multi-round old evacuation
    // (captures mutator writes occurring between old mark end and group k
    // evac).
    uint8_t *oldDeltaCards;
    // Live bitmap for Old/Full marking: 1 bit per 8-byte granule (1.56%).
    JadeBitmap liveBitmap;
    // Group-wise remembered sets: JADE_MAX_GROUPS x (1 bit per 512B card =
    // 0.39%), lazily mapped per active group in Old GC Phase 3.
    JadeBitmap groupRSets[JADE_MAX_GROUPS];
    // Global Cross-Region Discover Table: 4 bytes per 512B card = 0.78%.
    JadeCRDT crdt;

    // -------------------------------------------------------------------------
    // Cache-line isolated region pool, free list & emergency OOM reserve
    // -------------------------------------------------------------------------
    _Alignas(JADE_CACHE_LINE_SIZE) _Atomic(size_t) heapCommittedBytes;
    _Atomic(uint32_t) committedRegions;
    mutex_t regionLock;
    uint32_t freeListHead;
    atomic_uint_fast32_t freeRegionCount;
    atomic_uint_fast32_t youngRegionCount;
    atomic_uint_fast32_t oldRegionCount;
    atomic_uint_fast32_t humongousRegionCount;
    atomic_uint_fast32_t emergencyRegionId;
    atomic_bool emergencyClaimed;
    // Shared active To-Space copy regions reused across GC cycles & workers so
    // small promotions pack densely instead of wasting a 1MB region per cycle.
    atomic_uint_fast32_t activeOldCopyRegionId;
    atomic_uint_fast32_t activeSurvivorCopyRegionId;

    // -------------------------------------------------------------------------
    // Cache-line isolated active GC phase & concurrency controls
    // -------------------------------------------------------------------------
    _Alignas(JADE_CACHE_LINE_SIZE) mutex_t gcCycleLock;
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
    atomic_uint_fast64_t coRunYoungDuringOldMarkCount;
    atomic_uint_fast64_t stalledMutators;
    // Monotonically flips false -> true on the first region free/recycle.
    // While false (e.g. Young GC #1), zero stale recycled-region pointers can
    // exist anywhere in the heap.
    atomic_bool hasRecycledRegions;

    // -------------------------------------------------------------------------
    // Cache-line isolated parallel work queues (PR #5792: prevent cross-queue
    // false sharing when Young GC, Old Marking, and mutator SATB flushes
    // co-run)
    // -------------------------------------------------------------------------
    _Alignas(JADE_CACHE_LINE_SIZE) JadeWorkQueue youngWorkQueue;
    _Alignas(JADE_CACHE_LINE_SIZE) JadeWorkQueue oldMarkQueue;
    _Alignas(JADE_CACHE_LINE_SIZE) JadeWorkQueue satbQueue;
    _Alignas(JADE_CACHE_LINE_SIZE) JadeWorkQueue youngWeakRefQueue;
    _Alignas(JADE_CACHE_LINE_SIZE) JadeWorkQueue oldWeakRefQueue;

    // -------------------------------------------------------------------------
    // Cache-line isolated evacuation byte counters & Algorithm 2 metrics
    // -------------------------------------------------------------------------
    _Alignas(JADE_CACHE_LINE_SIZE) atomic_uint_fast64_t youngPromotedBytes;
    atomic_uint_fast64_t youngEvacCopiedBytes;
    atomic_uint_fast64_t promotionRateBps;
    atomic_uint_fast64_t estimatedOldGcNs;
    uint64_t lastYoungGcTimeNs;
    atomic_uint_fast32_t oldTriggerMinRegions;
    // Adaptive Young GC pacing statistics (atomic, lock-free reads from
    // CheckTriggers): survival EWMA/peak in permille (0..1000), allocation
    // velocity (bytes/sec), and recent Young GC cycle duration (ns).
    atomic_uint_fast64_t youngAllocatedRegions;
    uint64_t lastYoungAllocatedRegions;
    atomic_uint_fast64_t youngSurvivalPermille;
    atomic_uint_fast64_t youngSurvivalPeakPermille;
    atomic_uint_fast64_t youngAllocRateBps;
    atomic_uint_fast64_t estimatedYoungGcNs;
    atomic_uint_fast64_t maxRecentYoungGcNs;

    // Conservative/unbarriered objects list (BlobArrays & ObjectTracer owners)
    // tracked so minor cycles always scan old blob arrays / tracers.
    mutex_t specialObjectsLock;
    Object **specialObjects;
    size_t specialObjectCount;
    size_t specialObjectCap;

    // Grouping plan for current Old GC cycle.
    JadeGroupPlan groupPlan;

    // -------------------------------------------------------------------------
    // Lazy worker pool (normal concurrency + on-demand chasing mode core burst)
    // -------------------------------------------------------------------------
    _Alignas(JADE_CACHE_LINE_SIZE) int envGcThreads;
    int normalGcThreads;
    int chasingGcThreads;
    atomic_bool threadCountsResolved;
    mutex_t workerSpawnLock;
    atomic_bool workerSpawnFailed;
    int spawnedWorkerCount;
    atomic_int totalWorkerCount;
    atomic_bool workersShutdown;
    mutex_t taskDispatchLock;
    pthread_mutex_t workerLock;
    pthread_cond_t workerWakeCond;
    pthread_cond_t workerDoneCond;
    int activeTask;
    uint64_t taskEpoch;
    int targetWorkersForTask;
    int runningWorkersForTask;
    JadeWorkerSlot workerSlots[JADE_MAX_GC_THREADS];
    thread_t workerThreads[JADE_MAX_GC_THREADS];

    // Cooperative pause handshake for concurrent Old Phase 1 marking workers
    // so co-running Young GC (Paper Section 4.1 & 5.6) can safely rewrite and
    // prune oldMarkQueue / satbQueue / oldWeakRefQueue at Finish-Young STW
    // before reclaiming Young CSet regions.
    pthread_mutex_t oldMarkPauseLock;
    pthread_cond_t oldMarkPauseCond;
    atomic_bool oldMarkPauseRequested;
    int oldMarkActiveWorkers;
    int oldMarkPausedWorkers;

    // Cache-line isolated parallel work cursor (contended across active
    // workers), plus dedicated Young card-scan cursor so Young GC can co-run
    // even when Old GC holds taskDispatchLock during Phases 1-3.
    _Alignas(JADE_CACHE_LINE_SIZE) atomic_uint_fast32_t taskCursor;
    uint32_t taskLimit;
    _Alignas(JADE_CACHE_LINE_SIZE) atomic_uint_fast32_t youngCardCursor;
    uint32_t youngCardLimit;

    // -------------------------------------------------------------------------
    // Lazy background coordinator thread for asynchronous concurrent GC cycles
    // -------------------------------------------------------------------------
    _Alignas(JADE_CACHE_LINE_SIZE) atomic_uint_fast8_t bgInitState;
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

    bool initialized;
} JadeHeap;

extern JadeHeap jadeHeap;

// Single cache-line barrier state exported to LLVM-generated fast paths
// (defined in JadeBarrier.c). Packing all barrier globals into one struct
// reduces per-function ARM64/x86_64 global address materialization from 7
// adrp/LEA instructions to 1 base pointer.
// Field layout MUST match `Lower.GCJadeStateStructTy` in Lower.scala.
typedef struct JadeBarrierState {
    uint8_t evacActive;    // field 0: 1 while Young/Old evacuation CSet armed
    uint8_t markingActive; // field 1: 1 while concurrent Old SATB mark active
    uint8_t weakProcFlags; // field 2: JADE_WEAK_PROC_{YOUNG,OLD} bitmask
    uintptr_t heapBase;    // field 3: startup-immutable heap base
    size_t heapSize;       // field 4: startup-immutable heap reservation bytes
    size_t regionShift;    // field 5: startup-immutable log2(regionSize)
    uint8_t *csetTable;    // field 6: startup-immutable per-region CSet table
    uint8_t *cardTable;    // field 7: STW-swappable 512B dirty card table
    uint8_t
        *cardTableBias; // field 8: STW-swappable cardTable - (heapBase >> 9)
                        //          for 2-insn branchless in-heap card marks
} JadeBarrierState;

_Static_assert(sizeof(JadeBarrierState) <= 64,
               "JadeBarrierState must fit inside one 64-byte cache line");
_Static_assert(offsetof(JadeBarrierState, heapBase) == sizeof(uintptr_t),
               "JadeBarrierState layout must match NIR StructValue ABI");

extern JadeBarrierState scalanative_GC_jade_state;

#define scalanative_GC_jade_evac_active (scalanative_GC_jade_state.evacActive)
#define scalanative_GC_jade_marking_active                                     \
    (scalanative_GC_jade_state.markingActive)
#define scalanative_GC_jade_weak_proc_flags                                    \
    (scalanative_GC_jade_state.weakProcFlags)
#define scalanative_GC_jade_heap_base (scalanative_GC_jade_state.heapBase)
#define scalanative_GC_jade_heap_size (scalanative_GC_jade_state.heapSize)
#define scalanative_GC_jade_region_shift (scalanative_GC_jade_state.regionShift)
#define scalanative_GC_jade_cset_table (scalanative_GC_jade_state.csetTable)
#define scalanative_GC_jade_card_table (scalanative_GC_jade_state.cardTable)
#define scalanative_GC_jade_card_table_bias                                    \
    (scalanative_GC_jade_state.cardTableBias)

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

// Dynamic evacuation reserve: 6.25% of committed regions (minimum 2 regions)
// when committed heap cannot grow further, or minimum 2 regions while heap
// still has growth headroom, ensuring concurrent Young / Old Group evacuation
// always has To-Space headroom before mutators stall.
static inline uint32_t JadeHeap_MinFreeReserveRegions(const JadeHeap *heap) {
    uint32_t committed = JadeHeap_CommittedRegions(heap);
    if (committed < heap->maxRegions) {
        return JADE_MIN_FREE_RESERVE_REGIONS;
    }
    uint32_t scaled = committed >> 4; // 6.25%
    return scaled > JADE_MIN_FREE_RESERVE_REGIONS
               ? scaled
               : JADE_MIN_FREE_RESERVE_REGIONS;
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
void JadeHeap_AfterForkChild(JadeHeap *heap);
void JadeHeap_EnsureYoungMetadata(JadeHeap *heap);
void JadeHeap_EnsureOldMetadata(JadeHeap *heap);
bool JadeHeap_EnsureGroupRSet(JadeHeap *heap, uint32_t groupIdx);
void JadeHeap_RefillEmergencyReserve(JadeHeap *heap);
__attribute__((noreturn)) void JadeHeap_ThrowOutOfMemory(JadeHeap *heap);
JadeRegion *JadeHeap_AllocRegion(JadeHeap *heap, JadeRegionState newState,
                                 uint8_t age, bool allowReserve);
JadeRegion *JadeHeap_AllocHumongousRegions(JadeHeap *heap, uint32_t span);
void JadeHeap_FreeRegion(JadeHeap *heap, uint32_t regionId);
void JadeHeap_FreeHumongous(JadeHeap *heap, uint32_t startRegionId);
bool JadeHeap_TryGrow(JadeHeap *heap, uint32_t additionalRegions);
void JadeHeap_AccountRegionStateChange(JadeHeap *heap, JadeRegionState oldState,
                                       JadeRegionState newState);
void JadeHeap_DecayFreeRegions(JadeHeap *heap);
void JadeHeap_NotifyGcProgress(JadeHeap *heap);
void JadeHeap_RunYoungEvacTask(JadeHeap *heap, uint32_t snapshotCards);
void JadeHeap_RunYoungWeakProcTask(JadeHeap *heap);

// Object allocation APIs.
JADE_BARRIER_SLOW_PATH NOINLINE void *
JadeHeap_AllocSmallSlow(Rtti *rtti, size_t alignedSize);
JADE_BARRIER_SLOW_PATH NOINLINE void *JadeHeap_AllocSlow(Rtti *rtti,
                                                         size_t alignedSize);
JADE_BARRIER_SLOW_PATH NOINLINE void *
JadeHeap_AllocArraySlow(Rtti *rtti, size_t length, size_t stride);
JADE_BARRIER_SLOW_PATH NOINLINE void *
JadeHeap_CopyOfRefsSlow(Rtti *arrcls, void *srcObj, size_t srcPos,
                        size_t copyLen, size_t newLen);
void *JadeHeap_AllocSmall(JadeHeap *heap, Rtti *rtti, size_t alignedSize);
void *JadeHeap_AllocLarge(JadeHeap *heap, Rtti *rtti, size_t alignedSize);
void *JadeHeap_AllocArray(JadeHeap *heap, Rtti *rtti, size_t length,
                          size_t stride, size_t alignedSize);
void *JadeHeap_AllocCopy(JadeHeap *heap, JadeAllocBuffer *plab,
                         JadeRegionState targetState, uint8_t targetAge,
                         size_t alignedSize, bool allowReserve);
void JadeHeap_UndoCopy(JadeHeap *heap, JadeAllocBuffer *plab, void *copy,
                       size_t alignedSize);
void JadeHeap_RetirePlab(JadeHeap *heap, JadeAllocBuffer *plab);

// Exact object lookup via allocBitmap (supports interior pointers).
Object *JadeHeap_FindObjectContaining(JadeHeap *heap, uintptr_t addr);
void JadeHeap_EnsureRegionBitmapMaterialized(JadeHeap *heap, uint32_t regionId);
// Non-blocking variant for parallel GC workers: returns true if the region's
// allocBitmap is now JADE_BM_FULL (either already full or materialized by this
// thread), or false if another worker is currently materializing it so the
// caller can defer this region's cards and do other work instead of spinning.
bool JadeHeap_TryEnsureRegionBitmapMaterialized(JadeHeap *heap,
                                                uint32_t regionId);
bool JadeHeap_VerifyObjectStartInSlice(JadeHeap *heap, uint32_t regionId,
                                       const Object *obj);
void JadeHeap_RegisterSpecialObject(JadeHeap *heap, Object *obj);
void JadeHeap_RegisterSpecialObjectUnique(JadeHeap *heap, Object *obj);

// Returns true if `obj` is a valid published object start.
// Old, Survivor, and Humongous regions maintain full per-object allocBitmap
// coverage; retired Young regions materialize per-object bits on first demand.
static inline bool JadeHeap_IsValidObjectStart(JadeHeap *heap,
                                               const Object *obj) {
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (JADE_ALLOC_ALIGNMENT - 1)) != 0 ||
        !JadeHeap_ContainsAddr(heap, addr)) {
        return false;
    }
    uint32_t rIdx = JadeHeap_RegionIndex(heap, addr);
    if (rIdx >= JadeHeap_CommittedRegions(heap)) {
        return false;
    }
    JadeRegion *r = &heap->regions[rIdx];
    JadeRegionState st =
        (JadeRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (st == JADE_REGION_FREE || st == JADE_REGION_RESERVED ||
        st == JADE_REGION_HUMONGOUS_CONT) {
        return false;
    }
    if (UNLIKELY(atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                 JADE_BM_FULL)) {
        return JadeHeap_VerifyObjectStartInSlice(heap, rIdx, obj);
    }
    return JadeBitmap_Test(&heap->allocBitmap,
                           JadeHeap_GranuleIndex(heap, addr));
}

// Custom roots & weak slots.
bool JadeHeap_AddCustomRoots(JadeHeap *heap, void *low, void *high);
void JadeHeap_RemoveCustomRoots(JadeHeap *heap, void *low, void *high);
bool JadeHeap_RegisterWeakSlots(JadeHeap *heap, void **slots, size_t count);
void JadeHeap_UnregisterWeakSlots(JadeHeap *heap, void **slots);

// Parallel worker dispatch (supports lazy init & chasing mode dynamic burst).
bool JadeHeap_EnsureBgCoordinator(JadeHeap *heap);
void JadeHeap_EnsureWorkersForTask(JadeHeap *heap, bool useChasingThreads);
void JadeHeap_RunParallelTask(JadeHeap *heap, JadeWorkerTask task,
                              uint32_t workUnits, bool useChasingThreads);
void JadeHeap_EnterChasingMode(JadeHeap *heap);
void JadeHeap_LeaveChasingMode(JadeHeap *heap);
void JadeHeap_RequestAsyncGC(JadeHeap *heap, bool needYoung, bool needOld);

#endif // JADE_HEAP_H

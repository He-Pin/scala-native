// Helix GC C tests: embedded/No-MMU, BoxedPtr, Caffeine striping/MPSC/decay,
// Wave C7 (Tests 66-74).
#include "helix_test_common.h"
#include "HelixAllocProfile.h"
#include "HelixTrace.h"
#ifdef __APPLE__
#include <TargetConditionals.h>
#endif
#ifndef HELIX_TEST_HAS_TSAN
#if defined(__SANITIZE_THREAD__)
#define HELIX_TEST_HAS_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define HELIX_TEST_HAS_TSAN 1
#endif
#endif
#endif
#if defined(__SANITIZE_ADDRESS__)
#define HELIX_TEST_HAS_ASAN_OR_LSAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(leak_sanitizer)
#define HELIX_TEST_HAS_ASAN_OR_LSAN 1
#endif
#endif

// Memory that a test hands to the collector as the heap of a device.
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
// It has to be in reach of the references.
#define DEVICE_MEMORY_HEADER ((size_t)64U << 10U)

static void *deviceMemoryAlloc(size_t size) {
    const HelixBackingStore *os = HelixBackingStore_DefaultOS();
    void *raw = NULL;
    size_t rawSize = 0U;
    uint8_t *mem = (uint8_t *)os->reserve(
        os->ctx, size + DEVICE_MEMORY_HEADER, HELIX_ALLOC_ALIGNMENT,
        HELIX_BACKING_HEAP, false, "device memory", &raw, &rawSize);
    assert(mem != NULL && mem == raw);
    *(size_t *)mem = rawSize;
    return mem + DEVICE_MEMORY_HEADER;
}

static void deviceMemoryFree(void *ptr) {
    const HelixBackingStore *os = HelixBackingStore_DefaultOS();
    void *raw = (uint8_t *)ptr - DEVICE_MEMORY_HEADER;
    const size_t rawSize = *(size_t *)raw;
    os->unmap(os->ctx, raw, rawSize, raw, rawSize);
}
#else
static void *deviceMemoryAlloc(size_t size) { return malloc(size); }
static void deviceMemoryFree(void *ptr) { free(ptr); }
#endif

// =============================================================================
// Test 66: Wave 3.2 Pluggable No-MMU Backing Store (Contiguous SRAM Arena &
// Playdate-Style Universal realloc(ptr, size) Adapter)
// =============================================================================
typedef struct Test66PlaydateReallocState {
    size_t allocCalls;
    size_t freeCalls;
    size_t zeroSizeNullCalls;
} Test66PlaydateReallocState;

static void *test66PlaydateRealloc(void *userCtx, void *ptr, size_t size) {
    Test66PlaydateReallocState *st = (Test66PlaydateReallocState *)userCtx;
    if (ptr == NULL && size == 0U) {
        st->zeroSizeNullCalls++;
        assert(false); // Playdate SDK forbids realloc(NULL, 0)
    }
    if (size == 0U) {
        st->freeCalls++;
        deviceMemoryFree(ptr);
        return NULL;
    }
    st->allocCalls++;
    assert(ptr == NULL); // The collector never resizes a slice
    void *mem = deviceMemoryAlloc(size);
    if (mem != NULL) {
        // Poison freshly returned SRAM to prove HelixBackingStore zeroes every
        // reserved slice before HelixHeap_Init / Ensure*Metadata consumes it.
        memset(mem, 0x5A, size);
    }
    return mem;
}

static void resetCurrentMutatorForHeapReinit(void) {
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        HelixMutatorThread_RetireBuffers(self);
        __atomic_store_n(&self->tlab.cursor, 0U, __ATOMIC_RELAXED);
        self->tlab.limit = 0U;
        __atomic_store_n(&self->tlab.spanStart, 0U, __ATOMIC_RELAXED);
        self->tlab.regionId = UINT32_MAX;
        self->tlab.nextPlabSize = 0U;
        self->satb.count = 0U;
        self->specialBufCount = 0U;
        self->oldLvbBuf.count = 0U;
        atomic_store_explicit(&self->allocatedBytes, 0ULL,
                              memory_order_relaxed);
    }
}

static void shutdownAndReinitHeapForWave32(const HelixBackingStore *store,
                                           size_t minHeapBytes,
                                           size_t maxHeapBytes) {
    quiesceBgGcBegin();
    resetCurrentMutatorForHeapReinit();
    quiesceBgGcEnd();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    HelixBackingStore_SetDefault(store);
    HelixHeap_Init(&helixHeap, minHeapBytes, maxHeapBytes);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
}

static NOINLINE void allocWave32DyingWeakRef(_Atomic(uintptr_t) *weakDeadRoot,
                                             uint64_t id) {
    // Allocate the dying weak referent in an isolated callee frame so ASan -O1
    // cannot retain a stale stack slot for `dying` across the parent's GC
    // calls.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dying = allocNode(id);
    TestWeakRef *wd = (TestWeakRef *)helixLoadRef(weakDeadRoot);
    helixStoreRef((HelixAtomicRef_t *)&wd->referent, dying);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void populateWave32NoMmuGraph(_Atomic(uintptr_t) *rootArr,
                                              _Atomic(uintptr_t) *weakLiveRoot,
                                              _Atomic(uintptr_t) *weakDeadRoot,
                                              _Atomic(uintptr_t) *humRoot,
                                              size_t count, size_t humBytes,
                                              uint64_t idBase) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)count, sizeof(HelixRef_t));
    assert(arr != NULL);
    helixStoreRef(rootArr, arr);

    TestWeakRef *wrLive = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestWeakRef *wrDead = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wrLive != NULL && wrDead != NULL);
    helixStoreRef(weakLiveRoot, wrLive);
    helixStoreRef(weakDeadRoot, wrDead);

    // Retire root-holder region so all 400 live + 1200 dead TestNodes live in
    // unpinned Young regions and genuinely evacuate Young -> Survivor -> Old.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    for (size_t i = 0U; i < count; i++) {
        TestNode *n = allocNode(idBase + (uint64_t)i);
        // Also churn 3 dead siblings per live node to force fragmentation.
        for (int g = 0; g < 3; g++) {
            (void)allocNode(idBase + 900000ULL +
                            (uint64_t)(i * 3U + (size_t)g));
        }
        ArrayHeader *aCur = (ArrayHeader *)helixLoadRef(rootArr);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aCur + 1);
        helixStoreRef(&slots[i], n);
    }
    ArrayHeader *aFinal = (ArrayHeader *)helixLoadRef(rootArr);
    HelixAtomicRef_t *fSlots = (HelixAtomicRef_t *)(aFinal + 1);
    for (size_t i = 0U; i < count; i++) {
        TestNode *cur = (TestNode *)helixLoadRef(&fSlots[i]);
        TestNode *peer = (TestNode *)helixLoadRef(&fSlots[(i + 7U) % count]);
        helixStoreRef((HelixAtomicRef_t *)&cur->next, peer);
    }
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)humBytes, 1U);
    assert(hum != NULL);
    uint8_t *hb = (uint8_t *)(hum + 1);
    hb[0] = 0x32U;
    hb[humBytes - 1U] = 0x66U;
    helixStoreRef(humRoot, hum);

    ArrayHeader *aLive = (ArrayHeader *)helixLoadRef(rootArr);
    HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(aLive + 1);
    TestWeakRef *wl = (TestWeakRef *)helixLoadRef(weakLiveRoot);
    helixStoreRef((HelixAtomicRef_t *)&wl->referent, helixLoadRef(&lSlots[0]));

    // Put dying weak referent in its own fresh unpinned region.
    allocWave32DyingWeakRef(weakDeadRoot, idBase + 888888ULL);
}

static NOINLINE void verifyWave32NoMmuGraph(
    _Atomic(uintptr_t) *rootArr, _Atomic(uintptr_t) *weakLiveRoot,
    _Atomic(uintptr_t) *weakDeadRoot, _Atomic(uintptr_t) *humRoot, size_t count,
    size_t humBytes, uint64_t idBase, bool expectDeadCleared) {
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(rootArr);
    assert(arr != NULL && (size_t)arr->length == count);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (size_t i = 0U; i < count; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, idBase + (uint64_t)i);
        TestNode *peer = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
        verifyNode(peer, idBase + (uint64_t)((i + 7U) % count));
    }
    ArrayHeader *hum = (ArrayHeader *)helixLoadRef(humRoot);
    assert(hum != NULL && (size_t)hum->length == humBytes);
    const uint8_t *hb = (const uint8_t *)(hum + 1);
    assert(hb[0] == 0x32U && hb[humBytes - 1U] == 0x66U);

    TestWeakRef *wrLive = (TestWeakRef *)helixLoadRef(weakLiveRoot);
    TestNode *liveRef = (TestNode *)scalanative_GC_helix_weak_ref_get(
        HelixObject_ReferentSlot((Object *)wrLive));
    verifyNode(liveRef, idBase);
    if (expectDeadCleared) {
        TestWeakRef *wrDead = (TestWeakRef *)helixLoadRef(weakDeadRoot);
        assert(scalanative_GC_helix_weak_ref_get(
                   HelixObject_ReferentSlot((Object *)wrDead)) == NULL);
    }
}

NOINLINE void test_wave32_nommu_backing_store_arena_and_playdate_realloc(void) {
    printf("[Test 66] Wave 3.2 Pluggable No-MMU Backing Store (SRAM Arena & "
           "Playdate realloc)...\n");

    // 1. Pure arena budget & argument validation checks.
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20, 0U) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20,
                                                          24U << 10) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20,
                                                          8U << 10) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20,
                                                          256U << 20) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(64U << 10,
                                                          64U << 10) == 0U);
    size_t rec12M64K =
        HelixBackingStore_RecommendedHeapBytesForArena(12U << 20, 64U << 10);
    assert(rec12M64K >= (8U << 20) && rec12M64K < (12U << 20) &&
           (rec12M64K % (64U << 10)) == 0U);
    size_t rec2M16K =
        HelixBackingStore_RecommendedHeapBytesForArena(2U << 20, 16U << 10);
    assert(rec2M16K >= (1U << 20) && rec2M16K < (2U << 20) &&
           (rec2M16K % (16U << 10)) == 0U);

    HelixBackingStore badStore;
    HelixBackingArena badArena;
    uint8_t tinyBuf[64];
    assert(!HelixBackingStore_InitArena(&badStore, &badArena, NULL, 1U << 20));
    assert(!HelixBackingStore_InitArena(&badStore, &badArena, tinyBuf, 64U));

    // 2. Contiguous 12 MiB Playdate-sized No-MMU SRAM Arena end-to-end.
    const size_t arenaCap = (size_t)12U << 20;
    void *sramBuf = deviceMemoryAlloc(arenaCap);
    assert(sramBuf != NULL);
    memset(sramBuf, 0xA5, arenaCap); // dirty SRAM proves zero-init invariant

    HelixBackingStore arenaStore;
    HelixBackingArena arena;
    assert(HelixBackingStore_InitArena(&arenaStore, &arena, sramBuf, arenaCap));
    unsetenv("GC_HELIX_REGION_SIZE");
    shutdownAndReinitHeapForWave32(&arenaStore, 4U << 20, 16U << 20);

    assert(helixHeap.backingStore == &arenaStore);
    assert(!helixHeap.backingStore->supportsVirtualOvercommit);
    assert(!helixHeap.backingStore->supportsPageRelease);
    assert(!helixHeap.thpEnabled && !helixHeap.thpCoalesceEnabled);
    assert(helixHeap.platform != NULL &&
           helixHeap.platform->kind == HELIX_PLATFORM_EMBEDDED_HANDHELD);
    assert(helixHeap.minHeapSize == helixHeap.maxHeapSize);
    assert(helixHeap.regionSize == ((size_t)64U << 10)); // auto 64 KiB micro
    assert(helixHeap.heapBase >= (uintptr_t)sramBuf &&
           helixHeap.heapBase + helixHeap.maxHeapSize <=
               (uintptr_t)sramBuf + arenaCap);

    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                          memory_order_release);

    static _Atomic(uintptr_t) t66ArrRoot = 0U;
    static _Atomic(uintptr_t) t66WeakLive = 0U;
    static _Atomic(uintptr_t) t66WeakDead = 0U;
    static _Atomic(uintptr_t) t66HumRoot = 0U;
    t66ArrRoot = t66WeakLive = t66WeakDead = t66HumRoot = 0U;
    scalanative_GC_add_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_add_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_add_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_add_roots(&t66HumRoot, &t66HumRoot + 1);

    // Humongous 140 KiB (> 2 * 64 KiB) + 400 live nodes + 1200 dead + WeakRefs.
    populateWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead,
                             &t66HumRoot, 400U, 140U << 10, 660000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    verifyWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead, &t66HumRoot,
                           400U, 140U << 10, 660000ULL, true);

    // 50 FPS Playdate frame-hint pacing + Old GC + no-op Decay + Full STW.
    for (int f = 0; f < 5; f++) {
        scalanative_GC_frame_hint(20000);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead, &t66HumRoot,
                           400U, 140U << 10, 660000ULL, true);

    atomic_store_explicit(&t66ArrRoot, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakLive, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakDead, 0U, memory_order_release);
    atomic_store_explicit(&t66HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_remove_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_remove_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_remove_roots(&t66HumRoot, &t66HumRoot + 1);

    // Shutdown MUST unmap every slice cleanly with zero SRAM leaks.
    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena.activeAllocCount == 0U);
    assert(arena.usedBytes == 0U);
    assert(arena.peakUsedBytes > 0U && arena.peakUsedBytes <= arenaCap);
    assert(arena.totalReserves == arena.totalUnmaps &&
           arena.totalReserves >= 6U);
    deviceMemoryFree(sramBuf);

    // 3. Playdate universal `realloc(ptr, size)` adapter with 8 MiB budget cap.
    Test66PlaydateReallocState pdState = {0, 0, 0};
    HelixBackingStore reallocStore;
    HelixBackingReallocCtx rctx;
    const size_t reallocBudget = (size_t)8U << 20;
    assert(HelixBackingStore_InitRealloc(
        &reallocStore, &rctx, test66PlaydateRealloc, &pdState, reallocBudget));
    HelixBackingStore_SetDefault(&reallocStore);
    HelixHeap_Init(&helixHeap, 2U << 20, 16U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    assert(helixHeap.backingStore == &reallocStore);
    assert(helixHeap.regionSize == ((size_t)32U << 10)); // auto 32 KiB micro
    assert(helixHeap.maxHeapSize < reallocBudget);
    assert(rctx.activeBytes > 0U && rctx.activeBytes <= reallocBudget);
    // Over-budget reserve must return NULL cleanly without calling abort.
    assert(reallocStore.reserve(reallocStore.ctx, reallocBudget, 64U,
                                HELIX_BACKING_CORE_META, false, "over-budget",
                                NULL, NULL) == NULL);

    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    scalanative_GC_add_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_add_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_add_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_add_roots(&t66HumRoot, &t66HumRoot + 1);
    populateWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead,
                             &t66HumRoot, 200U, 72U << 10, 665000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead, &t66HumRoot,
                           200U, 72U << 10, 665000ULL, true);

    atomic_store_explicit(&t66ArrRoot, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakLive, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakDead, 0U, memory_order_release);
    atomic_store_explicit(&t66HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_remove_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_remove_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_remove_roots(&t66HumRoot, &t66HumRoot + 1);

    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(rctx.activeBytes == 0U && rctx.activeAllocCount == 0U);
    assert(rctx.peakBytes > 0U && rctx.peakBytes <= reallocBudget);
    assert(pdState.zeroSizeNullCalls == 0U);
    assert(pdState.allocCalls == pdState.freeCalls && pdState.allocCalls >= 6U);

    // Re-init temporary OS heap for Test 67 entry state.
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    HelixBackingStore_SetDefault(NULL);
    HelixHeap_Init(&helixHeap, 8U << 20, 32U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    printf("[Test 66] PASS (No-MMU 12MiB SRAM Arena peak=%zuKiB + Playdate "
           "8MiB realloc peak=%zuKiB, 0 leaks, 0 mmap/madvise)\n",
           arena.peakUsedBytes >> 10, rctx.peakBytes >> 10);
}

// =============================================================================
// Test 67: Wave 3.2 Micro-Regions (16 KiB / 32 KiB / 64 KiB), Odd-Region
// Group RSet Tail Clearing & 4x Medium Super-Regions on 16 KiB Regions
// =============================================================================
static NOINLINE void
populateMicroRegionWorkload(_Atomic(uintptr_t) *oldArrRoot,
                            _Atomic(uintptr_t) *medArrRoot,
                            _Atomic(uintptr_t) *humArrRoot, size_t nodeCount,
                            size_t medElems, size_t humBytes, uint64_t idBase) {
    ArrayHeader *oArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)nodeCount, sizeof(HelixRef_t));
    assert(oArr != NULL);
    helixStoreRef(oldArrRoot, oArr);

    // Retire root-holder region so all nodes live in unpinned micro-regions
    // and genuinely evacuate Young -> Survivor -> Old -> Group Evac.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    for (size_t i = 0U; i < nodeCount; i++) {
        TestNode *n = allocNode(idBase + (uint64_t)i);
        // Interleave dead siblings so Old regions fragment across groups.
        for (int g = 0; g < 2; g++) {
            (void)allocNode(idBase + 500000ULL +
                            (uint64_t)(i * 2U + (size_t)g));
        }
        ArrayHeader *oa = (ArrayHeader *)helixLoadRef(oldArrRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(oa + 1);
        helixStoreRef(&slots[i], n);
    }

    // Medium Object[] (> regionSize/2, <= 2*regionSize -> 4x Medium
    // Super-Region even on 16 KiB micro-regions!).
    ArrayHeader *med = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)medElems, sizeof(HelixRef_t));
    assert(med != NULL);
    helixStoreRef(medArrRoot, med);
    uint32_t medR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)med);
    assert(HelixRegion_IsSuperRegion(&helixHeap.regions[medR]));

    // Wire cross-region Old -> Old edges from `med` into `oArr` nodes.
    ArrayHeader *oa2 = (ArrayHeader *)helixLoadRef(oldArrRoot);
    HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa2 + 1);
    ArrayHeader *mCur = (ArrayHeader *)helixLoadRef(medArrRoot);
    HelixAtomicRef_t *mSlots = (HelixAtomicRef_t *)(mCur + 1);
    for (size_t i = 0U; i < medElems && i < nodeCount; i++) {
        helixStoreRef(&mSlots[i], helixLoadRef(&oSlots[i]));
    }

    // Humongous ByteArray (> 2*regionSize -> multi-region contiguous run).
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)humBytes, 1U);
    assert(hum != NULL);
    uint8_t *hb = (uint8_t *)(hum + 1);
    hb[0] = 0x16U;
    hb[humBytes - 1U] = 0x67U;
    helixStoreRef(humArrRoot, hum);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
attachYoungChildrenToMicroOld(_Atomic(uintptr_t) *oldArrRoot, size_t count,
                              uint64_t childBase) {
    for (size_t i = 0U; i < count; i += 4U) {
        TestNode *ch = allocNode(childBase + (uint64_t)i);
        ArrayHeader *oa = (ArrayHeader *)helixLoadRef(oldArrRoot);
        HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa + 1);
        TestNode *parent = (TestNode *)helixLoadRef(&oSlots[i]);
        helixStoreRef((HelixAtomicRef_t *)&parent->aux, ch);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void verifyMicroRegionWorkload(
    _Atomic(uintptr_t) *oldArrRoot, _Atomic(uintptr_t) *medArrRoot,
    _Atomic(uintptr_t) *humArrRoot, size_t nodeCount, size_t medElems,
    size_t humBytes, uint64_t idBase, uint64_t childBase, bool expectChildren) {
    ArrayHeader *oa = (ArrayHeader *)helixLoadRef(oldArrRoot);
    assert(oa != NULL && (size_t)oa->length == nodeCount);
    HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa + 1);
    ArrayHeader *med = (ArrayHeader *)helixLoadRef(medArrRoot);
    assert(med != NULL && (size_t)med->length == medElems);
    HelixAtomicRef_t *mSlots = (HelixAtomicRef_t *)(med + 1);

    for (size_t i = 0U; i < nodeCount; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&oSlots[i]);
        verifyNode(n, idBase + (uint64_t)i);
        if (i < medElems) {
            TestNode *mn = (TestNode *)helixLoadRef(&mSlots[i]);
            assert(mn == n);
        }
        if (expectChildren && (i % 4U) == 0U) {
            TestNode *ch =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->aux);
            verifyNode(ch, childBase + (uint64_t)i);
        }
    }
    ArrayHeader *hum = (ArrayHeader *)helixLoadRef(humArrRoot);
    assert(hum != NULL && (size_t)hum->length == humBytes);
    const uint8_t *hb = (const uint8_t *)(hum + 1);
    assert(hb[0] == 0x16U && hb[humBytes - 1U] == 0x67U);
}

NOINLINE void test_wave32_micro_regions_16k_32k_and_odd_rset_cards(void) {
    printf("[Test 67] Wave 3.2 Micro-Regions (16 KiB / 32 KiB / 64 KiB), Odd "
           "RSet Cards & 16 KiB 4x Super-Regions...\n");

    // 1. Pure policy matrix: allowMicroRegions=true vs false (zero 64-bit
    //    desktop/server policy drift).
    const size_t MB = (size_t)1U << 20;
    assert(HelixPolicy_ChooseRegionShiftEx(1U * MB, 2U * MB, 0U, true) == 14U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 8U * MB, 0U, true) == 15U);
    assert(HelixPolicy_ChooseRegionShiftEx(12U * MB, 16U * MB, 0U, true) ==
           16U);
    assert(HelixPolicy_ChooseRegionShiftEx(16U * MB, 32U * MB, 0U, true) ==
           18U);
    assert(HelixPolicy_ChooseRegionShiftEx(2U * MB, 8U * MB, 8U << 10, true) ==
           14U);
    assert(HelixPolicy_ChooseRegionShiftEx(2U * MB, 8U * MB, 16U << 10, true) ==
           14U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 8U * MB, 0U, false) == 17U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 16U * MB, 0U, false) ==
           17U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 16U * MB, 16U << 10,
                                           false) == 17U);

    // 2. Real 16 KiB Micro-Regions (32 cards/region) with ODD region count (65
    //    regions = 2,080 cards, NOT a multiple of 64!) stressing:
    //    - HelixHeap_OldEvacChunkShift == 14 (chunksPerRegion == 1, never 0)
    //    - groupRSet 64-bit rounded tail clear for odd 32-card counts
    //    - Young/OldBuildRSet/OldMergeCards < 64 / < 128-card micro paths
    //    - 4x Medium Super-Region (64 KiB) on 16 KiB micro-regions
    const size_t arena16Cap = (size_t)2U << 20;
    void *buf16 = deviceMemoryAlloc(arena16Cap);
    assert(buf16 != NULL);
    memset(buf16, 0xCC, arena16Cap);
    HelixBackingStore store16;
    HelixBackingArena arena16;
    assert(HelixBackingStore_InitArena(&store16, &arena16, buf16, arena16Cap));
    setenv("GC_HELIX_REGION_SIZE", "16K", 1);
    const size_t odd65Bytes = (size_t)65U * ((size_t)16U << 10);
    shutdownAndReinitHeapForWave32(&store16, odd65Bytes, odd65Bytes);

    assert(helixHeap.regionSize == ((size_t)16U << 10));
    assert(helixHeap.maxRegions == 65U);
    assert(HelixHeap_CommittedRegions(&helixHeap) == 65U);
    assert(HelixHeap_OldEvacChunkShift(&helixHeap) == 14U);
    assert(helixHeap.tlabMinRefillSize == HELIX_TLAB_MICRO_MIN_REFILL);
    assert(helixHeap.tlabMaxRefillSize == HELIX_TLAB_MICRO_MIN_REFILL);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                          memory_order_release);

    static _Atomic(uintptr_t) t67OldRoot = 0U;
    static _Atomic(uintptr_t) t67MedRoot = 0U;
    static _Atomic(uintptr_t) t67HumRoot = 0U;
    t67OldRoot = t67MedRoot = t67HumRoot = 0U;
    scalanative_GC_add_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_add_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_add_roots(&t67HumRoot, &t67HumRoot + 1);

    // Medium Object[] sized ~12 KiB (`> 8 KiB = regionSize/2`, `<= 32 KiB`).
    const size_t med16Elems = ((size_t)12U << 10) / sizeof(HelixRef_t);
    populateMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 256U,
                                med16Elems, 40U << 10, 670000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    // Attach fresh Young children to Old parents -> dirty Old->Young cards on
    // 32-card regions, then run Young GC + Old Group GC + Full STW!
    attachYoungChildrenToMicroOld(&t67OldRoot, 256U, 679000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 256U,
                              med16Elems, 40U << 10, 670000ULL, 679000ULL,
                              true);

    atomic_store_explicit(&t67OldRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67MedRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_remove_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_remove_roots(&t67HumRoot, &t67HumRoot + 1);

    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena16.activeAllocCount == 0U && arena16.usedBytes == 0U);
    deviceMemoryFree(buf16);

    // 3. Real 32 KiB Micro-Regions (64 cards/region) end-to-end check.
    const size_t arena32Cap = (size_t)4U << 20;
    void *buf32 = deviceMemoryAlloc(arena32Cap);
    assert(buf32 != NULL);
    HelixBackingStore store32;
    HelixBackingArena arena32;
    assert(HelixBackingStore_InitArena(&store32, &arena32, buf32, arena32Cap));
    setenv("GC_HELIX_REGION_SIZE", "32K", 1);
    HelixBackingStore_SetDefault(&store32);
    HelixHeap_Init(&helixHeap, 2U << 20, 2U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    assert(helixHeap.regionSize == ((size_t)32U << 10));
    assert(HelixHeap_OldEvacChunkShift(&helixHeap) == 15U);
    assert(helixHeap.tlabMaxRefillSize == ((size_t)8U << 10));
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);

    scalanative_GC_add_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_add_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_add_roots(&t67HumRoot, &t67HumRoot + 1);
    const size_t med32Elems = ((size_t)24U << 10) / sizeof(HelixRef_t);
    populateMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 320U,
                                med32Elems, 80U << 10, 675000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 320U,
                              med32Elems, 80U << 10, 675000ULL, 0ULL, false);

    atomic_store_explicit(&t67OldRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67MedRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_remove_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_remove_roots(&t67HumRoot, &t67HumRoot + 1);

    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena32.activeAllocCount == 0U && arena32.usedBytes == 0U);
    deviceMemoryFree(buf32);

    // Restore default OS VM heap cleanly.
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    HelixBackingStore_SetDefault(NULL);
    HelixHeap_Init(&helixHeap, 8U << 20, 32U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    printf("[Test 67] PASS (16KiB x 65 odd-card regions + 4x Super-Region + "
           "32KiB regions + Verify/Checkmark OK)\n");
}

// =============================================================================
// Test 68: Boxed Interior Pointers (section-2 raw Ptr fields) keep Young,
//          Medium 4x Super-Region, and Multi-Region Humongous arrays alive
//          across Young GC, Concurrent Old Mark + Old Group Evac, and Full STW,
//          without permanently pinning BoxedPtr's own region and pruning
//          cleanly once unreachable.
// =============================================================================
typedef struct TestBoxedPtr {
    ObjectHeader header;
    void *rawPtr;
} TestBoxedPtr;

static int32_t testBoxedPtrOffsets[] = {
    LAST_FIELD_OFFSET,
    (int32_t)offsetof(TestBoxedPtr, rawPtr),
    LAST_FIELD_OFFSET,
};

typedef struct Test68RootHolder {
    ObjectHeader header;
    HelixRef_t ptrArray;
} Test68RootHolder;

static int32_t test68HolderOffsets[] = {
    (int32_t)offsetof(Test68RootHolder, ptrArray),
    LAST_FIELD_OFFSET,
    LAST_FIELD_OFFSET,
};

static const size_t test68Sizes[8] = {
    256U,         2048U,        16384U,        65536U,
    160U * 1024U, 600U * 1024U, 1024U * 1024U, 2048U,
};

static size_t test68OffsetFor(size_t idx, size_t sz) {
    switch (idx) {
    case 0U:
        return 0U; // start byte (256B Young)
    case 1U:
        return sz / 2U; // middle byte (2 KiB Young)
    case 2U:
        return sz - 1U; // last byte (16 KiB Young)
    case 3U:
        return (sz * 5U) / 8U; // 64 KiB (InteriorPointerTest failure case!)
    case 4U:
        return sz - 1U; // last byte of 160 KiB Medium 4x Super-Region
    case 5U:
        return sz / 2U; // middle of 600 KiB multi-region Humongous
    case 6U:
        return sz - 1U; // last byte of 1 MiB multi-region Humongous
    default:
        return sz - 17U; // near tail of 2 KiB Young
    }
}

static NOINLINE void test68PopulateBoxedPtrs(Test68RootHolder *holder,
                                             Rtti *boxedPtrRtti) {
    ArrayHeader *ptrs = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8U, sizeof(HelixRef_t));
    assert(ptrs != NULL);
    HelixSlot_Store(&holder->ptrArray, false, (uintptr_t)ptrs,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&holder->ptrArray,
                                sizeof(HelixRef_t));

    HelixRef_t *slots = (HelixRef_t *)(ptrs + 1);
    for (size_t i = 0U; i < 8U; i++) {
        size_t sz = test68Sizes[i];
        ArrayHeader *bytes =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, sz, 1U);
        assert(bytes != NULL);
        uint8_t *data = (uint8_t *)(bytes + 1);
        uint8_t fill = (uint8_t)(0x40U + i);
        memset(data, fill, sz);

        TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_alloc(
            boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(bp != NULL);
        // BoxedPtr must NOT permanently pin its own region.
        uint32_t bpRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bp);
        assert(
            atomic_load_explicit(&helixHeap.regions[bpRIdx].permanentPinCount,
                                 memory_order_relaxed) == 0U);
        size_t off = test68OffsetFor(i, sz);
        bp->rawPtr = (void *)(data + off);
        HelixSlot_Store(&slots[i], false, (uintptr_t)bp, memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[i],
                                    sizeof(HelixRef_t));
    }
    // Scrub local stack frame before returning so ZERO stack roots point into
    // any ByteArray!
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

static NOINLINE void test68VerifyPtrs(void **rootSlot) {
    Test68RootHolder *holder = (Test68RootHolder *)(*rootSlot);
    assert(holder != NULL);
    ArrayHeader *ptrs = (ArrayHeader *)HelixSlot_Load(&holder->ptrArray, false,
                                                      memory_order_acquire);
    assert(ptrs != NULL && ptrs->length == 8);
    HelixRef_t *slots = (HelixRef_t *)(ptrs + 1);
    for (size_t i = 0U; i < 8U; i++) {
        TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(&slots[i], false,
                                                          memory_order_acquire);
        assert(bp != NULL);
        const uint8_t *p = (const uint8_t *)bp->rawPtr;
        assert(p != NULL);
        size_t sz = test68Sizes[i];
        size_t off = test68OffsetFor(i, sz);
        const uint8_t *base = p - off;
        uint8_t expected = (uint8_t)(0x40U + i);
        // Verify full array [0..sz) through interior pointer `p - off`.
        assert(base[0] == expected);
        assert(base[sz / 2U] == expected);
        assert(base[off] == expected);
        assert(base[sz - 1U] == expected);
        size_t step = sz > 4096U ? (sz / 64U) : 1U;
        for (size_t j = 0U; j < sz; j += step) {
            assert(base[j] == expected);
        }
    }
}

static NOINLINE void test68OverwriteNoise(void) {
    for (int n = 0; n < 32; n++) {
        size_t sz = (n % 4 == 0) ? 65536U : 4096U;
        ArrayHeader *junk =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, sz, 1U);
        assert(junk != NULL);
        memset(junk + 1, 0xAA, sz);
    }
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static void *test68NoiseThreadFn(void *arg) {
    (void)arg;
    test68OverwriteNoise();
    return NULL;
}

typedef struct Test68MtArg {
    Rtti *boxedPtrRtti;
    void **holderSlot;
    int tid;
} Test68MtArg;

static void *test68MtAllocThreadFn(void *arg) {
    Test68MtArg *a = (Test68MtArg *)arg;
    for (int k = 0; k < 4; k++) {
        size_t sz = (k == 0)   ? 512U
                    : (k == 1) ? 4096U
                    : (k == 2) ? 65536U
                               : 16384U;
        ArrayHeader *bytes =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, sz, 1U);
        assert(bytes != NULL);
        uint8_t fill = (uint8_t)(0x70U + a->tid * 4 + k);
        memset(bytes + 1, fill, sz);
        TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_alloc(
            a->boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(bp != NULL);
        bp->rawPtr = (void *)((uint8_t *)(bytes + 1) + (sz - 1U));
        // Reload holder & ptrArray AFTER every allocation safepoint and run
        // LVB + SATB + card mark so concurrent Young/Old evacuation cannot
        // leave a stale From-Space array pointer in `slots`.
        Test68RootHolder *h = (Test68RootHolder *)(*a->holderSlot);
        assert(h != NULL);
        ArrayHeader *arr = (ArrayHeader *)HelixSlot_Load(&h->ptrArray, false,
                                                         memory_order_acquire);
        arr =
            (ArrayHeader *)scalanative_GC_helix_load_barrier(arr, &h->ptrArray);
        assert(arr != NULL);
        HelixRef_t *slots = (HelixRef_t *)(arr + 1);
        int slotIdx = a->tid * 4 + k;
        assert(slotIdx >= 0 && slotIdx < arr->length);
        scalanative_GC_helix_satb_barrier(&slots[slotIdx]);
        HelixSlot_Store(&slots[slotIdx], false, (uintptr_t)bp,
                        memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[slotIdx],
                                    sizeof(HelixRef_t));
    }
    return NULL;
}

static NOINLINE void test68RunOverwriteInNewThread(void) {
    pthread_t th;
    int createRc =
        scalanative_GC_pthread_create(&th, NULL, test68NoiseThreadFn, NULL);
    assert(createRc == 0);
    (void)createRc;
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    int joinRc = pthread_join(th, NULL);
    assert(joinRc == 0);
    (void)joinRc;
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
}
#else
static NOINLINE void test68RunOverwriteInNewThread(void) {
    test68OverwriteNoise();
}
#endif

static NOINLINE void test68AttachYoungToOldBoxedPtr(void **oldBpRootSlot) {
    // `oldBp` is already promoted into Old Gen (`specialOldPrefix`): point it
    // at a freshly allocated Young array's last byte (zero stack roots left).
    ArrayHeader *freshYoung =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 8192U, 1U);
    assert(freshYoung != NULL);
    uint32_t yRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)freshYoung);
    HelixRegionState ySt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[yRIdx].state, memory_order_acquire);
    assert(ySt == HELIX_REGION_YOUNG || ySt == HELIX_REGION_YOUNG_SURVIVOR);
    memset(freshYoung + 1, 0x5CU, 8192U);
    TestBoxedPtr *oldBp = (TestBoxedPtr *)(*oldBpRootSlot);
    assert(oldBp != NULL);
    atomic_store_explicit((_Atomic(uintptr_t) *)&oldBp->rawPtr,
                          (uintptr_t)((uint8_t *)(freshYoung + 1) + 8191U),
                          memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&oldBp->rawPtr,
                                sizeof(uintptr_t));
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

static NOINLINE void test68RunAllScenarios(Rtti *boxedPtrRtti, Rtti *holderRtti,
                                           void **rootSlot, void **oldBpSlot,
                                           void **mtHolderSlot) {
    Test68RootHolder *holder = (Test68RootHolder *)scalanative_GC_alloc(
        holderRtti, sizeof(Test68RootHolder));
    assert(holder != NULL);
    *rootSlot = (void *)holder;
    test68PopulateBoxedPtrs(holder, boxedPtrRtti);
    holder = NULL;

    // 1. After 1 Young GC + new-thread overwrite noise:
    HelixCollector_CollectYoung(&helixHeap, true);
    test68RunOverwriteInNewThread();
    test68VerifyPtrs(rootSlot);

    // 2. After 5 total Young GCs + new-thread overwrite noise each round:
    for (int r = 0; r < 4; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        test68RunOverwriteInNewThread();
    }
    test68VerifyPtrs(rootSlot);

    // 3. Concurrent Old Mark + Old Group Evac + Full STW:
    HelixCollector_CollectOld(&helixHeap, true);
    test68RunOverwriteInNewThread();
    test68VerifyPtrs(rootSlot);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    test68VerifyPtrs(rootSlot);

    // 4. Old-Gen BoxedPtr (`specialOldPrefix`) pointing into a brand-new Young
    //    array's last byte:
    TestBoxedPtr *oldBp = (TestBoxedPtr *)scalanative_GC_alloc(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(oldBp != NULL);
    oldBp->rawPtr = NULL;
    *oldBpSlot = (void *)oldBp;
    oldBp = NULL;
    for (int p = 0; p < 6; p++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    {
        uint32_t rOld =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)(*oldBpSlot));
        assert((HelixRegionState)atomic_load_explicit(
                   &helixHeap.regions[rOld].state, memory_order_acquire) ==
               HELIX_REGION_OLD);
    }
    test68AttachYoungToOldBoxedPtr(oldBpSlot);
    for (int r = 0; r < 3; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        test68RunOverwriteInNewThread();
    }
    {
        TestBoxedPtr *bp = (TestBoxedPtr *)(*oldBpSlot);
        const uint8_t *lastByte = (const uint8_t *)bp->rawPtr;
        assert(lastByte != NULL);
        const uint8_t *base = lastByte - 8191U;
        assert(base[0] == 0x5CU && base[4096] == 0x5CU && base[8191] == 0x5CU);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 5. Multi-threaded concurrent BoxedPtr + array allocation (short-lived
    //    threads exiting via pthread_join, verifying HelixMutatorThread_Delete
    //    flushes L1 specialBuf):
    {
        Test68RootHolder *mtHolder = (Test68RootHolder *)scalanative_GC_alloc(
            holderRtti, sizeof(Test68RootHolder));
        assert(mtHolder != NULL);
        ArrayHeader *mtArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 16U, sizeof(HelixRef_t));
        assert(mtArr != NULL);
        HelixSlot_Store(&mtHolder->ptrArray, false, (uintptr_t)mtArr,
                        memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&mtHolder->ptrArray,
                                    sizeof(HelixRef_t));
        *mtHolderSlot = (void *)mtHolder;

        pthread_t threads[4];
        Test68MtArg args[4];
        for (int t = 0; t < 4; t++) {
            args[t].boxedPtrRtti = boxedPtrRtti;
            args[t].holderSlot = mtHolderSlot;
            args[t].tid = t;
            int createRc = scalanative_GC_pthread_create(
                &threads[t], NULL, test68MtAllocThreadFn, &args[t]);
            assert(createRc == 0);
            (void)createRc;
        }
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        for (int t = 0; t < 4; t++) {
            int joinRc = pthread_join(threads[t], NULL);
            assert(joinRc == 0);
            (void)joinRc;
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

        for (int r = 0; r < 3; r++) {
            HelixCollector_CollectYoung(&helixHeap, true);
            test68RunOverwriteInNewThread();
        }
        HelixCollector_CollectOld(&helixHeap, true);
        Test68RootHolder *hCheck = (Test68RootHolder *)(*mtHolderSlot);
        ArrayHeader *aCheck = (ArrayHeader *)HelixSlot_Load(
            &hCheck->ptrArray, false, memory_order_acquire);
        HelixRef_t *sCheck = (HelixRef_t *)(aCheck + 1);
        for (int t = 0; t < 4; t++) {
            for (int k = 0; k < 4; k++) {
                size_t sz = (k == 0)   ? 512U
                            : (k == 1) ? 4096U
                            : (k == 2) ? 65536U
                                       : 16384U;
                TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(
                    &sCheck[t * 4 + k], false, memory_order_acquire);
                assert(bp != NULL && bp->rawPtr != NULL);
                const uint8_t *base = (const uint8_t *)bp->rawPtr - (sz - 1U);
                uint8_t fill = (uint8_t)(0x70U + t * 4 + k);
                assert(base[0] == fill && base[sz / 2U] == fill &&
                       base[sz - 1U] == fill);
            }
        }
    }
#else
    (void)mtHolderSlot;
#endif
}

static NOINLINE void test68AllocOffHeapPtrs(Rtti *boxedPtrRtti) {
    static uint8_t offHeapBuf[64];
    for (int i = 0; i < 200; i++) {
        TestBoxedPtr *offBp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(offBp != NULL);
        offBp->rawPtr = &offHeapBuf[i & 63];
    }
}

static NOINLINE void test68AllocTransientOldTargetPtrs(Rtti *boxedPtrRtti,
                                                       uint8_t *oldBytes) {
    for (int i = 0; i < 200; i++) {
        TestBoxedPtr *oldBp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(oldBp != NULL);
        oldBp->rawPtr = oldBytes + ((i == 199) ? 4095U : (size_t)(i & 255));
        scalanative_GC_helix_register_raw_ptr_owner(oldBp);
    }
}

static NOINLINE void test68VerifyLiveOldPtr(void **slot) {
    TestBoxedPtr *liveBp = (TestBoxedPtr *)(*slot);
    assert(liveBp != NULL && liveBp->rawPtr != NULL);
    const uint8_t *baseCheck = (const uint8_t *)liveBp->rawPtr - 2048U;
    assert(baseCheck[0] == 0x5A && baseCheck[2048] == 0x5A &&
           baseCheck[4095] == 0x5A);
}

static NOINLINE void test68SetupLiveOldTargetPtr(Rtti *boxedPtrRtti,
                                                 void **rootSlot,
                                                 uint8_t *oldBytes,
                                                 size_t offset) {
    TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(bp != NULL);
    bp->rawPtr = oldBytes + offset;
    scalanative_GC_helix_register_raw_ptr_owner(bp);
    *rootSlot = bp;
}

static NOINLINE void test68SetupUnescapedYoungPtr(Rtti *boxedPtrRtti,
                                                  void **rootSlot) {
    ArrayHeader *yArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(yArr != NULL);
    memset(yArr + 1, 0xC3, 4096U);
    TestBoxedPtr *uBp = (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(uBp != NULL);
    uBp->rawPtr = (uint8_t *)(yArr + 1) + 4095U;
    // Deliberately do NOT call register_raw_ptr_owner!
    *rootSlot = uBp;
}

#define TEST68_BATCH_SURVIVOR_COUNT (HELIX_SPECIAL_BATCH_CAP * 2U + 32U)

static inline uint8_t test68BatchPatternByte(size_t idx) {
    return (uint8_t)(((idx * 31U) + 7U) & 0xFFU);
}

static NOINLINE void
test68PopulateBatchRawPtrSurvivors(Rtti *boxedPtrRtti, ArrayHeader *oldHolder,
                                   uint8_t *oldBytes,
                                   uint32_t *outSrcRegionIds) {
    _Static_assert(sizeof(ArrayHeader) % _Alignof(HelixRef_t) == 0U,
                   "HelixRef_t payload must be aligned after ArrayHeader");
    _Static_assert(TEST68_BATCH_SURVIVOR_COUNT <= 4096U,
                   "batch offsets must stay inside the 4096-byte target array");
    HelixRef_t *slots = (HelixRef_t *)(oldHolder + 1);
    for (uint32_t i = 0U; i < TEST68_BATCH_SURVIVOR_COUNT; i++) {
        TestBoxedPtr *bp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(bp != NULL);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bp);
        assert(HelixRegion_HasFlag(&helixHeap.regions[rIdx],
                                   HELIX_REGION_FLAG_RAW_PTR));
        outSrcRegionIds[i] = rIdx;
        size_t off = (i + 1U == TEST68_BATCH_SURVIVOR_COUNT) ? 4095U : i;
        bp->rawPtr = oldBytes + off;
        // Target is in OLD while !oldGcActive -> fast filter skips global
        // specialObjects until these BoxedPtrs actually survive Young GC.
        scalanative_GC_helix_register_raw_ptr_owner(bp);
        // `HelixSlot_Store(..., false, ...)` is a raw narrow-slot release store
        // without card marking; mark each slot's card immediately before the
        // next GC-capable allocation so a mid-loop Young GC cannot miss it.
        HelixSlot_Store(&slots[i], false, (uintptr_t)bp, memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[i],
                                    sizeof(HelixRef_t));
    }
}

static NOINLINE uint32_t test68AllocTransientInHeapPtrs(Rtti *boxedPtrRtti) {
    ArrayHeader *transientArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(transientArr != NULL);
    uint32_t arrRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)transientArr);
    for (int i = 0; i < 200; i++) {
        TestBoxedPtr *inBp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(inBp != NULL);
        uint32_t bpRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)inBp);
        assert(bpRIdx != arrRIdx);
        inBp->rawPtr = (void *)((uint8_t *)(transientArr + 1) + i);
        scalanative_GC_helix_register_raw_ptr_owner(inBp);
    }
    return arrRIdx;
}

static volatile uintptr_t test68BatchExpectedPayloadInv = 0U;

static NOINLINE size_t test68SetupBatchSurvivorScenario(
    Rtti *boxedPtrRtti, void **holderSlot, void **oldArrSlot,
    uint32_t *outOldArrRIdx, uint32_t *outSrcRawRIds) {
    ArrayHeader *batchHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, TEST68_BATCH_SURVIVOR_COUNT, sizeof(HelixRef_t));
    assert(batchHolder != NULL);
    *holderSlot = batchHolder;
    for (int g = 0; g < 4; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    batchHolder = (ArrayHeader *)(*holderSlot);
    uint32_t holderRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)batchHolder);
    assert(atomic_load_explicit(&helixHeap.regions[holderRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);

    // Allocate & promote `batchOldArr` in a separate Young->Old cycle so it
    // lands in a completely disjoint OLD region from `batchHolder` (ensuring
    // `*holderSlot` cannot accidentally pin `batchOldArr`'s region).
    ArrayHeader *batchOldArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(batchOldArr != NULL);
    uint8_t *initBytes = (uint8_t *)(batchOldArr + 1);
    for (size_t j = 0U; j < 4096U; j++) {
        initBytes[j] = test68BatchPatternByte(j);
    }
    initBytes = NULL;
    *oldArrSlot = batchOldArr;
    for (int g = 0; g < 4; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    batchHolder = (ArrayHeader *)(*holderSlot);
    batchOldArr = (ArrayHeader *)(*oldArrSlot);
    holderRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)batchHolder);
    uint32_t oldArrRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)batchOldArr);
    assert(atomic_load_explicit(&helixHeap.regions[holderRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[oldArrRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(oldArrRIdx != holderRIdx);
    // Bitwise-invert into an unregistered volatile static so conservative
    // stack/register root scanning across `CollectYoung`/`CollectOld` can
    // never observe a raw heap address into `batchOldArr` and pin its region.
    test68BatchExpectedPayloadInv = ~(uintptr_t)(batchOldArr + 1);

    size_t specBeforeBatch = helixHeap.specialObjectCount;
    test68PopulateBatchRawPtrSurvivors(
        boxedPtrRtti, batchHolder, (uint8_t *)(batchOldArr + 1), outSrcRawRIds);
    HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
    assert(helixHeap.specialObjectCount == specBeforeBatch);

    *oldArrSlot = NULL;
    *outOldArrRIdx = oldArrRIdx;
    return specBeforeBatch;
}

static NOINLINE size_t test68RunBatchSurvivorScenario(Rtti *boxedPtrRtti,
                                                      void **holderSlot,
                                                      void **oldArrSlot) {
    // Isolate all `batchOldArr`/`initBytes` pointers inside a dead callee frame
    // (`test68SetupBatchSurvivorScenario`) so no live pointer into
    // `batchOldArr` can exist anywhere in this frame across `CollectYoung` and
    // `CollectOld` (even under -O0 / ASan / TSan / UBSan).
    uint32_t oldArrRIdx = UINT32_MAX;
    uint32_t srcRawRIds[TEST68_BATCH_SURVIVOR_COUNT];
    size_t specBeforeBatch = test68SetupBatchSurvivorScenario(
        boxedPtrRtti, holderSlot, oldArrSlot, &oldArrRIdx, srcRawRIds);
    assert(oldArrRIdx != UINT32_MAX);

    test61ScrubStack();
    HelixCollector_CollectYoung(&helixHeap, true);
    // Exact equality checks both completeness (zero dropped entries across
    // MPSC overflow + Caffeine Drain-by-Winner + tail flushes) and zero
    // spurious duplicate registrations.
    assert(atomic_load_explicit(&helixHeap.specialPendingHead,
                                memory_order_acquire) == NULL);
    assert(atomic_load_explicit(&helixHeap.specialDrainStatus,
                                memory_order_acquire) ==
           HELIX_SPECIAL_DRAIN_IDLE);
    assert(helixHeap.specialObjectCount ==
           specBeforeBatch + TEST68_BATCH_SURVIVOR_COUNT);

    test61ScrubStack();
    HelixCollector_CollectOld(&helixHeap, true);
    // Spawns and joins a short-lived mutator thread that allocates & fills
    // scratch arrays so any prematurely freed/unpinned region is overwritten.
    test68RunOverwriteInNewThread();
    assert(atomic_load_explicit(&helixHeap.regions[oldArrRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    uintptr_t expectedPayloadAddr = ~test68BatchExpectedPayloadInv;
    ArrayHeader *hBatchCheck = (ArrayHeader *)(*holderSlot);
    assert(hBatchCheck != NULL);
    HelixRef_t *batchSlots = (HelixRef_t *)(hBatchCheck + 1);
    for (uint32_t i = 0U; i < TEST68_BATCH_SURVIVOR_COUNT; i++) {
        TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(&batchSlots[i], false,
                                                          memory_order_acquire);
        assert(bp != NULL && bp->rawPtr != NULL);
        // Unpinned RAW_PTR Young region is evacuated (never promoted in place).
        assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bp) !=
               srcRawRIds[i]);
        size_t off = (i + 1U == TEST68_BATCH_SURVIVOR_COUNT) ? 4095U : i;
        assert(*(const uint8_t *)bp->rawPtr == test68BatchPatternByte(off));
        const uint8_t *base = (const uint8_t *)bp->rawPtr - off;
        assert((uintptr_t)base == expectedPayloadAddr);
        assert(base[0] == test68BatchPatternByte(0U) &&
               base[2048] == test68BatchPatternByte(2048U) &&
               base[4095] == test68BatchPatternByte(4095U));
    }
    return specBeforeBatch;
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test68CaffeineMtArg {
    Rtti *boxedPtrRtti;
    void **holderArrSlot;
    uint32_t tid;
    uint32_t perThread;
} Test68CaffeineMtArg;

static void *test68CaffeineOverflowThreadFn(void *arg) {
    Test68CaffeineMtArg *a = (Test68CaffeineMtArg *)arg;
    ArrayHeader *yArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(yArr != NULL);
    uint8_t fill = (uint8_t)(0x41U + a->tid);
    memset(yArr + 1, fill, 4096U);
    ArrayHeader *holder = (ArrayHeader *)(*a->holderArrSlot);
    HelixRef_t *slots = (HelixRef_t *)(holder + 1);
    for (uint32_t i = 0U; i < a->perThread; i++) {
        TestBoxedPtr *bp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                a->boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(bp != NULL);
        size_t off = (i + 1U == a->perThread) ? 4095U : (size_t)(i & 1023U);
        bp->rawPtr = (uint8_t *)(yArr + 1) + off;
        // Target is Young -> hits RegisterSpecialObjectFast; >128 per thread
        // overflows self->specialBuf into lock-free MPSC `specialPendingHead`
        // + 3-state atomic Drain-by-Winner concurrently across all 4 threads!
        scalanative_GC_helix_register_raw_ptr_owner(bp);
        uint32_t slotIdx = a->tid * a->perThread + i;
        HelixSlot_Store(&slots[slotIdx], false, (uintptr_t)bp,
                        memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[slotIdx],
                                    sizeof(HelixRef_t));
    }
    return NULL;
}
#endif

NOINLINE static size_t
test68RunCaffeineDrainAndStripingScenario(Rtti *boxedPtrRtti,
                                          void **holderArrSlot) {
    // 1. Verify Caffeine `activeRawPtrPool` contention-adaptive stripe limits:
    //    - <= 32 MiB stays strictly at 1 stripe (zero embedded fragmentation).
    //    - > 32 MiB (48 MiB) scales 1 -> 2, 128 MiB -> 4, 1 GiB -> 8.
    //    - Tail-shrink clamp (`HelixActivePool_MaxStripesFor`) returns to 1.
    HelixHeap *mockHeap = helixTestAllocZeroedHeap();
    mockHeap->regionShift = 18U; // 256 KiB regions
    HelixActiveRegionPool mockPool;
    memset(&mockPool, 0, sizeof(mockPool));
    HelixActivePool_InitRawPtr(&mockPool);
    assert(atomic_load_explicit(&mockPool.stripeCount, memory_order_acquire) ==
           1U);
    atomic_store_explicit(&mockHeap->committedRegions, 128U,
                          memory_order_relaxed); // 32 MiB
    for (int k = 0; k < 20; k++) {
        HelixActivePool_NoteContention(mockHeap, &mockPool, 2U);
    }
    assert(atomic_load_explicit(&mockPool.stripeCount, memory_order_acquire) ==
           1U);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&mockHeap->committedRegions, 192U,
                          memory_order_relaxed); // 48 MiB
    for (int k = 0; k < 20; k++) {
        HelixActivePool_NoteContention(mockHeap, &mockPool, 2U);
    }
    assert(atomic_load_explicit(&mockPool.stripeCount, memory_order_acquire) ==
           2U);
    atomic_store_explicit(&mockHeap->committedRegions, 512U,
                          memory_order_relaxed); // 128 MiB
    for (int k = 0; k < 20; k++) {
        HelixActivePool_NoteContention(mockHeap, &mockPool, 2U);
    }
    assert(atomic_load_explicit(&mockPool.stripeCount, memory_order_acquire) ==
           4U);
    atomic_store_explicit(&mockHeap->committedRegions, 4096U,
                          memory_order_relaxed); // 1 GiB
    for (int k = 0; k < 20; k++) {
        HelixActivePool_NoteContention(mockHeap, &mockPool, 2U);
    }
    assert(atomic_load_explicit(&mockPool.stripeCount, memory_order_acquire) ==
           8U);
#endif
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPool, 128U) == 1U);
    free(mockHeap);

    uint32_t liveMaxRawPtrStripes =
        HelixActivePool_MaxStripesFor(&helixHeap, &helixHeap.activeRawPtrPool,
                                      HelixHeap_CommittedRegions(&helixHeap));
    assert(atomic_load_explicit(&helixHeap.activeRawPtrPool.stripeCount,
                                memory_order_acquire) <= liveMaxRawPtrStripes);

    size_t specBefore = helixHeap.specialObjectCount;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 2. Concurrent 4-thread mutator `specialBuf` overflow into lock-free MPSC
    //    `specialPendingHead` + 3-state atomic Drain-by-Winner.
    const uint32_t perThread = 200U;
    const uint32_t totalPtrs = 4U * perThread;
    ArrayHeader *mtHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, totalPtrs, sizeof(HelixRef_t));
    assert(mtHolder != NULL);
    *holderArrSlot = mtHolder;
    for (int g = 0; g < 4; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    // Capture baselines AFTER warm-up GCs so exact equality checks both
    // lossless delivery and zero duplicate registrations.
    specBefore = helixHeap.specialObjectCount;
    uint64_t mpscBefore = atomic_load_explicit(
        &helixHeap.specialMpscSubmissions, memory_order_acquire);
    pthread_t th[4];
    Test68CaffeineMtArg args[4];
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (uint32_t t = 0U; t < 4U; t++) {
        args[t].boxedPtrRtti = boxedPtrRtti;
        args[t].holderArrSlot = holderArrSlot;
        args[t].tid = t;
        args[t].perThread = perThread;
        int rc = scalanative_GC_pthread_create(
            &th[t], NULL, test68CaffeineOverflowThreadFn, &args[t]);
        assert(rc == 0);
        (void)rc;
    }
    for (uint32_t t = 0U; t < 4U; t++) {
        int jrc = pthread_join(th[t], NULL);
        assert(jrc == 0);
        (void)jrc;
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    test61ScrubStack();
    for (int r = 0; r < 2; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        test68RunOverwriteInNewThread();
    }
    assert(atomic_load_explicit(&helixHeap.specialMpscSubmissions,
                                memory_order_acquire) >= mpscBefore + 4ULL);
    assert(atomic_load_explicit(&helixHeap.specialPendingHead,
                                memory_order_acquire) == NULL);
    assert(atomic_load_explicit(&helixHeap.specialDrainStatus,
                                memory_order_acquire) ==
           HELIX_SPECIAL_DRAIN_IDLE);
    assert(helixHeap.specialObjectCount == specBefore + totalPtrs);

    ArrayHeader *hChk = (ArrayHeader *)(*holderArrSlot);
    assert(hChk != NULL);
    HelixRef_t *sChk = (HelixRef_t *)(hChk + 1);
    for (uint32_t t = 0U; t < 4U; t++) {
        uint8_t fill = (uint8_t)(0x41U + t);
        for (uint32_t i = 0U; i < perThread; i++) {
            TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(
                &sChk[t * perThread + i], false, memory_order_acquire);
            assert(bp != NULL && bp->rawPtr != NULL);
            size_t off = (i + 1U == perThread) ? 4095U : (size_t)(i & 1023U);
            const uint8_t *base = (const uint8_t *)bp->rawPtr - off;
            assert(base[0] == fill && base[2048] == fill && base[4095] == fill);
        }
    }
#else
    (void)boxedPtrRtti;
    (void)holderArrSlot;
#endif
    return specBefore;
}

static NOINLINE void
test68DumpSpecialObjectsOnFailure(size_t specialsBefore,
                                  const Rtti *boxedPtrRtti) {
    helix_mutex_lock(&helixHeap.specialObjectsLock);
    fprintf(stderr,
            "[Test 68 FAIL] specialObjectCount=%zu > specialsBefore=%zu "
            "specialPendingHead=%p specialDrainStatus=%d\n",
            helixHeap.specialObjectCount, specialsBefore,
            (void *)atomic_load_explicit(&helixHeap.specialPendingHead,
                                         memory_order_acquire),
            atomic_load_explicit(&helixHeap.specialDrainStatus,
                                 memory_order_acquire));
    for (size_t i = 0; i < helixHeap.specialObjectCount; i++) {
        Object *o = helixHeap.specialObjects[i].obj;
        uint32_t rIdx = (o != NULL && HelixHeap_ContainsPtr(&helixHeap, o))
                            ? HelixHeap_RegionIndex(&helixHeap, (uintptr_t)o)
                            : UINT32_MAX;
        int st = (rIdx != UINT32_MAX)
                     ? (int)atomic_load_explicit(&helixHeap.regions[rIdx].state,
                                                 memory_order_acquire)
                     : -1;
        Rtti *rtti = (o != NULL) ? HelixObject_SafeRtti(o) : NULL;
        bool isBoxedPtr = (rtti == boxedPtrRtti &&
                           rtti->size >= (int32_t)sizeof(TestBoxedPtr));
        void *rawVal = isBoxedPtr ? ((TestBoxedPtr *)o)->rawPtr : NULL;
        uint32_t tgtR =
            (rawVal != NULL && HelixHeap_ContainsPtr(&helixHeap, rawVal))
                ? HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawVal)
                : UINT32_MAX;
        int tgtSt =
            (tgtR != UINT32_MAX)
                ? (int)atomic_load_explicit(&helixHeap.regions[tgtR].state,
                                            memory_order_acquire)
                : -1;
        bool liveBit = (o != NULL && HelixHeap_ContainsPtr(&helixHeap, o) &&
                        helixHeap.liveBitmap.words != NULL)
                           ? HelixBitmap_Test(&helixHeap.liveBitmap,
                                              HelixHeap_GranuleIndex(
                                                  &helixHeap, (uintptr_t)o))
                           : false;
        fprintf(stderr,
                "  special[%zu]: obj=%p rIdx=%u state=%d rtti=%p "
                "isBoxedPtr=%d rawPtr=%p tgtR=%u tgtState=%d liveBit=%d\n",
                i, (void *)o, rIdx, st, (void *)rtti, (int)isBoxedPtr, rawVal,
                tgtR, tgtSt, (int)liveBit);
    }
    helix_mutex_unlock(&helixHeap.specialObjectsLock);
    fflush(stderr);
}

// Allocates a permanently pinned object and a byte array in the same Young
// region, and publishes a `BoxedPtr` into the array (slot 0) and the pinned
// object (slot 1) through the `Object[]` in `holderSlot`.
static NOINLINE void test68SetupPinnedNeighborPtr(Rtti *boxedPtrRtti,
                                                  void **holderSlot) {
    void *pinned = NULL;
    ArrayHeader *yArr = NULL;
    bool sameRegion = false;
    for (int attempt = 0; attempt < 16 && !sameRegion; attempt++) {
        // Allocate both byte arrays >= HELIX_YOUNG_LEAF_MIN_BYTES so they pack
        // into the same Young `LEAF` region (`leafTlab` /
        // `activeYoungLeafPool`).
        pinned = scalanative_GC_alloc_array(byteArrayRtti, 512U, 1U);
        assert(pinned != NULL);
        scalanative_GC_helix_pin(pinned);
        yArr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 2048U, 1U);
        assert(yArr != NULL);
        sameRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinned) ==
                     HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yArr);
    }
    assert(sameRegion);
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yArr);
    assert(atomic_load_explicit(&helixHeap.regions[rIdx].permanentPinCount,
                                memory_order_acquire) > 0U);
    memset(yArr + 1, 0x6D, 2048U);
    TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(bp != NULL);
    bp->rawPtr = (uint8_t *)(yArr + 1) + 1024U;
    scalanative_GC_helix_register_raw_ptr_owner(bp);
    ArrayHeader *holder = (ArrayHeader *)(*holderSlot);
    HelixRef_t *slots = (HelixRef_t *)(holder + 1);
    HelixSlot_Store(&slots[0], false, (uintptr_t)bp, memory_order_release);
    HelixSlot_Store(&slots[1], false, (uintptr_t)pinned, memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[0],
                                2U * sizeof(HelixRef_t));
}

static NOINLINE void test68DropPinnedNeighbor(void **holderSlot) {
    ArrayHeader *holder = (ArrayHeader *)(*holderSlot);
    HelixSlot_Store((HelixRef_t *)(holder + 1) + 1, false, (uintptr_t)NULL,
                    memory_order_release);
}

static NOINLINE void test68VerifyPinnedNeighborPtr(void **holderSlot) {
    ArrayHeader *holder = (ArrayHeader *)(*holderSlot);
    assert(holder != NULL);
    TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(
        (HelixRef_t *)(holder + 1), false, memory_order_acquire);
    assert(bp != NULL && bp->rawPtr != NULL);
    const uint8_t *base = (const uint8_t *)bp->rawPtr - 1024U;
    for (size_t i = 0U; i < 2048U; i++) {
        assert(base[i] == 0x6D);
    }
}

static NOINLINE void test68RunStep7NonMixingAndCaffeine(Rtti *boxedPtrRtti) {
    // 7. Dedicated non-mixing Young `activeRawPtrRegionId` + off-heap filter:
    //    (a) 200 off-heap `BoxedPtr`s allocated via
    //        `scalanative_GC_helix_alloc_raw_ptr_box` add ZERO specialObjects;
    //    (b) 200 dead transient in-heap `BoxedPtr`s sit in
    //        `activeRawPtrRegionId` (disjoint from the `ByteArray` Young
    //        region), so 1 Young GC prunes ALL 200 dead BoxedPtrs without
    //        self-pinning `activeRawPtrRegionId`, and Young GC #2 reclaims the
    //        unpinned `ByteArray` region!
    size_t specStart = helixHeap.specialObjectCount;
    test68AllocOffHeapPtrs(boxedPtrRtti);
    HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
    assert(helixHeap.specialObjectCount == specStart);

    uint32_t arrRIdx = test68AllocTransientInHeapPtrs(boxedPtrRtti);
    test61ScrubStack();
    HelixCollector_CollectYoung(&helixHeap, true);
    // Active raw-ptr region was NOT self-pinned, so ALL 200 dead transient
    // BoxedPtrs pruned in 1 Young GC!
    assert(helixHeap.specialObjectCount <= specStart);
    // Second Young GC sees 0 dead BoxedPtrs and reclaims `arrRIdx` cleanly.
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.regions[arrRIdx].state,
                                memory_order_acquire) != HELIX_REGION_YOUNG);

    // (c) 200 transient `BoxedPtr`s targeting an `OLD` `ByteArray` while
    //     `!oldGcActive` add ZERO `specialObjects` (eliminating `UTF_8` /
    //     `FdPollingSocket.scratchBuffer` STW flooding), while a surviving
    //     `BoxedPtr` targeting that `OLD` `ByteArray` registers on Young
    //     evacuation / OldMark and keeps the `OLD` array pinned & intact
    //     across Old Group Evacuation!
    static void *test68OldArrSlot = NULL;
    static void *test68LiveOldPtrSlot = NULL;
    test68OldArrSlot = NULL;
    test68LiveOldPtrSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68OldArrSlot,
                             &test68OldArrSlot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test68LiveOldPtrSlot,
                             &test68LiveOldPtrSlot + 1);
    ArrayHeader *oldArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(oldArr != NULL);
    memset(oldArr + 1, 0x5A, 4096U);
    test68OldArrSlot = oldArr;
    for (int g = 0; g < 4; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    oldArr = (ArrayHeader *)test68OldArrSlot;
    uint32_t oldArrRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldArr);
    assert(atomic_load_explicit(&helixHeap.regions[oldArrRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    size_t specBeforeOldPtrs = helixHeap.specialObjectCount;
    test68AllocTransientOldTargetPtrs(boxedPtrRtti, (uint8_t *)(oldArr + 1));
    HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
    assert(helixHeap.specialObjectCount == specBeforeOldPtrs);

    // Live BoxedPtr targeting the Old array: drop the strong `oldArr` root
    // so ONLY the BoxedPtr keeps `oldArr` alive & pinned across Young +
    // Old Group Evacuation! (Note: `customRoots` conservatively pins the
    // `RAW_PTR` region on Young GC, so `liveBp` may stay in place until
    // `CollectOld` visits it during Old Mark & registers it, OR be copied
    // by Young GC when held via an Old heap holder — both paths keep
    // `oldArr` pinned and intact!)
    uint8_t *oldPayload = (uint8_t *)(oldArr + 1);
    test68SetupLiveOldTargetPtr(boxedPtrRtti, &test68LiveOldPtrSlot, oldPayload,
                                2048U);
    test68OldArrSlot = NULL;
    oldArr = NULL;
    oldPayload = NULL;
    test61ScrubStack();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    // After Young + Old GC, liveBp is registered (either on Young
    // evacuation/promotion or during OldMark).
    assert(helixHeap.specialObjectCount >= specBeforeOldPtrs + 1U);
    test68VerifyLiveOldPtr(&test68LiveOldPtrSlot);
    test68LiveOldPtrSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68OldArrSlot,
                                &test68OldArrSlot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68LiveOldPtrSlot,
                                &test68LiveOldPtrSlot + 1);
    test61ScrubStack();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.specialObjectCount <= specStart);

    // (d) Unescaped root-only `BoxedPtr` in `RAW_PTR` Young region
    //     (NEVER calling `scalanative_GC_helix_register_raw_ptr_owner`, 0
    //     `specialObjects` entries!): allocated in a separate NOINLINE
    //     frame + stack scrubbed so `yArr` cannot survive via stale main
    //     stack slots; `HelixRoots.c`'s `HELIX_REGION_FLAG_RAW_PTR` root
    //     follow pins its target Young `ByteArray` across 5 Young GCs +
    //     child-thread heap overwrite noise!
    static void *test68UnescapedRootSlot = NULL;
    test68UnescapedRootSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68UnescapedRootSlot,
                             &test68UnescapedRootSlot + 1);
    size_t specBeforeUnescaped = helixHeap.specialObjectCount;
    test68SetupUnescapedYoungPtr(boxedPtrRtti, &test68UnescapedRootSlot);
    test61ScrubStack();
    HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
    assert(helixHeap.specialObjectCount == specBeforeUnescaped);
    for (int r = 0; r < 5; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        test68RunOverwriteInNewThread();
    }
    TestBoxedPtr *uCheck = (TestBoxedPtr *)test68UnescapedRootSlot;
    assert(uCheck != NULL && uCheck->rawPtr != NULL);
    const uint8_t *uBase = (const uint8_t *)uCheck->rawPtr - 4095U;
    assert(uBase[0] == 0xC3 && uBase[2048] == 0xC3 && uBase[4095] == 0xC3);
    test68UnescapedRootSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68UnescapedRootSlot,
                                &test68UnescapedRootSlot + 1);
    test61ScrubStack();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.specialObjectCount <= specStart);

    // (e) Worker-local `HelixSpecialBatchBuf` overflow + tail flush:
    //     Allocate `2 * HELIX_SPECIAL_BATCH_CAP + 32` surviving `BoxedPtr`s
    //     into unpinned `RAW_PTR` Young region(s) reachable ONLY through an
    //     `OLD` `Object[]` holder, targeting a disjoint `OLD_LEAF`
    //     `ByteArray` while `!oldGcActive` (0 delta over `specBeforeBatch`
    //     pre-GC). Parallel Young GC evacuates all survivors through
    //     worker-local `specialBatch` (exact count delta asserted),
    //     subsequent Old Group Evacuation keeps the `OLD_LEAF` array pinned
    //     at its original address with intact pattern bytes across all
    //     pointers, and Full STW prunes all entries back to
    //     `<= specBeforeBatch` after dropping the holder.
    static void *test68BatchHolderSlot = NULL;
    static void *test68BatchOldArrSlot = NULL;
    test68BatchHolderSlot = NULL;
    test68BatchOldArrSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68BatchHolderSlot,
                             &test68BatchHolderSlot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test68BatchOldArrSlot,
                             &test68BatchOldArrSlot + 1);
    size_t specBeforeBatch = test68RunBatchSurvivorScenario(
        boxedPtrRtti, &test68BatchHolderSlot, &test68BatchOldArrSlot);
    test68BatchHolderSlot = NULL;
    test68BatchOldArrSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68BatchHolderSlot,
                                &test68BatchHolderSlot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68BatchOldArrSlot,
                                &test68BatchOldArrSlot + 1);
    test61ScrubStack();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.specialObjectCount <= specBeforeBatch);

    // (f) Caffeine-style `activeRawPtrPool` contention-adaptive striping
    //     (1 -> 2 -> 4 -> 8 on large heaps, 1 on <= 32 MiB) & 4-thread
    //     concurrent `specialBuf` overflow -> lock-free MPSC
    //     `specialPendingHead` + 3-state atomic Drain-by-Winner.
    static void *test68CaffeineHolderSlot = NULL;
    test68CaffeineHolderSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68CaffeineHolderSlot,
                             &test68CaffeineHolderSlot + 1);
    size_t specBeforeCaffeine = test68RunCaffeineDrainAndStripingScenario(
        boxedPtrRtti, &test68CaffeineHolderSlot);
    test68CaffeineHolderSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68CaffeineHolderSlot,
                                &test68CaffeineHolderSlot + 1);
    test61ScrubStack();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.specialObjectCount == specBeforeCaffeine);

    // (g) A permanent pin only lasts as long as the pinned object: the box
    //     must keep the array's region in place after the pinned neighbor died
    //     and Final-Mark recomputed `permanentPinCount` to zero.
    static void *test68PinnedNeighborSlot = NULL;
    test68PinnedNeighborSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68PinnedNeighborSlot,
                             &test68PinnedNeighborSlot + 1);
    test68PinnedNeighborSlot =
        scalanative_GC_alloc_array(objArrayRtti, 8U, sizeof(HelixRef_t));
    assert(test68PinnedNeighborSlot != NULL);
    // Promote the root-pinned holder first so that it does not share (and
    // thereby pin) the array's region.
    for (int r = 0; r < 4; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    test68SetupPinnedNeighborPtr(boxedPtrRtti, &test68PinnedNeighborSlot);
    // The live pinned neighbor makes the array's region promote in place.
    for (int r = 0; r < 4; r++) {
        test61ScrubStack();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    test68VerifyPinnedNeighborPtr(&test68PinnedNeighborSlot);
    test68DropPinnedNeighbor(&test68PinnedNeighborSlot);
    for (int r = 0; r < 4; r++) {
        test61ScrubStack();
        HelixCollector_CollectOld(&helixHeap, true);
        test68RunOverwriteInNewThread();
        test68VerifyPinnedNeighborPtr(&test68PinnedNeighborSlot);
    }
    test68PinnedNeighborSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68PinnedNeighborSlot,
                                &test68PinnedNeighborSlot + 1);
    test61ScrubStack();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
}

NOINLINE void
test_boxed_interior_pointers_keep_young_medium_humongous_alive(void) {
    printf(
        "[Test 68] Boxed Interior Pointers (section-2 raw Ptr fields) across "
        "Young, Old Group Evac & Full STW...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

#ifdef USES_COMPACT_CLASS_REF
    Rtti *boxedPtrRtti = (Rtti *)(__scalanative_class_base + 0x1E00);
    Rtti *holderRtti = (Rtti *)(__scalanative_class_base + 0x1F00);
#else
    static Rtti boxedPtrRttiStorage;
    static Rtti holderRttiStorage;
    Rtti *boxedPtrRtti = &boxedPtrRttiStorage;
    Rtti *holderRtti = &holderRttiStorage;
#endif
    memset(boxedPtrRtti, 0, sizeof(Rtti));
    boxedPtrRtti->rt.flags = RTTI_FLAG_HAS_CONSERVATIVE_FIELDS;
    boxedPtrRtti->size = (int32_t)sizeof(TestBoxedPtr);
    boxedPtrRtti->refFieldOffsets = testBoxedPtrOffsets;

    memset(holderRtti, 0, sizeof(Rtti));
    holderRtti->rt.flags = 0;
    holderRtti->size = (int32_t)sizeof(Test68RootHolder);
    holderRtti->refFieldOffsets = test68HolderOffsets;

    assert(HelixObject_HasRawPtrFields(boxedPtrRtti));
    assert(HelixObject_HasConservativeFields(boxedPtrRtti));
    assert(HelixObject_IsSpecialTracked(boxedPtrRtti));
    assert(!HelixObject_IsPointerFree(boxedPtrRtti));
    assert(!HelixObject_IsIntrinsicPinned(boxedPtrRtti));
    assert(!HelixObject_IsCacheableTracerOwner(boxedPtrRtti));

    // Verify section-2 fallback detection even without bit 9 set:
    Rtti noFlagRawRtti;
    memset(&noFlagRawRtti, 0, sizeof(Rtti));
    noFlagRawRtti.size = (int32_t)sizeof(TestBoxedPtr);
    noFlagRawRtti.refFieldOffsets = testBoxedPtrOffsets;
    assert(HelixObject_HasRawPtrFields(&noFlagRawRtti));
    assert(HelixObject_IsSpecialTracked(&noFlagRawRtti));
    assert(!HelixObject_IsPointerFree(&noFlagRawRtti));

    static void *test68RootSlot = NULL;
    static void *test68OldBpSlot = NULL;
    static void *test68MtHolderSlot = NULL;
    test68RootSlot = NULL;
    test68OldBpSlot = NULL;
    test68MtHolderSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68RootSlot, &test68RootSlot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test68OldBpSlot,
                             &test68OldBpSlot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test68MtHolderSlot,
                             &test68MtHolderSlot + 1);

    size_t specialsBefore = helixHeap.specialObjectCount;
    test68RunAllScenarios(boxedPtrRtti, holderRtti, &test68RootSlot,
                          &test68OldBpSlot, &test68MtHolderSlot);

    // 6. Drop all roots, scrub caller stack below frame, and run Full STW GC:
    //    every dead BoxedPtr must be pruned cleanly from specialObjects with
    //    zero leaks.
    test68RootSlot = NULL;
    test68OldBpSlot = NULL;
    test68MtHolderSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68RootSlot,
                                &test68RootSlot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68OldBpSlot,
                                &test68OldBpSlot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68MtHolderSlot,
                                &test68MtHolderSlot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    helix_mutex_lock(&helixHeap.specialObjectsLock);
    size_t specialsAfter = helixHeap.specialObjectCount;
    size_t remainingBoxedPtrs = 0U;
    for (size_t i = 0; i < specialsAfter; i++) {
        Object *o = helixHeap.specialObjects[i].obj;
        if (o != NULL && HelixObject_SafeRtti(o) == boxedPtrRtti) {
            remainingBoxedPtrs++;
        }
    }
    helix_mutex_unlock(&helixHeap.specialObjectsLock);
    quiesceBgGcEnd();
    if (specialsAfter > specialsBefore || remainingBoxedPtrs != 0U) {
        test68DumpSpecialObjectsOnFailure(specialsBefore, boxedPtrRtti);
    }
    assert(specialsAfter <= specialsBefore);
    assert(remainingBoxedPtrs == 0U);

    test68RunStep7NonMixingAndCaffeine(boxedPtrRtti);

    printf("[Test 68] PASS (BoxedPtr 256B..1MB start/mid/last, 1x/5x GC + "
           "new-thread overwrite, Old->Young, MT concurrent, off-heap filter, "
           "non-self-pinning activeRawPtrPool, Caffeine MPSC drain & prune "
           "OK)\n");
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test69WorkQueueCtx {
    HelixWorkQueue q;
    atomic_int startGate;
    atomic_int producersLeft;
    atomic_uint_fast64_t consumedCount;
    atomic_uint_fast64_t consumedXor;
    atomic_uint_fast64_t consumedSum;
    uint32_t batchesPerProducer;
    uint32_t batchLen;
} Test69WorkQueueCtx;

typedef struct Test69ProducerArg {
    Test69WorkQueueCtx *ctx;
    uint32_t tid;
} Test69ProducerArg;

static void *test69ProducerFn(void *raw) {
    Test69ProducerArg *arg = (Test69ProducerArg *)raw;
    Test69WorkQueueCtx *ctx = arg->ctx;
    void *buf[64];
    while (atomic_load_explicit(&ctx->startGate, memory_order_acquire) == 0) {
        Helix_CpuPause();
    }
    for (uint32_t b = 0U; b < ctx->batchesPerProducer; b++) {
        uintptr_t baseTag =
            ((uintptr_t)(arg->tid + 1U) << 20) | ((uintptr_t)(b + 1U) << 8);
        for (uint32_t i = 0U; i < ctx->batchLen; i++) {
            buf[i] = (void *)(baseTag | (uintptr_t)(i + 1U));
        }
        HelixWorkQueue_PushItems(&ctx->q, buf, ctx->batchLen);
        if ((b & 15U) == 0U) {
            HelixWorkQueue_PushItem(&ctx->q,
                                    (void *)(baseTag | (uintptr_t)0xF0U));
        }
    }
    atomic_fetch_sub_explicit(&ctx->producersLeft, 1, memory_order_release);
    return NULL;
}

static void *test69ConsumerFn(void *raw) {
    Test69WorkQueueCtx *ctx = (Test69WorkQueueCtx *)raw;
    while (atomic_load_explicit(&ctx->startGate, memory_order_acquire) == 0) {
        Helix_CpuPause();
    }
    uint64_t localCnt = 0ULL;
    uint64_t localXor = 0ULL;
    uint64_t localSum = 0ULL;
    for (;;) {
        HelixWorkChunk *c = HelixWorkQueue_PopChunk(&ctx->q);
        if (c != NULL) {
            localCnt += (uint64_t)c->count;
            for (size_t i = 0U; i < c->count; i++) {
                uint64_t v = (uint64_t)(uintptr_t)c->items[i];
                localXor ^= v;
                localSum += v;
            }
            HelixWorkQueue_RecycleChunk(&ctx->q, c);
            continue;
        }
        if (atomic_load_explicit(&ctx->producersLeft, memory_order_acquire) ==
                0 &&
            HelixWorkQueue_IsEmpty(&ctx->q)) {
            break;
        }
        Helix_CpuPause();
    }
    atomic_fetch_add_explicit(&ctx->consumedCount, localCnt,
                              memory_order_relaxed);
    atomic_fetch_xor_explicit(&ctx->consumedXor, localXor,
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&ctx->consumedSum, localSum,
                              memory_order_relaxed);
    return NULL;
}
#endif

NOINLINE void test_workqueue_lockfree_mpsc_and_free_cache(void) {
    printf("[Test 69] Lock-Free MPSC HelixWorkQueue & ABA-Free freeCache...\n");

    // 1. Single-threaded MPSC PushItems/PushItem, CountAtLeast over mpscHead,
    //    freeCache reuse, Clear, ResetAfterFork, and leak-free Destroy.
    HelixWorkQueue q;
    HelixWorkQueue_Init(&q);
    assert(HelixWorkQueue_IsEmpty(&q));
    assert(HelixWorkQueue_ChunkCount(&q) == 0U);
    assert(!HelixWorkQueue_CountAtLeast(&q, 1U));
    assert(HelixWorkQueue_PopChunk(&q) == NULL);

    void *batch[64];
    for (size_t i = 0U; i < 64U; i++) {
        batch[i] = (void *)(uintptr_t)(i + 1U);
    }
    HelixWorkQueue_PushItems(&q, batch, 64U);
    HelixWorkQueue_PushItem(&q, (void *)(uintptr_t)999U);
    assert(!HelixWorkQueue_IsEmpty(&q));
    assert(HelixWorkQueue_ChunkCount(&q) == 2U);
    assert(HelixWorkQueue_CountAtLeast(&q, 65U));
    assert(!HelixWorkQueue_CountAtLeast(&q, 66U));

    size_t poppedTotal = 0U;
    HelixWorkChunk *c = NULL;
    while ((c = HelixWorkQueue_PopChunk(&q)) != NULL) {
        poppedTotal += c->count;
        HelixWorkQueue_RecycleChunk(&q, c);
    }
    assert(poppedTotal == 65U);
    assert(HelixWorkQueue_IsEmpty(&q));

    // Verify lock-free freeCache holds recycled chunks & returns them cleanly.
    uint32_t cachedSlots = 0U;
    for (uint32_t st = 0U; st < HELIX_WORK_STRIPES; st++) {
        for (uint32_t s = 0U; s < HELIX_WORK_FREE_CACHE_SLOTS; s++) {
            if (atomic_load_explicit(&q.lanes[st].freeCache[s],
                                     memory_order_acquire) != NULL) {
                cachedSlots++;
            }
        }
    }
    assert(cachedSlots >= 1U);

    HelixWorkQueue_PushItems(&q, batch, 64U);
    HelixWorkQueue_Clear(&q);
    assert(HelixWorkQueue_IsEmpty(&q));
    HelixWorkQueue_Destroy(&q);

    // Verify ResetAfterFork discards populated mpscHead & freeCache chunks
    // WITHOUT invoking free() (stack-allocated chunks would abort on free()).
    HelixWorkQueue forkQ;
    HelixWorkQueue_Init(&forkQ);
    HelixWorkChunk stackQueued;
    memset(&stackQueued, 0, sizeof(stackQueued));
    stackQueued.items[0] = (void *)(uintptr_t)0x1234U;
    stackQueued.count = 1U;
    HelixWorkQueue_PushChunk(&forkQ, &stackQueued);
    HelixWorkChunk stackCached;
    memset(&stackCached, 0, sizeof(stackCached));
    HelixWorkQueue_RecycleChunk(&forkQ, &stackCached);
    assert(HelixWorkQueue_ChunkCount(&forkQ) == 1U);
    HelixWorkQueue_ResetAfterFork(&forkQ);
    assert(HelixWorkQueue_IsEmpty(&forkQ));
    assert(HelixWorkQueue_ChunkCount(&forkQ) == 0U);
    for (uint32_t st = 0U; st < HELIX_WORK_STRIPES; st++) {
        assert(atomic_load_explicit(&forkQ.lanes[st].mpscHead,
                                    memory_order_relaxed) == NULL);
        assert(atomic_load_explicit(&forkQ.lanes[st].count,
                                    memory_order_relaxed) == 0U);
        for (uint32_t s = 0U; s < HELIX_WORK_FREE_CACHE_SLOTS; s++) {
            assert(atomic_load_explicit(&forkQ.lanes[st].freeCache[s],
                                        memory_order_relaxed) == NULL);
        }
    }
    HelixWorkQueue_Destroy(&forkQ);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 2. Concurrent 4-producer x 2-consumer MPSC + PushItem + freeCache soak.
    Test69WorkQueueCtx *ctx = (Test69WorkQueueCtx *)helixTestAlignedCalloc(
        _Alignof(Test69WorkQueueCtx), sizeof(Test69WorkQueueCtx));
    HelixWorkQueue_Init(&ctx->q);
    const uint32_t nProd = 4U;
    const uint32_t nCons = 2U;
    ctx->batchesPerProducer = 640U;
    ctx->batchLen = 64U;
    atomic_init(&ctx->startGate, 0);
    atomic_init(&ctx->producersLeft, (int)nProd);
    atomic_init(&ctx->consumedCount, 0ULL);
    atomic_init(&ctx->consumedXor, 0ULL);
    atomic_init(&ctx->consumedSum, 0ULL);

    uint64_t expectedCount = 0ULL;
    uint64_t expectedXor = 0ULL;
    uint64_t expectedSum = 0ULL;
    for (uint32_t t = 0U; t < nProd; t++) {
        for (uint32_t b = 0U; b < ctx->batchesPerProducer; b++) {
            uintptr_t baseTag =
                ((uintptr_t)(t + 1U) << 20) | ((uintptr_t)(b + 1U) << 8);
            for (uint32_t i = 0U; i < ctx->batchLen; i++) {
                uint64_t v = (uint64_t)(baseTag | (uintptr_t)(i + 1U));
                expectedXor ^= v;
                expectedSum += v;
                expectedCount++;
            }
            if ((b & 15U) == 0U) {
                uint64_t v = (uint64_t)(baseTag | (uintptr_t)0xF0U);
                expectedXor ^= v;
                expectedSum += v;
                expectedCount++;
            }
        }
    }

    pthread_t prods[4], cons[2];
    Test69ProducerArg pargs[4];
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (uint32_t t = 0U; t < nProd; t++) {
        pargs[t].ctx = ctx;
        pargs[t].tid = t;
        int rc = pthread_create(&prods[t], NULL, test69ProducerFn, &pargs[t]);
        assert(rc == 0);
        (void)rc;
    }
    for (uint32_t ci = 0U; ci < nCons; ci++) {
        int rc = pthread_create(&cons[ci], NULL, test69ConsumerFn, ctx);
        assert(rc == 0);
        (void)rc;
    }
    atomic_store_explicit(&ctx->startGate, 1, memory_order_release);
    for (uint32_t t = 0U; t < nProd; t++) {
        int rc = pthread_join(prods[t], NULL);
        assert(rc == 0);
        (void)rc;
    }
    for (uint32_t ci = 0U; ci < nCons; ci++) {
        int rc = pthread_join(cons[ci], NULL);
        assert(rc == 0);
        (void)rc;
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    assert(atomic_load_explicit(&ctx->consumedCount, memory_order_acquire) ==
           expectedCount);
    assert(atomic_load_explicit(&ctx->consumedXor, memory_order_acquire) ==
           expectedXor);
    assert(atomic_load_explicit(&ctx->consumedSum, memory_order_acquire) ==
           expectedSum);
    assert(HelixWorkQueue_IsEmpty(&ctx->q));
    for (uint32_t st = 0U; st < HELIX_WORK_STRIPES; st++) {
        assert(atomic_load_explicit(&ctx->q.lanes[st].mpscHead,
                                    memory_order_acquire) == NULL);
        assert(atomic_load_explicit(&ctx->q.lanes[st].count,
                                    memory_order_acquire) == 0U);
    }
    HelixWorkQueue_Destroy(&ctx->q);
    free(ctx);
#endif
    printf("  [Test 69] PASS (lock-free MPSC PushChunk/PushItems, freeCache "
           "reuse, CountAtLeast, ResetAfterFork & 4P2C exact-once XOR OK)\n");
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test70PinnedWorkerArg {
    int tid;
    size_t count;
    ArrayHeader **outBlobs;
    atomic_int *startGate;
} Test70PinnedWorkerArg;

static void *test70PinnedWorkerFn(void *raw) {
    Test70PinnedWorkerArg *a = (Test70PinnedWorkerArg *)raw;
    while (atomic_load_explicit(a->startGate, memory_order_acquire) == 0) {
        Helix_CpuPause();
        scalanative_GC_yield();
    }
    // Seed distinct non-zero per-worker probes `{1, 2, 3, 4}` so workers map
    // bijectively across all 4 stripes on BOTH 1-vCPU Linux (`cpuId ^ probe`)
    // and non-Linux (`probe & 3`), eliminating low-core scheduling flakiness.
    assert(currentMutatorThread != NULL);
    currentMutatorThread->poolProbe = (uint32_t)(a->tid + 1U);
    for (size_t i = 0U; i < a->count; i++) {
        ArrayHeader *blob =
            (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 128, 1);
        assert(blob != NULL);
        uint8_t *payload = (uint8_t *)(blob + 1);
        uint8_t tag = (uint8_t)(((uint32_t)a->tid * 37U + (uint32_t)i) ^ 0x5AU);
        for (size_t b = 0U; b < 128U; b++) {
            payload[b] = (uint8_t)(tag ^ (uint8_t)b);
        }
        a->outBlobs[i] = blob;
        if ((i & 31U) == 0U) {
            scalanative_GC_yield();
        }
    }
    return NULL;
}

static NOINLINE void test70RunMultiStripeBlobSoak(void) {
    enum { T70_THREADS = 4, T70_PER_THREAD = 192 };
    ArrayHeader *blobs[T70_THREADS * T70_PER_THREAD];
    memset(blobs, 0, sizeof(blobs));
    scalanative_GC_add_roots(blobs, blobs + T70_THREADS * T70_PER_THREAD);
    // On Linux the stripe also depends on the CPU a worker runs on, so all
    // workers can meet in one stripe: run them again then.
    uint32_t occupiedStripes = 0U;
    for (int round = 0; round < 16 && occupiedStripes < 2U; round++) {
        atomic_int startGate;
        atomic_init(&startGate, 0);
        pthread_t th[T70_THREADS];
        Test70PinnedWorkerArg args[T70_THREADS];
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        for (int t = 0; t < T70_THREADS; t++) {
            args[t].tid = t;
            args[t].count = T70_PER_THREAD;
            args[t].outBlobs = &blobs[t * T70_PER_THREAD];
            args[t].startGate = &startGate;
            int rc = scalanative_GC_pthread_create(
                &th[t], NULL, test70PinnedWorkerFn, &args[t]);
            assert(rc == 0);
        }
        atomic_store_explicit(&startGate, 1, memory_order_release);
        for (int t = 0; t < T70_THREADS; t++) {
            int rc = pthread_join(th[t], NULL);
            assert(rc == 0);
        }
        HelixMutatorThread_Admit(currentMutatorThread);

        // Verify >= 2 distinct stripes in activePinnedPool were populated live!
        occupiedStripes = 0U;
        for (uint32_t s = 0U; s < 4U; s++) {
            if (atomic_load_explicit(&helixHeap.activePinnedPool.slots[s],
                                     memory_order_acquire) != UINT32_MAX) {
                occupiedStripes++;
            }
        }
    }
    assert(occupiedStripes >= 2U);

    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    for (int t = 0; t < T70_THREADS; t++) {
        for (size_t i = 0U; i < T70_PER_THREAD; i++) {
            ArrayHeader *blob = blobs[t * T70_PER_THREAD + i];
            assert(blob != NULL);
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)blob);
            assert(atomic_load_explicit(&helixHeap.regions[rIdx].state,
                                        memory_order_acquire) ==
                   HELIX_REGION_OLD);
            assert(
                atomic_load_explicit(&helixHeap.regions[rIdx].permanentPinCount,
                                     memory_order_acquire) > 0U);
            uint8_t *payload = (uint8_t *)(blob + 1);
            uint8_t tag = (uint8_t)(((uint32_t)t * 37U + (uint32_t)i) ^ 0x5AU);
            for (size_t b = 0U; b < 128U; b++) {
                assert(payload[b] == (uint8_t)(tag ^ (uint8_t)b));
            }
        }
    }
    memset(blobs, 0, sizeof(blobs));
    scalanative_GC_remove_roots(blobs, blobs + T70_THREADS * T70_PER_THREAD);
}
#endif

NOINLINE void test_wave_c3_striped_pinned_pool_and_probe_rehash(void) {
    printf("[Test 70] Wave C3 Striped activePinnedPool & Caffeine Probe "
           "Rehash...\n");

    // 1. Verify hardware CPU-ID locality (`cpuId >= 0, probe == 0`) and
    //    guaranteed single-step collision escape across both Linux and
    //    non-Linux paths (`cpuId >= 0` and `cpuId == -1`), including high-64b
    //    salts on LP64.
    const uint32_t stripeTiers[4] = {2U, 4U, 8U, 16U};
    for (size_t t = 0U; t < 4U; t++) {
        uint32_t stripes = stripeTiers[t];
        for (int cpu = 0; cpu < 16; cpu++) {
            uint32_t hwIdx = HelixHeap_SelectStripeWithProbe(
                cpu, 0U, (uintptr_t)0x12340000ULL, stripes);
            assert(hwIdx == ((uint32_t)cpu & (stripes - 1U)));
        }
        const int testCpus[2] = {4, -1};
        for (int ci = 0; ci < 2; ci++) {
            int cpuId = testCpus[ci];
            uint32_t probe = 0U;
            uintptr_t salt =
                (uintptr_t)(0xDEADBEEF00001000ULL + (uint64_t)t * 64ULL);
            uint32_t seenMask = 0U;
            uint32_t prevIdx =
                HelixHeap_SelectStripeWithProbe(cpuId, probe, salt, stripes);
            seenMask |= (1U << prevIdx);
            for (uint32_t step = 1U; step <= 256U; step++) {
                HelixHeap_RehashPoolProbe(&probe, cpuId, salt, step, stripes);
                assert(probe != 0U);
                uint32_t nextIdx = HelixHeap_SelectStripeWithProbe(
                    cpuId, probe, salt, stripes);
                assert(nextIdx < stripes);
                assert(nextIdx != prevIdx);
                seenMask |= (1U << nextIdx);
                prevIdx = nextIdx;
            }
            assert(seenMask == ((1U << stripes) - 1U));
        }
    }

    // 2. Verify `HELIX_POOL_CLASS_PINNED` contention-adaptive tier ceilings,
    //    off-by-one boundaries, ILP32-safe 64-bit shift (4 GiB @ 256 KiB / 1M),
    //    and tail-shrink ceiling clamp.
    HelixHeap *mockHeap = helixTestAllocZeroedHeap();
    mockHeap->regionShift = 18; // 256 KiB regions
    atomic_init(&mockHeap->committedRegions, 128U);
    HelixActiveRegionPool mockPinned;
    HelixActivePool_InitPinned(&mockPinned);
    assert(mockPinned.poolClass == HELIX_POOL_CLASS_PINNED);
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 1U);

    // Boundary checks: 128 (32 MiB) -> 1; 129 (>32 MiB) -> 2; 511 -> 2;
    // 512 (128 MiB) -> 4; 16384 (4 GiB) -> 4 (no 32-bit shift overflow).
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 128U) == 1U);
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 129U) == 2U);
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 511U) == 2U);
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 512U) == 4U);
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 16384U) == 4U);
    mockHeap->regionShift = 20; // 1 MiB regions
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 64U) == 2U);
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 127U) == 2U);
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 128U) == 4U);
    mockHeap->regionShift = 18;

    // 32 MiB (128 regions): strictly 1 stripe even under heavy contention.
    atomic_store_explicit(&mockHeap->committedRegions, 128U,
                          memory_order_relaxed);
    for (int i = 0; i < 64; i++) {
        HelixActivePool_NoteContention(mockHeap, &mockPinned, 2U);
    }
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 1U);

    // 64 MiB (256 regions): sustained contention (threshold 32) expands 1 -> 2.
    atomic_store_explicit(&mockHeap->committedRegions, 256U,
                          memory_order_relaxed);
    for (int i = 0; i < 20; i++) {
        HelixActivePool_NoteContention(mockHeap, &mockPinned, 2U);
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 2U);
#endif

    // 128 MiB (512 regions) & 1 GiB (4096 regions): expands 2 -> 4, capped
    // at 4.
    atomic_store_explicit(&mockHeap->committedRegions, 512U,
                          memory_order_relaxed);
    for (int i = 0; i < 32; i++) {
        HelixActivePool_NoteContention(mockHeap, &mockPinned, 2U);
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 4U);
#endif
    atomic_store_explicit(&mockHeap->committedRegions, 4096U,
                          memory_order_relaxed);
    for (int i = 0; i < 32; i++) {
        HelixActivePool_NoteContention(mockHeap, &mockPinned, 4U);
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 4U);
#endif
    // Tail-shrink ceiling returns to 1 on <= 32 MiB.
    assert(HelixActivePool_MaxStripesFor(mockHeap, &mockPinned, 128U) == 1U);

    // 3. Verify `HelixActivePool_PruneUnpinnedSlotsSTW(pool, heap, committed)`
    //    across stripes (0, 1, 2, 3, 15): 3rd arg `committed = 4U` is the
    //    committed-region bound, so slot 1 (`pin == 0`) AND slot 2 (`rId == 4
    //    >= committed`) are pruned while pinned in-range slots 0, 3, 15 stay.
    //    Also verify stripeCount collapses to 1 when non-zero stripes drain,
    //    and `HelixActivePool_ClearRegion` clears retired stripes after shrink.
    HelixRegion mockRegions[5];
    memset(mockRegions, 0, sizeof(mockRegions));
    atomic_init(&mockRegions[0].permanentPinCount, 2U);
    atomic_init(&mockRegions[1].permanentPinCount, 0U);
    atomic_init(&mockRegions[2].permanentPinCount, 1U);
    atomic_init(&mockRegions[3].permanentPinCount, 3U);
    atomic_init(&mockRegions[4].permanentPinCount, 1U);
    mockHeap->regions = mockRegions;
    atomic_store_explicit(&mockPinned.stripeCount, 4U, memory_order_relaxed);
    atomic_store_explicit(&mockPinned.slots[0], 0U, memory_order_relaxed);
    atomic_store_explicit(&mockPinned.slots[1], 1U, memory_order_relaxed);
    atomic_store_explicit(&mockPinned.slots[2], 4U, memory_order_relaxed);
    atomic_store_explicit(&mockPinned.slots[3], 3U, memory_order_relaxed);
    atomic_store_explicit(&mockPinned.slots[HELIX_ACTIVE_REGION_STRIPES - 1U],
                          2U, memory_order_relaxed);
    HelixActivePool_PruneUnpinnedSlotsSTW(&mockPinned, mockHeap, 4U);
    assert(atomic_load_explicit(&mockPinned.slots[0], memory_order_relaxed) ==
           0U);
    assert(atomic_load_explicit(&mockPinned.slots[1], memory_order_relaxed) ==
           UINT32_MAX);
    assert(atomic_load_explicit(&mockPinned.slots[2], memory_order_relaxed) ==
           UINT32_MAX);
    assert(atomic_load_explicit(&mockPinned.slots[3], memory_order_relaxed) ==
           3U);
    assert(atomic_load_explicit(
               &mockPinned.slots[HELIX_ACTIVE_REGION_STRIPES - 1U],
               memory_order_relaxed) == 2U);
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 4U);
    // Unpin stripes 3 & 15 -> PruneUnpinnedSlotsSTW clears them AND collapses
    // stripeCount back to 1U.
    atomic_store_explicit(&mockRegions[3].permanentPinCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&mockRegions[2].permanentPinCount, 0U,
                          memory_order_relaxed);
    HelixActivePool_PruneUnpinnedSlotsSTW(&mockPinned, mockHeap, 4U);
    assert(atomic_load_explicit(&mockPinned.slots[0], memory_order_relaxed) ==
           0U);
    assert(atomic_load_explicit(&mockPinned.slots[3], memory_order_relaxed) ==
           UINT32_MAX);
    assert(atomic_load_explicit(
               &mockPinned.slots[HELIX_ACTIVE_REGION_STRIPES - 1U],
               memory_order_relaxed) == UINT32_MAX);
    assert(atomic_load_explicit(&mockPinned.stripeCount,
                                memory_order_relaxed) == 1U);
    // ClearRegion clears even high retired slots when stripeCount == 1U.
    atomic_store_explicit(&mockPinned.slots[3], 3U, memory_order_relaxed);
    HelixActivePool_ClearRegion(&mockPinned, 3U);
    assert(atomic_load_explicit(&mockPinned.slots[3], memory_order_relaxed) ==
           UINT32_MAX);
    free(mockHeap);

    // 4. Live multi-stripe `activePinnedPool` soak + `AllocImmortal` stripe-0
    //    density invariant across Young + Old + Full STW GC cycles.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // On the <= 32 MiB harness heap, default activePinnedPool stays 1 stripe.
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.stripeCount,
                                memory_order_acquire) == 1U);
    // Temporarily arm 4 stripes to exercise true multi-stripe concurrent
    // BlobArray allocation, probe spreading, and post-GC collapse back to 1.
    // Test 70 runs at the end of main() after prior tests release transient
    // pinned roots; ResetSlots only clears cached pool heads (never unpins).
    HelixActivePool_ResetSlots(&helixHeap.activePinnedPool);
    atomic_store_explicit(&helixHeap.activePinnedPool.stripeCount, 4U,
                          memory_order_release);

    // Immortal allocation MUST stay strictly on stripe 0 (zero multi-stripe
    // immortal fragmentation) even while activePinnedPool.stripeCount == 4.
    static _Atomic(uintptr_t) sT70ImmRoot = 0;
    scalanative_GC_add_roots(&sT70ImmRoot, &sT70ImmRoot + 1);
    TestNode *imm0 = (TestNode *)HelixHeap_AllocImmortal(&helixHeap, nodeRtti,
                                                         sizeof(TestNode));
    assert(imm0 != NULL);
    helixStoreRef(&sT70ImmRoot, imm0);
    uint32_t immR0 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)imm0);
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.slots[0],
                                memory_order_acquire) == immR0);
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.slots[1],
                                memory_order_acquire) == UINT32_MAX);
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.slots[2],
                                memory_order_acquire) == UINT32_MAX);
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.slots[3],
                                memory_order_acquire) == UINT32_MAX);

    test70RunMultiStripeBlobSoak();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    // After releasing all transient BlobArrays, non-zero pinned stripes drain
    // and PruneUnpinnedSlotsSTW collapses activePinnedPool back to 1 stripe
    // while keeping the live immortal singleton's region pinned in stripe 0.
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.stripeCount,
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.slots[0],
                                memory_order_acquire) == immR0);
    assert(atomic_load_explicit(&helixHeap.regions[immR0].permanentPinCount,
                                memory_order_acquire) > 0U);
    atomic_store_explicit(&sT70ImmRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&sT70ImmRoot, &sT70ImmRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.activePinnedPool.stripeCount,
                                memory_order_acquire) == 1U);
    printf("  [Test 70] PASS (probe collision escape, activePinnedPool 1/2/4 "
           "tier ceilings + shrink/prune collapse, AllocImmortal stripe-0 & "
           "4T live multi-stripe BlobArray soak OK)\n");
#else
    printf("  [Test 70] PASS (probe collision escape, activePinnedPool 1/2/4 "
           "tier ceilings + shrink/prune collapse OK)\n");
#endif
}

NOINLINE void test_wave_c5_simd_freq_sketch_decay_and_grouping(void) {
    printf("[Test 71] Wave C5 Hardware-SIMD HelixFreqSketch, Decay Protection "
           "& Hot-Old Grouping...\n");

    // 1. Unit verification of HelixFreqSketch (512 counters) &
    //    HelixFreqSketch64 (128 counters), saturation, auto-halving, heavy-
    //    hitter separation under noise, and HelixSimd_SampleDirtyCardsCapped.
    {
        HelixFreqSketch sk;
        HelixFreqSketch_Init(&sk, 0U);
        assert(HelixFreqSketch_SampleSize(&sk) ==
               HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE);
        for (uint32_t i = 0U; i < 20U; i++) {
            HelixFreqSketch_Increment(&sk, 777U);
        }
        assert(HelixFreqSketch_Frequency(&sk, 777U) ==
               HELIX_FREQ_SKETCH_MAX_FREQ);
        // Flood 400 distinct cold keys to trigger at least one SIMD halve.
        for (uint32_t k = 1000U; k < 1400U; k++) {
            HelixFreqSketch_Increment(&sk, k);
            if ((k & 31U) == 0U) {
                HelixFreqSketch_Increment(&sk, 777U);
            }
        }
        assert(HelixFreqSketch_HalveCount(&sk) >= 1ULL);
        assert(HelixFreqSketch_Frequency(&sk, 777U) >= 6U);
        assert(HelixFreqSketch_Frequency(&sk, 999999U) <= 2U);

        // Zero-initialized compact 64B sketch lazy-clamps sampleSize and ages.
        HelixFreqSketch64 sk64 = {0};
        for (uint32_t k = 0U; k < 120U; k++) {
            HelixFreqSketch64_Increment(&sk64, k);
        }
        assert(HelixFreqSketch64_SampleSize(&sk64) ==
               HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE);
        assert(HelixFreqSketch64_HalveCount(&sk64) >= 1ULL);

        // HelixSimd_SampleDirtyCardsCapped across 64B/16B/8B/1B tails.
        uint8_t cards[139];
        memset(cards, 0, sizeof(cards));
        assert(HelixSimd_SampleDirtyCardsCapped(cards, 0U, sizeof(cards), 4U) ==
               0U);
        cards[71] = HELIX_CARD_DIRTY;
        cards[138] = HELIX_CARD_YOUNG_ONLY;
        assert(HelixSimd_SampleDirtyCardsCapped(cards, 0U, sizeof(cards), 4U) ==
               2U);
        cards[0] = HELIX_CARD_DIRTY;
        cards[63] = HELIX_CARD_DIRTY;
        cards[100] = HELIX_CARD_DIRTY;
        assert(HelixSimd_SampleDirtyCardsCapped(cards, 0U, sizeof(cards), 4U) ==
               4U);
        assert(HelixSimd_SampleDirtyCardsCapped(cards, 0U, sizeof(cards), 2U) ==
               2U);
    }

    // 2. Old-grouping tie-break penalty + exact liveBytes & 256 MiB cap safety:
    //    `rSparseHot` (20% live, hotFreq=12 -> score 23.75%) MUST still sort
    //    first (no leak); `rCold` (58% live, hotFreq=0 -> score 58.0%) MUST
    //    sort ahead of `rHot` (55% live, hotFreq=12 -> score 65.3%) so
    //    tight-budget Old GC evacuates cold regions before hot-mutating caches.
    {
        HelixRegion regs[3];
        memset(regs, 0, sizeof(regs));
        const size_t regSz = (size_t)256U << 10;
        const size_t liveVals[3] = {
            (regSz * 55U) / 100U, // id 0: rHot (55% live, hotFreq=12 -> 65.3%)
            (regSz * 58U) / 100U, // id 1: rCold (58% live, hotFreq=0 -> 58.0%)
            (regSz * 20U) / 100U  // id 2: rSparseHot (20% live, hotFreq=12 ->
                                  //       23.75%)
        };
        for (uint32_t i = 0U; i < 3U; i++) {
            regs[i].id = i;
            regs[i].humongousSpan = 1U;
            atomic_init(&regs[i].state, (int)HELIX_REGION_OLD);
            atomic_init(&regs[i].groupId, (int8_t)-1);
            atomic_init(&regs[i].liveBytes, liveVals[i]);
            atomic_init(&regs[i].tams, (uintptr_t)0x100000ULL);
            atomic_init(&regs[i].top, (uintptr_t)0x100000ULL);
            atomic_init(&regs[i].permanentPinCount, 0U);
            atomic_init(&regs[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
            atomic_init(&regs[i].regionFlags, HELIX_REGION_FLAG_NONE);
        }
        HelixFreqSketch hotSk;
        HelixFreqSketch_Init(&hotSk, 0U);
        for (uint32_t n = 0U; n < 12U; n++) {
            HelixFreqSketch_Increment(&hotSk, 0U);
            HelixFreqSketch_Increment(&hotSk, 2U);
        }
        assert(HelixFreqSketch_Frequency(&hotSk, 0U) == 12U);
        assert(HelixFreqSketch_Frequency(&hotSk, 1U) == 0U);
        assert(HelixFreqSketch_Frequency(&hotSk, 2U) == 12U);

        // With freeRegionCount=1 (enough for 20%+58%=78% <= 100%, NOT 133%),
        // maxGroups=1 must select rSparseHot (2) and rCold (1) and defer
        // rHot (0), recording EXACT true liveBytes.
        HelixGroupingInput gIn = {
            .regions = regs,
            .regionCount = 3U,
            .regionSize = regSz,
            .freeRegionCount = 1U,
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.0,
            .liveThreshold = 0.85,
            .youngRatio = 0.0,
            .maxGroups = 1U,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
            .hotMutationSketch = &hotSk,
        };
        HelixGroupPlan plan;
        HelixGroupPlan_Init(&plan);
        HelixGrouping_ConstructGroups(&gIn, &plan);
        assert(plan.groupCount == 1U);
        assert(plan.groups[0].count == 2U);
        assert(plan.groups[0].regionIds[0] == 2U);
        assert(plan.groups[0].regionIds[1] == 1U);
        assert(plan.groups[0].totalLiveBytes == liveVals[2] + liveVals[1]);
        assert(atomic_load_explicit(&regs[0].groupId, memory_order_relaxed) ==
               -1);
        assert(atomic_load_explicit(&regs[1].groupId, memory_order_relaxed) ==
               0);
        assert(atomic_load_explicit(&regs[2].groupId, memory_order_relaxed) ==
               0);

        // Control: with hotMutationSketch == NULL, rHot (55%) sorts ahead of
        // rCold (58%) as before (20% + 55% = 75% <= 100%).
        gIn.hotMutationSketch = NULL;
        HelixGrouping_ConstructGroups(&gIn, &plan);
        assert(plan.groupCount == 1U);
        assert(plan.groups[0].count == 2U);
        assert(plan.groups[0].regionIds[0] == 2U);
        assert(plan.groups[0].regionIds[1] == 0U);

        // Genuine >= 2 GiB (6 x 512 MiB = 3 GiB) 256 MiB per-group cap check
        // with active `hotMutationSketch`: every group MUST obey
        // `totalLiveBytes <= HELIX_OLD_GROUP_MAX_LIVE_BYTES` (256 MiB).
        HelixRegion bigRegs[6];
        memset(bigRegs, 0, sizeof(bigRegs));
        const size_t bigRegSz = (size_t)512U << 20;
        const size_t bigLive = (size_t)160U << 20; // 2 * 160 MiB = 320 > 256
        for (uint32_t i = 0U; i < 6U; i++) {
            bigRegs[i].id = i;
            bigRegs[i].humongousSpan = 1U;
            atomic_init(&bigRegs[i].state, (int)HELIX_REGION_OLD);
            atomic_init(&bigRegs[i].groupId, (int8_t)-1);
            atomic_init(&bigRegs[i].liveBytes, bigLive);
            atomic_init(&bigRegs[i].tams, (uintptr_t)0x100000ULL);
            atomic_init(&bigRegs[i].top, (uintptr_t)0x100000ULL);
            atomic_init(&bigRegs[i].permanentPinCount, 0U);
            atomic_init(&bigRegs[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
            atomic_init(&bigRegs[i].regionFlags, HELIX_REGION_FLAG_NONE);
        }
        HelixGroupingInput bigIn = {
            .regions = bigRegs,
            .regionCount = 6U,
            .regionSize = bigRegSz,
            .freeRegionCount = 4U,
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.0,
            .liveThreshold = 0.85,
            .youngRatio = 0.0,
            .maxGroups = 4U,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
            .hotMutationSketch = &hotSk,
        };
        HelixGrouping_ConstructGroups(&bigIn, &plan);
        assert(plan.groupCount == 4U);
        for (uint32_t g = 0U; g < plan.groupCount; g++) {
            assert(plan.groups[g].totalLiveBytes <=
                   HELIX_OLD_GROUP_MAX_LIVE_BYTES);
            assert(plan.groups[g].count == 1U);
        }
        HelixGroupPlan_Destroy(&plan);
    }

    // 3. Live `decayChurnSketch` protection vs cold burst decay & eventual idle
    //    release (runs on platforms whose backing store supports page release).
    if (helixHeap.backingStore == NULL ||
        helixHeap.backingStore->supportsPageRelease) {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        bool savedBlocked = atomic_exchange_explicit(
            &helixHeap.youngGcBlocked, false, memory_order_seq_cst);
        // Pin normal two-stage MUZZY decay so ambient host RAM pressure (<24%
        // free on macOS/CI) does not trigger emergency direct-CLEAN bypass and
        // mask the non-aggressive TinyLFU 2/4/8 idle-tick grace window under
        // test.
        int savedMuzzyMode =
            HelixMemoryControl_MuzzyDecayMode(&helixHeap.memCtrl);
        HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, 1);
        uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
        // Allocate enough regions to exceed `warmFloor` by >= 4 DIRTY free
        // regions so both a cold burst region and a hot working-set region sit
        // past `warmFloor`.
        uint32_t ids[64];
        uint32_t count = 0U;
        while (count < 64U && count < committed) {
            HelixRegion *r =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, false);
            if (r == NULL) {
                break;
            }
            uintptr_t b = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, r->id);
            memset((void *)b, 0x5A, 4096U);
            atomic_store_explicit(&r->top, b + 4096U, memory_order_release);
            raiseTestDirtyLimit(r, b + 4096U);
            ids[count++] = r->id;
        }
        assert(count >= 4U);
        // Sort ascending so the highest 2 IDs are guaranteed above `warmFloor`.
        for (uint32_t i = 1U; i < count; i++) {
            uint32_t key = ids[i];
            uint32_t j = i;
            while (j > 0U && ids[j - 1U] > key) {
                ids[j] = ids[j - 1U];
                j--;
            }
            ids[j] = key;
        }
        uint32_t coldId = ids[count - 1U];
        uint32_t hotId = ids[count - 2U];

        mutex_lock(&helixHeap.regionLock);
        HelixFreqSketch_Reset(&helixHeap.decayChurnSketch);
        for (uint32_t n = 0U; n < 10U; n++) {
            HelixFreqSketch_Increment(&helixHeap.decayChurnSketch, hotId);
        }
        mutex_unlock(&helixHeap.regionLock);
        for (uint32_t i = 0U; i < count; i++) {
            HelixHeap_FreeRegion(&helixHeap, ids[i]);
            assert(helixHeap.regions[ids[i]].decayState ==
                   HELIX_REGION_DECAY_DIRTY);
        }
        uint64_t skipsBefore = atomic_load_explicit(
            &helixHeap.decaySketchProtectedSkips, memory_order_relaxed);
        // After 2 non-aggressive ticks, `coldId` (freq=0) decays immediately,
        // while `hotId` (freq=10 -> requiredIdle=8) stays DIRTY & warm!
        HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
        assert(helixHeap.regions[coldId].decayState !=
               HELIX_REGION_DECAY_DIRTY);
        assert(helixHeap.regions[hotId].decayState == HELIX_REGION_DECAY_DIRTY);
        assert(atomic_load_explicit(&helixHeap.decaySketchProtectedSkips,
                                    memory_order_relaxed) > skipsBefore);
        // After 6 more non-aggressive ticks (total 8 idle ticks), `hotId`
        // decays cleanly so RSS never leaks on sustained idle.
        for (int tick = 0; tick < 6; tick++) {
            HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
        }
        assert(helixHeap.regions[hotId].decayState != HELIX_REGION_DECAY_DIRTY);

        // Positive aggressive-decay control: even with freq == 10, an
        // aggressive decay tick (`aggressive == true`, e.g., Old/Full/Periodic
        // GC) immediately cools `hotId` in 1 call (zero RSS return blockage).
        _Static_assert(sizeof(*helixHeap.freeHotBitmap) == sizeof(uint64_t) &&
                           sizeof(*helixHeap.freeColdBitmap) ==
                               sizeof(uint64_t),
                       "freeHotBitmap/freeColdBitmap use 64-bit words on all "
                       "32-bit and 64-bit targets");
        mutex_lock(&helixHeap.regionLock);
        HelixRegion *hotR = &helixHeap.regions[hotId];
        uintptr_t hotBase =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, hotId);
        uint32_t hw = hotId >> 6;
        uint64_t hb = 1ULL << (hotId & 63U);
        hotR->decayState = HELIX_REGION_DECAY_DIRTY;
        hotR->idleCycles = 0U;
        raiseTestDirtyLimit(hotR, hotBase + 4096U);
        bool wasMuzzy = (helixHeap.freeMuzzyBitmap[hw] & hb) != 0ULL;
        bool wasClean =
            ((helixHeap.freeColdBitmap[hw] & ~helixHeap.freeMuzzyBitmap[hw]) &
             hb) != 0ULL;
        helixHeap.freeMuzzyBitmap[hw] &= ~hb;
        helixHeap.freeColdBitmap[hw] &= ~hb;
        helixHeap.freeHotBitmap[hw] |= hb;
        if (wasMuzzy) {
            atomic_fetch_sub_explicit(&helixHeap.freeMuzzyRegionCount, 1U,
                                      memory_order_release);
        }
        if (wasClean) {
            atomic_fetch_sub_explicit(&helixHeap.freeCleanRegionCount, 1U,
                                      memory_order_release);
        }
        mutex_unlock(&helixHeap.regionLock);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        assert(helixHeap.regions[hotId].decayState != HELIX_REGION_DECAY_DIRTY);
        HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, savedMuzzyMode);
        atomic_store_explicit(&helixHeap.youngGcBlocked, savedBlocked,
                              memory_order_seq_cst);
    }

    // 4. Live Old GC Phase 2 dirty-card sampling into `oldCardHotSketch`
    //    (owned by `gcCycleLock`; test runs quiescently outside Old GC) with
    //    both a clean-heap negative control (`Size == 0`) and a dirty-card
    //    positive assertion (`Size >= 1 && Frequency >= 1`).
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        static _Atomic(uintptr_t) sT71OldRoot = 0;
        scalanative_GC_add_roots(&sT71OldRoot, &sT71OldRoot + 1);
        TestNode *parent = allocNode(71001ULL);
        helixStoreRef(&sT71OldRoot, parent);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
        parent = (TestNode *)helixLoadRef(&sT71OldRoot);
        assert(parent != NULL);
        uint32_t oldRegId =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)parent);
        assert(atomic_load_explicit(&helixHeap.regions[oldRegId].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        // Clear any tenure-time cards on `oldRegId` (`parent->next == NULL`,
        // zero outgoing refs) so the clean negative control has 0 dirty cards.
        {
            uint32_t cShift = helixHeap.regionShift - HELIX_CARD_SHIFT;
            size_t cStart = (size_t)oldRegId << cShift;
            size_t cCount = (size_t)1U << cShift;
            memset(&helixHeap.cardTable[cStart], 0, cCount);
            if (helixHeap.oldDeltaCards != NULL) {
                memset(&helixHeap.oldDeltaCards[cStart], 0, cCount);
            }
        }
        // Negative control: with clean cards in `oldRegId`, Phase 2 sampling
        // records `Frequency(oldRegId) == 0U` and establishes the exact
        // baseline `cleanSize` across any pinned residual Old regions.
        mutex_lock(&helixHeap.gcCycleLock);
        HelixFreqSketch_Reset(&helixHeap.oldCardHotSketch);
        mutex_unlock(&helixHeap.gcCycleLock);
        HelixCollector_CollectOld(&helixHeap, true);
        uint32_t cleanSize = HelixFreqSketch_Size(&helixHeap.oldCardHotSketch);
        assert(HelixFreqSketch_Frequency(&helixHeap.oldCardHotSketch,
                                         oldRegId) == 0U);
        parent = (TestNode *)helixLoadRef(&sT71OldRoot);
        assert(parent != NULL);
        oldRegId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)parent);
        assert(atomic_load_explicit(&helixHeap.regions[oldRegId].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        // Positive test: reset sketch, dirty parent's Old card via the real
        // card barrier before Old GC -> Phase 2 MUST increment
        // `oldCardHotSketch` by +1 over `cleanSize` with `Frequency >= 1U`.
        mutex_lock(&helixHeap.gcCycleLock);
        HelixFreqSketch_Reset(&helixHeap.oldCardHotSketch);
        mutex_unlock(&helixHeap.gcCycleLock);
        TestNode *youngChild = allocNode(71002ULL);
        helixStoreRef(&parent->next, youngChild);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&parent->next,
                                    sizeof(parent->next));
        HelixCollector_CollectOld(&helixHeap, true);
        assert(HelixFreqSketch_Size(&helixHeap.oldCardHotSketch) >=
               cleanSize + 1U);
        assert(HelixFreqSketch_Frequency(&helixHeap.oldCardHotSketch,
                                         oldRegId) >= 1U);
        atomic_store_explicit(&sT71OldRoot, 0, memory_order_release);
        scalanative_GC_remove_roots(&sT71OldRoot, &sT71OldRoot + 1);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 71] PASS (SIMD HelixFreqSketch/64 aging, hot-Old grouping "
           "tie-break + 256MiB safety, decay working-set protection & idle "
           "release, live Old dirty-card sampling OK)\n");
}

static NOINLINE void test72AllocTransientYoungBurst(void) {
    for (int i = 0; i < 64; i++) {
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096, 1);
        assert(arr != NULL);
        ((uint8_t *)(arr + 1))[0] = (uint8_t)i;
    }
}

NOINLINE void test_wave_c4_window_climber_young_ratio_pacing(void) {
    printf("[Test 72] Wave C4 Fixed-Point HelixWindowClimber & Young-Ratio "
           "Pacing...\n");

    // 1. Unit verification of HelixWindowClimber: cold-start bias, anchor
    //    rollback into AUDIT with step halving, phase-shift recovery, periodic
    //    PROBE, symmetric wall clamp [-150, +150], and half-up ApplyTarget.
    {
        HelixWindowClimber c;
        HelixPolicy_ClimberInit(&c);
        assert(c.offsetPermille == 0);
        assert(c.stepPermille == HELIX_CLIMBER_INIT_STEP_PERMILLE);
        assert(c.state == HELIX_CLIMBER_STATE_CLIMB);

        // Low survival (10%) biases initial direction to GROW (+30).
        int32_t o1 = HelixPolicy_ClimberObserve(&c, 100U, 20U, 30U);
        assert(o1 == HELIX_CLIMBER_INIT_STEP_PERMILLE);
        assert(c.direction == HELIX_CLIMBER_DIR_GROW);

        // Regression (> deadband) rolls back to anchor (0), flips direction to
        // SHRINK, halves step 30 -> 15, and enters AUDIT.
        int32_t o2 = HelixPolicy_ClimberObserve(&c, 350U, 100U, 120U);
        assert(o2 == 0);
        assert(c.state == HELIX_CLIMBER_STATE_AUDIT);
        assert(c.direction == HELIX_CLIMBER_DIR_SHRINK);
        assert(c.stepPermille == 15);

        // High-survival cold start biases SHRINK (-30).
        HelixWindowClimber cHi;
        HelixPolicy_ClimberInit(&cHi);
        int32_t oHi = HelixPolicy_ClimberObserve(&cHi, 600U, 100U, 50U);
        assert(oHi == -HELIX_CLIMBER_INIT_STEP_PERMILLE);
        assert(cHi.direction == HELIX_CLIMBER_DIR_SHRINK);

        // ApplyClimberYoungTarget half-up rounding, wall clamping, and ceiling
        // precedence when minYoungRegions > maxYoungRegions.
        assert(HelixPolicy_ApplyClimberYoungTarget(100U, 8U, 200U, 0) == 100U);
        assert(HelixPolicy_ApplyClimberYoungTarget(100U, 8U, 200U, 150) ==
               115U);
        assert(HelixPolicy_ApplyClimberYoungTarget(100U, 8U, 200U, -150) ==
               85U);
        assert(HelixPolicy_ApplyClimberYoungTarget(100U, 8U, 200U, 9999) ==
               115U);
        assert(HelixPolicy_ApplyClimberYoungTarget(100U, 8U, 200U, -9999) ==
               85U);
        assert(HelixPolicy_ApplyClimberYoungTarget(100U, 50U, 40U, 150) == 40U);
    }

    // 2. Integration with `HelixPolicy_ShouldTriggerYoungGC` across BOTH
    //    growth-headroom and steady-state near-cap paths, plus explicit-ratio
    //    override immunity.
    {
        // 2a. Growth-headroom path: availR = 100, maxYoungRatio = 0.50 ->
        //     base target = 50; +150 -> 58 (youngR=54 does NOT trigger),
        //     -150 -> 43 (youngR=45 DOES trigger), 0 -> 50 (45 false, 54 true).
        HelixYoungTriggerInput gIn;
        memset(&gIn, 0, sizeof(gIn));
        gIn.committed = 100U;
        gIn.maxRegions = 512U;
        gIn.minRegions = 16U;
        gIn.regionShift = 20U;
        gIn.regionSize = (size_t)1U << 20;
        gIn.heapMaxBytes = (size_t)512U << 20;
        gIn.youngGcCount = 5ULL;
        gIn.youngSurvivalPermille = 100U;
        gIn.youngSurvivalPeakPermille = 150U;
        gIn.youngTriggerRatio = 0.25;
        gIn.minYoungRatio = 0.20;
        gIn.maxYoungRatio = 0.50;

        gIn.youngR = 54U;
        gIn.freeR = 46U;
        gIn.climberOffsetPermille = 0;
        assert(HelixPolicy_ShouldTriggerYoungGC(&gIn));
        gIn.climberOffsetPermille = 150;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&gIn));
        // Explicit maxYoungRatio / youngTriggerExplicit must ignore climber.
        gIn.maxYoungRatioExplicit = 1U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&gIn));
        gIn.maxYoungRatioExplicit = 0U;
        gIn.youngTriggerExplicit = 1U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&gIn));
        gIn.youngTriggerExplicit = 0U;

        gIn.youngR = 45U;
        gIn.freeR = 55U;
        gIn.climberOffsetPermille = 0;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&gIn));
        gIn.climberOffsetPermille = -150;
        assert(HelixPolicy_ShouldTriggerYoungGC(&gIn));

        // 2b. Steady-state near-cap path: committed == maxRegions == 200,
        //     low survival (5%), maxYoungRatio = 0.50 -> base maxYoungR = 100;
        //     -150 lowers maxYoungR to 85 -> youngR=90 triggers immediately,
        //     while 0 / +150 stay below maxYoungR and reserve headroom.
        HelixYoungTriggerInput sIn;
        memset(&sIn, 0, sizeof(sIn));
        sIn.committed = 200U;
        sIn.maxRegions = 200U;
        sIn.minRegions = 200U;
        sIn.regionShift = 20U;
        sIn.regionSize = (size_t)1U << 20;
        sIn.heapMaxBytes = (size_t)200U << 20;
        sIn.youngGcCount = 10ULL;
        sIn.youngSurvivalPermille = 50U;
        sIn.youngSurvivalPeakPermille = 80U;
        sIn.estimatedYoungGcNs = 500000ULL;
        sIn.maxRecentYoungGcNs = 500000ULL;
        sIn.youngAllocRateBps = (uint64_t)10U << 20;
        sIn.youngTriggerRatio = 0.25;
        sIn.minYoungRatio = 0.20;
        sIn.maxYoungRatio = 0.50;
        sIn.youngR = 90U;
        sIn.freeR = 110U;
        sIn.climberOffsetPermille = 0;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&sIn));
        sIn.climberOffsetPermille = -150;
        assert(HelixPolicy_ShouldTriggerYoungGC(&sIn));
    }

    // 3. Live runtime integration: reset `helixHeap.youngClimber`, run real
    //    transient Young GC bursts, and verify live Finish-Young STW updates
    //    `sampleCount` and publishes bounded `youngClimberOffsetPermille`.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        HelixPolicy_ClimberInit(&helixHeap.youngClimber);
        atomic_store_explicit(&helixHeap.youngClimberOffsetPermille, 0,
                              memory_order_release);
        int32_t coldStartOff = 0;
        for (int iter = 0; iter < 3; iter++) {
            test72AllocTransientYoungBurst();
            scrubStackFrame();
            HelixCollector_CollectYoung(&helixHeap, true);
            if (iter == 0) {
                coldStartOff =
                    atomic_load_explicit(&helixHeap.youngClimberOffsetPermille,
                                         memory_order_acquire);
            }
        }
        assert(helixHeap.youngClimber.sampleCount >= 3U);
        // Cold start deterministically steps +/-INIT_STEP off 0 regardless of
        // wall-clock pause jitter on subsequent cycles (which may legitimately
        // roll back to anchor 0 on loaded CI hosts).
        assert(coldStartOff == HELIX_CLIMBER_INIT_STEP_PERMILLE ||
               coldStartOff == -HELIX_CLIMBER_INIT_STEP_PERMILLE);
        int32_t liveOff = atomic_load_explicit(
            &helixHeap.youngClimberOffsetPermille, memory_order_acquire);
        assert(liveOff >= -HELIX_CLIMBER_MAX_OFFSET_PERMILLE &&
               liveOff <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 72] PASS (HelixWindowClimber rollback/AUDIT/bias/clamps, "
           "ShouldTriggerYoungGC growth+steady integration & live Finish-Young "
           "climber observation OK)\n");
}

NOINLINE void test_wave_c6_decay_wheel_pacer_and_cyclic_simd(void) {
    printf("[Test 73] Wave C6 Cyclic SIMD, HelixPacer & O(1) "
           "HelixDecayWheel...\n");

    // 1. Multi-platform 64-bit cyclic hardware bit-scan primitives in
    //    `HelixSimd.h`: rotate round-trip (shifts 0..64), cyclic next-set-bit
    //    wraparound, and cyclic range mask (count 0..99).
    {
        const uint64_t pat = 0x0123456789ABCDEFULL;
        for (uint32_t k = 0U; k <= 64U; k++) {
            assert(HelixSimd_Rotl64(HelixSimd_Rotr64(pat, k), k) == pat);
            assert(HelixSimd_Rotr64(HelixSimd_Rotl64(pat, k), k) == pat);
        }
        assert(HelixSimd_FindNextSetCyclic64(0ULL, 0U) == -1);
        assert(HelixSimd_FindNextSetCyclic64(0ULL, 37U) == -1);
        for (uint32_t s = 0U; s < 64U; s++) {
            uint64_t singleBit = 1ULL << ((s + 17U) & 63U);
            assert(HelixSimd_FindNextSetCyclic64(singleBit, s) == 17);
            assert(HelixSimd_FindNextSetCyclic64(1ULL << s, s) == 0);
            assert(HelixSimd_CyclicRangeMask64(s, 0U) == 0ULL);
            assert(HelixSimd_CyclicRangeMask64(s, 64U) == ~0ULL);
            assert(HelixSimd_CyclicRangeMask64(s, 99U) == ~0ULL);
            uint64_t m7 = HelixSimd_CyclicRangeMask64(s, 7U);
            assert(HelixSwar_Popcount64(m7) == 7);
            for (uint32_t j = 0U; j < 7U; j++) {
                assert(((m7 >> ((s + j) & 63U)) & 1ULL) == 1ULL);
            }
        }
    }

    // 2. `HelixPacer` wake coalescing, earlier-deadline preemption, 0ULL
    //    sentinel avoidance, `UINT64_MAX` clamping, and cancellation.
    {
        HelixPacer p;
        HelixPacer_Init(&p, HELIX_PACER_ECO_TOLERANCE_NS);
        assert(!HelixPacer_IsScheduled(&p, 0ULL));
        uint64_t act = 0ULL;
        // 0ULL sentinel avoided -> clamped to tolerance
        bool sig0 = HelixPacer_ShouldSignal(
            &p, 0ULL, 0ULL, HELIX_PACER_PERF_TOLERANCE_NS, &act);
        assert(sig0);
        assert(p.nextFireNs == HELIX_PACER_PERF_TOLERANCE_NS);
        assert(act == HELIX_PACER_PERF_TOLERANCE_NS);
        assert(HelixPacer_IsScheduled(&p, 0ULL));

        // Burst of 16 redundant wakes within tolerance -> ALL coalesced
        for (uint64_t i = 1ULL; i <= 16ULL; i++) {
            bool sigBurst = HelixPacer_ShouldSignal(
                &p, i * 1000000ULL, HELIX_IDLE_DECAY_INTERVAL_NS,
                HELIX_PACER_ECO_TOLERANCE_NS, NULL);
            assert(!sigBurst);
        }
        assert(p.coalescedSkips == 16ULL);

        // Re-init with a distant 10s fire, then submit an urgent 1s fire ->
        // strictly earlier than `nextFireNs - tol`, so it MUST preempt!
        HelixPacer_Init(&p, HELIX_PACER_ECO_TOLERANCE_NS);
        bool sigFar =
            HelixPacer_ShouldSignal(&p, 100ULL, 10000000000ULL, 0ULL, NULL);
        assert(sigFar);
        bool sigNear =
            HelixPacer_ShouldSignal(&p, 200ULL, 1000000000ULL, 0ULL, NULL);
        assert(sigNear);
        assert(p.nextFireNs == 200ULL + HELIX_PACER_ECO_TOLERANCE_NS);

        // Overflow clamp & Cancel
        bool sigOvf = HelixPacer_ShouldSignal(&p, UINT64_MAX - 5ULL, 10000ULL,
                                              0ULL, NULL);
        assert(sigOvf);
        assert(p.nextFireNs == UINT64_MAX);
        HelixPacer_Cancel(&p);
        assert(!HelixPacer_IsScheduled(&p, 0ULL));
    }

    // 3. Standalone 3-level `HelixDecayWheel`: L0/L1/L2 scheduling, cross-
    //    level `peekAhead`, idempotent reschedule/deschedule, multi-level
    //    cascade, and partial-`maxBatch` rewind (20 nodes, maxBatch = 6).
    {
        HelixDecayNode nodes[24];
        HelixDecayWheel w;
        const uint64_t t0 = 1000000000ULL;
        HelixDecayWheel_Init(&w, nodes, 24U, t0);
        assert(HelixDecayWheel_NextExpirationDelayNs(&w, t0) == UINT64_MAX);

        // Schedule 20 nodes across L0 (0..13), L1 (14..17), L2 overflow
        // (18..19)
        for (uint32_t i = 0U; i < 14U; i++) {
            HelixDecayWheel_Schedule(
                &w, i, t0 + (uint64_t)(i + 1U) * HELIX_DECAY_WHEEL_SPAN0_NS,
                (i & 1U) != 0U);
        }
        for (uint32_t i = 14U; i < 18U; i++) {
            HelixDecayWheel_Schedule(
                &w, i, t0 + (uint64_t)(i - 12U) * HELIX_DECAY_WHEEL_SPAN1_NS,
                true);
        }
        HelixDecayWheel_Schedule(&w, 18U,
                                 t0 + HELIX_DECAY_WHEEL_SPAN2_NS +
                                     3ULL * HELIX_DECAY_WHEEL_SPAN0_NS,
                                 false);
        HelixDecayWheel_Schedule(&w, 19U,
                                 t0 + 2ULL * HELIX_DECAY_WHEEL_SPAN2_NS, false);
        assert(w.scheduledCount == 20U);

        // Idempotent reschedule + deschedule of node 19
        HelixDecayWheel_Schedule(&w, 19U,
                                 t0 + 2ULL * HELIX_DECAY_WHEEL_SPAN0_NS, false);
        assert(w.scheduledCount == 20U);
        HelixDecayWheel_Deschedule(&w, 19U);
        HelixDecayWheel_Deschedule(&w, 19U);
        assert(w.scheduledCount == 19U);
        assert(!HelixDecayWheel_IsScheduled(&w, 19U));

        // Drain all 14 L0 nodes using maxBatch = 6 (exercises rewind twice!)
        uint64_t tL0End = t0 + 15ULL * HELIX_DECAY_WHEEL_SPAN0_NS;
        uint32_t seenL0 = 0U;
        uint32_t totalDrained = 0U;
        for (int pass = 0; pass < 4; pass++) {
            uint32_t out[6];
            uint32_t n = HelixDecayWheel_Advance(&w, tL0End, out, 6U);
            for (uint32_t j = 0U; j < n; j++) {
                assert(out[j] < 14U);
                assert((seenL0 & (1U << out[j])) == 0U);
                seenL0 |= (1U << out[j]);
                totalDrained++;
            }
            if (n < 6U) {
                break;
            }
        }
        assert(totalDrained == 14U);
        assert(seenL0 == ((1U << 14U) - 1U));
        assert(w.scheduledCount == 5U);
        assert(w.currentNs == tL0End);

        // Intermediate cascade step: advance past L1 nodes 14..17 while L2
        // node 18 (`t0 + SPAN2 + 3*SPAN0`) is still strictly in the future,
        // exercising `expNs > nowNs` L2 -> L1 cascade & preserving node 18!
        uint64_t tL1End = t0 + 6ULL * HELIX_DECAY_WHEEL_SPAN1_NS;
        uint32_t outL1[8];
        uint32_t nL1 = HelixDecayWheel_Advance(&w, tL1End, outL1, 8U);
        assert(nL1 == 4U);
        assert(w.scheduledCount == 1U);
        assert(HelixDecayWheel_IsScheduled(&w, 18U));

        // Now advance past L2 node 18 -> expires and empties the wheel cleanly
        uint64_t tFar = t0 + HELIX_DECAY_WHEEL_SPAN2_NS +
                        10ULL * HELIX_DECAY_WHEEL_SPAN0_NS;
        uint32_t outFar[8];
        uint32_t nFar = HelixDecayWheel_Advance(&w, tFar, outFar, 8U);
        assert(nFar == 1U && outFar[0] == 18U);
        assert(w.scheduledCount == 0U);
        assert(w.hotProtectedCount == 0U);
        assert(w.occupiedMask[0] == 0ULL && w.occupiedMask[1] == 0ULL &&
               w.occupiedMask[2] == 0ULL);
        assert(HelixDecayWheel_NextExpirationDelayNs(&w, tFar) == UINT64_MAX);
    }

    // 4. Live runtime `helixHeap.decayWheel`, `HelixHeap_NextDecayDelayNs`,
    //    O(1) deschedule on `HelixHeap_AllocRegion`, and `idleDecayPacer`.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        // Keep `youngGcBlocked = true` while dirtying `r0` before freeing so
        // no concurrent Young GC can scan uninitialized bytes in `r0`.
        bool savedBlocked = atomic_exchange_explicit(
            &helixHeap.youngGcBlocked, true, memory_order_seq_cst);
        HelixRegion *r0 =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r0 != NULL);
        uint32_t rid = r0->id;
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rid);
        memset((void *)base, 0x3C, 4096U);
        atomic_store_explicit(&r0->top, base + 4096U, memory_order_release);
        raiseTestDirtyLimit(r0, base + 4096U);
        HelixHeap_FreeRegion(&helixHeap, rid);

        // Unblock `youngGcBlocked` only after `r0` is FREE so one non-
        // aggressive decay pass ensures `decayWheel` is live & seeded.
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_seq_cst);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_seq_cst);
        if (helixHeap.backingStore == NULL ||
            helixHeap.backingStore->supportsPageRelease) {
            mutex_lock(&helixHeap.regionLock);
            assert(helixHeap.decayWheel.nodes != NULL);
            assert(HelixDecayWheel_IsScheduled(&helixHeap.decayWheel, rid));
            mutex_unlock(&helixHeap.regionLock);

            // With only a single warm-floor hot region, `NextDecayDelayNs`
            // must return either `UINT64_MAX` (0% CPU sleep) or a bounded
            // `>= HELIX_IDLE_DECAY_INTERVAL_NS` interval (zero 268 ms spin).
            uint64_t nextNs = HelixHeap_NextDecayDelayNs(
                &helixHeap, (uint64_t)Time_current_nanos());
            assert(nextNs == UINT64_MAX ||
                   (nextNs >= HELIX_IDLE_DECAY_INTERVAL_NS &&
                    nextNs <= 4ULL * HELIX_IDLE_DECAY_INTERVAL_NS));

            // Re-allocating from `freeHotBitmap` MUST pop `rid` (the sole
            // dirty hot region after Full STW) and O(1)-deschedule it from
            // `decayWheel` without scanning the wheel.
            HelixRegion *reclaimed =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
            assert(reclaimed != NULL);
            assert(reclaimed->id == rid);
            mutex_lock(&helixHeap.regionLock);
            assert(!HelixDecayWheel_IsScheduled(&helixHeap.decayWheel,
                                                reclaimed->id));
            mutex_unlock(&helixHeap.regionLock);
            HelixHeap_FreeRegion(&helixHeap, reclaimed->id);
        }

        // Verify live `idleDecayPacer` under `bgLock` coalesces redundant
        // signals while saving/restoring prior pacer state cleanly.
        helix_mutex_lock(&helixHeap.bgLock);
        HelixPacer savedPacer = helixHeap.idleDecayPacer;
        HelixPacer_Cancel(&helixHeap.idleDecayPacer);
        uint64_t nowP = (uint64_t)Time_current_nanos();
        bool pSig1 = HelixPacer_ShouldSignal(
            &helixHeap.idleDecayPacer, nowP, HELIX_IDLE_DECAY_INTERVAL_NS,
            HELIX_PACER_ECO_TOLERANCE_NS, NULL);
        assert(pSig1);
        bool pSig2 = HelixPacer_ShouldSignal(
            &helixHeap.idleDecayPacer, nowP + 1000000ULL,
            HELIX_IDLE_DECAY_INTERVAL_NS, HELIX_PACER_ECO_TOLERANCE_NS, NULL);
        assert(!pSig2);
        helixHeap.idleDecayPacer = savedPacer;
        helix_mutex_unlock(&helixHeap.bgLock);

        atomic_store_explicit(&helixHeap.youngGcBlocked, savedBlocked,
                              memory_order_seq_cst);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 73] PASS (HelixSimd cyclic bitops, HelixPacer wake "
           "coalescing, 3-level HelixDecayWheel cascade/rewind & live heap "
           "integration OK)\n");
}

// =============================================================================
// Test 74: Wave C7 Hardened HelixVerify STW Invariants (Region Conservation,
//          FREE/RECLAIMING Orphan & Residue Scan, Active Pool Hygiene,
//          Post-Full-STW Reclamation, & Full specialObjects/RAW_PTR/WeakSlot
//          Consistency + 10 Gate-A Negative-Injection Self-Tests)
// =============================================================================
NOINLINE void test_wave_c7_verify_conservation_orphans_full_and_specials(void) {
    printf("[Test 74] Wave C7 Hardened HelixVerify (Region conservation, "
           "FREE/RECLAIMING orphans, Full STW & specialObjects/RAW_PTR/"
           "WeakSlots)...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    uint32_t prevQCap =
        atomic_load_explicit(&helixHeap.quarantineCap, memory_order_acquire);
    bool prevQProt = atomic_load_explicit(&helixHeap.quarantineProtNone,
                                          memory_order_acquire);

    HelixVerify_SetEnabled(&helixHeap, true);
    HelixVerify_SetQuarantine(&helixHeap, 4U, false);

#ifdef USES_COMPACT_CLASS_REF
    Rtti *bpRtti = (Rtti *)(__scalanative_class_base + 0x1E00);
#else
    static Rtti bpRttiStorage;
    Rtti *bpRtti = &bpRttiStorage;
#endif
    memset(bpRtti, 0, sizeof(Rtti));
    bpRtti->rt.flags = RTTI_FLAG_HAS_CONSERVATIVE_FIELDS;
    bpRtti->size = (int32_t)sizeof(TestBoxedPtr);
    bpRtti->refFieldOffsets = testBoxedPtrOffsets;

    static void *t74Roots[4] = {NULL, NULL, NULL, NULL};
    static void *t74WeakSlots[2] = {NULL, NULL};
    memset(t74Roots, 0, sizeof(t74Roots));
    memset(t74WeakSlots, 0, sizeof(t74WeakSlots));
    scalanative_GC_add_roots(&t74Roots[0], &t74Roots[4]);
    assert(scalanative_GC_weak_slots_register(t74WeakSlots, 2U));

    // 1. Positive end-to-end pass across Young (with quarantine), Old, and
    //    Full STW with live Young/Old/Leaf/Humongous/WeakSlot/BoxedPtr graph.
    TestNode *liveNode = allocNode(740001ULL);
    ArrayHeader *targetArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(targetArr != NULL);
    ((uint8_t *)(targetArr + 1))[0] = 0x74U;
    TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
        bpRtti, sizeof(TestBoxedPtr));
    assert(bp != NULL);
    bp->rawPtr = (uint8_t *)(targetArr + 1) + 2048U;
    scalanative_GC_helix_register_raw_ptr_owner(bp);

    ArrayHeader *humArr = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, 600U << 10, 1U);
    assert(humArr != NULL);
    ((uint8_t *)(humArr + 1))[0] = 0xC7U;

    t74Roots[0] = liveNode;
    t74Roots[1] = bp;
    t74Roots[2] = humArr;
    t74WeakSlots[0] = liveNode;

    // Also churn a few dead Young regions so quarantineRing exercises live
    // RECLAIMING accounting during Finish-Young STW.
    for (int i = 0; i < 64; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, 8192U, 1U);
    }
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    for (int i = 0; i < 64; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, 8192U, 1U);
    }
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixVerify_SetQuarantine(&helixHeap, 0U, false);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.quarantineCount == 0U);
    assert(helixHeap.reclaimingDeferredCount == 0U);

    // 2. Gate A Negative-Injection Self-Tests (10 distinct injected faults).
    //    Pause background coordinators and hold STW so every check is
    //    deterministic and every fault is restored cleanly before release.
    quiesceBgGcBegin();
    HelixSynchronizer_AcquireBlocking(true);

    const char *reason = NULL;
    assert(HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                  HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason == NULL);

    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    // Find one FREE region (preferring one not in decayWheel so Faults 1 & 3
    // test pure orphaned FREE/RECLAIMING detection without secondary decayWheel
    // noise) and one active OLD/YOUNG region for fault tests.
    uint32_t freeR = UINT32_MAX;
    uint32_t activeR = UINT32_MAX;
    for (uint32_t i = 0U; i < committed; i++) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[i].state, memory_order_relaxed);
        if (st == HELIX_REGION_FREE) {
            bool inWheel =
                (helixHeap.decayWheel.nodes != NULL &&
                 HelixDecayWheel_IsScheduled(&helixHeap.decayWheel, i));
            if (freeR == UINT32_MAX ||
                (!inWheel && helixHeap.decayWheel.nodes != NULL &&
                 HelixDecayWheel_IsScheduled(&helixHeap.decayWheel, freeR))) {
                freeR = i;
            }
        } else if ((st == HELIX_REGION_OLD || st == HELIX_REGION_YOUNG ||
                    st == HELIX_REGION_YOUNG_SURVIVOR) &&
                   !HelixRegion_HasFlag(&helixHeap.regions[i],
                                        HELIX_REGION_FLAG_LEAF) &&
                   activeR == UINT32_MAX) {
            activeR = i;
        }
    }
    assert(freeR != UINT32_MAX && activeR != UINT32_MAX);
    uint32_t fw = freeR >> 6;
    uint64_t fBit = 1ULL << (freeR & 63U);
    bool wasHot = (helixHeap.freeHotBitmap[fw] & fBit) != 0ULL;
    bool wasMuzzy = (helixHeap.freeMuzzyBitmap[fw] & fBit) != 0ULL;

    // Fault 1: Orphaned FREE region missing from freeHotBitmap/freeColdBitmap.
    if (wasHot) {
        helixHeap.freeHotBitmap[fw] &= ~fBit;
    } else {
        helixHeap.freeMuzzyBitmap[fw] &= ~fBit;
        helixHeap.freeColdBitmap[fw] &= ~fBit;
    }
    atomic_fetch_sub_explicit(&helixHeap.freeRegionCount, 1U,
                              memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "orphaned FREE") != NULL);
    if (wasHot) {
        helixHeap.freeHotBitmap[fw] |= fBit;
    } else {
        if (wasMuzzy) {
            helixHeap.freeMuzzyBitmap[fw] |= fBit;
        }
        helixHeap.freeColdBitmap[fw] |= fBit;
    }
    atomic_fetch_add_explicit(&helixHeap.freeRegionCount, 1U,
                              memory_order_relaxed);

    // Fault 2: FREE region with uncleared metadata residue (`liveBytes != 0`).
    atomic_store_explicit(&helixHeap.regions[freeR].liveBytes, 64U,
                          memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "FREE region") != NULL);
    atomic_store_explicit(&helixHeap.regions[freeR].liveBytes, 0U,
                          memory_order_relaxed);

    // Fault 3: Orphaned RECLAIMING region not accounted in quarantine /
    //          reclaimingDeferredCount / reclaimingTransientCount.
    if (wasHot) {
        helixHeap.freeHotBitmap[fw] &= ~fBit;
    } else {
        helixHeap.freeMuzzyBitmap[fw] &= ~fBit;
        helixHeap.freeColdBitmap[fw] &= ~fBit;
    }
    atomic_fetch_sub_explicit(&helixHeap.freeRegionCount, 1U,
                              memory_order_relaxed);
    atomic_store_explicit(&helixHeap.regions[freeR].state,
                          HELIX_REGION_RECLAIMING, memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FINISH_YOUNG,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "RECLAIMING") != NULL);
    // Fault 7b: Full STW must also reject non-zero `reclaimingDeferredCount`
    //           even when total RECLAIMING count matches.
    helixHeap.reclaimingDeferredCount++;
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "deferred reclaim") != NULL);
    helixHeap.reclaimingDeferredCount--;
    atomic_store_explicit(&helixHeap.regions[freeR].state, HELIX_REGION_FREE,
                          memory_order_relaxed);
    if (wasHot) {
        helixHeap.freeHotBitmap[fw] |= fBit;
    } else {
        if (wasMuzzy) {
            helixHeap.freeMuzzyBitmap[fw] |= fBit;
        }
        helixHeap.freeColdBitmap[fw] |= fBit;
    }
    atomic_fetch_add_explicit(&helixHeap.freeRegionCount, 1U,
                              memory_order_relaxed);

    // Fault 4: Atomic region state-count drift (`youngRegionCount` off by +1).
    atomic_fetch_add_explicit(&helixHeap.youngRegionCount, 1U,
                              memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "youngRegionCount") != NULL);
    atomic_fetch_sub_explicit(&helixHeap.youngRegionCount, 1U,
                              memory_order_relaxed);

    // Fault 5: Summary bitmap parity mismatch (missing bit in
    //          `scannableRegionBitmap` for active non-leaf region).
    uint32_t aw = activeR >> 6;
    uint64_t aBit = 1ULL << (activeR & 63U);
    atomic_fetch_and_explicit(&helixHeap.scannableRegionBitmap[aw], ~aBit,
                              memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "bitmap parity mismatch") != NULL);
    atomic_fetch_or_explicit(&helixHeap.scannableRegionBitmap[aw], aBit,
                             memory_order_relaxed);

    // Fault 6: Dangling active pool slot pointing to a FREE region.
    uint32_t savedYoungSlot = atomic_load_explicit(
        &helixHeap.activeYoungPool.slots[0], memory_order_relaxed);
    atomic_store_explicit(&helixHeap.activeYoungPool.slots[0], freeR,
                          memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "active pool") != NULL);
    atomic_store_explicit(&helixHeap.activeYoungPool.slots[0], savedYoungSlot,
                          memory_order_relaxed);

    // Fault 7a: Post-Full-STW lingering `csetTable[activeR] != NONE`.
    helixHeap.csetTable[activeR] = HELIX_CSET_OLD;
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "csetTable") != NULL);
    helixHeap.csetTable[activeR] = HELIX_CSET_NONE;

    // Fault 8: Corrupt `specialObjects` tail entry (non-tracked `TestNode`
    //          inserted beyond `specialOldPrefix`).
    assert(helixHeap.specialObjectCount > 0U);
    size_t tailIdx = helixHeap.specialObjectCount - 1U;
    Object *savedSpecObj = helixHeap.specialObjects[tailIdx].obj;
    helixHeap.specialObjects[tailIdx].obj = (Object *)t74Roots[0];
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "special-tracked") != NULL);
    helixHeap.specialObjects[tailIdx].obj = savedSpecObj;

    // Fault 9: Tracked `RAW_PTR` (`BoxedPtr`) targeting an unpinned CSet
    //          region at Finish-Young STW.
    TestBoxedPtr *curBp = (TestBoxedPtr *)t74Roots[1];
    assert(curBp != NULL && curBp->rawPtr != NULL);
    uint32_t bpTargetR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)curBp->rawPtr);
    uint8_t savedTargetCset = helixHeap.csetTable[bpTargetR];
    uint8_t savedTargetPin = atomic_load_explicit(
        &helixHeap.regions[bpTargetR].cyclePinned, memory_order_relaxed);
    uint32_t savedTargetPerm = atomic_load_explicit(
        &helixHeap.regions[bpTargetR].permanentPinCount, memory_order_relaxed);
    helixHeap.csetTable[bpTargetR] = HELIX_CSET_YOUNG;
    atomic_store_explicit(&helixHeap.regions[bpTargetR].cyclePinned, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&helixHeap.regions[bpTargetR].permanentPinCount, 0U,
                          memory_order_relaxed);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FINISH_YOUNG,
                                   HELIX_CSET_YOUNG, HELIX_CYCLE_PIN_YOUNG,
                                   false, &reason));
    assert(reason != NULL && strstr(reason, "RAW_PTR") != NULL);
    helixHeap.csetTable[bpTargetR] = savedTargetCset;
    atomic_store_explicit(&helixHeap.regions[bpTargetR].cyclePinned,
                          savedTargetPin, memory_order_relaxed);
    atomic_store_explicit(&helixHeap.regions[bpTargetR].permanentPinCount,
                          savedTargetPerm, memory_order_relaxed);

    // Fault 10: Dangling `WeakSlot` pointing into a FREE region.
    void *savedWeak0 = t74WeakSlots[0];
    t74WeakSlots[0] = (void *)HelixRegion_Base(helixHeap.heapBase,
                                               helixHeap.regionShift, freeR);
    assert(!HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                   HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason != NULL && strstr(reason, "WeakSlot") != NULL);
    t74WeakSlots[0] = savedWeak0;

    // Confirm full clean restoration passes `HelixVerify_CheckSTWEx`.
    assert(HelixVerify_CheckSTWEx(&helixHeap, HELIX_VERIFY_FULL_STW,
                                  HELIX_CSET_NONE, 0U, false, &reason));
    assert(reason == NULL);

    HelixSynchronizer_Release(true);
    quiesceBgGcEnd();

    // Clean up test roots, weak slots, and restore previous verify settings.
    t74WeakSlots[0] = NULL;
    t74WeakSlots[1] = NULL;
    scalanative_GC_weak_slots_unregister(t74WeakSlots);
    memset(t74Roots, 0, sizeof(t74Roots));
    scalanative_GC_remove_roots(&t74Roots[0], &t74Roots[4]);
    HelixVerify_SetQuarantine(&helixHeap, prevQCap, prevQProt);
    HelixVerify_SetEnabled(&helixHeap, prevVerify);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 74] PASS (positive Young/Old/Full+quarantine pass + 10/10 "
           "Gate-A negative faults deterministically caught)\n");
}

// =============================================================================
// Test 75: Wave C8 Clean-Room Chaos/Unique-Stack Stress Modes & Steady-State
//          RSS / Committed-Region Plateau Soak
// =============================================================================
static volatile int test75NoTailCallSink = 0;
static NOINLINE void test75UniqueSiteAlpha(void) {
    scalanative_GC_yield();
    test75NoTailCallSink = 1;
}
static NOINLINE void test75UniqueSiteBeta(void) {
    scalanative_GC_yield();
    test75NoTailCallSink = 2;
}

static size_t test75QueryResidentRssBytes(void) {
#if defined(__APPLE__)
    mach_task_basic_info_data_t info;
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&info,
                  &count) == KERN_SUCCESS) {
        return (size_t)info.resident_size;
    }
    return 0U;
#elif defined(__linux__)
    FILE *f = fopen("/proc/self/statm", "r");
    if (f == NULL) {
        return 0U;
    }
    unsigned long sizePages = 0UL, rssPages = 0UL;
    int rc = fscanf(f, "%lu %lu", &sizePages, &rssPages);
    fclose(f);
    if (rc == 2) {
        long pg = sysconf(_SC_PAGESIZE);
        return (size_t)rssPages * (size_t)(pg > 0 ? pg : 4096L);
    }
    return 0U;
#else
    return 0U;
#endif
}

static NOINLINE void test75AllocChaosCycle(void **rootSlot, int cyc) {
    // Place root array and child nodes in disjoint Young regions so the
    // conservative customRoot pinning `arr` never pins the children's region:
    // every cycle must have an unpinned Young CSet (`csetCount >= 1`) that
    // actually evacuates and updates `tenuringThreshold` 1 <-> 2!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 128U, sizeof(HelixRef_t));
    assert(arr != NULL);
    *rootSlot = arr;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    for (size_t i = 0U; i < 128U; i++) {
        TestNode *n = allocNode(750000ULL + (uint64_t)cyc * 1000ULL + i);
        ArrayHeader *aLive = (ArrayHeader *)(*rootSlot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aLive + 1);
        helixStoreRef(&slots[i], n);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_wave_c8_stress_modes_and_rss_plateau_soak(void) {
    printf("[Test 75] Wave C8 Clean-Room Chaos/Unique-Stack Stress Modes & "
           "Steady-State RSS Plateau Soak...\n");

    const bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    const bool prevCheckmark =
        atomic_load_explicit(&helixHeap.checkmarkEnabled, memory_order_acquire);
    const bool prevStressEvac = atomic_load_explicit(
        &helixHeap.stressEvacEnabled, memory_order_acquire);
    const bool prevRace = atomic_load_explicit(&helixHeap.raceJitterEnabled,
                                               memory_order_acquire);
    const uint32_t prevQCap =
        atomic_load_explicit(&helixHeap.quarantineCap, memory_order_acquire);
    const bool prevQProt = atomic_load_explicit(&helixHeap.quarantineProtNone,
                                                memory_order_acquire);
    const uint8_t prevStressMode =
        atomic_load_explicit(&helixHeap.stressMode, memory_order_acquire);

    // 1. Aggressive Chaos Mode (`GC_HELIX_STRESS=aggressive`):
    //    - Auto-arms VERIFY + CHECKMARK + STRESS_EVAC + RACE_JITTER +
    //      QUARANTINE(>=8)
    //    - Oscillates tenuringThreshold 1 <-> 2 across Young cycles
    //    - Evacuates even 100%-live unpinned Old regions with 0 verifier faults
    HelixVerify_SetStressMode(&helixHeap, HELIX_STRESS_AGGRESSIVE);
    assert(atomic_load_explicit(&helixHeap.stressMode, memory_order_acquire) ==
           (uint8_t)HELIX_STRESS_AGGRESSIVE);
    assert(
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.checkmarkEnabled,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.stressEvacEnabled,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.raceJitterEnabled,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.quarantineCap,
                                memory_order_acquire) >= 8U);

    static void *t75Roots[8];
    memset(t75Roots, 0, sizeof(t75Roots));
    scalanative_GC_add_roots(&t75Roots[0], &t75Roots[8]);

    bool sawThresh1 = false;
    bool sawThresh2 = false;
    for (int cyc = 0; cyc < 4; cyc++) {
        quiesceBgGcBegin();
        test75AllocChaosCycle(&t75Roots[cyc], cyc);
        atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                              memory_order_release);
        quiesceBgGcEnd();
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        uint8_t th = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                          memory_order_acquire);
        if (th == 1U) {
            sawThresh1 = true;
        } else if (th == 2U) {
            sawThresh2 = true;
        }
    }
    assert(sawThresh1 && sawThresh2);
    // Run full Old GC under aggressive chaos mode (liveThreshold > 1.0 +
    // checkmark + verify + quarantine): every live object must stay intact.
    assert(HelixCollector_CollectOld(&helixHeap, true));
    for (int cyc = 0; cyc < 4; cyc++) {
        ArrayHeader *arr = (ArrayHeader *)t75Roots[cyc];
        assert(arr != NULL);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0U; i < 128U; i += 16U) {
            TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
            verifyNode(n, 750000ULL + (uint64_t)cyc * 1000ULL + i);
        }
    }

    // Restore chaos flags before unique-stack & RSS soak phases.
    HelixVerify_SetStressMode(&helixHeap, HELIX_STRESS_NONE);
    HelixVerify_SetQuarantine(&helixHeap, prevQCap, prevQProt);
    HelixVerify_SetEnabled(&helixHeap, prevVerify);
    HelixVerify_SetCheckmark(&helixHeap, prevCheckmark);
    HelixVerify_SetStressEvac(&helixHeap, prevStressEvac);
    HelixVerify_SetRaceJitter(&helixHeap, prevRace);

    // 2. Unique-Stack Deduplicating Stress Mode (`unique_stack`):
    //    - Deterministic dedup on repeated hashes, zero-sentinel remapping,
    //      and distinct NOINLINE safepoint callsites triggering once each.
    // Quiesce background GC BEFORE arming `unique_stack` so any yield inside
    // `quiesceBgGcBegin()` cannot record an extra callsite fingerprint.
    quiesceBgGcBegin();
    HelixVerify_SetStressMode(&helixHeap, HELIX_STRESS_UNIQUE_STACK);
    assert(atomic_load_explicit(&helixHeap.stressMode, memory_order_acquire) ==
           (uint8_t)HELIX_STRESS_UNIQUE_STACK);
    assert(atomic_load_explicit(&helixHeap.stressUniqueTable,
                                memory_order_acquire) != 0U);

    assert(HelixVerify_RecordStackFingerprint(&helixHeap, 0ULL) == true);
    assert(HelixVerify_RecordStackFingerprint(&helixHeap, 0ULL) == false);
    assert(HelixVerify_RecordStackFingerprint(&helixHeap, 1ULL) == false);
    assert(HelixVerify_RecordStackFingerprint(&helixHeap,
                                              0x123456789ABCDEFULL) == true);
    assert(HelixVerify_RecordStackFingerprint(&helixHeap,
                                              0x123456789ABCDEFULL) == false);

    uint64_t trigBefore = atomic_load_explicit(&helixHeap.stressUniqueTriggers,
                                               memory_order_acquire);
    uint64_t skipBefore = atomic_load_explicit(&helixHeap.stressUniqueSkipped,
                                               memory_order_acquire);
    for (volatile int i = 0; i < 8; i++) {
        test75UniqueSiteAlpha();
        test75UniqueSiteBeta();
    }
    uint64_t trigAfter = atomic_load_explicit(&helixHeap.stressUniqueTriggers,
                                              memory_order_acquire);
    uint64_t skipAfter = atomic_load_explicit(&helixHeap.stressUniqueSkipped,
                                              memory_order_acquire);
    assert(trigAfter == trigBefore + 2ULL);
    assert(skipAfter == skipBefore + 14ULL);
    HelixVerify_SetStressMode(&helixHeap, (HelixStressMode)prevStressMode);
    quiesceBgGcEnd();

    // 3. Steady-State RSS & Committed-Region Plateau Soak (120 churn cycles):
    //    Maintain a constant ~1 MiB live working set while allocating ~48 MiB
    //    of short-lived garbage across 120 Young/Old/Decay cycles. Post-warmup
    //    (cycle 30 -> cycle 120), committedRegions and resident RSS must
    //    plateau without unbounded upward drift.
    memset(t75Roots, 0, sizeof(t75Roots));
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    for (int r = 0; r < 4; r++) {
        ArrayHeader *ws = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 200000U, 1U);
        assert(ws != NULL);
        memset(ws + 1, 0x3C + r, 200000U);
        t75Roots[r] = ws;
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    uint32_t commWarmup = 0U;
    size_t rssWarmup = 0U;
    uint32_t commPeakAfterWarmup = 0U;
    size_t rssPeakAfterWarmup = 0U;
    for (int cyc = 0; cyc < 120; cyc++) {
        // Allocate ~400 KiB transient churn per cycle (~48 MiB total).
        for (int k = 0; k < 25; k++) {
            ArrayHeader *tmp = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 16000U, 1U);
            assert(tmp != NULL);
            ((uint8_t *)(tmp + 1))[0] = (uint8_t)cyc;
            ((uint8_t *)(tmp + 1))[15999] = (uint8_t)k;
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        if ((cyc % 3) == 2) {
            scrubStackFrame();
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        if ((cyc % 30) == 29) {
            scrubStackFrame();
            HelixCollector_CollectOld(&helixHeap, true);
            HelixHeap_DecayFreeRegions(&helixHeap);
            HelixHeap_TryShrinkTail(&helixHeap);
        }
        if (cyc == 29) {
            commWarmup = HelixHeap_CommittedRegions(&helixHeap);
            rssWarmup = test75QueryResidentRssBytes();
        } else if (cyc > 29) {
            uint32_t cNow = HelixHeap_CommittedRegions(&helixHeap);
            size_t rNow = test75QueryResidentRssBytes();
            if (cNow > commPeakAfterWarmup) {
                commPeakAfterWarmup = cNow;
            }
            if (rNow > rssPeakAfterWarmup) {
                rssPeakAfterWarmup = rNow;
            }
        }
    }
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    HelixHeap_DecayFreeRegions(&helixHeap);
    HelixHeap_TryShrinkTail(&helixHeap);
    uint32_t commEnd = HelixHeap_CommittedRegions(&helixHeap);
    size_t rssEnd = test75QueryResidentRssBytes();

    // Verify steady-state working set intact and zero unbounded memory drift.
    for (int r = 0; r < 4; r++) {
        ArrayHeader *ws = (ArrayHeader *)t75Roots[r];
        assert(ws != NULL);
        const uint8_t *p = (const uint8_t *)(ws + 1);
        assert(p[0] == (uint8_t)(0x3C + r) && p[199999] == (uint8_t)(0x3C + r));
    }
    assert(commEnd <= commWarmup + 16U);
    assert(commPeakAfterWarmup <= commWarmup + 24U &&
           commPeakAfterWarmup <= helixHeap.maxRegions);
    if (rssWarmup > 0U && rssEnd > 0U) {
        // Bound post-warmup steady-state RSS growth (both peak and end)
        // strictly within +24 MiB: Helix allocations reside in mmap heap
        // regions (not libc malloc/ASan quarantine), so steady-state RSS
        // stays flat across 48 MiB of churn even under ASan/LSan/TSan.
        const size_t rssBudget = (size_t)24U << 20;
        assert(rssEnd <= rssWarmup + rssBudget);
        if (rssPeakAfterWarmup > 0U) {
            assert(rssPeakAfterWarmup <= rssWarmup + rssBudget);
        }
    }

    memset(t75Roots, 0, sizeof(t75Roots));
    scalanative_GC_remove_roots(&t75Roots[0], &t75Roots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 75] PASS (aggressive chaos + tenuring 1<->2 + unique_stack "
           "dedup trig=%llu skip=%llu + 120-cycle plateau comm=%u->%u "
           "peak=%u rss=%.1f->%.1f peak=%.1f MiB)\n",
           (unsigned long long)(trigAfter - trigBefore),
           (unsigned long long)(skipAfter - skipBefore), commWarmup, commEnd,
           commPeakAfterWarmup, (double)rssWarmup / (1024.0 * 1024.0),
           (double)rssEnd / (1024.0 * 1024.0),
           (double)rssPeakAfterWarmup / (1024.0 * 1024.0));
}

// =============================================================================
// Test 76: Low-Core Budget Cap, Anti-Storm Young Throttle, WorkQueue FreeList
// Trim, PIN_BITMAP_DIRTY Skip + Batched Reclaim, and CRDT CSV Telemetry
// =============================================================================
static void *t76Roots[16];

static NOINLINE uintptr_t t76AllocCleanAndPinnedPair(uintptr_t *outPinAddr) {
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 4, (int32_t)sizeof(HelixRef_t));
    assert(holder != NULL);
    scalanative_GC_helix_pin(holder);
    t76Roots[0] = holder;
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    TestNode *cleanYoung = allocNode(76001ULL);
    helixStoreRef(&slots[0], cleanYoung);
    uintptr_t cleanAddr = (uintptr_t)cleanYoung;
    uint32_t cleanR = HelixHeap_RegionIndex(&helixHeap, cleanAddr);
    assert(!HelixRegion_HasFlag(&helixHeap.regions[cleanR],
                                HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    TestNode *pinYoung = allocNode(76002ULL);
    helixStoreRef(&slots[1], pinYoung);
    uintptr_t pinAddr = (uintptr_t)pinYoung;
    scalanative_GC_helix_pin(pinYoung);
    uint32_t pinR = HelixHeap_RegionIndex(&helixHeap, pinAddr);
    assert(cleanR != pinR);
    assert(!HelixRegion_HasFlag(&helixHeap.regions[cleanR],
                                HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    assert(HelixRegion_HasFlag(&helixHeap.regions[pinR],
                               HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    *outPinAddr = pinAddr;
    // Obfuscate cleanAddr so caller's stack frame cannot conservatively pin it.
    return cleanAddr ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
}

static NOINLINE void t76AllocSparseOldCandidates(void) {
    ArrayHeader *oldHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, (int32_t)sizeof(HelixRef_t));
    assert(oldHolder != NULL);
    scalanative_GC_helix_pin(oldHolder);
    t76Roots[2] = oldHolder;
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(oldHolder + 1);
    // Create 6 unpinned arrays in distinct Young regions + garbage so repeated
    // Young GCs promote them into sparse Old regions that HelixGrouping
    // reliably selects (independent of Test 76D).
    for (int g = 0; g < 6; g++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        ArrayHeader *keep = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 16000U, 1U);
        assert(keep != NULL);
        ((uint8_t *)(keep + 1))[0] = (uint8_t)(0x40 + g);
        helixStoreRef(&hSlots[g], keep);
        for (int junk = 0; junk < 12; junk++) {
            ArrayHeader *drop = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 16000U, 1U);
            assert(drop != NULL);
            ((uint8_t *)(drop + 1))[0] = (uint8_t)junk;
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
}

NOINLINE void test_req79_ttsp_budget_trim_and_crdt_stats(void) {
    printf("[Test 76] Low-Core Budget Cap, Anti-Storm Throttle, WorkQueue Trim,"
           " PIN_BITMAP_DIRTY & CRDT CSV...\n");

    // 76A. HelixWorkQueue_TrimFreeLists frees overflow freeList while
    //      preserving lock-free freeCache slots (zero LSan leaks on Destroy).
    {
        HelixWorkQueue q;
        HelixWorkQueue_Init(&q);
        HelixWorkChunk *chunks[40];
        for (int i = 0; i < 40; i++) {
            chunks[i] = HelixWorkQueue_AllocChunk(&q);
            assert(chunks[i] != NULL);
        }
        for (int i = 0; i < 40; i++) {
            HelixWorkQueue_RecycleChunk(&q, chunks[i]);
        }
        uint32_t overflowBefore = 0U;
        uint32_t cachedBefore = 0U;
        for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
            overflowBefore += atomic_load_explicit(&q.lanes[s].freeChunkCount,
                                                   memory_order_relaxed);
            for (uint32_t k = 0U; k < HELIX_WORK_FREE_CACHE_SLOTS; k++) {
                if (atomic_load_explicit(&q.lanes[s].freeCache[k],
                                         memory_order_relaxed) != NULL) {
                    cachedBefore++;
                }
            }
        }
        assert(overflowBefore > 0U);
        assert(cachedBefore > 0U);

        HelixWorkQueue_TrimFreeLists(&q);
        uint32_t cachedAfter = 0U;
        for (uint32_t s = 0U; s < HELIX_WORK_STRIPES; s++) {
            assert(atomic_load_explicit(&q.lanes[s].freeChunkCount,
                                        memory_order_relaxed) == 0U);
            assert(q.lanes[s].freeList == NULL);
            for (uint32_t k = 0U; k < HELIX_WORK_FREE_CACHE_SLOTS; k++) {
                if (atomic_load_explicit(&q.lanes[s].freeCache[k],
                                         memory_order_relaxed) != NULL) {
                    cachedAfter++;
                }
            }
        }
        assert(cachedAfter == cachedBefore);
        HelixWorkQueue_Destroy(&q);
    }

    // 76B. HelixPlatform_ComputeThreadBudget: explicit envGcThreads > 0 caps
    //      chasingOut too; 2-vCPU default keeps normal=1, chasing=2.
    {
        const HelixPlatformStrategy *strat =
            HelixPlatform_StrategyForKind(HELIX_PLATFORM_LINUX_SERVER);
        int norm = 0, chase = 0;
        HelixPlatform_ComputeThreadBudget(strat, 8, 8, false, 1, 0, &norm,
                                          &chase);
        assert(norm == 1 && chase == 1);
        HelixPlatform_ComputeThreadBudget(strat, 8, 8, false, 2, 0, &norm,
                                          &chase);
        assert(norm == 2 && chase == 2);
        HelixPlatform_ComputeThreadBudget(strat, 2, 2, false, 0, 0, &norm,
                                          &chase);
        assert(norm == 1 && chase == 2);
    }

    // 76C. HelixPolicy_ShouldTriggerYoungGC anti-1-3-region Young GC storm
    //      throttle while Old GC is active and freeR > reserveR.
    {
        HelixYoungTriggerInput in;
        memset(&in, 0, sizeof(in));
        in.committed = 512U;
        in.maxRegions = 512U;
        in.minRegions = 512U;
        in.regionShift = 18U;
        in.regionSize = (size_t)256U << 10;
        in.heapMaxBytes = (size_t)512U * in.regionSize;
        in.youngR = 2U;
        in.pinnedYoung = 0U;
        uint32_t resR =
            HelixPolicy_MinFreeReserveForCommitted(in.committed, in.maxRegions);
        in.freeR = resR + 1U;
        in.oldGcActive = 1U;
        in.minYoungRatio = 0.05;
        in.maxYoungRatio = 0.60;
        in.youngTriggerRatio = 0.25;
        assert(HelixPolicy_ShouldTriggerYoungGC(&in) == false);
        in.youngR = 4U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&in) == true);
        in.youngR = 2U;
        in.freeR = resR; // At reserve floor: must trigger immediately.
        assert(HelixPolicy_ShouldTriggerYoungGC(&in) == true);
        in.freeR = resR + 1U;
        in.oldGcActive = 0U; // No Old GC reclaiming: normal trigger.
        assert(HelixPolicy_ShouldTriggerYoungGC(&in) == true);
    }

    // 76D. PIN_BITMAP_DIRTY fast-path skip + batched DeferFreeYoungBatchSTW +
    //      independent concurrent_phase,old_crdt CSV telemetry.
    memset(t76Roots, 0, sizeof(t76Roots));
    scalanative_GC_add_roots(&t76Roots[0], &t76Roots[16]);

    // Allocate a clean Young node (region PIN_BITMAP_DIRTY clear) and a pinned
    // Young node in TWO DISTINCT Young regions, verify pinned keeps address
    // while clean Young relocates and its region reclaims via batched
    // DeferFreeYoungBatchSTW (non-vacuous).
    uintptr_t pinAddrBefore = 0U;
    uintptr_t cleanAddrMasked = t76AllocCleanAndPinnedPair(&pinAddrBefore);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    ArrayHeader *holderAfter = (ArrayHeader *)t76Roots[0];
    HelixAtomicRef_t *slotsAfter = (HelixAtomicRef_t *)(holderAfter + 1);
    TestNode *cleanAfter = (TestNode *)helixLoadRef(&slotsAfter[0]);
    TestNode *pinAfter = (TestNode *)helixLoadRef(&slotsAfter[1]);
    assert((uintptr_t)pinAfter == pinAddrBefore);
    assert(((uintptr_t)cleanAfter ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL) !=
           cleanAddrMasked);
    assert(cleanAfter->id == 76001ULL);
    assert(pinAfter->id == 76002ULL);
    holderAfter = NULL;
    slotsAfter = NULL;
    cleanAfter = NULL;
    pinAfter = NULL;

    // 76E. Open a temporary GC_STATS_FILE under TMPDIR, populate sparse Old
    //      regions so Old GC builds a group plan and executes Phase 3 CRDT,
    //      then verify `concurrent_phase,old_crdt,` and `stw_pause,` rows.
    const char *keepDir = getenv("HELIX_KEEP_HPROF_DIR");
    const char *tmpDir =
        (keepDir != NULL && keepDir[0] != '\0') ? keepDir : getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char statsPath[512];
    snprintf(statsPath, sizeof(statsPath), "%s/helix_test76_crdt_%lu.csv",
             tmpDir, (unsigned long)getpid());
    assert(HelixSynchronizer_OpenStatsFile(statsPath));

    // Create 6 unpinned arrays stored inside a precise Object[] holder so they
    // promote into sparse Old regions and trigger HELIX_PHASE_OLD_BUILD_RSET.
    t76AllocSparseOldCandidates();
    // Promote live arrays to Old via repeated Young GCs.
    for (int y = 0; y < 10; y++) {
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    // 76F. Non-vacuous livelock regression test for Phase 4 preemption
    // throttle:
    //      allocate 1 unpinned Young region (evacY == 1 < 4) with ample free
    //      headroom and arm bgRequestYoung + oldPhase4PreemptRequested before
    //      CollectOld; Phase 4 must clear both flags and finish cleanly without
    //      spinning or livelocking.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(76999ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    atomic_store_explicit(&helixHeap.bgRequestYoung, true,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldPhase4PreemptRequested, true,
                          memory_order_release);

    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(!atomic_load_explicit(&helixHeap.oldPhase4PreemptRequested,
                                 memory_order_acquire));

    HelixSynchronizer_FlushStatsOnExit();
    HelixMutatorThread_Admit(currentMutatorThread);

    FILE *sf = fopen(statsPath, "r");
    assert(sf != NULL);
    bool sawHeader = false;
    bool sawStwPause = false;
    bool sawCrdtPhase = false;
    bool sawCrdtStats = false;
    char line[256];
    while (fgets(line, sizeof(line), sf) != NULL) {
        if (strncmp(line, "event_type,phase,", 17) == 0) {
            sawHeader = true;
        } else if (strncmp(line, "stw_pause,", 10) == 0) {
            sawStwPause = true;
        } else if (strncmp(line, "concurrent_phase,old_crdt,", 26) == 0) {
            sawCrdtPhase = true;
        } else if (strncmp(line, "crdt_stats,old_build_rset,", 26) == 0) {
            unsigned long long ts = 0ULL, act = 0ULL, c12 = 0ULL, ovf = 0ULL;
            int parsed =
                sscanf(line + 26, "%llu,%llu,%llu,%llu", &ts, &act, &c12, &ovf);
            assert(parsed == 4);
            assert(act > 0ULL && act >= c12 + ovf);
            sawCrdtStats = true;
        }
    }
    fclose(sf);
    remove(statsPath);
    assert(sawHeader);
    assert(sawStwPause);
    assert(sawCrdtPhase);
    assert(sawCrdtStats);

    // 76G. Verify Young-source objects do NOT record wasted CRDT entries or
    //      false `crdtOverflowCards` during Old Mark: place a fresh Young
    //      Object[] referencing promoted Old objects, run Old Mark, and verify
    //      its Young card stays 0 in `helixHeap.crdt`.
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        ArrayHeader *yHolder = (ArrayHeader *)scalanative_GC_alloc(
            objArrayRtti, sizeof(ArrayHeader) + 8U * sizeof(HelixRef_t));
        assert(yHolder != NULL);
        yHolder->length = 8;
        yHolder->stride = (int32_t)sizeof(HelixRef_t);
        HelixAtomicRef_t *ySlots = (HelixAtomicRef_t *)(yHolder + 1);
        for (int k = 0; k < 8; k++) {
            helixStoreRef(&ySlots[k], t76Roots[0]);
        }
        t76Roots[15] = (void *)yHolder;
        size_t yCard = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&ySlots[0]);
        uint32_t yReg =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)&ySlots[0]);
        HelixRegionState ySt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[yReg].state, memory_order_acquire);
        assert(ySt == HELIX_REGION_YOUNG || ySt == HELIX_REGION_YOUNG_SURVIVOR);
        double savedThresh = helixHeap.liveThreshold;
        helixHeap.liveThreshold = 0.002;
        HelixCollector_CollectOld(&helixHeap, true);
        helixHeap.liveThreshold = savedThresh;
        assert(HelixCRDT_Load(&helixHeap.crdt, yCard) == 0U);
        t76Roots[15] = NULL;
    }

    memset(t76Roots, 0, sizeof(t76Roots));
    scalanative_GC_remove_roots(&t76Roots[0], &t76Roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 76] PASS (WorkQueue TrimFreeLists + envGcThreads chasing "
           "cap + anti-storm Young throttle + PIN_BITMAP_DIRTY skip + "
           "old_crdt CSV telemetry OK)\n");
}

// =============================================================================
// Test 77: Wave K1b — Idle-Period ReferenceRegistry Async Wakeup
// =============================================================================
#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
typedef struct K1bWeakWaiterArgs {
    uint64_t startEpoch;
    atomic_uint_fast64_t returnedEpoch;
    atomic_bool entered;
    atomic_bool done;
} K1bWeakWaiterArgs;

static atomic_int k1bInlineCbCount = 0;
static void k1bInlineCb(void) {
    atomic_fetch_add_explicit(&k1bInlineCbCount, 1, memory_order_relaxed);
}

static void *k1bWeakWaiterThread(void *arg) {
    K1bWeakWaiterArgs *a = (K1bWeakWaiterArgs *)arg;
    atomic_store_explicit(&a->entered, true, memory_order_release);
    uint64_t next = scalanative_GC_wait_weak_refs_collected(a->startEpoch);
    atomic_store_explicit(&a->returnedEpoch, next, memory_order_release);
    atomic_store_explicit(&a->done, true, memory_order_release);
    return NULL;
}

static NOINLINE void k1bSetupDeadWeakRef(_Atomic(uintptr_t) *wrRootSlot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wr != NULL);
    scalanative_GC_helix_pin(wr);
    helixStoreRef(wrRootSlot, wr);

    // Place dead referent in a separate unpinned young region and ensure at
    // least 4 young regions exist so background Young GC runs even standalone.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *ephemeral = allocNode(777777ULL);
    assert(ephemeral != NULL);
    helixRawStoreField(&wr->referent, ephemeral);
    for (int i = 0; i < 4; i++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        (void)allocNode((uint64_t)(778000 + i));
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}
#endif

NOINLINE void test_wave_k1b_idle_weak_ref_async_wakeup(void) {
    printf(
        "[Test 77] Wave K1b Idle-Period ReferenceRegistry Async Wakeup...\n");

#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) ||                            \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
    assert(scalanative_GC_wait_weak_refs_collected(0ULL) == 0ULL);
    scalanative_GC_notify_weak_refs_collected();
    printf("  [Test 77] PASS (ST/No-MMU fallback returns 0 cleanly)\n");
#else
    // Part A: A parked `@blocking` daemon thread waiting in
    // `scalanative_GC_wait_weak_refs_collected` must be woken directly by a
    // background Young GC (`callerIsMutator = false`) clearing a dead
    // WeakReference, with ZERO mutator allocations and ZERO inline callback
    // execution on the non-mutator GC thread.
    quiesceBgGcBegin();
    atomic_store_explicit(&k1bInlineCbCount, 0, memory_order_relaxed);
    scalanative_GC_set_weak_references_collected_callback(k1bInlineCb);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);

    static _Atomic(uintptr_t) k1bWrRoot = 0;
    scalanative_GC_add_roots(&k1bWrRoot, &k1bWrRoot + 1);
    k1bSetupDeadWeakRef(&k1bWrRoot);
    scrubStackFrame();

    uint64_t baseEpoch =
        atomic_load_explicit(&helixHeap.weakRefWakeEpoch, memory_order_acquire);
    assert(baseEpoch >= 1ULL);

    K1bWeakWaiterArgs w1 = {
        .startEpoch = baseEpoch,
        .returnedEpoch = 0ULL,
        .entered = false,
        .done = false,
    };
    pthread_t th1;
    assert(pthread_create(&th1, NULL, k1bWeakWaiterThread, &w1) == 0);
    uint64_t parkStart = Time_current_nanos();
    while (!atomic_load_explicit(&w1.entered, memory_order_acquire) ||
           atomic_load_explicit(&helixHeap.weakRefWaiters,
                                memory_order_acquire) == 0U) {
        assert(!atomic_load_explicit(&w1.done, memory_order_acquire));
        assert(Time_current_nanos() - parkStart < 2000000000ULL);
        Helix_MicroYield();
    }
    assert(!atomic_load_explicit(&w1.done, memory_order_acquire));
    quiesceBgGcEnd();

    // Trigger a pure background Young GC (`callerIsMutator = false`) while all
    // mutators are idle/Unmanaged (no mutator allocation happens after GC).
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    bool ran =
        HelixCollector_CollectYoung(&helixHeap, /*callerIsMutator=*/false);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(ran);

    TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&k1bWrRoot);
    assert(wr != NULL);
    assert(helixRawLoadField(&wr->referent) == NULL);

    // Waiter must wake promptly without any mutator allocation!
    uint64_t waitStart = Time_current_nanos();
    while (!atomic_load_explicit(&w1.done, memory_order_acquire)) {
        assert(Time_current_nanos() - waitStart < 2000000000ULL);
        Helix_MicroYield();
    }
    assert(pthread_join(th1, NULL) == 0);
    // Callback MUST NOT have executed inline on the non-mutator GC thread.
    assert(atomic_load_explicit(&k1bInlineCbCount, memory_order_acquire) == 0);
    scalanative_GC_set_weak_references_collected_callback(NULL);
    uint64_t epoch1 =
        atomic_load_explicit(&w1.returnedEpoch, memory_order_acquire);
    assert(epoch1 > baseEpoch);

    // Part B: No lost wakeups — if another weak-ref signal arrives while the
    // daemon handler is NOT yet parked, the subsequent wait(epoch1) returns
    // immediately with epoch2 > epoch1. Preserve the caller thread's alloc
    // deadline/exemption context across this direct main-thread probe so later
    // sequential tests observe a clean default non-exempt thread.
    uint64_t savedAllocCtx = scalanative_GC_swap_alloc_deadline_context(0ULL);
    scalanative_GC_notify_weak_refs_collected();
    uint64_t epoch2 = scalanative_GC_wait_weak_refs_collected(epoch1);
    assert(epoch2 > epoch1);
    assert(scalanative_GC_is_alloc_stall_exempt());
    (void)scalanative_GC_swap_alloc_deadline_context(savedAllocCtx);

    // Part C: Explicit `scalanative_GC_notify_weak_refs_collected()` wakes a
    // parked waiter with zero GC activity (used by
    // ReferenceRegistry.requestScan).
    quiesceBgGcBegin();
    uint64_t cBaseEpoch =
        atomic_load_explicit(&helixHeap.weakRefWakeEpoch, memory_order_acquire);
    K1bWeakWaiterArgs w2 = {
        .startEpoch = cBaseEpoch,
        .returnedEpoch = 0ULL,
        .entered = false,
        .done = false,
    };
    pthread_t th2;
    assert(pthread_create(&th2, NULL, k1bWeakWaiterThread, &w2) == 0);
    parkStart = Time_current_nanos();
    while (!atomic_load_explicit(&w2.entered, memory_order_acquire) ||
           atomic_load_explicit(&helixHeap.weakRefWaiters,
                                memory_order_acquire) == 0U) {
        assert(!atomic_load_explicit(&w2.done, memory_order_acquire));
        assert(Time_current_nanos() - parkStart < 2000000000ULL);
        Helix_MicroYield();
    }
    assert(!atomic_load_explicit(&w2.done, memory_order_acquire));
    quiesceBgGcEnd();
    scalanative_GC_notify_weak_refs_collected();
    waitStart = Time_current_nanos();
    while (!atomic_load_explicit(&w2.done, memory_order_acquire)) {
        assert(Time_current_nanos() - waitStart < 2000000000ULL);
        Helix_MicroYield();
    }
    assert(pthread_join(th2, NULL) == 0);
    uint64_t epoch3 =
        atomic_load_explicit(&w2.returnedEpoch, memory_order_acquire);
    assert(epoch3 > cBaseEpoch);
    assert(atomic_load_explicit(&helixHeap.weakRefWaiters,
                                memory_order_acquire) == 0U);
    assert((atomic_load_explicit(&helixHeap.weakRefWakeUsers,
                                 memory_order_acquire) &
            HELIX_WEAK_WAKE_USERS_MASK) == 0U);

    atomic_store(&k1bWrRoot, 0);
    scalanative_GC_remove_roots(&k1bWrRoot, &k1bWrRoot + 1);
    printf("  [Test 77] PASS (idle background GC wakeup + no-lost-wakeup "
           "epoch + explicit notify OK)\n");
#endif
}

// =============================================================================
// Test 78: Wave K2 — Streaming Deferred Reclaim & Mutator On-Demand Steal
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct {
    atomic_bool start;
    atomic_bool stop;
    atomic_uint_fast32_t stolenCount;
    uint32_t stolenIds[64];
} K2StealWorkerCtx;

static void *k2StealWorkerEntry(void *arg) {
    K2StealWorkerCtx *ctx = (K2StealWorkerCtx *)arg;
    word_t *stackMarker = NULL;
    assert(HelixMutatorThread_Init(&stackMarker));
    while (!atomic_load_explicit(&ctx->start, memory_order_acquire)) {
        Helix_MicroYield();
    }
    uint32_t count = 0U;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire) &&
           count < 64U) {
        HelixRegion *r = helix_allocRegionModeEx(&helixHeap, HELIX_REGION_YOUNG,
                                                 0U, HELIX_RESERVE_NONE,
                                                 /*allowGrow=*/false, false);
        if (r != NULL) {
            ctx->stolenIds[count++] = r->id;
        } else {
            Helix_MicroYield();
        }
    }
    atomic_store_explicit(&ctx->stolenCount, count, memory_order_release);
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

NOINLINE void test_wave_k2_streaming_reclaim_and_ondemand_steal(void) {
    printf("[Test 78] Wave K2 Streaming Reclaim & Mutator On-Demand "
           "Single-Region Steal...\n");

    HelixVerify_SetEnabled(&helixHeap, true);
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Drain any existing deferred queue before the deterministic sub-tests.
    HelixHeap_DrainQueuedReclaim(&helixHeap, false);
    HelixHeap_DrainQueuedReclaim(&helixHeap, true);

    // Part A: Allocate Young regions until freeCount <= minFree, defer-free
    // them into the stealable Young reclaim queue, and verify:
    //   1. Reserve-floor refusal (`freeCount + totalQueued <= minFree`).
    //   2. Non-`Managed` (Unmanaged) caller refusal.
    //   3. Quarantine (`quarantineCap > 0`) refusal.
    //   4. Managed mutator steals 1 RECLAIMING region on demand (direct &
    //      `pool != NULL` anti-orphan reuse) without growing committedRegions.
    //   5. Streaming `HelixHeap_DrainQueuedReclaim` drains in <=16-region
    //      chunks (`reclaimStreamBatches` >= 2 for >16 queued regions) and
    //      quiesces `reclaimStealsInFlight == 0`.
    uint32_t heldIds[64];
    uint32_t heldCount = 0U;
    uint32_t minFree = HelixHeap_EffectiveMutatorMinFree(&helixHeap);
    while (heldCount < 64U) {
        HelixRegion *r = helix_allocRegionModeEx(&helixHeap, HELIX_REGION_YOUNG,
                                                 0U, HELIX_RESERVE_NONE,
                                                 /*allowGrow=*/false, false);
        if (r == NULL) {
            break;
        }
        heldIds[heldCount++] = r->id;
    }
    assert(heldCount >= 3U);
    uint32_t freeAtFloor =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    assert(freeAtFloor <= minFree);

    // 1. Reserve-floor refusal: dip 1 region into reserve via HELIX_RESERVE_GC
    //    (so `freeCount == minFree - 1`), queue only that 1 region so
    //    `freeCount + totalQueued == minFree <= minFree`, and assert normal
    //    mutator allocation refuses to steal!
    if (minFree >= 1U && freeAtFloor == minFree) {
        HelixRegion *resReg = helix_allocRegionModeEx(
            &helixHeap, HELIX_REGION_YOUNG, 0U, HELIX_RESERVE_GC,
            /*allowGrow=*/false, false);
        assert(resReg != NULL);
        uint32_t resId = resReg->id;
        HelixHeap_DeferFreeYoungBatchSTW(&helixHeap, &resId, 1U, false);
        assert(helixHeap.reclaimYoungQueuedCount == 1U);
        uint64_t stealsBeforeFloor = atomic_load_explicit(
            &helixHeap.reclaimOnDemandSteals, memory_order_acquire);
        HelixRegion *blockedByFloor = helix_allocRegionModeEx(
            &helixHeap, HELIX_REGION_YOUNG, 0U, HELIX_RESERVE_NONE,
            /*allowGrow=*/false, false);
        assert(blockedByFloor == NULL);
        assert(atomic_load_explicit(&helixHeap.reclaimOnDemandSteals,
                                    memory_order_acquire) == stealsBeforeFloor);
        HelixHeap_DrainQueuedReclaim(&helixHeap, false);
        assert(helixHeap.reclaimYoungQueuedCount == 0U);
        assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                    memory_order_acquire) == minFree);
    }

    // Defer-free all held Young regions into `reclaimYoungHead` (keeping them
    // queued without draining yet).
    HelixHeap_DeferFreeYoungBatchSTW(&helixHeap, heldIds, heldCount, false);
    assert(helixHeap.reclaimYoungQueuedCount == heldCount);
    assert(helixHeap.reclaimOldQueuedCount == 0U);
    assert(helixHeap.reclaimingDeferredCount >= heldCount);

    // 2. Non-Managed (`Unmanaged`) caller must never steal from reclaim queue.
    {
        uint64_t stealsBeforeU = atomic_load_explicit(
            &helixHeap.reclaimOnDemandSteals, memory_order_acquire);
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        HelixRegion *blockedByUnmanaged = helix_allocRegionModeEx(
            &helixHeap, HELIX_REGION_YOUNG, 0U, HELIX_RESERVE_NONE,
            /*allowGrow=*/false, false);
        HelixMutatorThread_Admit(currentMutatorThread);
        assert(blockedByUnmanaged == NULL);
        assert(atomic_load_explicit(&helixHeap.reclaimOnDemandSteals,
                                    memory_order_acquire) == stealsBeforeU);
    }

    // 3. Quarantine active must bypass on-demand steal.
    HelixVerify_SetQuarantine(&helixHeap, 2U, false);
    uint64_t stealsBeforeQ = atomic_load_explicit(
        &helixHeap.reclaimOnDemandSteals, memory_order_acquire);
    HelixRegion *blockedByQ = helix_allocRegionModeEx(
        &helixHeap, HELIX_REGION_YOUNG, 0U, HELIX_RESERVE_NONE,
        /*allowGrow=*/false, false);
    assert(blockedByQ == NULL);
    assert(atomic_load_explicit(&helixHeap.reclaimOnDemandSteals,
                                memory_order_acquire) == stealsBeforeQ);
    HelixVerify_SetQuarantine(&helixHeap, 0U, false);

    // 4a. With quarantine disabled and `freeCount + totalReclaimQueued >
    //     minFree`, Managed mutator steals 1 region directly RECLAIMING->YOUNG!
    uint64_t stealsBefore = atomic_load_explicit(
        &helixHeap.reclaimOnDemandSteals, memory_order_acquire);
    uint32_t committedBefore = HelixHeap_CommittedRegions(&helixHeap);
    HelixRegion *stolen = helix_allocRegionModeEx(
        &helixHeap, HELIX_REGION_YOUNG, 0U, HELIX_RESERVE_NONE,
        /*allowGrow=*/false, false);
    assert(stolen != NULL);
    assert(atomic_load_explicit(&stolen->state, memory_order_acquire) ==
           HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.reclaimOnDemandSteals,
                                memory_order_acquire) == stealsBefore + 1ULL);
    assert(HelixHeap_CommittedRegions(&helixHeap) == committedBefore);
    assert(helixHeap.reclaimYoungQueuedCount == heldCount - 1U);
    assert(helixHeap.reclaimingTransientCount == 0U);
    assert(atomic_load_explicit(&helixHeap.reclaimStealsInFlight,
                                memory_order_acquire) == 0U);

    // 4b. Anti-orphan `pool != NULL` path: first call steals & installs into
    //     stripe 0; second call reuses stripe 0 without stealing another!
    HelixActiveRegionPool k2Pool;
    HelixActivePool_Init(&k2Pool);
    HelixRegion *stolenPoolReg = helix_allocRegionForPoolModeEx(
        &helixHeap, &k2Pool, 0U, HELIX_REGION_YOUNG, 0U, 256U,
        HELIX_RESERVE_NONE, /*allowGrow=*/false, false);
    assert(stolenPoolReg != NULL);
    assert(atomic_load_explicit(&k2Pool.slots[0], memory_order_acquire) ==
           stolenPoolReg->id);
    assert(atomic_load_explicit(&helixHeap.reclaimOnDemandSteals,
                                memory_order_acquire) == stealsBefore + 2ULL);
    HelixRegion *reusedPoolReg = helix_allocRegionForPoolModeEx(
        &helixHeap, &k2Pool, 0U, HELIX_REGION_YOUNG, 0U, 256U,
        HELIX_RESERVE_NONE, /*allowGrow=*/false, false);
    assert(reusedPoolReg == stolenPoolReg);
    assert(atomic_load_explicit(&helixHeap.reclaimOnDemandSteals,
                                memory_order_acquire) == stealsBefore + 2ULL);

    // 5. Drain remaining queued regions via streaming batches and verify
    //    `reclaimStreamBatches` incremented and all counts returned to zero.
    uint64_t batchesBefore = atomic_load_explicit(
        &helixHeap.reclaimStreamBatches, memory_order_acquire);
    HelixHeap_DrainQueuedReclaim(&helixHeap, false);
    uint64_t batchesAfter = atomic_load_explicit(
        &helixHeap.reclaimStreamBatches, memory_order_acquire);
    assert(batchesAfter > batchesBefore);
    if (heldCount - 2U > HELIX_RECLAIM_STREAM_BATCH) {
        assert(batchesAfter >= batchesBefore + 2ULL);
    }
    assert(helixHeap.reclaimYoungQueuedCount == 0U);
    assert(helixHeap.reclaimOldQueuedCount == 0U);
    assert(helixHeap.reclaimingDeferredCount == 0U);
    assert(helixHeap.reclaimingTransientCount == 0U);
    assert(atomic_load_explicit(&helixHeap.reclaimStealsInFlight,
                                memory_order_acquire) == 0U);

    // Free both stolen regions cleanly before concurrent stress.
    HelixHeap_FreeRegion(&helixHeap, stolen->id);
    HelixHeap_FreeRegion(&helixHeap, stolenPoolReg->id);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Part B: Multi-threaded concurrent steal-vs-drain TSan stress!
    // One Managed mutator steals on demand while the main thread concurrently
    // drains `reclaimYoungHead` via `HelixHeap_DrainQueuedReclaim`, verifying
    // `reclaimStealsInFlight` quiescing and zero data races under TSan.
    for (int round = 0; round < 4; round++) {
        uint32_t concIds[32];
        uint32_t concCount = 0U;
        while (concCount < 32U) {
            HelixRegion *r = helix_allocRegionModeEx(
                &helixHeap, HELIX_REGION_YOUNG, 0U, HELIX_RESERVE_NONE,
                /*allowGrow=*/false, false);
            if (r == NULL) {
                break;
            }
            concIds[concCount++] = r->id;
        }
        if (concCount < 2U) {
            for (uint32_t k = 0U; k < concCount; k++) {
                HelixHeap_FreeRegion(&helixHeap, concIds[k]);
            }
            break;
        }
        HelixHeap_DeferFreeYoungBatchSTW(&helixHeap, concIds, concCount, false);
        K2StealWorkerCtx wCtx;
        memset(&wCtx, 0, sizeof(wCtx));
        atomic_init(&wCtx.start, false);
        atomic_init(&wCtx.stop, false);
        atomic_init(&wCtx.stolenCount, 0U);
        pthread_t th;
        assert(pthread_create(&th, NULL, k2StealWorkerEntry, &wCtx) == 0);
        atomic_store_explicit(&wCtx.start, true, memory_order_release);
        HelixHeap_DrainQueuedReclaim(&helixHeap, false);
        atomic_store_explicit(&wCtx.stop, true, memory_order_release);
        assert(pthread_join(th, NULL) == 0);
        assert(atomic_load_explicit(&helixHeap.reclaimStealsInFlight,
                                    memory_order_acquire) == 0U);
        uint32_t sc =
            atomic_load_explicit(&wCtx.stolenCount, memory_order_acquire);
        for (uint32_t k = 0U; k < sc; k++) {
            HelixHeap_FreeRegion(&helixHeap, wCtx.stolenIds[k]);
        }
    }
#endif
    quiesceBgGcEnd();

    // Part C: End-to-end churn with HelixVerify enabled exercises Young GC
    // streaming drain + concurrent allocation conservation.
    for (int cycle = 0; cycle < 4; cycle++) {
        for (int i = 0; i < 4000; i++) {
            (void)allocNode((uint64_t)(780000 + cycle * 10000 + i));
        }
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.reclaimYoungQueuedCount == 0U);
    assert(helixHeap.reclaimOldQueuedCount == 0U);
    assert(helixHeap.reclaimingDeferredCount == 0U);
    assert(helixHeap.reclaimingTransientCount == 0U);
    assert(atomic_load_explicit(&helixHeap.reclaimStealsInFlight,
                                memory_order_acquire) == 0U);
    HelixVerify_SetEnabled(&helixHeap, false);

    printf("  [Test 78] PASS (streaming reclaim batches=%llu, on-demand "
           "steals=%llu, floor/unmanaged/quarantine/pool/MT-drain + Full STW "
           "verify OK)\n",
           (unsigned long long)(batchesAfter - batchesBefore),
           (unsigned long long)(atomic_load_explicit(
                                    &helixHeap.reclaimOnDemandSteals,
                                    memory_order_acquire) -
                                stealsBefore));
}

// =============================================================================
// Test 79: Wave K3 — FUGC Deterministic Ragged-Safepoint SATB Soft Handshake
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct {
    atomic_bool stop;
    atomic_uint_fast64_t ops;
    _Atomic(uintptr_t) *rootSlot;
    uint32_t tid;
} K3SatbMutatorCtx;

static void *k3SatbMutatorEntry(void *arg) {
    K3SatbMutatorCtx *ctx = (K3SatbMutatorCtx *)arg;
    word_t *stackMarker = NULL;
    assert(HelixMutatorThread_Init(&stackMarker));
    uint64_t iter = 0ULL;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
        TestNode *n =
            allocNode(7900000ULL + (uint64_t)ctx->tid * 1000000ULL + iter);
        // Exercise SATB slow path whenever Old marking is active + TLAB refill
        // slow path every ~32 KiB on this thread's private Old anchor.
        uintptr_t rawAnchor =
            atomic_load_explicit(ctx->rootSlot, memory_order_acquire);
        if (rawAnchor != 0U) {
            TestNode *anchor =
                (TestNode *)scalanative_GC_helix_load_barrier_wide(
                    (void *)rawAnchor, (void *)ctx->rootSlot);
            scalanative_GC_helix_satb_barrier(&anchor->next);
            helixStoreRef(&anchor->next, n);
            scalanative_GC_helix_card_fast(&anchor->next);
        }
        if ((iter & 63ULL) == 63ULL) {
            // Exercise `@blocking` Unmanaged pre-flush + lock-free Admit.
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Unmanaged);
            Helix_MicroYield();
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Managed);
        }
        iter++;
    }
    atomic_store_explicit(&ctx->ops, iter, memory_order_release);
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

NOINLINE void test_wave_k3_ragged_satb_soft_handshake(void) {
    printf("[Test 79] Wave K3 FUGC Ragged-Safepoint SATB Soft Handshake...\n");

    // 1. Modular wraparound epoch predicate sanity.
    assert(HelixBarrier_EpochReached(0U, 0U));
    assert(HelixBarrier_EpochReached(1U, 0U));
    assert(!HelixBarrier_EpochReached(0U, 1U));
    assert(HelixBarrier_EpochReached(0U, 0xFFFFFFFFU));
    assert(!HelixBarrier_EpochReached(0xFFFFFFFFU, 0U));
    assert(HelixBarrier_EpochReached(5U, 0xFFFFFFFEU));

    HelixVerify_SetEnabled(&helixHeap, true);
    HelixVerify_SetCheckmark(&helixHeap, true);

    // Build per-thread Old-gen anchors & payload node so SATB barriers observe
    // real pre-TAMS Old pointers without cross-mutator field races.
    static _Atomic(uintptr_t) k3Roots[3];
    for (int i = 0; i < 3; i++) {
        atomic_store(&k3Roots[i], 0);
    }
    scalanative_GC_add_roots(&k3Roots[0], &k3Roots[3]);

    TestNode *anchor0 = allocNode(790001ULL);
    TestNode *anchor1 = allocNode(790002ULL);
    TestNode *target = allocNode(790003ULL);
    helixStoreRef(&anchor0->next, target);
    helixStoreRef(&anchor1->next, target);
    atomic_store(&k3Roots[0], (uintptr_t)anchor0);
    atomic_store(&k3Roots[1], (uintptr_t)anchor1);
    atomic_store(&k3Roots[2], (uintptr_t)target);
    for (int i = 0; i < 3; i++) {
        // Retire TLAB & allocate into a fresh Young region so Young CSet is
        // non-empty and `anchor0`/`anchor1`/`target` actually promote to OLD.
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(790100ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    anchor0 = (TestNode *)atomic_load(&k3Roots[0]);
    anchor1 = (TestNode *)atomic_load(&k3Roots[1]);
    target = (TestNode *)atomic_load(&k3Roots[2]);
    assert(
        atomic_load_explicit(
            &helixHeap
                 .regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)anchor0)]
                 .state,
            memory_order_acquire) == HELIX_REGION_OLD);
    assert(
        atomic_load_explicit(
            &helixHeap
                 .regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target)]
                 .state,
            memory_order_acquire) == HELIX_REGION_OLD);

    // 2. Direct unit check of `@blocking` EnterUnmanaged pre-flush invariant:
    //    quiesce background GC while manipulating `satbQueue` directly.
    quiesceBgGcBegin();
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    self->satb.items[0] = (void *)target;
    self->satb.count = 1U;
    atomic_store_explicit(&self->satbHasPending, 1U, memory_order_seq_cst);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(self->satb.count == 0U);
    assert(atomic_load_explicit(&self->satbHasPending, memory_order_acquire) ==
           0U);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));
    HelixWorkQueue_Clear(&helixHeap.satbQueue);

    // 3. Direct unit check of TLAB refill slow-path self-flush when
    //    `satbHandshakeEpoch` advances without any STW.
    uint64_t flushesBeforeUnit = atomic_load_explicit(
        &helixHeap.satbRaggedMutatorFlushes, memory_order_acquire);
    self->satb.items[0] = (void *)target;
    self->satb.count = 1U;
    atomic_store_explicit(&self->satbHasPending, 1U, memory_order_seq_cst);
    uint32_t nextEp = atomic_fetch_add_explicit(&helixHeap.satbHandshakeEpoch,
                                                1U, memory_order_seq_cst) +
                      1U;
    // Force a TLAB refill slow path by retiring the current TLAB first.
    HelixMutatorThread_RetireBuffers(self);
    (void)allocNode(790004ULL);
    assert(self->satb.count == 0U);
    assert(atomic_load_explicit(&self->satbHasPending, memory_order_acquire) ==
           0U);
    assert(HelixBarrier_EpochReached(
        atomic_load_explicit(&self->satbAckEpoch, memory_order_acquire),
        nextEp));
    assert(atomic_load_explicit(&helixHeap.satbRaggedMutatorFlushes,
                                memory_order_acquire) ==
           flushesBeforeUnit + 1ULL);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    quiesceBgGcEnd();

    // 4. End-to-end Old GC ragged handshake with concurrent mutators (and Yuasa
    //    Checkmark + HelixVerify active across every cycle).
    uint64_t hsBefore = atomic_load_explicit(&helixHeap.satbRaggedHandshakes,
                                             memory_order_acquire);
    uint64_t savedBefore = atomic_load_explicit(
        &helixHeap.satbRaggedPreDrainsSaved, memory_order_acquire);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    K3SatbMutatorCtx mCtx[2];
    pthread_t threads[2];
    for (int i = 0; i < 2; i++) {
        memset(&mCtx[i], 0, sizeof(mCtx[i]));
        atomic_init(&mCtx[i].stop, false);
        atomic_init(&mCtx[i].ops, 0ULL);
        mCtx[i].rootSlot = &k3Roots[i];
        mCtx[i].tid = (uint32_t)i;
        assert(pthread_create(&threads[i], NULL, k3SatbMutatorEntry,
                              &mCtx[i]) == 0);
    }
    for (int c = 0; c < 3; c++) {
        for (int j = 0; j < 200; j++) {
            (void)allocNode(791000ULL + (uint64_t)c * 1000ULL + (uint64_t)j);
        }
        HelixCollector_CollectOld(&helixHeap, true);
    }
    for (int i = 0; i < 2; i++) {
        atomic_store_explicit(&mCtx[i].stop, true, memory_order_release);
    }
    for (int i = 0; i < 2; i++) {
        assert(pthread_join(threads[i], NULL) == 0);
    }
#else
    HelixCollector_CollectOld(&helixHeap, true);
#endif

    uint64_t hsAfter = atomic_load_explicit(&helixHeap.satbRaggedHandshakes,
                                            memory_order_acquire);
    uint64_t savedAfter = atomic_load_explicit(
        &helixHeap.satbRaggedPreDrainsSaved, memory_order_acquire);
    assert(hsAfter > hsBefore);
    assert(savedAfter > savedBefore);

    // Clean up and verify full conservation via Full STW.
    for (int i = 0; i < 3; i++) {
        atomic_store(&k3Roots[i], 0);
    }
    scalanative_GC_remove_roots(&k3Roots[0], &k3Roots[3]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixVerify_SetCheckmark(&helixHeap, false);
    HelixVerify_SetEnabled(&helixHeap, false);

    printf("  [Test 79] PASS (handshakes=%llu, preDrainsSaved=%llu, "
           "mutatorFlushes=%llu, Unmanaged+TLAB+Checkmark+Verify OK)\n",
           (unsigned long long)(hsAfter - hsBefore),
           (unsigned long long)(savedAfter - savedBefore),
           (unsigned long long)(atomic_load_explicit(
                                    &helixHeap.satbRaggedMutatorFlushes,
                                    memory_order_acquire) -
                                flushesBeforeUnit));
}

// =============================================================================
// Test 80: Wave K4 — Edge-FIFO Array Prefetch, Zero-Alloc Seqlock GCInfo Ring
// & Unified Single-Load Safepoint Action Word
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct {
    atomic_bool started;
    atomic_bool stop;
    atomic_uint_fast64_t readsOk;
} K4PauseReaderCtx;

static void *k4PauseReaderEntry(void *arg) {
    K4PauseReaderCtx *ctx = (K4PauseReaderCtx *)arg;
    atomic_store_explicit(&ctx->started, true, memory_order_release);
    uint64_t ok = 0ULL;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
        size_t cnt = scalanative_GC_get_pause_info_count();
        if (cnt > 0U) {
            uint64_t fields[HELIX_PAUSE_INFO_FIELD_COUNT];
            if (scalanative_GC_get_pause_info(0U, fields,
                                              HELIX_PAUSE_INFO_FIELD_COUNT)) {
                assert(fields[0] >= 1ULL);
                assert(fields[4] >= fields[3]);
                assert(fields[8] >= fields[7]);
                ok++;
            }
        }
        Helix_CpuPause();
    }
    atomic_store_explicit(&ctx->readsOk, ok, memory_order_release);
    return NULL;
}
#endif

NOINLINE void test_wave_k4_prefetch_pause_info_and_unified_yield(void) {
    printf("[Test 80] Wave K4 Edge-FIFO Array Prefetch, Seqlock PauseInfo "
           "Ring & Unified Yield Action...\n");

    HelixVerify_SetEnabled(&helixHeap, true);
    HelixVerify_SetCheckmark(&helixHeap, true);

    // 1. Pillar 4A: Exercise wide & compressed Object[] edge-FIFO read-intent
    //    prefetch in BOTH Young GC (`youngVisitArrayRange`) and Old GC
    //    (`oldMarkVisitArrayRange`) with >128 live refs (triggering both >=48
    //    batch drains and tail drains) and assert 100% element preservation.
    static _Atomic(uintptr_t) k4ArrRoot = 0;
    scalanative_GC_add_roots(&k4ArrRoot, &k4ArrRoot + 1);
    const size_t k4Len = 192U;
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)k4Len, sizeof(HelixRef_t));
    assert(arr != NULL);
    atomic_store(&k4ArrRoot, (uintptr_t)arr);
    for (size_t i = 0U; i < k4Len; i++) {
        TestNode *node =
            ((i & 3U) != 1U) ? allocNode(800000ULL + (uint64_t)i) : NULL;
        ArrayHeader *curArr = (ArrayHeader *)atomic_load(&k4ArrRoot);
        HelixRef_t *elems = (HelixRef_t *)(curArr + 1);
        helixStoreRef(&elems[i], node);
        scalanative_GC_helix_card_fast(&elems[i]);
    }
    // Promote array + children to Old via Young GCs, then run Old GC + Full
    // STW.
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(801000ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    HelixCollector_CollectOld(&helixHeap, true);
    arr = (ArrayHeader *)atomic_load(&k4ArrRoot);
    HelixRef_t *elems = (HelixRef_t *)(arr + 1);
    for (size_t i = 0U; i < k4Len; i++) {
        TestNode *node = (TestNode *)helixLoadRef(&elems[i]);
        if ((i & 3U) != 1U) {
            assert(node != NULL);
            verifyNode(node, 800000ULL + (uint64_t)i);
        } else {
            assert(node == NULL);
        }
    }

    // 2. Pillar 4B: Zero-alloc seqlock PauseInfo ring snapshot + wraparound
    //    (>64 pauses) + concurrent TSan reader stress. Quiesce background GC
    //    first so consecutive snapshot checks (`info`/`bigInfo`/`shortInfo`)
    //    cannot race with a background STW pause.
    quiesceBgGcBegin();
    size_t countBefore = scalanative_GC_get_pause_info_count();
    assert(countBefore >= 1U);
    uint64_t info[HELIX_PAUSE_INFO_FIELD_COUNT];
    memset(info, 0, sizeof(info));
    assert(
        scalanative_GC_get_pause_info(0U, info, HELIX_PAUSE_INFO_FIELD_COUNT));
    assert(info[0] >= (uint64_t)countBefore);
    assert(info[1] > 0ULL);     // startNs
    assert(info[4] >= info[3]); // totalNs >= workNs
    assert(info[8] >= info[7]); // committedBytes >= freeBytes
    assert(!scalanative_GC_get_pause_info(HELIX_PAUSE_INFO_RING_CAP, info,
                                          HELIX_PAUSE_INFO_FIELD_COUNT));
    assert(
        !scalanative_GC_get_pause_info(0U, NULL, HELIX_PAUSE_INFO_FIELD_COUNT));
    assert(!scalanative_GC_get_pause_info(0U, info, 0U));
    // Verify tail zero-fill when caller supplies > HELIX_PAUSE_INFO_FIELD_COUNT
    // slots, and partial copy when caller supplies <
    // HELIX_PAUSE_INFO_FIELD_COUNT.
    uint64_t bigInfo[HELIX_PAUSE_INFO_FIELD_COUNT + 2U];
    for (size_t k = 0U; k < HELIX_PAUSE_INFO_FIELD_COUNT + 2U; k++) {
        bigInfo[k] = 0xDEADBEEFULL;
    }
    assert(scalanative_GC_get_pause_info(0U, bigInfo,
                                         HELIX_PAUSE_INFO_FIELD_COUNT + 2U));
    assert(bigInfo[0] == (uint64_t)countBefore);
    assert(bigInfo[HELIX_PAUSE_INFO_FIELD_COUNT] == 0ULL);
    assert(bigInfo[HELIX_PAUSE_INFO_FIELD_COUNT + 1U] == 0ULL);
    uint64_t shortInfo[3] = {0ULL, 0ULL, 0ULL};
    assert(scalanative_GC_get_pause_info(0U, shortInfo, 3U));
    assert(shortInfo[0] == bigInfo[0]);

    // Exercise wraparound (>64 STW pauses) alongside a concurrent lock-free
    // seqlock reader thread (non-vacuous TSan race-free verification).
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    K4PauseReaderCtx rCtx;
    atomic_init(&rCtx.started, false);
    atomic_init(&rCtx.stop, false);
    atomic_init(&rCtx.readsOk, 0ULL);
    pthread_t rTh;
    assert(pthread_create(&rTh, NULL, k4PauseReaderEntry, &rCtx) == 0);
    while (!atomic_load_explicit(&rCtx.started, memory_order_acquire)) {
        Helix_MicroYield();
    }
#endif
    for (int p = 0; p < 70; p++) {
        HelixSynchronizer_AcquireBlocking(true);
        HelixSynchronizer_Release(true);
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&rCtx.stop, true, memory_order_release);
    assert(pthread_join(rTh, NULL) == 0);
    assert(atomic_load_explicit(&rCtx.readsOk, memory_order_acquire) > 0ULL);
#endif
    size_t countAfterWrap = scalanative_GC_get_pause_info_count();
    assert(countAfterWrap >= countBefore + 70U);
    uint64_t prevSeq = 0ULL;
    for (size_t idx = 0U; idx < HELIX_PAUSE_INFO_RING_CAP; idx++) {
        assert(scalanative_GC_get_pause_info(idx, info,
                                             HELIX_PAUSE_INFO_FIELD_COUNT));
        assert(info[0] == (uint64_t)countAfterWrap - (uint64_t)idx);
        if (idx > 0U) {
            assert(info[0] + 1ULL == prevSeq);
        }
        prevSeq = info[0];
    }
    assert(!scalanative_GC_get_pause_info(HELIX_PAUSE_INFO_RING_CAP, info,
                                          HELIX_PAUSE_INFO_FIELD_COUNT));

    // 3. Pillar 4C: Unified single-load `HelixSynchronizer_safepointAction`.
    assert(atomic_load_explicit(&HelixSynchronizer_safepointAction,
                                memory_order_acquire) == 0U);
    scalanative_GC_yield(); // 1-load fast path

    // Arm HELIX_SP_ACTION_STRESS via SetStressMode and verify bit sync.
    HelixVerify_SetStressMode(&helixHeap, HELIX_STRESS_UNIQUE_STACK);
    assert((atomic_load_explicit(&HelixSynchronizer_safepointAction,
                                 memory_order_acquire) &
            HELIX_SP_ACTION_STRESS) != 0U);
    HelixVerify_SetStressMode(&helixHeap, HELIX_STRESS_NONE);
    assert((atomic_load_explicit(&HelixSynchronizer_safepointAction,
                                 memory_order_acquire) &
            HELIX_SP_ACTION_STRESS) == 0U);

    // Arm HELIX_SP_ACTION_SATB + bump satbHandshakeEpoch and verify
    // `scalanative_GC_yield()` self-flushes buffered SATB items cleanly.
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    MutatorThread *self = currentMutatorThread;
    TestNode *sampleNode = (TestNode *)helixLoadRef(&elems[0]);
    assert(sampleNode != NULL);
    self->satb.items[0] = (void *)sampleNode;
    self->satb.count = 1U;
    atomic_store_explicit(&self->satbHasPending, 1U, memory_order_seq_cst);
    uint32_t nextEp = atomic_fetch_add_explicit(&helixHeap.satbHandshakeEpoch,
                                                1U, memory_order_seq_cst) +
                      1U;
    HelixSynchronizer_SetActionBit(HELIX_SP_ACTION_SATB);
    scalanative_GC_yield();
    HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_SATB);
    assert(self->satb.count == 0U);
    assert(atomic_load_explicit(&self->satbHasPending, memory_order_acquire) ==
           0U);
    assert(HelixBarrier_EpochReached(
        atomic_load_explicit(&self->satbAckEpoch, memory_order_acquire),
        nextEp));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    assert(atomic_load_explicit(&HelixSynchronizer_safepointAction,
                                memory_order_acquire) == 0U);
    quiesceBgGcEnd();

    // Clean up and verify full conservation via Full STW.
    atomic_store(&k4ArrRoot, 0);
    scalanative_GC_remove_roots(&k4ArrRoot, &k4ArrRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixVerify_SetCheckmark(&helixHeap, false);
    HelixVerify_SetEnabled(&helixHeap, false);

    printf("  [Test 80] PASS (array-prefetch wide/comp OK, pauseRing "
           "count=%zu wrap-64+MT-seqlock OK, unified yield action=0 OK)\n",
           countAfterWrap);
}

// =============================================================================
// [Test 81] Wave D2: Streaming HPROF 1.0.2 Binary Snapshot, Delta-Field
// Inheritance, BoxedPtr Interior-to-Base Resolution, Pin Forensics & OOM Hook
// =============================================================================
typedef struct D2BaseObj {
    ObjectHeader header;
    HelixRef_t baseRef;
    uint64_t baseTag;
} D2BaseObj;

typedef struct D2SubObj {
    D2BaseObj base;
    HelixRef_t subRef;
    uint64_t subTag;
} D2SubObj;

static uint32_t d2ReadBe32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static uint16_t d2ReadBe16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static uintptr_t d2ReadBeId(const uint8_t *p, uint32_t idSize) {
    if (idSize == 8U) {
        uint64_t hi = (uint64_t)d2ReadBe32(p);
        uint64_t lo = (uint64_t)d2ReadBe32(p + 4);
        return (uintptr_t)((hi << 32) | lo);
    }
    return (uintptr_t)d2ReadBe32(p);
}

typedef struct D2HprofParsed {
    uint32_t idSize;
    bool hasSegments;
    bool hasHeapDumpEnd;
    size_t classDumpCount;
    size_t instanceDumpCount;
    size_t objArrayCount;
    size_t primArrayCount;
    bool foundBaseClass;
    bool foundSubClass;
    uint16_t baseOwnFields;
    uint16_t subOwnFields;
    uintptr_t subSuperId;
    bool foundSubInstance;
    uint32_t subInstanceBytes;
    uintptr_t subField0;
    uintptr_t subField1;
    bool foundBoxedPtr;
    uintptr_t boxedPtrTarget;
    bool foundWeakRef;
    uintptr_t weakRefTarget;
    bool foundLargeByteArr;
    uint32_t largeByteArrLen;
    uint8_t largeByteArrElemType;
    bool largeByteArrAllZero;
    uint8_t largeByteArrFirstByte;
    bool foundLargeObjArr;
    uint32_t largeObjArrLen;
    uintptr_t largeObjArrFirstElem;
    bool foundPermPinRoot;
    uint32_t permPinRegionId;
    bool foundCyclePinRoot;
    uint32_t cyclePinRegionId;
} D2HprofParsed;

static void d2RecordUniqueId(uintptr_t **ids, size_t *count, size_t *cap,
                             uintptr_t id) {
    for (size_t s = 0U; s < *count; s++) {
        assert((*ids)[s] != id);
    }
    if (*count == *cap) {
        *cap *= 2U;
        *ids = (uintptr_t *)realloc(*ids, (*cap) * sizeof(uintptr_t));
        assert(*ids != NULL);
    }
    (*ids)[(*count)++] = id;
}

static void d2ParseAndCheckHprof(const char *path, uintptr_t baseClsId,
                                 uintptr_t subClsId, uintptr_t subObjId,
                                 uintptr_t bpObjId, uintptr_t weakObjId,
                                 uintptr_t largeArrId, uintptr_t largeObjArrId,
                                 uintptr_t permPinObjId,
                                 uintptr_t cyclePinObjId, D2HprofParsed *out) {
    memset(out, 0, sizeof(*out));
    FILE *fp = fopen(path, "rb");
    assert(fp != NULL);
    assert(fseek(fp, 0, SEEK_END) == 0);
    long fsz = ftell(fp);
    assert(fsz > 31L);
    assert(fseek(fp, 0, SEEK_SET) == 0);
    uint8_t *buf = (uint8_t *)malloc((size_t)fsz);
    assert(buf != NULL);
    assert(fread(buf, 1U, (size_t)fsz, fp) == (size_t)fsz);
    fclose(fp);

    static const char kMagic[19] = "JAVA PROFILE 1.0.2";
    assert(memcmp(buf, kMagic, sizeof(kMagic)) == 0);
    uint32_t idSz = d2ReadBe32(buf + 19);
    assert(idSz == (uint32_t)sizeof(uintptr_t));
    out->idSize = idSz;

    size_t seenCap = 1024U;
    size_t seenCount = 0U;
    uintptr_t *seenIds = (uintptr_t *)malloc(seenCap * sizeof(uintptr_t));
    assert(seenIds != NULL);

    size_t off = 31U;
    size_t end = (size_t)fsz;
    while (off < end) {
        assert(off + 9U <= end);
        uint8_t tag = buf[off];
        uint32_t bodyLen = d2ReadBe32(buf + off + 5);
        off += 9U;
        assert(off + (size_t)bodyLen <= end);
        const uint8_t *body = buf + off;
        off += (size_t)bodyLen;

        if (tag == 0x2CU) {
            assert(bodyLen == 0U);
            out->hasHeapDumpEnd = true;
            continue;
        }
        if (tag != 0x1CU) {
            continue;
        }
        out->hasSegments = true;
        size_t pos = 0U;
        while (pos < (size_t)bodyLen) {
            uint8_t sub = body[pos++];
            if (sub == 0x01U) {
                pos += 2U * idSz;
            } else if (sub == 0x02U) {
                uintptr_t oid = d2ReadBeId(body + pos, idSz);
                pos += idSz;
                uint32_t tser = d2ReadBe32(body + pos);
                uint32_t frame = d2ReadBe32(body + pos + 4);
                pos += 8U;
                if (tser == HELIX_HPROF_THREAD_SERIAL_PERM_PIN &&
                    oid == permPinObjId) {
                    out->foundPermPinRoot = true;
                    out->permPinRegionId = frame;
                }
                if (tser == HELIX_HPROF_THREAD_SERIAL_CYCLE_PIN &&
                    (oid == cyclePinObjId ||
                     HelixHeap_RegionIndex(&helixHeap, oid) ==
                         HelixHeap_RegionIndex(&helixHeap, cyclePinObjId))) {
                    out->foundCyclePinRoot = true;
                    out->cyclePinRegionId = frame;
                }
            } else if (sub == 0x03U || sub == 0x08U) {
                pos += idSz + 8U;
            } else if (sub == 0x04U || sub == 0x06U) {
                pos += idSz + 4U;
            } else if (sub == 0x05U || sub == 0x07U || sub == 0xFFU) {
                pos += idSz;
            } else if (sub == 0x20U) {
                out->classDumpCount++;
                uintptr_t cid = d2ReadBeId(body + pos, idSz);
                d2RecordUniqueId(&seenIds, &seenCount, &seenCap, cid);
                pos += idSz + 4U;
                uintptr_t supId = d2ReadBeId(body + pos, idSz);
                pos += 6U * idSz + 4U;
                uint16_t cpCnt = d2ReadBe16(body + pos);
                pos += 2U;
                assert(cpCnt == 0U);
                uint16_t stCnt = d2ReadBe16(body + pos);
                pos += 2U;
                assert(stCnt == 0U);
                uint16_t ifCnt = d2ReadBe16(body + pos);
                pos += 2U;
                pos += (size_t)ifCnt * (idSz + 1U);
                if (cid == baseClsId) {
                    out->foundBaseClass = true;
                    out->baseOwnFields = ifCnt;
                } else if (cid == subClsId) {
                    out->foundSubClass = true;
                    out->subOwnFields = ifCnt;
                    out->subSuperId = supId;
                }
            } else if (sub == 0x21U) {
                out->instanceDumpCount++;
                uintptr_t oid = d2ReadBeId(body + pos, idSz);
                d2RecordUniqueId(&seenIds, &seenCount, &seenCap, oid);
                pos += idSz + 4U + idSz;
                uint32_t nbytes = d2ReadBe32(body + pos);
                pos += 4U;
                assert(pos + (size_t)nbytes <= (size_t)bodyLen);
                if (oid == subObjId) {
                    out->foundSubInstance = true;
                    out->subInstanceBytes = nbytes;
                    if (nbytes >= 2U * idSz) {
                        out->subField0 = d2ReadBeId(body + pos, idSz);
                        out->subField1 = d2ReadBeId(body + pos + idSz, idSz);
                    }
                } else if (oid == bpObjId) {
                    out->foundBoxedPtr = true;
                    if (nbytes >= idSz) {
                        out->boxedPtrTarget = d2ReadBeId(body + pos, idSz);
                    }
                } else if (oid == weakObjId) {
                    out->foundWeakRef = true;
                    if (nbytes >= idSz) {
                        out->weakRefTarget = d2ReadBeId(body + pos, idSz);
                    }
                }
                pos += (size_t)nbytes;
            } else if (sub == 0x22U) {
                out->objArrayCount++;
                uintptr_t oid = d2ReadBeId(body + pos, idSz);
                d2RecordUniqueId(&seenIds, &seenCount, &seenCap, oid);
                pos += idSz + 4U;
                uint32_t len = d2ReadBe32(body + pos);
                pos += 4U + idSz;
                size_t pbytes = (size_t)len * idSz;
                assert(pos + pbytes <= (size_t)bodyLen);
                if (oid == largeObjArrId) {
                    out->foundLargeObjArr = true;
                    out->largeObjArrLen = len;
                    out->largeObjArrFirstElem =
                        (len > 0U) ? d2ReadBeId(body + pos, idSz) : 0U;
                }
                pos += pbytes;
            } else if (sub == 0x23U) {
                out->primArrayCount++;
                uintptr_t oid = d2ReadBeId(body + pos, idSz);
                d2RecordUniqueId(&seenIds, &seenCount, &seenCap, oid);
                pos += idSz + 4U;
                uint32_t len = d2ReadBe32(body + pos);
                pos += 4U;
                uint8_t etype = body[pos++];
                size_t esz =
                    (etype == 4U || etype == 8U)
                        ? 1U
                        : ((etype == 5U || etype == 9U)
                               ? 2U
                               : ((etype == 6U || etype == 10U) ? 4U : 8U));
                size_t pbytes = (size_t)len * esz;
                assert(pos + pbytes <= (size_t)bodyLen);
                if (oid == largeArrId) {
                    out->foundLargeByteArr = true;
                    out->largeByteArrLen = len;
                    out->largeByteArrElemType = etype;
                    bool allZero = true;
                    for (size_t k = 0U; k < pbytes; k++) {
                        if (body[pos + k] != 0U) {
                            allZero = false;
                            break;
                        }
                    }
                    out->largeByteArrAllZero = allZero;
                    out->largeByteArrFirstByte = (pbytes > 0U) ? body[pos] : 0U;
                }
                pos += pbytes;
            } else {
                assert(!"unexpected HPROF sub-record tag");
            }
            assert(pos <= (size_t)bodyLen);
        }
        assert(pos == (size_t)bodyLen);
    }
    assert(off == end);
    free(seenIds);
    free(buf);
}

void test_wave_d2_hprof_dump_and_pin_forensics(void) {
    printf(
        "[Test 81] Wave D2: streaming HPROF 1.0.2 snapshot, delta-field "
        "inheritance, BoxedPtr interior edge, pin forensics & OOM hook...\n");
    quiesceBgGcBegin();

    // 1. Negative argument / invalid path checks.
    assert(!scalanative_GC_dump_heap_hprof(NULL, 0U));
    assert(!scalanative_GC_dump_heap_hprof("", 0U));
    assert(!scalanative_GC_dump_heap_hprof(
        "/nonexistent_helix_dir_xyz/should_fail.hprof", 0U));

    // 2. Build a 2-level class hierarchy (D2SubObj extends D2BaseObj) with
    //    flattened refFieldOffsets matching Scala Native codegen so we verify
    //    exact HPROF delta-field decomposition.
    static int32_t baseRefOffs[] = {(int32_t)offsetof(D2BaseObj, baseRef),
                                    LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
    static int32_t subRefOffs[] = {(int32_t)offsetof(D2BaseObj, baseRef),
                                   (int32_t)offsetof(D2SubObj, subRef),
                                   LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
#ifdef USES_COMPACT_CLASS_REF
    Rtti *d2BaseRtti = (Rtti *)(__scalanative_class_base + 5632);
    Rtti *d2SubRtti = (Rtti *)(__scalanative_class_base + 6144);
#else
    static Rtti d2BaseStorage;
    static Rtti d2SubStorage;
    Rtti *d2BaseRtti = &d2BaseStorage;
    Rtti *d2SubRtti = &d2SubStorage;
#endif
    memset(d2BaseRtti, 0, sizeof(Rtti));
    memset(d2SubRtti, 0, sizeof(Rtti));
    d2BaseRtti->size = (int32_t)sizeof(D2BaseObj);
    d2BaseRtti->superclassCount = 0;
    d2BaseRtti->refFieldOffsets = baseRefOffs;
    d2BaseRtti->lineage[0] = d2BaseRtti;

    d2SubRtti->size = (int32_t)sizeof(D2SubObj);
    d2SubRtti->superclassCount = 1;
    d2SubRtti->refFieldOffsets = subRefOffs;
    d2SubRtti->lineage[0] = d2BaseRtti;
    d2SubRtti->lineage[1] = d2SubRtti;

    // 3. Allocate a rich object graph:
    //    - baseTarget & subTarget referenced by D2SubObj
    //    - 24 KiB (> 16 KiB segment buffer!) byte[] streamed in chunks,
    //      referenced via an interior BoxedPtr pointing to the last byte
    //    - WeakReference pointing to baseTarget
    //    - Permanently pinned TestNode (GC.pin) + cycle-pinned region marker
    static _Atomic(uintptr_t) d2Roots[9];
    for (int i = 0; i < 9; i++) {
        atomic_store(&d2Roots[i], 0U);
    }
    scalanative_GC_add_roots(&d2Roots[0], &d2Roots[9]);

    TestNode *baseTarget = allocNode(8101ULL);
    TestNode *subTarget = allocNode(8102ULL);
    D2SubObj *subObj =
        (D2SubObj *)scalanative_GC_alloc_small(d2SubRtti, sizeof(D2SubObj));
    assert(subObj != NULL);
    helixStoreRef(&subObj->base.baseRef, baseTarget);
    helixStoreRef(&subObj->subRef, subTarget);

    // 24 KiB byte array forces standalone chunked HPROF streaming (> 16 KiB).
    const size_t kLargeBytes = 24576U;
    ByteArray *largeArr =
        (ByteArray *)scalanative_GC_alloc_array(byteArrayRtti, kLargeBytes, 1U);
    assert(largeArr != NULL);
    memset(largeArr->values, 0x5AU, kLargeBytes);
    largeArr->values[0] = 0xA5U;

    // 4608-element Object[] forces standalone chunked OBJECT_ARRAY_DUMP
    // streaming (> 16 KiB on BOTH 32-bit [18 KiB] and 64-bit [36 KiB]).
    const size_t kLargeObjElems = 4608U;
    ArrayHeader *largeObjArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, kLargeObjElems, sizeof(HelixRef_t));
    assert(largeObjArr != NULL);
    HelixRef_t *objArrSlots = (HelixRef_t *)(largeObjArr + 1);
    helixStoreRef(&objArrSlots[0], baseTarget);
    helixStoreRef(&objArrSlots[kLargeObjElems - 1U], subTarget);

    TestRawPtrHolder *bp = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
        &helixHeap, rawPtrHolderRtti,
        Helix_AlignUp(sizeof(TestRawPtrHolder), HELIX_ALLOC_ALIGNMENT));
    assert(bp != NULL);
    bp->rawPtr = (void *)&largeArr->values[kLargeBytes - 1U];
    scalanative_GC_helix_register_raw_ptr_owner(bp);

    TestWeakRef *wref = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wref != NULL);
    helixStoreRef(&wref->referent, baseTarget);

    TestNode *permPinned = allocNode(8103ULL);
    scalanative_GC_helix_pin(permPinned);

    atomic_store(&d2Roots[0], (uintptr_t)subObj);
    atomic_store(&d2Roots[1], (uintptr_t)bp);
    atomic_store(&d2Roots[2], (uintptr_t)wref);
    atomic_store(&d2Roots[3], (uintptr_t)permPinned);
    atomic_store(&d2Roots[4], (uintptr_t)largeArr);
    atomic_store(&d2Roots[6], (uintptr_t)largeObjArr);

    // Run Full STW first so surviving objects settle cleanly into Old regions
    // (preserving permanentPinCount on permPinned's region), then allocate a
    // chain of fresh Young objects in an ANCHORS_ONLY slice (with a forward
    // sibling reference!) and mark its region cyclePinned to verify both pin
    // forensics and zero duplicate emission on straddling-slice TAMS walks.
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    subObj = (D2SubObj *)atomic_load(&d2Roots[0]);
    bp = (TestRawPtrHolder *)atomic_load(&d2Roots[1]);
    wref = (TestWeakRef *)atomic_load(&d2Roots[2]);
    permPinned = (TestNode *)atomic_load(&d2Roots[3]);
    largeArr = (ByteArray *)atomic_load(&d2Roots[4]);
    largeObjArr = (ArrayHeader *)atomic_load(&d2Roots[6]);
    baseTarget = (TestNode *)helixLoadRef(&subObj->base.baseRef);
    subTarget = (TestNode *)helixLoadRef(&subObj->subRef);

    TestNode *cycleObj = allocNode(8104ULL);
    TestNode *fwdA = allocNode(8105ULL);
    TestNode *fwdB = allocNode(8106ULL);
    helixStoreRef(&fwdA->next, fwdB);
    atomic_store(&d2Roots[5], (uintptr_t)cycleObj);
    atomic_store(&d2Roots[7], (uintptr_t)fwdA);
    atomic_store(&d2Roots[8], (uintptr_t)fwdB);
    uint32_t permRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)permPinned);
    uint32_t cycleRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cycleObj);
    HelixRegion *cycReg = &helixHeap.regions[cycleRIdx];
    uintptr_t savedCycTams =
        atomic_load_explicit(&cycReg->tams, memory_order_relaxed);
    if ((uintptr_t)fwdA > (uintptr_t)cycleObj &&
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fwdA) == cycleRIdx &&
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fwdB) == cycleRIdx) {
        HelixBitmap_SetAtomic(
            &helixHeap.liveBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)cycleObj));
        atomic_store_explicit(&cycReg->tams, (uintptr_t)fwdA,
                              memory_order_release);
    }
    HelixRegion_SetCyclePinMask(cycReg, HELIX_CYCLE_PIN_YOUNG);

    const char *keepDir = getenv("HELIX_KEEP_HPROF_DIR");
    const char *tmpDir =
        (keepDir != NULL && keepDir[0] != '\0') ? keepDir : getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char pathFull[512];
    char pathRedact[512];
    char pathOmit[512];
    char pathOom[512];
    unsigned long pid = (unsigned long)getpid();
    snprintf(pathFull, sizeof(pathFull), "%s/helix_d2_full_%lu.hprof", tmpDir,
             pid);
    snprintf(pathRedact, sizeof(pathRedact), "%s/helix_d2_redact_%lu.hprof",
             tmpDir, pid);
    snprintf(pathOmit, sizeof(pathOmit), "%s/helix_d2_omit_%lu.hprof", tmpDir,
             pid);
    snprintf(pathOom, sizeof(pathOom), "%s/helix_d2_oom_%lu.hprof", tmpDir,
             pid);

    // 4. Full dump with Pin Forensics (`GC_HPROF_FLAG_PIN_ROOTS`).
    assert(scalanative_GC_dump_heap_hprof(pathFull, GC_HPROF_FLAG_PIN_ROOTS));
    atomic_store_explicit(&cycReg->tams, savedCycTams, memory_order_release);
    D2HprofParsed fullP;
    d2ParseAndCheckHprof(pathFull, (uintptr_t)d2BaseRtti, (uintptr_t)d2SubRtti,
                         (uintptr_t)subObj, (uintptr_t)bp, (uintptr_t)wref,
                         (uintptr_t)largeArr, (uintptr_t)largeObjArr,
                         (uintptr_t)permPinned, (uintptr_t)cycleObj, &fullP);
    assert(fullP.hasSegments && fullP.hasHeapDumpEnd);
    assert(fullP.foundBaseClass && fullP.baseOwnFields == 1U);
    assert(fullP.foundSubClass && fullP.subOwnFields == 1U);
    assert(fullP.subSuperId == (uintptr_t)d2BaseRtti);
    assert(fullP.foundSubInstance &&
           fullP.subInstanceBytes == 2U * sizeof(uintptr_t));
    // Subclass own field (subRef) comes before superclass field (baseRef).
    assert(fullP.subField0 == (uintptr_t)subTarget);
    assert(fullP.subField1 == (uintptr_t)baseTarget);
    // BoxedPtr interior pointer to last byte resolves to largeArr base ID!
    assert(fullP.foundBoxedPtr && fullP.boxedPtrTarget == (uintptr_t)largeArr);
    // WeakReference `$referent` edge resolves to baseTarget!
    assert(fullP.foundWeakRef && fullP.weakRefTarget == (uintptr_t)baseTarget);
    // Full primitive array preserves exact length & non-zero payload bytes!
    assert(fullP.foundLargeByteArr && fullP.largeByteArrLen == kLargeBytes &&
           fullP.largeByteArrElemType == 8U && !fullP.largeByteArrAllZero &&
           fullP.largeByteArrFirstByte == 0xA5U);
    // Oversized chunked Object[] preserves exact length & decoded element 0!
    assert(fullP.foundLargeObjArr && fullP.largeObjArrLen == kLargeObjElems &&
           fullP.largeObjArrFirstElem == (uintptr_t)baseTarget);
    // Pin forensics roots decode exact permanent & cycle pinned region IDs!
    assert(fullP.foundPermPinRoot && fullP.permPinRegionId == permRIdx);
    assert(fullP.foundCyclePinRoot && fullP.cyclePinRegionId == cycleRIdx);

    // 5. REDACT_PRIMITIVES: exact length preserved, payload bytes all zero!
    assert(scalanative_GC_dump_heap_hprof(
        pathRedact, GC_HPROF_FLAG_REDACT_PRIMITIVES | GC_HPROF_FLAG_PIN_ROOTS));
    D2HprofParsed redP;
    d2ParseAndCheckHprof(pathRedact, (uintptr_t)d2BaseRtti,
                         (uintptr_t)d2SubRtti, (uintptr_t)subObj, (uintptr_t)bp,
                         (uintptr_t)wref, (uintptr_t)largeArr,
                         (uintptr_t)largeObjArr, (uintptr_t)permPinned,
                         (uintptr_t)cycleObj, &redP);
    assert(redP.hasSegments && redP.hasHeapDumpEnd);
    assert(redP.foundLargeByteArr && redP.largeByteArrLen == kLargeBytes &&
           redP.largeByteArrAllZero);

    // 6. OMIT_PRIMITIVES + LIVE_ONLY: numElements == 0 and valid dump.
    HelixRegion_SetCyclePinned(&helixHeap.regions[cycleRIdx], false);
    assert(scalanative_GC_dump_heap_hprof(
        pathOmit, GC_HPROF_FLAG_OMIT_PRIMITIVES | GC_HPROF_FLAG_LIVE_ONLY |
                      GC_HPROF_FLAG_PIN_ROOTS));
    subObj = (D2SubObj *)atomic_load(&d2Roots[0]);
    bp = (TestRawPtrHolder *)atomic_load(&d2Roots[1]);
    wref = (TestWeakRef *)atomic_load(&d2Roots[2]);
    permPinned = (TestNode *)atomic_load(&d2Roots[3]);
    largeArr = (ByteArray *)atomic_load(&d2Roots[4]);
    cycleObj = (TestNode *)atomic_load(&d2Roots[5]);
    largeObjArr = (ArrayHeader *)atomic_load(&d2Roots[6]);
    D2HprofParsed omitP;
    d2ParseAndCheckHprof(pathOmit, (uintptr_t)d2BaseRtti, (uintptr_t)d2SubRtti,
                         (uintptr_t)subObj, (uintptr_t)bp, (uintptr_t)wref,
                         (uintptr_t)largeArr, (uintptr_t)largeObjArr,
                         (uintptr_t)permPinned, (uintptr_t)cycleObj, &omitP);
    assert(omitP.hasSegments && omitP.hasHeapDumpEnd);
    assert(omitP.foundLargeByteArr && omitP.largeByteArrLen == 0U);
    assert(omitP.foundBoxedPtr && omitP.boxedPtrTarget == (uintptr_t)largeArr);

    // 7. Verify one-shot OOM hook (`HelixHeapDump_MaybeDumpOnOom`).
    atomic_store_explicit(&helixHeap.oomHprofDumpTaken, false,
                          memory_order_release);
    setenv("GC_HELIX_DUMP_ON_OOM", pathOom, 1);
    setenv("GC_HELIX_DUMP_FLAGS", "redact,pin", 1);
    HelixHeapDump_MaybeDumpOnOom(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.oomHprofDumpTaken,
                                memory_order_acquire));
    FILE *oomFp = fopen(pathOom, "rb");
    assert(oomFp != NULL);
    fclose(oomFp);
    // Second call must be a one-shot no-op (even after deleting the file).
    remove(pathOom);
    HelixHeapDump_MaybeDumpOnOom(&helixHeap);
    assert(fopen(pathOom, "rb") == NULL);
    unsetenv("GC_HELIX_DUMP_ON_OOM");
    unsetenv("GC_HELIX_DUMP_FLAGS");
    atomic_store_explicit(&helixHeap.oomHprofDumpTaken, false,
                          memory_order_release);

    if (keepDir == NULL || keepDir[0] == '\0') {
        remove(pathFull);
        remove(pathRedact);
        remove(pathOmit);
    } else {
        printf("  [Test 81] Kept HPROF snapshots: %s , %s , %s\n", pathFull,
               pathRedact, pathOmit);
    }

    quiesceBgGcEnd();
    for (int i = 0; i < 9; i++) {
        atomic_store(&d2Roots[i], 0U);
    }
    scalanative_GC_remove_roots(&d2Roots[0], &d2Roots[9]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 81] PASS (HPROF 1.0.2 idSize=%uB classes=%zu objs=%zu "
           "delta-fields OK, BoxedPtr->base OK, WeakRef OK, permPin=r%u "
           "cyclePin=r%u, redact/omit/OOM-oneshot OK)\n",
           fullP.idSize, fullP.classDumpCount,
           fullP.instanceDumpCount + fullP.objArrayCount + fullP.primArrayCount,
           fullP.permPinRegionId, fullP.cyclePinRegionId);
}

// =============================================================================
// Test 82: Wave D3 Regression — Concurrent Lazy Metadata Publication
//          (`HelixHeap_EnsureYoungMetadata` / `HelixHeap_EnsureOldMetadata` /
//          `HelixHeap_EnsureGroupRSet` vs concurrent region allocation,
//          PLAB retire, metadata clear, and Young GC `oldSpanRing` reads).
// =============================================================================
#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
typedef struct Test82RaceCtx {
    atomic_int ready;
    atomic_bool go;
    atomic_bool exerciseGroupEvacPlab;
    atomic_uint_fast32_t regionsTouched;
    atomic_uint_fast32_t groupNewlyMapped0;
    atomic_uint_fast32_t groupNewlyMapped1;
} Test82RaceCtx;

static void *test82EnsureThread(void *arg) {
    Test82RaceCtx *ctx = (Test82RaceCtx *)arg;
    atomic_fetch_add_explicit(&ctx->ready, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(&ctx->go, memory_order_acquire)) {
        sched_yield();
    }
    HelixHeap_EnsureYoungMetadata(&helixHeap);
    HelixHeap_EnsureOldMetadata(&helixHeap);
    if (HelixHeap_EnsureGroupRSet(&helixHeap, 0U)) {
        atomic_fetch_add_explicit(&ctx->groupNewlyMapped0, 1U,
                                  memory_order_relaxed);
    }
    if (HelixHeap_EnsureGroupRSet(&helixHeap, 1U)) {
        atomic_fetch_add_explicit(&ctx->groupNewlyMapped1, 1U,
                                  memory_order_relaxed);
    }
    return NULL;
}

static void *test82AllocThread(void *arg) {
    Test82RaceCtx *ctx = (Test82RaceCtx *)arg;
    bool withGroupEvac =
        atomic_load_explicit(&ctx->exerciseGroupEvacPlab, memory_order_acquire);
    atomic_fetch_add_explicit(&ctx->ready, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(&ctx->go, memory_order_acquire)) {
        sched_yield();
    }
    for (int k = 0; k < 16; k++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, false);
        if (r != NULL) {
            uint32_t rId = r->id;
            uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                              helixHeap.regionShift, rId);
            // `HelixHeap_RetirePlab` accesses strictly `regionId`, `cursor`,
            // `limit`, and resets `spanStart`/`nextPlabSize` (no thread owner
            // pointer or filler formatting); `r->top == limit` matches a valid
            // checked-out tail slice.
            HelixAllocBuffer fakePlab;
            memset(&fakePlab, 0, sizeof(fakePlab));
            fakePlab.regionId = rId;
            fakePlab.spanStart = base;
            fakePlab.cursor = base + 64U;
            fakePlab.limit = base + 1024U;
            atomic_store_explicit(&r->top, base + 1024U, memory_order_release);
            if (withGroupEvac && k == 0) {
                // Force `RetirePlab` past its `oldGroupEvacActive` guard to
                // exercise `HelixHeap_HasOldMetadata` ->
                // `oldPhase4YoungLimitOff` concurrently with
                // `HelixHeap_EnsureOldMetadata`.
                atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                                      memory_order_release);
                HelixHeap_RetirePlab(&helixHeap, &fakePlab);
                atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                                      memory_order_release);
            } else {
                HelixHeap_RetirePlab(&helixHeap, &fakePlab);
            }
            assert(fakePlab.regionId == UINT32_MAX &&
                   fakePlab.spanStart == 0U && fakePlab.nextPlabSize == 0U);
            HelixHeap_ClearRegionMetadata(&helixHeap, rId, true);
            HelixHeap_FreeRegion(&helixHeap, rId);
            atomic_fetch_add_explicit(&ctx->regionsTouched, 1U,
                                      memory_order_relaxed);
        }
        if (HelixHeap_EnsureGroupRSet(&helixHeap, 0U)) {
            atomic_fetch_add_explicit(&ctx->groupNewlyMapped0, 1U,
                                      memory_order_relaxed);
        }
    }
    return NULL;
}

static void *test82EnsureOldOnlyThread(void *arg) {
    Test82RaceCtx *ctx = (Test82RaceCtx *)arg;
    atomic_fetch_add_explicit(&ctx->ready, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(&ctx->go, memory_order_acquire)) {
        sched_yield();
    }
    HelixHeap_EnsureOldMetadata(&helixHeap);
    return NULL;
}

void test_wave_d3_lazy_metadata_publish_race(void) {
    printf("[Test 82] Wave D3: concurrent lazy metadata publication vs region "
           "alloc/clear/retire & Young GC...\n");
    uint32_t totalRegions = 0U;
    for (int iter = 0; iter < 8; iter++) {
        shutdownAndReinitHeapForWave32(NULL, 4U << 20, 16U << 20);
        assert(helixHeap.maxGroups >= 2U);
        assert(!HelixHeap_HasYoungMetadata(&helixHeap));
        assert(!HelixHeap_HasOldMetadata(&helixHeap));
        assert(atomic_load_explicit(&helixHeap.groupRSetReadyMask,
                                    memory_order_acquire) == 0U);

        Test82RaceCtx ctx;
        atomic_init(&ctx.ready, 0);
        atomic_init(&ctx.go, false);
        atomic_init(&ctx.exerciseGroupEvacPlab, (iter & 1) == 0);
        atomic_init(&ctx.regionsTouched, 0U);
        atomic_init(&ctx.groupNewlyMapped0, 0U);
        atomic_init(&ctx.groupNewlyMapped1, 0U);

        pthread_t tEnsure, tAlloc;
        int rc1 = pthread_create(&tEnsure, NULL, test82EnsureThread, &ctx);
        int rc2 = pthread_create(&tAlloc, NULL, test82AllocThread, &ctx);
        assert(rc1 == 0 && rc2 == 0);
        while (atomic_load_explicit(&ctx.ready, memory_order_acquire) < 2) {
            sched_yield();
        }
        atomic_store_explicit(&ctx.go, true, memory_order_release);
        int j1 = pthread_join(tEnsure, NULL);
        int j2 = pthread_join(tAlloc, NULL);
        assert(j1 == 0 && j2 == 0);

        assert(HelixHeap_HasYoungMetadata(&helixHeap));
        assert(HelixHeap_HasOldMetadata(&helixHeap));
        assert((atomic_load_explicit(&helixHeap.groupRSetReadyMask,
                                     memory_order_acquire) &
                3U) == 3U);
        assert(atomic_load_explicit(&ctx.groupNewlyMapped0,
                                    memory_order_relaxed) == 1U);
        assert(atomic_load_explicit(&ctx.groupNewlyMapped1,
                                    memory_order_relaxed) == 1U);
        assert(helixHeap.cardSnapshot != NULL);
        assert(helixHeap.oldPhase4YoungLimitOff != NULL);
        assert(helixHeap.liveBitmap.words != NULL);
        assert(helixHeap.groupRSets[0].words != NULL);
        assert(helixHeap.groupRSets[1].words != NULL);
        totalRegions +=
            atomic_load_explicit(&ctx.regionsTouched, memory_order_relaxed);
    }
    assert(totalRegions >= 1U);

    // Also race `HelixHeap_EnsureOldMetadata` directly against a real Young GC
    // (exercises `HelixYoungGC.c` `oldSpanRing` / `oldGroupCardSnapshot` /
    // `DeferFreeYoungBatchSTW` / `ClearRegionMetadata` concurrently with Old
    // metadata publication).
    for (int iter = 0; iter < 4; iter++) {
        shutdownAndReinitHeapForWave32(NULL, 4U << 20, 16U << 20);
        assert(!HelixHeap_HasOldMetadata(&helixHeap));
        for (int n = 0; n < 64; n++) {
            (void)allocNode((uint64_t)(n + 1));
        }
        Test82RaceCtx ctx;
        atomic_init(&ctx.ready, 0);
        atomic_init(&ctx.go, false);
        atomic_init(&ctx.exerciseGroupEvacPlab, false);
        atomic_init(&ctx.regionsTouched, 0U);
        atomic_init(&ctx.groupNewlyMapped0, 0U);
        atomic_init(&ctx.groupNewlyMapped1, 0U);

        pthread_t tOld;
        int rc = pthread_create(&tOld, NULL, test82EnsureOldOnlyThread, &ctx);
        assert(rc == 0);
        while (atomic_load_explicit(&ctx.ready, memory_order_acquire) < 1) {
            sched_yield();
        }
        atomic_store_explicit(&ctx.go, true, memory_order_release);
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        int j = pthread_join(tOld, NULL);
        assert(j == 0);
        assert(HelixHeap_HasOldMetadata(&helixHeap));
        assert(helixHeap.oldSpanRing != NULL);
    }

    // Restore standard default OS VM heap cleanly.
    shutdownAndReinitHeapForWave32(NULL, 8U << 20, 32U << 20);
    printf("  [Test 82] PASS (8 Ensure*Metadata vs Alloc/Clear/Retire + 4 "
           "EnsureOldMetadata vs Young GC rounds, %u regions exercised)\n",
           totalRegions);
}
#else
void test_wave_d3_lazy_metadata_publish_race(void) {
    printf("[Test 82] SKIP (requires multithreading + OS VM)\n");
}
#endif

// =============================================================================
// Test 83: Streaming TTSP Lock-Free Admit Wait, Unmanaged Pending SATB 0-us
// Bailout & Fixed-Cap Old-Reserve Zero-CSet Pre-STW Guard
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct {
    atomic_int ready;
    atomic_bool enterAdmit;
    atomic_int admitted;
} Test83AdmitWaitCtx;

static void *test83AdmitWaitThread(void *arg) {
    Test83AdmitWaitCtx *ctx = (Test83AdmitWaitCtx *)arg;
    word_t *stackMarker = NULL;
    assert(HelixMutatorThread_Init(&stackMarker));
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    atomic_fetch_add_explicit(&ctx->ready, 1, memory_order_release);
    while (!atomic_load_explicit(&ctx->enterAdmit, memory_order_acquire)) {
        Helix_MicroYield();
    }
    // Returning from `@blocking` I/O while an STW pause holds
    // `HelixMutatorThreads_LockRead()` must park lock-free via
    // `HelixSynchronizer_WaitWhileStopped` without contending on LockWrite().
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
    atomic_fetch_add_explicit(&ctx->admitted, 1, memory_order_release);
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}

typedef struct {
    uintptr_t maskedTarget;
    MutatorThread *peerThread;
    atomic_bool parked;
    atomic_bool release;
} Test83UnmgdSatbCtx;

// NOINLINE frame isolation so `rawPtr` never spills into the caller's live
// stack frame or callee-saved `registersBuffer` snapshot before `Unmanaged`.
static NOINLINE void test83InstallMaskedSatb(MutatorThread *self,
                                             uintptr_t maskedTarget) {
    void *rawPtr = (void *)(maskedTarget ^ UINTPTR_MAX);
    self->satb.items[0] = rawPtr;
    self->satb.count = 1U;
    // Publish `satb.items[0]` / `satb.count` before `satbHasPending = 1`
    // (`seq_cst` Dekker pair with `helix_runRaggedSatbPreDrain` + STW flush).
    atomic_store_explicit(&self->satbHasPending, 1U, memory_order_seq_cst);
}

static void *test83UnmanagedSatbThread(void *arg) {
    Test83UnmgdSatbCtx *ctx = (Test83UnmgdSatbCtx *)arg;
    word_t *stackMarker = NULL;
    assert(HelixMutatorThread_Init(&stackMarker));
    MutatorThread *self = currentMutatorThread;
    ctx->peerThread = self;
    test83InstallMaskedSatb(self, ctx->maskedTarget);
    scrubStackFrame();
    SpillCalleeSavedRegisters();
    // Park via SwitchState(Unmanaged) (matching internal GC sleep paths that
    // leave `satbHasPending == 1` while Unmanaged, with zero unmasked stack or
    // register pointers to the target object).
    HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    atomic_store_explicit(&ctx->parked, true, memory_order_release);
    while (!atomic_load_explicit(&ctx->release, memory_order_acquire)) {
        Helix_MicroYield();
    }
    HelixMutatorThread_Admit(self);
    assert(self->satb.count == 0U);
    assert(atomic_load_explicit(&self->satbHasPending, memory_order_acquire) ==
           0U);
    HelixMutatorThread_Delete(self);
    return NULL;
}

// Allocate `oldTarget` + `TestWeakRef` while `gcCycleLock` is held by
// `quiesceBgGcBegin` (preventing any concurrent background Old/Full GC),
// promote both to `HELIX_REGION_OLD` via 3 synchronous Young GCs, clear the
// sole strong root `roots[0] = 0`, and return ONLY `addr ^ UINTPTR_MAX`
// (unaligned + outside `[heapBase, heapEnd)`, invisible to conservative stack
// and register root scanning).
static NOINLINE uintptr_t
test83PrepareMaskedOldWeakTarget(_Atomic(uintptr_t) *roots, uint64_t val) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *oldTarget = allocNode(val);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    helixRawStoreField(&wr->referent, oldTarget);
    atomic_store(&roots[0], (uintptr_t)oldTarget);
    atomic_store(&roots[1], (uintptr_t)wr);

    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(val + 100ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(self);
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_seq_cst)) {
        Helix_MicroYield();
    }
    uintptr_t promotedAddr = atomic_load(&roots[0]);
    assert(promotedAddr != 0U);
    assert(
        atomic_load_explicit(
            &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, promotedAddr)]
                 .state,
            memory_order_acquire) == HELIX_REGION_OLD);
    atomic_store(&roots[0], 0U);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    return promotedAddr ^ UINTPTR_MAX;
}
#endif

NOINLINE void test_stream_ttsp_admit_and_zero_cset_guards(void) {
    printf("[Test 83] Streaming TTSP Lock-Free Admit Wait, Unmanaged SATB "
           "0-us Bailout & Zero-CSet Guard...\n");
    quiesceBgGcBegin();

    // 1. Fixed-cap active Old-reserve zero-CSet pre-STW guard: must skip
    //    before STW (both when `youngGcBlocked` is set and when unblocked)
    //    without retiring/shattering active mutator TLABs.
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    (void)allocNode(830001ULL);
    volatile uintptr_t tlabLimitMasked = self->tlab.limit ^ UINTPTR_MAX;
    assert((tlabLimitMasked ^ UINTPTR_MAX) > 0U);
    uint32_t savedMaxRegions = helixHeap.maxRegions;
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t curFree =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    uint32_t skipsBefore = atomic_load_explicit(
        &helixHeap.consecutiveYoungSkips, memory_order_acquire);
    helixHeap.maxRegions = curComm;
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.activeOldGroupToSpaceReserve, curFree + 1U,
                          memory_order_release);
    assert(!HelixHeap_HasUnreservedYoungRoom(&helixHeap));
    // 1a. Blocked path (`quiesceBgGcBegin` holds `youngGcBlocked == true`).
    assert(!HelixCollector_CollectYoung(&helixHeap, true));
    assert((self->tlab.limit ^ UINTPTR_MAX) == tlabLimitMasked);
    // 1b. Unblocked path (`youngGcBlocked == false` with `asyncYoungRequested`
    //     cleared under `gcCycleLock`): exercises pre-STW bailout after winning
    //     `youngGcActive` CAS and increments `consecutiveYoungSkips`.
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_release);
    assert(!HelixCollector_CollectYoung(&helixHeap, true));
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_seq_cst)) {
        Helix_MicroYield();
    }
    assert((self->tlab.limit ^ UINTPTR_MAX) == tlabLimitMasked);
    assert(atomic_load_explicit(&helixHeap.consecutiveYoungSkips,
                                memory_order_acquire) >= skipsBefore + 1U);
    atomic_store_explicit(&helixHeap.activeOldGroupToSpaceReserve, 0U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    helixHeap.maxRegions = savedMaxRegions;
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, skipsBefore,
                          memory_order_release);
    tlabLimitMasked = 0U;
    assert(HelixHeap_HasUnreservedYoungRoom(&helixHeap));

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 2. Concurrent `!inHost` Admit during active STW must register on
    //    `lifecycleWaiters` (`WaitWhileStopped`) while `LockRead()` is held,
    //    never entering Managed prematurely, and resume cleanly on Release.
    Test83AdmitWaitCtx aCtx;
    atomic_init(&aCtx.ready, 0);
    atomic_init(&aCtx.enterAdmit, false);
    atomic_init(&aCtx.admitted, 0);
    pthread_t aThreads[2];
    for (int i = 0; i < 2; i++) {
        assert(pthread_create(&aThreads[i], NULL, test83AdmitWaitThread,
                              &aCtx) == 0);
    }
    while (atomic_load_explicit(&aCtx.ready, memory_order_acquire) < 2) {
        Helix_MicroYield();
    }
    HelixSynchronizer_AcquireBlocking(true);
    atomic_store_explicit(&aCtx.enterAdmit, true, memory_order_release);
    uint64_t waitDeadlineNs = Time_current_nanos() + 5000000000ULL;
    while (atomic_load_explicit(&HelixSynchronizer_lifecycleWaiters,
                                memory_order_acquire) < 2 &&
           Time_current_nanos() < waitDeadlineNs) {
        Helix_MicroYield();
    }
    int observedWaiters = atomic_load_explicit(
        &HelixSynchronizer_lifecycleWaiters, memory_order_acquire);
    int prematureAdmitted =
        atomic_load_explicit(&aCtx.admitted, memory_order_acquire);
    HelixSynchronizer_Release(true);
    for (int i = 0; i < 2; i++) {
        assert(pthread_join(aThreads[i], NULL) == 0);
    }
    assert(observedWaiters >= 2);
    assert(prematureAdmitted == 0);
    assert(atomic_load_explicit(&aCtx.admitted, memory_order_acquire) == 2);

    // 3. Non-vacuous Yuasa SATB liveness & 0-us 1-pass ragged-handshake bailout
    //    for an already-Unmanaged parked mutator holding buffered SATB:
    //    - 3a (Negative Control): identical XOR-masked setup WITHOUT a parked
    //      SATB entry MUST clear `wrDead->referent == NULL`, proving zero
    //      conservative stack/register root leakage.
    //    - 3b (Positive Proof): identical XOR-masked setup WITH `uThread`
    //      holding `satb.items[0]` while Unmanaged MUST bail out in 1 pass
    //      (`satbRaggedHandshakes + 1`, `satbRaggedPreDrainsSaved + 0`) and
    //      keep `wrAlive->referent` alive across Phase 1 Mark & Phase 4 Evac.
    static _Atomic(uintptr_t) t83Roots[2];
    atomic_store(&t83Roots[0], 0U);
    atomic_store(&t83Roots[1], 0U);
    scalanative_GC_add_roots(&t83Roots[0], &t83Roots[2]);

    uintptr_t deadMasked =
        test83PrepareMaskedOldWeakTarget(t83Roots, 830010ULL);
    (void)deadMasked;
    scrubStackFrame();
    quiesceBgGcEnd();
    {
        bool gcOk = HelixCollector_CollectOld(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    quiesceBgGcBegin();
    {
        TestWeakRef *wrDead = (TestWeakRef *)atomic_load(&t83Roots[1]);
        assert(wrDead != NULL);
        assert(helixRawLoadField(&wrDead->referent) == NULL);
        atomic_store(&t83Roots[1], 0U);
    }

    uintptr_t liveMasked =
        test83PrepareMaskedOldWeakTarget(t83Roots, 830002ULL);
    scrubStackFrame();

    Test83UnmgdSatbCtx uCtx;
    uCtx.maskedTarget = liveMasked;
    uCtx.peerThread = NULL;
    atomic_init(&uCtx.parked, false);
    atomic_init(&uCtx.release, false);
    pthread_t uThread;
    assert(pthread_create(&uThread, NULL, test83UnmanagedSatbThread, &uCtx) ==
           0);
    while (!atomic_load_explicit(&uCtx.parked, memory_order_acquire)) {
        Helix_MicroYield();
    }
    uint64_t hsBefore = atomic_load_explicit(&helixHeap.satbRaggedHandshakes,
                                             memory_order_acquire);
    uint64_t savedBefore = atomic_load_explicit(
        &helixHeap.satbRaggedPreDrainsSaved, memory_order_acquire);
    quiesceBgGcEnd();
    {
        bool gcOk = HelixCollector_CollectOld(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    quiesceBgGcBegin();
    uint64_t hsAfter = atomic_load_explicit(&helixHeap.satbRaggedHandshakes,
                                            memory_order_acquire);
    uint64_t savedAfter = atomic_load_explicit(
        &helixHeap.satbRaggedPreDrainsSaved, memory_order_acquire);
    assert(hsAfter == hsBefore + 1ULL);
    assert(savedAfter == savedBefore);
    assert(uCtx.peerThread != NULL);
    assert(atomic_load_explicit(&uCtx.peerThread->satbHasPending,
                                memory_order_acquire) == 0U);
    {
        TestWeakRef *wrAfter = (TestWeakRef *)atomic_load(&t83Roots[1]);
        assert(wrAfter != NULL);
        TestNode *survived = (TestNode *)helixRawLoadField(&wrAfter->referent);
        assert(survived != NULL);
        verifyNode(survived, 830002ULL);
    }
    quiesceBgGcEnd();
    atomic_store_explicit(&uCtx.release, true, memory_order_release);
    assert(pthread_join(uThread, NULL) == 0);
    atomic_store(&t83Roots[1], 0U);
    scalanative_GC_remove_roots(&t83Roots[0], &t83Roots[2]);
#else
    quiesceBgGcEnd();
#endif

    printf("  [Test 83] PASS (zero-CSet TLAB guard + lock-free STW Admit wait "
           "+ Unmanaged SATB 0-us bailout OK)\n");
}

typedef struct Test84RefRegion {
    uint32_t id;
    uint8_t hotFreq;
    size_t liveBytes;
} Test84RefRegion;

static int test84CompareRefRegions(const void *a, const void *b) {
    const Test84RefRegion *ra = (const Test84RefRegion *)a;
    const Test84RefRegion *rb = (const Test84RefRegion *)b;
    uint64_t aLive = (uint64_t)ra->liveBytes;
    uint64_t bLive = (uint64_t)rb->liveBytes;
    uint64_t aScore = aLive + ((aLive >> 4) * (uint64_t)(ra->hotFreq >> 2));
    uint64_t bScore = bLive + ((bLive >> 4) * (uint64_t)(rb->hotFreq >> 2));
    if (aScore < bScore)
        return -1;
    if (aScore > bScore)
        return 1;
    if (ra->liveBytes < rb->liveBytes)
        return -1;
    if (ra->liveBytes > rb->liveBytes)
        return 1;
    if (ra->id < rb->id)
        return -1;
    if (ra->id > rb->id)
        return 1;
    return 0;
}

static inline HelixRef_t *test84RootElems(ArrayHeader *rootArr) {
    return (HelixRef_t *)((uintptr_t)rootArr + sizeof(ArrayHeader));
}

NOINLINE static void test84AllocTargetsAndPromote(ArrayHeader *rootArr) {
    HelixRef_t *roots = test84RootElems(rootArr);
    TestNode *tHead = NULL;
    for (uint32_t i = 0U; i < 160U; i++) {
        TestNode *target = allocNode(841000ULL + (uint64_t)(i * 4U));
        assert(target != NULL);
        helixStoreRef(&target->next, tHead);
        tHead = target;
    }
    helixStoreRef(&roots[7], tHead);
}

NOINLINE static void
test84AllocateBatch2SpecialsAndWeakSlots(ArrayHeader *rootArr, void **weakSlots,
                                         bool rootDeadWeakForOld) {
    // 160 live TestRawPtrHolders referencing promoted Old target nodes + 480
    // unrooted ephemeral TestRawPtrHolders (>= 512 threshold for parallel
    // HELIX_TASK_STW_PRUNE_SPECIALS) + 29 weakSlotRegions entries (3 x 8-wide
    // SIMD chunks + 5-slot scalar tail) in an unpinned Young region.
    HelixRef_t *roots = test84RootElems(rootArr);
    TestNode *targets[160];
    TestNode *tCur = (TestNode *)helixLoadRef(&roots[7]);
    for (uint32_t k = 160U; k > 0U; k--) {
        assert(tCur != NULL);
        targets[k - 1U] = tCur;
        tCur = (TestNode *)helixLoadRef(&tCur->next);
    }
    assert(tCur == NULL);

    TestNode *head = NULL;
    const size_t rawBoxSize =
        Helix_AlignUp(sizeof(TestRawPtrHolder), HELIX_ALLOC_ALIGNMENT);
    for (uint32_t i = 0U; i < 640U; i++) {
        TestRawPtrHolder *h = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
            &helixHeap, rawPtrHolderRtti, rawBoxSize);
        assert(h != NULL);
        h->tag = 840000ULL + i;
        if ((i & 3U) == 0U) {
            TestNode *target = targets[i >> 2];
            h->rawPtr = (void *)((uintptr_t)target + sizeof(ObjectHeader));
            scalanative_GC_helix_register_raw_ptr_owner(h);
            TestNode *link = allocNode(842000ULL + i);
            assert(link != NULL);
            helixStoreRef(&link->next, head);
            helixStoreRef(&link->aux, h);
            head = link;
        } else {
            h->rawPtr = NULL;
            scalanative_GC_helix_register_raw_ptr_owner(h);
        }
    }
    helixStoreRef(&roots[0], head);

    TestNode *deadChain = NULL;
    for (size_t s = 0U; s < 29U; s++) {
        if ((s % 5U) == 0U) {
            weakSlots[s] = NULL;
        } else if ((s % 5U) == 1U) {
            // Non-heap sentinel address: must be left untouched by SIMD filter.
            weakSlots[s] = (void *)(uintptr_t)(0x12340ULL + s * 16ULL);
        } else if ((s % 5U) == 2U) {
            TestNode *liveW = allocNode(843000ULL + (uint64_t)s);
            assert(liveW != NULL);
            helixStoreRef(&roots[1U + (s / 5U)], liveW);
            weakSlots[s] = (void *)liveW;
        } else {
            TestNode *deadW = allocNode(844000ULL + (uint64_t)s);
            assert(deadW != NULL);
            weakSlots[s] = (void *)deadW;
            if (rootDeadWeakForOld) {
                helixStoreRef(&deadW->next, deadChain);
                deadChain = deadW;
            }
        }
    }
    helixStoreRef(&roots[8], deadChain);
}

NOINLINE static void test84AllocEphemeralSpecials(uint32_t count) {
    const size_t rawBoxSize =
        Helix_AlignUp(sizeof(TestRawPtrHolder), HELIX_ALLOC_ALIGNMENT);
    for (uint32_t i = 0U; i < count; i++) {
        TestRawPtrHolder *ephem = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
            &helixHeap, rawPtrHolderRtti, rawBoxSize);
        assert(ephem != NULL);
        ephem->rawPtr = NULL;
        ephem->tag = 849000ULL + i;
        scalanative_GC_helix_register_raw_ptr_owner(ephem);
    }
}

NOINLINE static void test84VerifyWeakSlots(void **weakSlots) {
    for (size_t s = 0U; s < 29U; s++) {
        if ((s % 5U) == 0U) {
            assert(weakSlots[s] == NULL);
        } else if ((s % 5U) == 1U) {
            assert(weakSlots[s] == (void *)(uintptr_t)(0x12340ULL + s * 16ULL));
        } else if ((s % 5U) == 2U) {
            TestNode *w = (TestNode *)weakSlots[s];
            assert(w != NULL);
            verifyNode(w, 843000ULL + (uint64_t)s);
        } else {
            assert(weakSlots[s] == NULL);
        }
    }
}

NOINLINE static void test84VerifyLiveHolders(ArrayHeader *rootArr) {
    HelixRef_t *roots = test84RootElems(rootArr);
    uint32_t count = 0U;
    TestNode *cur = (TestNode *)helixLoadRef(&roots[0]);
    while (cur != NULL) {
        TestRawPtrHolder *h = (TestRawPtrHolder *)helixLoadRef(&cur->aux);
        assert(h != NULL);
        assert(h->rawPtr != NULL);
        TestNode *target =
            (TestNode *)((uintptr_t)h->rawPtr - sizeof(ObjectHeader));
        uint64_t idx = h->tag - 840000ULL;
        verifyNode(target, 841000ULL + idx);
        verifyNode(cur, 842000ULL + idx);
        cur = (TestNode *)helixLoadRef(&cur->next);
        count++;
    }
    assert(count == 160U);
}

NOINLINE void
test_live_bytes_cache_lsd_grouping_and_parallel_special_prune(void) {
    printf("[Test 84] HelixLiveBytesCache Collision/Lazy-Init, 256-Radix LSD "
           "Grouping Isomorphism & Parallel STW Special Prune + SIMD "
           "WeakSlots...\n");

    // 1. Direct HelixLiveBytesCache verification across 160 regions (guaranteed
    //    multi-way direct-mapped hash collisions on both 64-slot LP64 and
    //    8-slot ILP32/NO_MMU builds) with poisoned uninitialized slot memory.
    {
        enum { kMockRegs = 160 };
        size_t regBytes =
            ((size_t)kMockRegs * sizeof(HelixRegion) + 63U) & ~(size_t)63U;
        HelixRegion *mockRegs = (HelixRegion *)aligned_alloc(64U, regBytes);
        assert(mockRegs != NULL);
        memset(mockRegs, 0, regBytes);
        for (uint32_t i = 0U; i < kMockRegs; i++) {
            mockRegs[i].id = i;
            atomic_init(&mockRegs[i].liveBytes, (size_t)0U);
        }
        HelixHeap *mockHeap = helixTestAllocZeroedHeap();
        mockHeap->regions = mockRegs;

        size_t expected[kMockRegs];
        memset(expected, 0, sizeof(expected));

        HelixLiveBytesCache cache;
        memset(&cache, 0xA5, sizeof(cache));
        HelixLiveBytesCache_Init(&cache);
        assert(cache.dirtyMask == 0ULL);

        for (uint32_t step = 0U; step < 512U; step++) {
            uint32_t rIdx = (step * 37U + (step >> 3)) % kMockRegs;
            size_t sz = ((size_t)((step % 23U) + 1U)) * 16U;
            HelixLiveBytesCache_Add(mockHeap, &cache, rIdx, sz);
            expected[rIdx] += sz;
        }
        // Zero-byte no-op & NULL-cache direct atomic fallback.
        HelixLiveBytesCache_Add(mockHeap, &cache, 7U, 0U);
        HelixLiveBytesCache_Add(mockHeap, NULL, 13U, 128U);
        expected[13U] += 128U;
#if UINTPTR_MAX == UINT64_MAX
        // Exercise 32-bit slot accumulator overflow flush (`cur + sz < cur`)
        // and `> UINT32_MAX` oversized direct flush on 64-bit targets.
        HelixLiveBytesCache_Add(mockHeap, &cache, 19U, 0x90000000ULL);
        HelixLiveBytesCache_Add(mockHeap, &cache, 19U, 0x90000000ULL);
        expected[19U] += 0x120000000ULL;
        HelixLiveBytesCache_Add(mockHeap, &cache, 29U, 0x100000010ULL);
        expected[29U] += 0x100000010ULL;
#endif
        HelixLiveBytesCache_Flush(mockHeap, &cache);
        assert(cache.dirtyMask == 0ULL);
        for (uint32_t i = 0U; i < kMockRegs; i++) {
            assert(atomic_load_explicit(&mockRegs[i].liveBytes,
                                        memory_order_relaxed) == expected[i]);
        }
        free(mockHeap);
        free(mockRegs);
    }

    // 2. 256-radix LSD + SIMD byte-skipping `HelixGrouping_ConstructGroups`
    //    (`N = 136 > 64`) 100% element-by-element total-order equivalence with
    //    `qsort(..., test84CompareRefRegions)` across score-collision pairs
    //    `(live=17, tier=0)` vs `(live=16, tier=1)` and `live < 16` zero-shift
    //    tiers.
    {
        enum { kTotalRegs = 136, kEligibleOld = 130 };
        const size_t regSize = (size_t)256U << 10;
        size_t regBytes =
            ((size_t)kTotalRegs * sizeof(HelixRegion) + 63U) & ~(size_t)63U;
        HelixRegion *regs = (HelixRegion *)aligned_alloc(64U, regBytes);
        assert(regs != NULL);
        memset(regs, 0, regBytes);

        HelixFreqSketch sketch;
        HelixFreqSketch_Init(&sketch, 4096U);

        Test84RefRegion refList[kEligibleOld];
        for (uint32_t i = 0U; i < kTotalRegs; i++) {
            regs[i].id = i;
            regs[i].humongousSpan = 1U;
            atomic_init(&regs[i].groupId, (int8_t)-1);
            atomic_init(&regs[i].regionFlags, HELIX_REGION_FLAG_NONE);
            atomic_init(&regs[i].permanentPinCount, 0U);
            atomic_init(&regs[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
            uintptr_t base = (uintptr_t)0x10000000ULL + (uintptr_t)i * regSize;
            atomic_init(&regs[i].tams, base);
            atomic_init(&regs[i].top, base);

            if (i >= kEligibleOld) {
                atomic_init(&regs[i].state, (int)HELIX_REGION_FREE);
                atomic_init(&regs[i].liveBytes, 0U);
                continue;
            }

            atomic_init(&regs[i].state, (int)HELIX_REGION_OLD);
            // Keep total sketch increments strictly below `MAX_SAMPLE_SIZE`
            // (768) by assigning hot tiers to every 3rd region + explicit
            // boundary IDs, then snapshot frozen `Frequency` after all
            // increments complete.
            uint32_t targetTier = ((i % 3U) == 0U) ? (((i / 3U) & 3U)) : 0U;
            size_t live = 16U + (size_t)(((i * 97U + 31U) % 180U) * 1024U);

            // Inject exact score-collision & sub-16B boundary cases:
            if (i == 5U) {
                live = 17U;
                targetTier = 0U; // score = 17, live = 17
            } else if (i == 10U) {
                live = 16U;
                targetTier = 1U; // score = 17, live = 16 (< id 5 despite id>5!)
            } else if (i == 15U) {
                live = 16U;
                targetTier = 1U; // score = 17, live = 16
            } else if (i == 20U) {
                live = 17U;
                targetTier = 0U; // score = 17, live = 17
            } else if (i >= 25U && i <= 32U) {
                // `live < 16` => `live >> 4 == 0`: score == live regardless of
                // tier, so ties MUST break purely by ascending `id`, never by
                // inverted tier!
                live = (i <= 28U) ? 15U : 7U;
                targetTier = 3U - ((i - 25U) & 3U);
            }

            uint32_t targetIncrements = targetTier * 4U;
            for (uint32_t inc = 0U; inc < targetIncrements; inc++) {
                HelixFreqSketch_Increment(&sketch, i);
            }
            atomic_init(&regs[i].liveBytes, live);
            refList[i].id = i;
            refList[i].hotFreq = 0U;
            refList[i].liveBytes = live;
        }
        assert(HelixFreqSketch_HalveCount(&sketch) == 0ULL);
        for (uint32_t i = 0U; i < kEligibleOld; i++) {
            refList[i].hotFreq = (uint8_t)HelixFreqSketch_Frequency(&sketch, i);
        }
        assert((refList[5].hotFreq >> 2) == 0U);
        assert((refList[10].hotFreq >> 2) == 1U);

        qsort(refList, kEligibleOld, sizeof(refList[0]),
              test84CompareRefRegions);

        HelixGroupingInput gIn = {
            .regions = regs,
            .regionCount = kTotalRegs,
            .regionSize = regSize,
            .freeRegionCount = 128U, // Enough budget to select all 130 regions
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.0,
            .liveThreshold = 0.95,
            .youngRatio = 0.0,
            .maxGroups = HELIX_MAX_GROUPS,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
            .hotMutationSketch = &sketch,
        };
        HelixGroupPlan plan;
        HelixGroupPlan_Init(&plan);
        HelixGrouping_ConstructGroups(&gIn, &plan);
        assert(plan.totalSelectedRegions == kEligibleOld);

        uint32_t flatIdx = 0U;
        uint32_t posId5 = UINT32_MAX;
        uint32_t posId10 = UINT32_MAX;
        for (uint32_t g = 0U; g < plan.groupCount; g++) {
            const HelixGroup *grp = &plan.groups[g];
            for (uint32_t k = 0U; k < grp->count; k++) {
                uint32_t gotId = grp->regionIds[k];
                assert(flatIdx < kEligibleOld);
                assert(gotId == refList[flatIdx].id);
                if (gotId == 5U)
                    posId5 = flatIdx;
                if (gotId == 10U)
                    posId10 = flatIdx;
                flatIdx++;
            }
        }
        assert(flatIdx == kEligibleOld);
        assert(posId10 < posId5);

        HelixGroupPlan_Destroy(&plan);
        free(regs);
    }

    // 3. End-to-end parallel lock-free STW `HELIX_TASK_STW_PRUNE_SPECIALS`
    //    (640 entries >= 512) + 8-wide SIMD `weakSlotRegions` (29 slots) across
    //    Young GC and Old Mark/Evac under HelixVerify.
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);
    const size_t rootArrSize = Helix_AlignUp(
        sizeof(ArrayHeader) + 9U * sizeof(HelixRef_t), HELIX_ALLOC_ALIGNMENT);
    ArrayHeader *t84RootArr = (ArrayHeader *)HelixHeap_AllocImmortal(
        &helixHeap, objArrayRtti, rootArrSize);
    assert(t84RootArr != NULL);
    t84RootArr->length = 9;
    t84RootArr->stride = (int32_t)sizeof(HelixRef_t);

    static _Atomic(uintptr_t) t84RootContainerSlot;
    atomic_store_explicit(&t84RootContainerSlot, (uintptr_t)t84RootArr,
                          memory_order_release);
    scalanative_GC_add_roots(&t84RootContainerSlot, &t84RootContainerSlot + 1);

    void **t84WeakSlots = (void **)calloc(29U, sizeof(void *));
    assert(t84WeakSlots != NULL);
    assert(scalanative_GC_weak_slots_register(t84WeakSlots, 29U));

    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_relaxed);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);

    // Promote the 160 interior-pointer target nodes into Old first so raw-ptr
    // scanning never cycle-pins the fresh Young region holding dead WeakSlots.
    // Note: if a residual coordinator register happens to cycle-pin the age-1
    // Survivor region on the 2nd Young GC, Helix promotes it in-place to OLD
    // and returns false (`csetCount == 0`, `youngRegionCount == 0`), which
    // satisfies the exact same promotion postcondition.
    test84AllocTargetsAndPromote(t84RootArr);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);
    test84AllocateBatch2SpecialsAndWeakSlots(t84RootArr, t84WeakSlots, false);
    helixStoreRef(&test84RootElems(t84RootArr)[7], NULL);
    scrubStackFrame();

    // Young GC #1: evacuates 160 live holders + 6 live weak-slot targets,
    // prunes 480 dead holders in parallel via HELIX_TASK_STW_PRUNE_SPECIALS,
    // and clears all 11 dead Young weak-slot targets via 8-wide SIMD.
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test84VerifyWeakSlots(t84WeakSlots);

    // Promote a fresh set of 29 weak-slot targets + 160 holders to Old, drop
    // roots to the 11 dead Old weak-slot targets, add 420 ephemeral specials
    // (>= 580 total >= 512), and run a full Old Mark + Group Evac cycle to
    // exercise Final-Mark STW parallel `HELIX_TASK_STW_PRUNE_SPECIALS` and
    // Old 8-wide SIMD `helix_processOldWeakSlotsAndSpecialsSTW`.
    test84AllocTargetsAndPromote(t84RootArr);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);
    test84AllocateBatch2SpecialsAndWeakSlots(t84RootArr, t84WeakSlots, true);
    helixStoreRef(&test84RootElems(t84RootArr)[7], NULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);
    helixStoreRef(&test84RootElems(t84RootArr)[8], NULL);
    test84AllocEphemeralSpecials(420U);
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));

    test84VerifyWeakSlots(t84WeakSlots);
    test84VerifyLiveHolders(t84RootArr);

    for (size_t i = 0U; i < 9U; i++) {
        helixStoreRef(&test84RootElems(t84RootArr)[i], NULL);
    }
    memset(t84WeakSlots, 0, 29U * sizeof(void *));
    scalanative_GC_weak_slots_unregister(t84WeakSlots);
    free(t84WeakSlots);
    atomic_store_explicit(&t84RootContainerSlot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t84RootContainerSlot,
                                &t84RootContainerSlot + 1);
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectOld(&helixHeap, true);
    atomic_store_explicit(&helixHeap.verifyEnabled, prevVerify,
                          memory_order_release);

    printf("  [Test 84] PASS (HelixLiveBytesCache 160-region collisions, "
           "130-region 256-radix LSD == qsort, parallel STW 640-special prune "
           "& 29-slot Young+Old SIMD WeakSlots OK)\n");
}

// =============================================================================
// [Test 85] 16-64 Core Scalability: Lock-Free Hot Free-Region Magazine,
//           Live Verify / Contiguous & Decay Drains, Parallel Final-Mark STW
//           Region Scan, and Batched Old Defer-Free
// =============================================================================
#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
typedef struct Test85AllocWorkerCtx {
    atomic_bool *startGate;
    atomic_uint_fast32_t *readyCount;
    uint32_t iters;
} Test85AllocWorkerCtx;

static void *test85AllocWorkerFn(void *arg) {
    Test85AllocWorkerCtx *ctx = (Test85AllocWorkerCtx *)arg;
    atomic_fetch_add_explicit(ctx->readyCount, 1U, memory_order_release);
    while (!atomic_load_explicit(ctx->startGate, memory_order_acquire)) {
        // Poll: a pending collection blocks the threads still registering, and
        // the gate opens only once all of them are ready.
        scalanative_GC_yield();
        Helix_CpuPause();
    }
    for (uint32_t i = 0U; i < ctx->iters; i++) {
        // 8 KiB byte arrays rapidly roll TLABs across multiple stripes to hit
        // `helixTryAllocRegionFromHotMag` & `stripeRefillMask` concurrently.
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 8192U, 1U);
        assert(arr != NULL);
        ((uint8_t *)(arr + 1))[0] = (uint8_t)(i & 0xFFU);
        if ((i & 31U) == 0U) {
            scalanative_GC_yield();
        }
    }
    return NULL;
}
#endif

static NOINLINE void test85DirtyRegionsForHotMag(uint32_t count) {
    for (uint32_t i = 0U; i < count; i++) {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 65536U, 1U);
        assert(arr != NULL);
        ((uint8_t *)(arr + 1))[0] = (uint8_t)(i & 0xFFU);
    }
}

static NOINLINE void test85BuildMixedOldWorkload(ArrayHeader *rootArr) {
    HelixAtomicRef_t *roots = (HelixAtomicRef_t *)(rootArr + 1);
    // Slot 0: live regular Old node
    TestNode *liveNode = allocNode(85001ULL);
    assert(liveNode != NULL);
    helixStoreRef(&roots[0], liveNode);
    // Slot 1: live pinned Old BlobArray
    ArrayHeader *liveBlob =
        (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 2048U, 1U);
    assert(liveBlob != NULL);
    ((uint8_t *)(liveBlob + 1))[0] = 0x5AU;
    helixStoreRef(&roots[1], liveBlob);
    // Slot 2: live OLD_LEAF byte[]
    ArrayHeader *liveLeaf =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(liveLeaf != NULL);
    ((uint8_t *)(liveLeaf + 1))[0] = 0xA5U;
    helixStoreRef(&roots[2], liveLeaf);
    // Slot 3: temporary Old batch (later promoted & dropped to create empty Old
    // regions reclaimed by `HelixHeap_DeferFreeOldBatchSTW`)
    ArrayHeader *deadOldHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 128U, sizeof(HelixRef_t));
    assert(deadOldHolder != NULL);
    helixStoreRef(&roots[3], deadOldHolder);
    HelixAtomicRef_t *deadSlots = (HelixAtomicRef_t *)(deadOldHolder + 1);
    for (uint32_t i = 0U; i < 128U; i++) {
        ArrayHeader *b = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 12288U, 1U);
        assert(b != NULL);
        ((uint8_t *)(b + 1))[0] = (uint8_t)(i & 0xFFU);
        helixStoreRef(&deadSlots[i], b);
    }
    // Dead 4x Medium Super-Region (`3 * regionSize / 4`, direct Old allocation)
    // and dead 2-region Humongous span (dropped immediately before Old GC).
    size_t medBytes = (helixHeap.regionSize * 3U) / 4U;
    ArrayHeader *deadMed =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, medBytes, 1U);
    assert(deadMed != NULL);
    ((uint8_t *)(deadMed + 1))[0] = 0x33U;
    size_t humBytes = helixHeap.regionSize * 2U - 4096U;
    ArrayHeader *deadHum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humBytes, 1U);
    assert(deadHum != NULL);
    ((uint8_t *)(deadHum + 1))[0] = 0x77U;
}

void test_hot_free_magazine_parallel_final_mark_and_old_batch_reclaim(void) {
    printf("[Test 85] 16-64 core lock-free hotFreeMag, parallel Final-Mark STW "
           "regions & batched Old defer-free...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);

    // Start from a clean Full STW, then grow >= 80 committed regions and dirty
    // a working set via Young GC (which does not tail-shrink clean pages back
    // to 8 MiB) so `committed >= 64` and `freeHotBitmap` is rich with DIRTY
    // regions before launching the concurrent `hotFreeMag` burst.
    scrubStackFrame();
    assert(HelixCollector_CollectFullSTW(&helixHeap, true, false));
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    if (comm < 80U && helixHeap.maxRegions >= 80U) {
        assert(HelixHeap_TryGrow(&helixHeap, 80U - comm));
    }
    test85DirtyRegionsForHotMag(200U);
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixHeap_HasContiguousFreeRunEx(&helixHeap, 4U, true);
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);

    // Part 1: Concurrent multi-thread allocation burst exercising
    // `helixHotFreeMagRefillLocked`, lock-free `helixTryAllocRegionFromHotMag`,
    // and per-stripe `stripeRefillMask` anti-orphan reuse.
    uint64_t hitsBefore = atomic_load_explicit(&helixHeap.hotFreeMag.popHits,
                                               memory_order_acquire);
    uint64_t refillsBefore = atomic_load_explicit(
        &helixHeap.hotFreeMag.refillBatches, memory_order_acquire);

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
    {
        enum { T85_THREADS = 4U };
        pthread_t threads[T85_THREADS];
        atomic_bool startGate = false;
        atomic_uint_fast32_t readyCount = 0U;
        Test85AllocWorkerCtx ctx = {&startGate, &readyCount, 400U};
        for (uint32_t t = 0U; t < T85_THREADS; t++) {
            int rc = scalanative_GC_pthread_create(&threads[t], NULL,
                                                   test85AllocWorkerFn, &ctx);
            assert(rc == 0);
            (void)rc;
        }
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        while (atomic_load_explicit(&readyCount, memory_order_acquire) <
               T85_THREADS) {
            Helix_MicroYield();
        }
        atomic_store_explicit(&startGate, true, memory_order_release);
        for (uint32_t t = 0U; t < T85_THREADS; t++) {
            int jrc = pthread_join(threads[t], NULL);
            assert(jrc == 0);
            (void)jrc;
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    }
#else
    test85DirtyRegionsForHotMag(64U);
#endif

    uint64_t hitsAfter = atomic_load_explicit(&helixHeap.hotFreeMag.popHits,
                                              memory_order_acquire);
    uint64_t refillsAfter = atomic_load_explicit(
        &helixHeap.hotFreeMag.refillBatches, memory_order_acquire);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
    if (HelixVerify_IsNocache(&helixHeap)) {
        assert(refillsAfter == refillsBefore);
        assert(hitsAfter == hitsBefore);
    } else if (HelixHeap_CommittedRegions(&helixHeap) >= 64U &&
               atomic_load_explicit(&helixHeap.quarantineCap,
                                    memory_order_acquire) == 0U) {
        assert(refillsAfter > refillsBefore);
        assert(hitsAfter > hitsBefore);
    }
#else
    (void)hitsBefore;
    (void)hitsAfter;
    (void)refillsBefore;
    (void)refillsAfter;
#endif

    // Verify live STW invariant check accepts non-empty `hotFreeMag` cleanly,
    // then confirm contiguous search and aggressive decay drain it to 0.
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixHeap_HasContiguousFreeRunEx(&helixHeap, 4U, true);
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);

    // Re-populate `hotFreeMag` via single-region dirty allocation and verify
    // `HelixHeap_DecayFreeRegionsMode(aggressive=true)` drains it cleanly.
    test85DirtyRegionsForHotMag(32U);
    scrubStackFrame();
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);

    // Part 2: Real Old GC exercising `helix_workerStwFinalMarkRegions`,
    // `HelixHeap_DeferFreeOldBatchSTW`, Fast-Gear Phase 2 hot-card sampling,
    // and O(1) `activeCopyBloom` across regular Old, 4x Medium, Humongous,
    // pinned BlobArray, and `OLD_LEAF` regions.
    static _Atomic(uintptr_t) t85RootSlot = 0U;
    scalanative_GC_add_roots(&t85RootSlot, &t85RootSlot + 1);
    ArrayHeader *rootArr = (ArrayHeader *)HelixHeap_AllocImmortal(
        &helixHeap, objArrayRtti,
        Helix_AlignUp(sizeof(ArrayHeader) + 4U * sizeof(HelixRef_t),
                      HELIX_ALLOC_ALIGNMENT));
    assert(rootArr != NULL);
    rootArr->length = 4;
    rootArr->stride = (int32_t)sizeof(HelixRef_t);
    atomic_store_explicit(&t85RootSlot, (uintptr_t)rootArr,
                          memory_order_release);

    test85BuildMixedOldWorkload(rootArr);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);

    // Drop the dead Old holder (while keeping live regular Old, pinned Blob,
    // and OLD_LEAF byte[] anchored in `rootArr`).
    HelixAtomicRef_t *roots = (HelixAtomicRef_t *)(rootArr + 1);
    helixStoreRef(&roots[3], NULL);
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));

    // Verify all 3 live roots survived intact.
    TestNode *checkNode = (TestNode *)helixLoadRef(&roots[0]);
    verifyNode(checkNode, 85001ULL);
    ArrayHeader *checkBlob = (ArrayHeader *)helixLoadRef(&roots[1]);
    assert(checkBlob != NULL && ((uint8_t *)(checkBlob + 1))[0] == 0x5AU);
    ArrayHeader *checkLeaf = (ArrayHeader *)helixLoadRef(&roots[2]);
    assert(checkLeaf != NULL && ((uint8_t *)(checkLeaf + 1))[0] == 0xA5U);

    // Part 3: Directly exercise multi-worker
    // `HELIX_TASK_STW_FINAL_MARK_REGIONS` dispatch under STW and verify exact
    // parity with a sequential scan.
    HelixSynchronizer_AcquireBlocking(true);
    uint32_t stwComm = HelixHeap_CommittedRegions(&helixHeap);
    HelixStwFinalMarkRegionsState fmState;
    fmState.committed = stwComm;
    atomic_init(&fmState.cursor, 0U);
    atomic_init(&fmState.reclaimCount, 0U);
    atomic_init(&fmState.emptyReclaimed, 0U);
    atomic_init(&fmState.leafHitRegions, 0U);
    atomic_init(&fmState.pinnedRegions, 0U);
    atomic_store_explicit(&helixHeap.stwRescueState, (void *)&fmState,
                          memory_order_release);
    HelixHeap_RunStwParallelTask(&helixHeap, HELIX_TASK_STW_FINAL_MARK_REGIONS,
                                 stwComm < 256U ? 256U : stwComm, true);
    atomic_store_explicit(&helixHeap.stwRescueState, NULL,
                          memory_order_release);
    uint64_t fmWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_FINAL_MARK_REGIONS]
             .lastWorkTotal,
        memory_order_acquire);
    assert(fmWork >= (uint64_t)stwComm);
    // Every returned reclaim ID must be `< stwComm` and strictly unique.
    uint32_t recCnt =
        atomic_load_explicit(&fmState.reclaimCount, memory_order_acquire);
    for (uint32_t a = 0U; a < recCnt; a++) {
        assert(helixHeap.oldReclaimIds[a] < stwComm);
        for (uint32_t b = a + 1U; b < recCnt; b++) {
            assert(helixHeap.oldReclaimIds[a] != helixHeap.oldReclaimIds[b]);
        }
    }
    HelixSynchronizer_Release(true);

    // Cleanup.
    for (size_t i = 0U; i < 4U; i++) {
        helixStoreRef(&roots[i], NULL);
    }
    atomic_store_explicit(&t85RootSlot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t85RootSlot, &t85RootSlot + 1);
    scrubStackFrame();
    assert(HelixCollector_CollectFullSTW(&helixHeap, true, false));
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);
    atomic_store_explicit(&helixHeap.verifyEnabled, prevVerify,
                          memory_order_release);

    printf("  [Test 85] PASS (hotFreeMag lock-free pops=%llu refills=%llu, "
           "parallel STW Final-Mark regions work=%llu & batched Old "
           "defer-free OK)\n",
           (unsigned long long)(hitsAfter - hitsBefore),
           (unsigned long long)(refillsAfter - refillsBefore),
           (unsigned long long)fmWork);
}

// =============================================================================
// Test 86: Async-Signal-Safe Bare-IP Crash Stack Walker & SIGSEGV Subprocess
// =============================================================================
#if !defined(_WIN32) && defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS) &&        \
    !defined(__SANITIZE_ADDRESS__) && !defined(__SANITIZE_THREAD__)
#if defined(__has_feature)
#if !__has_feature(address_sanitizer) && !__has_feature(thread_sanitizer)
#define HELIX_T86_RUN_SIGSEGV_SUBPROCESS 1
#endif
#else
#define HELIX_T86_RUN_SIGSEGV_SUBPROCESS 1
#endif
#endif

#ifdef HELIX_T86_RUN_SIGSEGV_SUBPROCESS
static NOINLINE void t86_crashLeaf(volatile int *badPtr) { *badPtr = 42; }
static NOINLINE void t86_crashCaller(volatile int *badPtr) {
    t86_crashLeaf(badPtr);
    __asm__ volatile("" ::: "memory");
}
#endif

void test_async_signal_safe_crash_stack_walker(void) {
    printf("[Test 86] Async-signal-safe crash stack walker & fatal SIGSEGV "
           "raw-IP output...\n");
#ifndef _WIN32
    // 1. Valid synthetic 3-frame FP chain within [stackLow, stackHigh).
    uintptr_t fakeStack[16];
    memset(fakeStack, 0, sizeof(fakeStack));
    uintptr_t sLow = (uintptr_t)&fakeStack[0];
    uintptr_t sHigh = (uintptr_t)&fakeStack[16];
    // Frame 0 at fakeStack[2] -> nextFp = &fakeStack[6], ret = 0x1001
    fakeStack[2] = (uintptr_t)&fakeStack[6];
    fakeStack[3] = (uintptr_t)0x1001U;
    // Frame 1 at fakeStack[6] -> nextFp = &fakeStack[10], ret = 0x2002
    fakeStack[6] = (uintptr_t)&fakeStack[10];
    fakeStack[7] = (uintptr_t)0x2002U;
    // Frame 2 at fakeStack[10] -> nextFp = 0, ret = 0x3003
    fakeStack[10] = 0U;
    fakeStack[11] = (uintptr_t)0x3003U;

    uintptr_t ips[HELIX_CRASH_MAX_FRAMES];
    size_t n = HelixSynchronizer_WalkCrashFrames(
        (uintptr_t)0x0500U, (uintptr_t)&fakeStack[2], sLow, sHigh, ips,
        HELIX_CRASH_MAX_FRAMES);
    assert(n == 4U);
    assert(ips[0] == (uintptr_t)0x0500U);
    assert(ips[1] == (uintptr_t)0x1001U);
    assert(ips[2] == (uintptr_t)0x2002U);
    assert(ips[3] == (uintptr_t)0x3003U);

    // 2. Misaligned FP must stop immediately without dereferencing.
    n = HelixSynchronizer_WalkCrashFrames((uintptr_t)0x0500U,
                                          (uintptr_t)&fakeStack[2] | 1U, sLow,
                                          sHigh, ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == 1U && ips[0] == (uintptr_t)0x0500U);

    // 3. Out-of-bounds FP (< stackLow, > stackHigh - 2*word, or UINTPTR_MAX)
    //    must stop safely without reading memory.
    n = HelixSynchronizer_WalkCrashFrames((uintptr_t)0x0500U,
                                          (uintptr_t)&fakeStack[15], sLow,
                                          sHigh, ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == 1U && ips[0] == (uintptr_t)0x0500U);
    n = HelixSynchronizer_WalkCrashFrames(
        (uintptr_t)0x0500U, (uintptr_t)(sLow - sizeof(uintptr_t)), sLow, sHigh,
        ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == 1U && ips[0] == (uintptr_t)0x0500U);
    n = HelixSynchronizer_WalkCrashFrames(
        (uintptr_t)0x0500U, UINTPTR_MAX - sizeof(uintptr_t) + 1U,
        UINTPTR_MAX - 16U, UINTPTR_MAX, ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == 1U && ips[0] == (uintptr_t)0x0500U);

    // 4. Non-monotonic / cyclic FP (nextFp <= fp) must terminate immediately.
    fakeStack[6] = (uintptr_t)&fakeStack[2]; // cycle back to lower address
    n = HelixSynchronizer_WalkCrashFrames((uintptr_t)0x0500U,
                                          (uintptr_t)&fakeStack[2], sLow, sHigh,
                                          ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == 3U);
    assert(ips[1] == (uintptr_t)0x1001U && ips[2] == (uintptr_t)0x2002U);

    // 5. Zero return address stops walk cleanly (matches coroutine entry).
    fakeStack[6] = (uintptr_t)&fakeStack[10];
    fakeStack[7] = 0U;
    n = HelixSynchronizer_WalkCrashFrames((uintptr_t)0x0500U,
                                          (uintptr_t)&fakeStack[2], sLow, sHigh,
                                          ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == 2U && ips[1] == (uintptr_t)0x1001U);

    // 6. Deep 80-frame chain truncates cleanly at HELIX_CRASH_MAX_FRAMES (64).
    uintptr_t deepStack[160];
    for (size_t k = 0U; k < 80U; k++) {
        deepStack[k * 2U] =
            (k + 1U < 80U) ? (uintptr_t)&deepStack[(k + 1U) * 2U] : 0U;
        deepStack[k * 2U + 1U] = (uintptr_t)(0x10000U + k);
    }
    n = HelixSynchronizer_WalkCrashFrames(
        (uintptr_t)0x0900U, (uintptr_t)&deepStack[0], (uintptr_t)&deepStack[0],
        (uintptr_t)&deepStack[160], ips, HELIX_CRASH_MAX_FRAMES);
    assert(n == HELIX_CRASH_MAX_FRAMES);
    assert(ips[0] == (uintptr_t)0x0900U);
    assert(ips[1] == (uintptr_t)0x10000U);
    assert(ips[HELIX_CRASH_MAX_FRAMES - 1U] ==
           (uintptr_t)(0x10000U + (HELIX_CRASH_MAX_FRAMES - 2U)));

    // 7. Live fork()-isolated fatal SIGSEGV subprocess checks that
    //    helixSignalFatal prints both header (`image_base=0x`) and raw-IP
    //    `ScalaNative: crash stack (` lines to stderr without deadlocking.
    bool subprocessChecked = false;
#ifdef HELIX_T86_RUN_SIGSEGV_SUBPROCESS
    quiesceBgGcBegin();
    int pipeFds[2];
    assert(pipe(pipeFds) == 0);
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        close(pipeFds[0]);
        (void)dup2(pipeFds[1], STDERR_FILENO);
        close(pipeFds[1]);
        void *faultPage =
            mmap(NULL, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (faultPage == MAP_FAILED) {
            _exit(2);
        }
        t86_crashCaller((volatile int *)faultPage);
        _exit(0);
    }
    close(pipeFds[1]);
    char errBuf[4096];
    size_t errLen = 0U;
    while (errLen + 1U < sizeof(errBuf)) {
        ssize_t r =
            read(pipeFds[0], errBuf + errLen, sizeof(errBuf) - 1U - errLen);
        if (r <= 0) {
            break;
        }
        errLen += (size_t)r;
    }
    close(pipeFds[0]);
    errBuf[errLen] = '\0';
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV);
    assert(strstr(errBuf, "ScalaNative: fatal signal=11") != NULL);
    assert(strstr(errBuf, "image_base=0x") != NULL);
    assert(strstr(errBuf, "ScalaNative: crash stack (") != NULL);
    assert(strstr(errBuf, "  #0 0x") != NULL);
    subprocessChecked = true;
#endif
    printf("  [Test 86] PASS (WalkCrashFrames valid/misaligned/OOB/cycle/"
           "zero-ret/cap64 OK, live SIGSEGV subprocess=%s)\n",
           subprocessChecked ? "OK" : "skipped-sanitizer");
#else
    printf("  [Test 86] PASS (POSIX-only crash walker skipped on Win32)\n");
#endif
}

// =============================================================================
// Test 87: Scoped Transient Pinning (`pin_scoped`/`unpin_scoped`) & Movable
//          Bitmap-Segmented `StableRef[T]` (Zero Region Pinning + MT Stress)
// =============================================================================
typedef struct Test87MtCtx {
    atomic_bool stop;
    atomic_uint_fast64_t ops;
} Test87MtCtx;

static NOINLINE void *t87_allocNodeGraphInStableRef(uint64_t rootId,
                                                    uint64_t childId,
                                                    uintptr_t *outOrigAddr,
                                                    uint32_t *outOrigRegion) {
    TestNode *root = allocNode(rootId);
    TestNode *child = allocNode(childId);
    helixRawStoreField(&root->next, child);
    if (outOrigAddr != NULL) {
        *outOrigAddr = (uintptr_t)root ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    }
    if (outOrigRegion != NULL) {
        *outOrigRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)root);
    }
    void *h = scalanative_GC_stable_ref_create((void *)root);
    assert(h != NULL);
    return h;
}

static NOINLINE void *t87_allocAndTransientPin(uint64_t id,
                                               uint32_t *outRegion) {
    TestNode *n = allocNode(id);
    void *pinned = scalanative_GC_pin_scoped((void *)n);
    assert(pinned != NULL);
    if (outRegion != NULL) {
        *outRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinned);
    }
    return pinned;
}

static NOINLINE void t87_verifyStableRefGraph(void *handle, uint64_t rootId,
                                              uint64_t childId,
                                              uintptr_t *outCurAddr) {
    TestNode *root = (TestNode *)scalanative_GC_stable_ref_get(handle);
    assert(root != NULL);
    verifyNode(root, rootId);
    TestNode *child = (TestNode *)helixRawLoadField(&root->next);
    assert(child != NULL);
    verifyNode(child, childId);
    if (outCurAddr != NULL) {
        *outCurAddr = (uintptr_t)root ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    }
}

static ThreadRoutineReturnType WINAPI t87_mtWorker(void *arg) {
    Test87MtCtx *ctx = (Test87MtCtx *)arg;
    void *handles[16];
    uint64_t expectedIds[16];
    memset(handles, 0, sizeof(handles));
    memset(expectedIds, 0, sizeof(expectedIds));
    uint64_t seq = 1U;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
        uint64_t id = 870000ULL + seq;
        TestNode *n = allocNode(id);
        void *pinned = scalanative_GC_pin_scoped((void *)n);
        assert(pinned != NULL);
        verifyNode((const TestNode *)pinned, id);

        size_t slot = (size_t)(seq & 15U);
        if (handles[slot] != NULL) {
            TestNode *prev =
                (TestNode *)scalanative_GC_stable_ref_get(handles[slot]);
            assert(prev != NULL);
            verifyNode(prev, expectedIds[slot]);
            scalanative_GC_stable_ref_dispose(handles[slot]);
            handles[slot] = NULL;
            expectedIds[slot] = 0U;
        }
        handles[slot] = scalanative_GC_stable_ref_create(pinned);
        assert(handles[slot] != NULL);
        expectedIds[slot] = id;
        scalanative_GC_unpin_scoped(pinned);

        if ((seq & 63U) == 0U) {
            scalanative_GC_yield();
        }
        seq++;
        atomic_fetch_add_explicit(&ctx->ops, 1ULL, memory_order_relaxed);
    }
    for (size_t i = 0U; i < 16U; i++) {
        if (handles[i] != NULL) {
            TestNode *prev =
                (TestNode *)scalanative_GC_stable_ref_get(handles[i]);
            assert(prev != NULL);
            verifyNode(prev, expectedIds[i]);
            scalanative_GC_stable_ref_dispose(handles[i]);
        }
    }
    return (ThreadRoutineReturnType)0;
}

void test_scoped_pin_and_movable_stable_ref(void) {
    printf("[Test 87] Scoped transient pinning & movable StableRef[T]...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();
    bool prevVerify = atomic_exchange_explicit(&helixHeap.verifyEnabled, true,
                                               memory_order_acq_rel);
    bool prevCheckmark = atomic_exchange_explicit(&helixHeap.checkmarkEnabled,
                                                  true, memory_order_acq_rel);

    // 1. Null / off-heap edge cases for pin_scoped & StableRef.
    int stackLocal = 42;
    assert(scalanative_GC_pin_scoped(NULL) == NULL);
    scalanative_GC_unpin_scoped(NULL);
    assert(scalanative_GC_pin_scoped(&stackLocal) == (void *)&stackLocal);
    scalanative_GC_unpin_scoped(&stackLocal);
    assert(scalanative_GC_stable_ref_create(NULL) == NULL);
    assert(scalanative_GC_stable_ref_get(NULL) == NULL);
    scalanative_GC_stable_ref_dispose(NULL);

    // 2. Scoped transient pin holds object immovable across Young & Full GC
    //    without dirtying permanentPinCount, and restores movability upon
    //    unpin.
    uint32_t pinnedRIdx = 0U;
    void *pinnedPtr = t87_allocAndTransientPin(87001ULL, &pinnedRIdx);
    HelixRegion *pinnedR = &helixHeap.regions[pinnedRIdx];
    assert(atomic_load_explicit(&pinnedR->transientPinCount,
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&pinnedR->permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(HelixRegion_IsPinned(pinnedR));

    // Nested transient pin increments cleanly 1 -> 2 -> 1.
    void *pinnedPtr2 = scalanative_GC_pin_scoped(pinnedPtr);
    assert(pinnedPtr2 == pinnedPtr);
    assert(atomic_load_explicit(&pinnedR->transientPinCount,
                                memory_order_acquire) == 2U);
    scalanative_GC_unpin_scoped(pinnedPtr2);
    assert(atomic_load_explicit(&pinnedR->transientPinCount,
                                memory_order_acquire) == 1U);

    // Trigger Young GC and Full GC while transiently pinned: object stays at
    // exact same address and does NOT get permanently pinned.
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&pinnedR->transientPinCount,
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&pinnedR->permanentPinCount,
                                memory_order_acquire) == 0U);
    verifyNode((const TestNode *)pinnedPtr, 87001ULL);

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&pinnedR->transientPinCount,
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&pinnedR->permanentPinCount,
                                memory_order_acquire) == 0U);
    verifyNode((const TestNode *)pinnedPtr, 87001ULL);

    // Release transient pin: region pin count drops cleanly back to 0.
    scalanative_GC_unpin_scoped(pinnedPtr);
    assert(atomic_load_explicit(&pinnedR->transientPinCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&pinnedR->permanentPinCount,
                                memory_order_acquire) == 0U);
    pinnedPtr = NULL;
    pinnedPtr2 = NULL;

    // 3. Movable StableRef[T]: zero region pinning, survives & relocates
    //    across Young -> Survivor -> Old -> Old Evac -> Full GC compaction!
    //    Retire current TLAB and scrub stack before allocating so the new
    //    Young region has zero conservative stack pins!
    HelixCollector_CollectYoung(&helixHeap, true);
    uintptr_t origAddr = 0U;
    uint32_t origRIdx = 0U;
    void *hMovable =
        t87_allocNodeGraphInStableRef(87100ULL, 87101ULL, &origAddr, &origRIdx);
    scrubStackFrame();
    assert(atomic_load_explicit(&helixHeap.regions[origRIdx].permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.regions[origRIdx].transientPinCount,
                                memory_order_acquire) == 0U);

    // Young GC #1: StableRef root must evacuate `root` into Survivor/Old
    // WITHOUT pinning `origRIdx`!
    HelixCollector_CollectYoung(&helixHeap, true);
    uintptr_t afterY1 = 0U;
    t87_verifyStableRefGraph(hMovable, 87100ULL, 87101ULL, &afterY1);
    scrubStackFrame();
    assert(afterY1 != origAddr);

    // Additional Young GCs to promote into Old, followed by Old GC + Full STW!
    for (int c = 0; c < 4; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    uintptr_t afterOldPromo = 0U;
    t87_verifyStableRefGraph(hMovable, 87100ULL, 87101ULL, &afterOldPromo);
    scrubStackFrame();

    HelixCollector_CollectOld(&helixHeap, true);
    uintptr_t afterOldGc = 0U;
    t87_verifyStableRefGraph(hMovable, 87100ULL, 87101ULL, &afterOldGc);
    scrubStackFrame();

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    uintptr_t afterFullGc = 0U;
    t87_verifyStableRefGraph(hMovable, 87100ULL, 87101ULL, &afterFullGc);
    scrubStackFrame();

    // Dispose + double-dispose idempotency.
    scalanative_GC_stable_ref_dispose(hMovable);
    assert(scalanative_GC_stable_ref_get(hMovable) == NULL);
    scalanative_GC_stable_ref_dispose(hMovable);
    assert(scalanative_GC_stable_ref_get(hMovable) == NULL);

    // 4. Multi-block slab growth (> 128 handles -> >= 3 blocks) & slot reuse
    //    without unbounded block allocation.
    enum { T87_BATCH = 150 };
    void *batch[T87_BATCH];
    for (int i = 0; i < T87_BATCH; i++) {
        batch[i] = t87_allocNodeGraphInStableRef(
            87200ULL + (uint64_t)i, 87500ULL + (uint64_t)i, NULL, NULL);
    }
    scrubStackFrame();
    uint32_t blocksAfterGrow = atomic_load_explicit(
        &helixHeap.stableRefs.blockCount, memory_order_acquire);
    assert(blocksAfterGrow >= 3U);
    assert(atomic_load_explicit(&helixHeap.stableRefs.activeCount,
                                memory_order_acquire) == (size_t)T87_BATCH);

    HelixCollector_CollectYoung(&helixHeap, true);
    for (int i = 0; i < T87_BATCH; i++) {
        t87_verifyStableRefGraph(batch[i], 87200ULL + (uint64_t)i,
                                 87500ULL + (uint64_t)i, NULL);
    }
    scrubStackFrame();

    // Dispose odd handles and re-create 75 handles: must reuse existing blocks!
    for (int i = 1; i < T87_BATCH; i += 2) {
        scalanative_GC_stable_ref_dispose(batch[i]);
        batch[i] = NULL;
    }
    for (int i = 1; i < T87_BATCH; i += 2) {
        batch[i] = t87_allocNodeGraphInStableRef(
            87800ULL + (uint64_t)i, 87900ULL + (uint64_t)i, NULL, NULL);
    }
    scrubStackFrame();
    assert(atomic_load_explicit(&helixHeap.stableRefs.blockCount,
                                memory_order_acquire) == blocksAfterGrow);
    HelixCollector_CollectOld(&helixHeap, true);
    for (int i = 0; i < T87_BATCH; i++) {
        uint64_t expectedRoot = ((i & 1) == 0) ? (87200ULL + (uint64_t)i)
                                               : (87800ULL + (uint64_t)i);
        uint64_t expectedChild = ((i & 1) == 0) ? (87500ULL + (uint64_t)i)
                                                : (87900ULL + (uint64_t)i);
        t87_verifyStableRefGraph(batch[i], expectedRoot, expectedChild, NULL);
        scalanative_GC_stable_ref_dispose(batch[i]);
    }
    assert(atomic_load_explicit(&helixHeap.stableRefs.activeCount,
                                memory_order_acquire) == 0U);

    // 5. Concurrent multi-threaded pin_scoped + StableRef + GC stress.
    Test87MtCtx mtCtx;
    atomic_init(&mtCtx.stop, false);
    atomic_init(&mtCtx.ops, 0ULL);
    enum { T87_THREADS = 3 };
#ifdef _WIN32
    HANDLE threads[T87_THREADS];
    for (int i = 0; i < T87_THREADS; i++) {
        threads[i] =
            scalanative_GC_CreateThread(NULL, 0, t87_mtWorker, &mtCtx, 0, NULL);
        assert(threads[i] != NULL);
    }
#else
    pthread_t threads[T87_THREADS];
    for (int i = 0; i < T87_THREADS; i++) {
        assert(scalanative_GC_pthread_create(&threads[i], NULL, t87_mtWorker,
                                             &mtCtx) == 0);
    }
#endif
    // Ensure spawned workers have entered their loop before driving GCs so
    // CPU-saturated CI runners never finish all 6 GCs before thread startup.
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    while (atomic_load_explicit(&mtCtx.ops, memory_order_relaxed) < 3ULL) {
        Helix_MicroYield();
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    for (int gcIter = 0; gcIter < 6; gcIter++) {
        for (int a = 0; a < 200; a++) {
            (void)allocNode(880000ULL + (uint64_t)(gcIter * 200 + a));
        }
        HelixCollector_CollectYoung(&helixHeap, true);
        if ((gcIter & 1) == 1) {
            HelixCollector_CollectOld(&helixHeap, true);
        }
    }
    atomic_store_explicit(&mtCtx.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < T87_THREADS; i++) {
#ifdef _WIN32
        WaitForSingleObject(threads[i], INFINITE);
        CloseHandle(threads[i]);
#else
        pthread_join(threads[i], NULL);
#endif
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&helixHeap.stableRefs.activeCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&mtCtx.ops, memory_order_relaxed) > 0ULL);

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, prevCheckmark,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.verifyEnabled, prevVerify,
                          memory_order_release);

    const uintptr_t kMask = (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    printf("  [Test 87] PASS (transientPin Young/Full=OK, StableRef moved "
           "0x%llx->0x%llx->0x%llx->0x%llx, blocks=%u, mtOps=%llu)\n",
           (unsigned long long)(origAddr ^ kMask),
           (unsigned long long)(afterY1 ^ kMask),
           (unsigned long long)(afterOldGc ^ kMask),
           (unsigned long long)(afterFullGc ^ kMask), blocksAfterGrow,
           (unsigned long long)atomic_load_explicit(&mtCtx.ops,
                                                    memory_order_relaxed));
}

// =============================================================================
// Test 88: Striped Monotonic PublishedBatches, Allocation-Watermark Idle
//          Periodic GC Quiescence, Concurrent HelixTrace & GC Shutdown
// =============================================================================
static NOINLINE void t88_allocBurst(uint64_t baseId, int count) {
    for (int i = 0; i < count; i++) {
        TestNode *n = allocNode(baseId + (uint64_t)i);
        assert(n != NULL);
    }
}

void test_idle_periodic_monotonic_trace_and_shutdown(void) {
    printf("[Test 88] Monotonic PublishedBatches, idle periodic GC watermark, "
           "concurrent HelixTrace & scalanative_GC_shutdown...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    // 1. Striped `HelixWorkQueue_PublishedBatches`: strictly monotonic across
    //    `PushChunk`, `PushItem`, `PopChunk` (never regresses on pop), and
    //    resets cleanly on `ResetAfterFork`.
    {
        HelixWorkQueue wq;
        HelixWorkQueue_Init(&wq);
        assert(HelixWorkQueue_PublishedBatches(&wq) == 0ULL);

        for (uintptr_t i = 1U; i <= 5U; i++) {
            HelixWorkQueue_PushItem(&wq, (void *)i);
        }
        assert(HelixWorkQueue_PublishedBatches(&wq) == 5ULL);

        void *batch[8];
        for (size_t i = 0U; i < 8U; i++) {
            batch[i] = (void *)(uintptr_t)(100U + i);
        }
        HelixWorkQueue_PushItems(&wq, batch, 8U);
        assert(HelixWorkQueue_PublishedBatches(&wq) == 6ULL);

        size_t popped = 0U;
        HelixWorkChunk *c;
        while ((c = HelixWorkQueue_PopChunk(&wq)) != NULL) {
            popped += c->count;
            // Must never regress when consumers drain chunks!
            assert(HelixWorkQueue_PublishedBatches(&wq) == 6ULL);
            HelixWorkQueue_RecycleChunk(&wq, c);
        }
        assert(popped == 13U);
        assert(HelixWorkQueue_IsEmpty(&wq));
        assert(HelixWorkQueue_PublishedBatches(&wq) == 6ULL);

        HelixWorkQueue_TrimFreeLists(&wq);
        assert(HelixWorkQueue_PublishedBatches(&wq) == 6ULL);
        HelixWorkQueue_Destroy(&wq);
    }

    // 2. Live Old GC ragged SATB monotonic convergence (`satbQueue` zero-ABA
    //    `PublishedBatches` check).
    uint64_t monoBefore = atomic_load_explicit(
        &helixHeap.satbRaggedMonotonicConverged, memory_order_relaxed);
    t88_allocBurst(880000ULL, 64);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    uint64_t monoAfter = atomic_load_explicit(
        &helixHeap.satbRaggedMonotonicConverged, memory_order_relaxed);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(monoAfter > monoBefore);
#else
    (void)monoBefore;
    (void)monoAfter;
#endif

    // 3. Allocation-watermark idle periodic GC quiescence:
    //    - First tick after allocations cleans Young/Old and sets
    //      `periodicIdleClean == true`;
    //    - Subsequent ticks with zero allocation activity increment
    //      `periodicGcIdleSkipped` with 0 redundant Young/Old GCs;
    //    - Fresh allocation invalidates the fingerprint and triggers the next
    //      periodic collection automatically.
    uint64_t idleSkipsObserved = 0ULL;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 0ULL);
        while (atomic_load_explicit(&helixHeap.periodicGcRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestYoung,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestOld,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            thread_yield();
        }
        t88_allocBurst(881000ULL, 128);
        scrubStackFrame();
        atomic_store_explicit(&helixHeap.periodicGcIdleSkipped, 0ULL,
                              memory_order_release);
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 30000000ULL); // 30ms

        // Wait for initial periodic clean sweep to complete.
        uint64_t t0 = Time_current_nanos();
        while ((Time_current_nanos() - t0) < 5000000000ULL) {
            scalanative_GC_yield();
            if (atomic_load_explicit(&helixHeap.periodicIdleClean,
                                     memory_order_acquire) &&
                !atomic_load_explicit(&helixHeap.periodicGcRunning,
                                      memory_order_acquire)) {
                break;
            }
            thread_yield();
        }
        assert(atomic_load_explicit(&helixHeap.periodicIdleClean,
                                    memory_order_acquire));

        // Stay strictly idle (0 allocations) across >= 2 periodic intervals:
        // must skip redundant collections with flat Young/Old GC counts.
        uint64_t yClean =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t oClean =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        t0 = Time_current_nanos();
        while ((Time_current_nanos() - t0) < 5000000000ULL) {
            scalanative_GC_yield();
            idleSkipsObserved = atomic_load_explicit(
                &helixHeap.periodicGcIdleSkipped, memory_order_acquire);
            if (idleSkipsObserved >= 2ULL) {
                break;
            }
            thread_yield();
        }
        assert(idleSkipsObserved >= 2ULL);
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == yClean);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == oClean);

        // Fresh allocation must invalidate the watermark and wake periodic GC.
        t88_allocBurst(882000ULL, 128);
        scrubStackFrame();
        bool retriggered = false;
        t0 = Time_current_nanos();
        while ((Time_current_nanos() - t0) < 5000000000ULL) {
            scalanative_GC_yield();
            if (atomic_load_explicit(&helixHeap.youngGcCount,
                                     memory_order_acquire) > yClean ||
                atomic_load_explicit(&helixHeap.oldGcCount,
                                     memory_order_acquire) > oClean) {
                retriggered = true;
                break;
            }
            thread_yield();
        }
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 0ULL);
        assert(retriggered);
        while (atomic_load_explicit(&helixHeap.periodicGcRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestYoung,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestOld,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            thread_yield();
        }
    }
#endif

    // 4. Linux ftrace `trace_marker` concurrent, STW & counter HelixTrace
    // probes.
    size_t traceEvents = 0U;
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    {
        const char *tmpDir = getenv("TMPDIR");
        if (tmpDir == NULL || tmpDir[0] == '\0') {
            tmpDir = "/tmp";
        }
        char tracePath[512];
        snprintf(tracePath, sizeof(tracePath), "%s/helix_t88_ftrace_%ld.log",
                 tmpDir, (long)getpid());
        unlink(tracePath);
        assert(setenv("GC_HELIX_FTRACE_PATH", tracePath, 1) == 0);
        HelixTrace_Shutdown();
        HelixTrace_Init();
        assert(HelixTrace_IsEnabled());

        t88_allocBurst(883000ULL, 64);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);

        uint64_t sid = HelixTrace_NextId();
        HelixTrace_ConcBegin(HELIX_TRACE_CONC_ASSIST, sid);
        HelixTrace_ConcEnd(HELIX_TRACE_CONC_ASSIST, sid);
        HelixTrace_ConcBegin(HELIX_TRACE_CONC_WEAK_REF, sid + 1ULL);
        HelixTrace_ConcEnd(HELIX_TRACE_CONC_WEAK_REF, sid + 1ULL);

        HelixTrace_Shutdown();
        unsetenv("GC_HELIX_FTRACE_PATH");
        assert(!HelixTrace_IsEnabled());

        FILE *fp = fopen(tracePath, "rb");
        assert(fp != NULL);
        char traceBuf[65536];
        size_t nRead = fread(traceBuf, 1U, sizeof(traceBuf) - 1U, fp);
        fclose(fp);
        unlink(tracePath);
        traceBuf[nRead] = '\0';

        size_t bCount = 0U;
        size_t eCount = 0U;
        size_t cCount = 0U;
        for (size_t i = 0U; i < nRead; i++) {
            if (i == 0U || traceBuf[i - 1U] == '\n') {
                if (traceBuf[i] == 'B' && i + 1U < nRead &&
                    traceBuf[i + 1U] == '|') {
                    bCount++;
                } else if (traceBuf[i] == 'E' && i + 1U < nRead &&
                           traceBuf[i + 1U] == '|') {
                    eCount++;
                } else if (traceBuf[i] == 'C' && i + 1U < nRead &&
                           traceBuf[i + 1U] == '|') {
                    cCount++;
                }
            }
        }
        assert(bCount == eCount && bCount >= 4U);
        assert(cCount >= 9U);
        assert(strstr(traceBuf, "HelixSTW_TTSP") != NULL);
        assert(strstr(traceBuf, "HelixSTW_Work") != NULL);
        assert(strstr(traceBuf, "HelixConc_OldMark") != NULL);
        assert(strstr(traceBuf, "HelixConc_Assist") != NULL);
        assert(strstr(traceBuf, "HelixConc_WeakRef") != NULL);
        assert(strstr(traceBuf, "|HelixHeap_UsedKiB|") != NULL);
        assert(strstr(traceBuf, "|HelixHeap_CommittedKiB|") != NULL);
        assert(strstr(traceBuf, "|HelixMem_MetaKiB|") != NULL);
        traceEvents = bCount;
    }
#endif

    // 5. Idempotent heap shutdown (`HelixHeap_Shutdown` twice on an isolated
    //    heap under all configs, plus real `scalanative_GC_shutdown()` twice
    //    in a clean `fork()` child subprocess outside sanitizers).
    {
        HelixHeap *iso = helixTestAllocZeroedHeap();
        HelixHeap_Init(iso, 2U * 1024U * 1024U, 4U * 1024U * 1024U);
        assert(iso->initialized);
        HelixHeap_Shutdown(iso);
        assert(!iso->initialized);
        HelixHeap_Shutdown(iso);
        assert(!iso->initialized);
        free(iso);
    }

    bool forkShutdownOk = false;
#if !defined(_WIN32) && !defined(__SANITIZE_THREAD__) &&                       \
    !defined(__SANITIZE_ADDRESS__)
    {
        fflush(stdout);
        fflush(stderr);
        pid_t pid = fork();
        assert(pid >= 0);
        if (pid == 0) {
            HelixHeap_AfterForkChild(&helixHeap);
            t88_allocBurst(884000ULL, 32);
            HelixCollector_CollectYoung(&helixHeap, true);
            scalanative_GC_shutdown();
            scalanative_GC_shutdown();
            _exit(0);
        }
        int status = 0;
        pid_t wr = waitpid(pid, &status, 0);
        assert(wr == pid);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
        forkShutdownOk = true;
    }
#endif

    printf("  [Test 88] PASS (PublishedBatches=OK, satbMono=%llu, "
           "periodicIdleSkips=%llu, ftracePairs=%zu, shutdownFork=%s)\n",
           (unsigned long long)monoAfter, (unsigned long long)idleSkipsObserved,
           traceEvents, forkShutdownOk ? "OK" : "skipped-sanitizer");
}

NOINLINE void test_green_tea_live_fifo_overflow_pack_and_muzzy_priority(void) {
    printf("[Test 89] Green Tea Live FIFO Aging, Open-Tail Overflow Packing, "
           "Fused SpanDiff Count & 3-Tier MUZZY Rescue Priority...\n");

    // 1. Live HelixSpanLocal_Push + Pop WITHOUT premature Flush must preserve
    //    strict oldest-first FIFO across local [256] + SPMC [128] + overflow.
    {
        HelixSpanRingPool *ring = HelixSpanRingPool_Create();
        HelixSpanLocal owner;
        HelixSpanLocal_InitAttached(&owner, ring, HELIX_WORKER_ID_COORDINATOR);

        for (uint32_t s = 0U; s < 420U; s++) {
            HelixSpanLocal_Push(&owner, s);
        }
        uint32_t got = UINT32_MAX;
        for (uint32_t expected = 0U; expected < 420U; expected++) {
            assert(HelixSpanLocal_Pop(&owner, &got));
            if (got != expected) {
                fprintf(stderr,
                        "FAIL [Test 89.1]: expected oldest span %u, got %u\n",
                        expected, got);
                abort();
            }
        }
        assert(!HelixSpanLocal_Pop(&owner, &got));

        // Interleaved low-water aging: after delayed spill (64->16), popping 4
        // items and pushing fresh spans must still drain aged SPMC spills ahead
        // of brand-new local arrivals.
        for (uint32_t s = 1000U; s < 1064U; s++) {
            HelixSpanLocal_Push(&owner, s);
        }
        for (uint32_t k = 0U; k < 4U; k++) {
            assert(HelixSpanLocal_Pop(&owner, &got));
            assert(got == 1000U + k);
        }
        HelixSpanLocal_Push(&owner, 2000U);
        HelixSpanLocal_Push(&owner, 2001U);
        for (uint32_t expected = 1004U; expected < 1064U; expected++) {
            assert(HelixSpanLocal_Pop(&owner, &got));
            assert(got == expected);
        }
        assert(HelixSpanLocal_Pop(&owner, &got) && got == 2000U);
        assert(HelixSpanLocal_Pop(&owner, &got) && got == 2001U);
        assert(!HelixSpanLocal_Pop(&owner, &got));
        assert(HelixSpanRingPool_IsEmpty(ring));

        // 2. Open-tail in-place packing: 60 single-span PushOne calls must pack
        //    into 1 single 256-byte HelixSpanOverflowChunk (not 60 chunks).
        for (uint32_t s = 0U; s < HELIX_SPAN_OVERFLOW_CHUNK_SIZE; s++) {
            HelixSpanRingPool_PushOne(ring, 500U + s);
        }
        if (ring->overflowHead == NULL ||
            ring->overflowHead != ring->overflowTail ||
            ring->overflowHead->head != 0U ||
            HelixSpanOverflowChunk_Count(ring->overflowHead) !=
                HELIX_SPAN_OVERFLOW_CHUNK_SIZE) {
            fprintf(
                stderr,
                "FAIL [Test 89.2]: PushOne did not pack in-place "
                "(head=%p tail=%p chunkHead=%u chunkCount=%u)\n",
                (void *)ring->overflowHead, (void *)ring->overflowTail,
                ring->overflowHead ? (unsigned)ring->overflowHead->head : 0U,
                ring->overflowHead
                    ? (unsigned)HelixSpanOverflowChunk_Count(ring->overflowHead)
                    : 0U);
            abort();
        }
        HelixSpanRingPool_PushOne(ring, 500U + HELIX_SPAN_OVERFLOW_CHUNK_SIZE);
        assert(ring->overflowHead != ring->overflowTail);
        assert(ring->overflowTail->head == 0U);
        assert(HelixSpanOverflowChunk_Count(ring->overflowTail) == 1U);
        for (uint32_t expected = 500U;
             expected <= 500U + HELIX_SPAN_OVERFLOW_CHUNK_SIZE; expected++) {
            assert(HelixSpanLocal_Pop(&owner, &got));
            assert(got == expected);
        }
        assert(!HelixSpanLocal_Pop(&owner, &got));
        assert(HelixSpanRingPool_IsEmpty(ring));
        HelixSpanRingPool_Destroy(ring);
    }

    // 3. Three-tier DIRTY > MUZZY > CLEAN lowest-address allocation priority:
    //    when no DIRTY free region exists and rLow (CLEAN) < rHigh (MUZZY),
    //    HelixHeap_AllocRegion MUST rescue rHigh (MUZZY, zero page faults)
    //    strictly before rLow (CLEAN, unmapped PTEs).
    {
        scrubStackFrame();
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        (void)HelixCollector_CollectOld(&helixHeap, true);
        HelixHeap_DrainQueuedReclaim(&helixHeap, true);

        uint32_t rLowClean = UINT32_MAX;
        uint32_t rHighMuzzy = UINT32_MAX;
        uint8_t savedDecay[256];
        bool savedValid[256];
        memset(savedDecay, 0, sizeof(savedDecay));
        memset(savedValid, 0, sizeof(savedValid));

        mutex_lock(&helixHeap.regionLock);
        HelixHeap_DrainHotFreeMagLocked(&helixHeap);
        uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
        assert(comm <= 256U);
        for (uint32_t id = 0U; id < comm; id++) {
            HelixRegion *r = &helixHeap.regions[id];
            if (atomic_load_explicit(&r->state, memory_order_acquire) ==
                HELIX_REGION_FREE) {
                savedDecay[id] = r->decayState;
                savedValid[id] = true;
                if (rLowClean == UINT32_MAX) {
                    rLowClean = id;
                }
                rHighMuzzy = id;
                r->decayState = HELIX_REGION_DECAY_CLEAN;
                helixFreeBitmapAddLocked(&helixHeap, id);
            }
        }
        assert(rLowClean != UINT32_MAX && rHighMuzzy > rLowClean);
        helixHeap.regions[rHighMuzzy].decayState = HELIX_REGION_DECAY_MUZZY;
        helixFreeBitmapAddLocked(&helixHeap, rHighMuzzy);
        mutex_unlock(&helixHeap.regionLock);

        HelixRegion *picked1 =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        assert(picked1 != NULL);
        uint32_t picked1Id = picked1->id;
        HelixHeap_FreeRegion(&helixHeap, picked1Id);

        // Also check 2-region contiguous Humongous run priority when both a low
        // CLEAN pair and a high MUZZY pair exist.
        uint32_t lowPair = UINT32_MAX;
        uint32_t highPair = UINT32_MAX;
        mutex_lock(&helixHeap.regionLock);
        HelixHeap_DrainHotFreeMagLocked(&helixHeap);
        for (uint32_t id = 0U; id + 1U < comm; id += 2U) {
            if (atomic_load_explicit(&helixHeap.regions[id].state,
                                     memory_order_relaxed) ==
                    HELIX_REGION_FREE &&
                atomic_load_explicit(&helixHeap.regions[id + 1U].state,
                                     memory_order_relaxed) ==
                    HELIX_REGION_FREE) {
                if (lowPair == UINT32_MAX) {
                    lowPair = id;
                } else {
                    highPair = id;
                }
                helixHeap.regions[id].decayState = HELIX_REGION_DECAY_CLEAN;
                helixHeap.regions[id + 1U].decayState =
                    HELIX_REGION_DECAY_CLEAN;
                helixFreeBitmapAddLocked(&helixHeap, id);
                helixFreeBitmapAddLocked(&helixHeap, id + 1U);
            }
        }
        if (lowPair != UINT32_MAX && highPair != UINT32_MAX) {
            helixHeap.regions[highPair].decayState = HELIX_REGION_DECAY_MUZZY;
            helixHeap.regions[highPair + 1U].decayState =
                HELIX_REGION_DECAY_MUZZY;
            helixFreeBitmapAddLocked(&helixHeap, highPair);
            helixFreeBitmapAddLocked(&helixHeap, highPair + 1U);
        }
        mutex_unlock(&helixHeap.regionLock);

        uint32_t pickedPairId = UINT32_MAX;
        if (lowPair != UINT32_MAX && highPair != UINT32_MAX) {
            HelixRegion *hum =
                HelixHeap_AllocHumongousRegionsEx(&helixHeap, 2U, true);
            assert(hum != NULL);
            pickedPairId = hum->id;
            HelixHeap_FreeHumongous(&helixHeap, pickedPairId);
        }

        // Restore saved decay states cleanly under regionLock.
        mutex_lock(&helixHeap.regionLock);
        HelixHeap_DrainHotFreeMagLocked(&helixHeap);
        for (uint32_t id = 0U; id < comm; id++) {
            HelixRegion *r = &helixHeap.regions[id];
            if (savedValid[id] &&
                atomic_load_explicit(&r->state, memory_order_acquire) ==
                    HELIX_REGION_FREE) {
                r->decayState = savedDecay[id];
                helixFreeBitmapAddLocked(&helixHeap, id);
            }
        }
        mutex_unlock(&helixHeap.regionLock);

        if (picked1Id != rHighMuzzy) {
            fprintf(stderr,
                    "FAIL [Test 89.3]: expected MUZZY region %u over CLEAN %u, "
                    "got %u\n",
                    rHighMuzzy, rLowClean, picked1Id);
            abort();
        }
        if (lowPair != UINT32_MAX && highPair != UINT32_MAX &&
            pickedPairId != highPair) {
            fprintf(stderr,
                    "FAIL [Test 89.3b]: expected MUZZY 2-region run %u over "
                    "CLEAN %u, got %u\n",
                    highPair, lowPair, pickedPairId);
            abort();
        }
    }

    // 4. Single-pass HelixSimd_SpanDiffMarkAndCount exact bit-count & bitmap
    //    parity across 0, 1, 31 (sparse), 32 (dense threshold), 513, and 1024.
    {
        static const uint32_t kTargets[] = {0U, 1U, 31U, 32U, 513U, 1024U};
        for (size_t t = 0U; t < sizeof(kTargets) / sizeof(kTargets[0]); t++) {
            _Atomic(uint64_t) seen[16];
            uint64_t scannedA[16];
            uint64_t scannedB[16];
            uint64_t diffA[16];
            uint64_t diffB[16];
            uint64_t outScanA[16];
            uint64_t outScanB[16];
            for (size_t i = 0U; i < 16U; i++) {
                uint64_t pre = (i & 1U) ? 0x00FF00FF00FF00FFULL : 0ULL;
                atomic_init(&seen[i], pre);
                scannedA[i] = pre;
                scannedB[i] = pre;
            }
            uint32_t added = 0U;
            for (uint32_t bit = 0U; bit < 1024U && added < kTargets[t]; bit++) {
                size_t w = bit >> 6;
                uint64_t m = 1ULL << (bit & 63U);
                if ((scannedA[w] & m) == 0ULL) {
                    atomic_fetch_or_explicit(&seen[w], m, memory_order_relaxed);
                    added++;
                } else if (kTargets[t] == 1024U) {
                    scannedA[w] &= ~m;
                    scannedB[w] &= ~m;
                    atomic_fetch_or_explicit(&seen[w], m, memory_order_relaxed);
                    added++;
                }
            }
            assert(added == kTargets[t]);
            uint32_t cnt =
                HelixSimd_SpanDiffMarkAndCount(seen, scannedA, diffA, outScanA);
            bool anyB =
                HelixSimd_SpanDiffAndMark(seen, scannedB, diffB, outScanB);
            uint32_t popB = anyB ? HelixSimd_SpanPopcount16(diffB) : 0U;
            assert(cnt == added && cnt == popB);
            assert((cnt > 0U) == anyB);
            assert(memcmp(diffA, diffB, sizeof(diffA)) == 0);
            assert(memcmp(scannedA, scannedB, sizeof(scannedA)) == 0);
            assert(memcmp(outScanA, outScanB, sizeof(outScanA)) == 0);
        }
    }

    printf("  [Test 89] PASS (Green Tea live FIFO aging, 60-in-1 overflow "
           "packing, fused SpanDiffMarkAndCount & 1x/2x MUZZY > CLEAN rescue "
           "OK)\n");
}

// =============================================================================
// Test 90: Failed CAS in-heap `expectedPtr` card mark, post-Final-Mark pre-TAMS
//          dead corpse `allocBitmap` pruning (Old `BM_FULL` + partial 64-bit
//          tail word + cycle-pinned `ANCHORS_ONLY` Young), and parked special
//          (`SuspendedStacks`) stack-ephemeral `RAW_PTR` cycle-pinning.
// =============================================================================
static NOINLINE void test90IssueFailedWitnessCas(ArrayHeader *oldBlob,
                                                 TestNode *oldHolder) {
    uintptr_t *blobWords = (uintptr_t *)(oldBlob + 1);
    size_t blobCard0 =
        ((uintptr_t)&blobWords[0] - helixHeap.heapBase) >> HELIX_CARD_SHIFT;
    size_t blobCard1 =
        ((uintptr_t)&blobWords[1] - helixHeap.heapBase) >> HELIX_CARD_SHIFT;

    TestNode *yIntWitness = allocNode(840021ULL);
    TestNode *yRefWitness = allocNode(840022ULL);
    assert(atomic_load_explicit(&helixHeap
                                     .regions[HelixHeap_RegionIndex(
                                         &helixHeap, (uintptr_t)yIntWitness)]
                                     .state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    intptr_t offHeapIntSlot = (intptr_t)(uintptr_t)yIntWitness;
    HelixRef_t offHeapRefSlot = 0;
    HelixSlot_Store(&offHeapRefSlot, false, (uintptr_t)yRefWitness,
                    memory_order_release);

    blobWords[0] = 0U;
    blobWords[1] = 0U;
    HelixHeap_EnsureOldMetadata(&helixHeap);
    helixHeap.cardTable[blobCard0] = HELIX_CARD_CLEAN;
    helixHeap.cardTable[blobCard1] = HELIX_CARD_CLEAN;
    helixHeap.oldDeltaCards[blobCard0] = HELIX_CARD_CLEAN;
    helixHeap.oldDeltaCards[blobCard1] = HELIX_CARD_CLEAN;
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);

    bool okInt = scalanative_GC_helix_atomic_cas_intptr(
        &offHeapIntSlot, (intptr_t *)&blobWords[0], 0,
        (int)memory_order_seq_cst, (int)memory_order_acquire, false);
    assert(!okInt);
    (void)okInt;
    assert(blobWords[0] == (uintptr_t)yIntWitness);
    assert(helixHeap.cardTable[blobCard0] != HELIX_CARD_CLEAN);
    assert(helixHeap.oldDeltaCards[blobCard0] != HELIX_CARD_CLEAN);

    bool okRef = scalanative_GC_helix_atomic_cas_ref(
        &offHeapRefSlot, (void **)&blobWords[1], NULL,
        (int)memory_order_seq_cst, (int)memory_order_acquire, false);
    assert(!okRef);
    (void)okRef;
    assert(blobWords[1] == (uintptr_t)yRefWitness);
    assert(helixHeap.cardTable[blobCard1] != HELIX_CARD_CLEAN);
    assert(helixHeap.oldDeltaCards[blobCard1] != HELIX_CARD_CLEAN);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    helixHeap.cardTable[blobCard0] = HELIX_CARD_CLEAN;
    helixHeap.cardTable[blobCard1] = HELIX_CARD_CLEAN;
    helixHeap.oldDeltaCards[blobCard0] = HELIX_CARD_CLEAN;
    helixHeap.oldDeltaCards[blobCard1] = HELIX_CARD_CLEAN;
    blobWords[0] = 0U;
    blobWords[1] = 0U;

#ifndef SCALANATIVE_HELIX_COMPRESSED_REFS
    // 1b. Wide-pointer end-to-end card-table root proof: `expectedPtr` points
    //     directly to `&oldHolder->next` / `&oldHolder->aux` (card-scanned Old
    //     object with ZERO `specialObjects` registration) while its card starts
    //     `HELIX_CARD_CLEAN` and this sub-frame is popped + scrubbed before
    //     `CollectYoung` + `HelixVerify`.
    size_t holderCardNext =
        ((uintptr_t)&oldHolder->next - helixHeap.heapBase) >> HELIX_CARD_SHIFT;
    size_t holderCardAux =
        ((uintptr_t)&oldHolder->aux - helixHeap.heapBase) >> HELIX_CARD_SHIFT;
    oldHolder->next = 0U;
    oldHolder->aux = 0U;
    helixHeap.cardTable[holderCardNext] = HELIX_CARD_CLEAN;
    helixHeap.cardTable[holderCardAux] = HELIX_CARD_CLEAN;

    bool okWideInt = scalanative_GC_helix_atomic_cas_intptr(
        &offHeapIntSlot, (intptr_t *)&oldHolder->next, 0,
        (int)memory_order_seq_cst, (int)memory_order_acquire, false);
    bool okWideRef = scalanative_GC_helix_atomic_cas_ref(
        &offHeapRefSlot, (void **)&oldHolder->aux, NULL,
        (int)memory_order_seq_cst, (int)memory_order_acquire, false);
    assert(!okWideInt && !okWideRef);
    (void)okWideInt;
    (void)okWideRef;
    assert(helixHeap.cardTable[holderCardNext] != HELIX_CARD_CLEAN);
    assert(helixHeap.cardTable[holderCardAux] != HELIX_CARD_CLEAN);
#else
    (void)oldHolder;
#endif

    yIntWitness = NULL;
    yRefWitness = NULL;
    offHeapIntSlot = 0;
    HelixSlot_Store(&offHeapRefSlot, false, 0U, memory_order_release);
}

static NOINLINE void test90RunFailedCasSubtests(_Atomic(uintptr_t) *roots) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);

    // Allocate an Old `BlobArray` (in `activePinnedPool`, immediately
    // `HELIX_REGION_OLD`) and an Old `TestNode` promoted across 3 Young GCs.
    ArrayHeader *oldBlob = (ArrayHeader *)scalanative_GC_alloc_array(
        blobArrayRtti, 8U, sizeof(uintptr_t));
    assert(oldBlob != NULL);
    memset(oldBlob + 1, 0, 8U * sizeof(uintptr_t));
    TestNode *oldHolder = allocNode(840001ULL);
    atomic_store(&roots[0], (uintptr_t)oldBlob);
    atomic_store(&roots[1], (uintptr_t)oldHolder);

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(840010ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(self);
        bool yOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(yOk);
        (void)yOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);

    oldBlob = (ArrayHeader *)atomic_load(&roots[0]);
    oldHolder = (TestNode *)atomic_load(&roots[1]);
    assert(oldBlob != NULL && oldHolder != NULL);
    assert(
        atomic_load_explicit(
            &helixHeap
                 .regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldBlob)]
                 .state,
            memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap
                                     .regions[HelixHeap_RegionIndex(
                                         &helixHeap, (uintptr_t)oldHolder)]
                                     .state,
                                memory_order_acquire) == HELIX_REGION_OLD);

    test90IssueFailedWitnessCas(oldBlob, oldHolder);
    scrubStackFrame();
}

typedef struct Test90CorpseInfo {
    uintptr_t deadOldMasked;
    uintptr_t deadYoungMasked;
    uintptr_t deadTailMasked;
    uint32_t oldRIdx;
    uint32_t pinnedYoungRIdx;
    size_t gDeadOld;
    size_t gLiveOld;
    size_t gDeadYoung;
    size_t gLiveYoung;
    size_t gDeadTail;
    size_t gLiveTail;
} Test90CorpseInfo;

static NOINLINE void test90SetupPreTamsCorpses(_Atomic(uintptr_t) *roots,
                                               MockCapturedStack *pinCap,
                                               Test90CorpseInfo *out) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);

    // Allocate `liveOld` + `deadOld` in the same TLAB slice so they co-reside
    // in the same region (and within the same 512B / 64-granule bitmap word!),
    // then promote both to `HELIX_REGION_OLD`.
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *liveOld = allocNode(840101ULL);
    TestNode *deadOld = allocNode(840102ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOld) ==
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadOld));
    atomic_store(&roots[0], (uintptr_t)liveOld);
    atomic_store(&roots[1], (uintptr_t)deadOld);

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(840110ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(self);
        bool yOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(yOk);
        (void)yOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);

    liveOld = (TestNode *)atomic_load(&roots[0]);
    deadOld = (TestNode *)atomic_load(&roots[1]);
    uint32_t oldR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOld);
    assert(oldR == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadOld));
    assert(atomic_load_explicit(&helixHeap.regions[oldR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    // Newly in-place-tenured OLD regions stay `HELIX_BM_ANCHORS_ONLY` across
    // their linear-walk Young GC sweep; materialize `oldR` explicitly so this
    // test can inspect pre-Old-GC `allocBitmap` bits prior to Final-Mark
    // corpse pruning.
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldR);
    assert(atomic_load_explicit(&helixHeap.regions[oldR].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    // Permanently pin `liveOld` so Phase 4 leaves `oldR` in place (testing
    // surviving pre-TAMS Old region `allocBitmap &= liveBitmap` pruning!).
    scalanative_GC_helix_pin(liveOld);
    // Drop root to `deadOld` and mask its address so conservative stack scans
    // cannot keep `deadOld` alive.
    atomic_store(&roots[1], 0U);
    out->deadOldMasked = (uintptr_t)deadOld ^ UINTPTR_MAX;
    out->oldRIdx = oldR;
    out->gDeadOld = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)deadOld);
    out->gLiveOld = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveOld);
    assert((out->gLiveOld >> 6) == (out->gDeadOld >> 6));
    assert(HelixBitmap_Test(&helixHeap.allocBitmap, out->gDeadOld));
    assert(HelixBitmap_Test(&helixHeap.allocBitmap, out->gLiveOld));

    // Allocate `liveYoung` + `deadYoung` inside a fresh `HELIX_BM_ANCHORS_ONLY`
    // Young TLAB region and cycle-pin `liveYoung` via a rooted
    // `MockSuspendedStacks` in a separate region!
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    MockSuspendedStacks *pinVt =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(pinVt != NULL);
    memset(pinCap, 0, sizeof(*pinCap));
    pinVt->capturedStackBuf = (void *)pinCap;
    (void)scalanative_GC_trace_owned(pinVt, mockVThreadStackTracer,
                                     mockVThreadStackTracer);
    atomic_store(&roots[2], (uintptr_t)pinVt);

    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *liveYoung = allocNode(840201ULL);
    TestNode *deadYoung = allocNode(840202ULL);
    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveYoung);
    assert(yR == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadYoung));
    assert(yR != HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinVt));
    assert(atomic_load_explicit(&helixHeap.regions[yR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.regions[yR].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    HelixMutatorThread_RetireBuffers(self);
    pinCap->words[1] = (uintptr_t)liveYoung;
    out->deadYoungMasked = (uintptr_t)deadYoung ^ UINTPTR_MAX;
    out->pinnedYoungRIdx = yR;
    out->gDeadYoung = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)deadYoung);
    out->gLiveYoung = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveYoung);
    assert((out->gLiveYoung >> 6) == (out->gDeadYoung >> 6));

    // Also allocate `liveTailBlob` + `deadTailBlob` directly in a fresh
    // non-TLAB `activePinnedPool` Old region where `r->top` advances by exact
    // 8B-aligned object sizes (NOT rounded to 512B TLAB/PLAB boundaries), so
    // `(gTams & 63) != 0` non-vacuously exercises partial tail-word (`wTail`)
    // `allocBitmap` pruning!
    HelixActivePool_ResetSlots(&helixHeap.activePinnedPool);
    ArrayHeader *liveTailBlob = (ArrayHeader *)scalanative_GC_alloc_array(
        blobArrayRtti, 1U, sizeof(uintptr_t));
    ArrayHeader *deadTailBlob = (ArrayHeader *)scalanative_GC_alloc_array(
        blobArrayRtti, 1U, sizeof(uintptr_t));
    assert(liveTailBlob != NULL && deadTailBlob != NULL);
    memset(liveTailBlob + 1, 0, sizeof(uintptr_t));
    memset(deadTailBlob + 1, 0, sizeof(uintptr_t));
    uint32_t tailR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveTailBlob);
    assert(tailR == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadTailBlob));
    uintptr_t tailTop = atomic_load_explicit(&helixHeap.regions[tailR].top,
                                             memory_order_acquire);
    assert(((HelixHeap_GranuleIndex(&helixHeap, tailTop)) & 63U) != 0U);
    atomic_store(&roots[3], (uintptr_t)liveTailBlob);
    out->deadTailMasked = (uintptr_t)deadTailBlob ^ UINTPTR_MAX;
    out->gLiveTail =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveTailBlob);
    out->gDeadTail =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)deadTailBlob);
    assert((out->gLiveTail >> 6) == (out->gDeadTail >> 6));

    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

static NOINLINE uintptr_t test90SetupParkedVtRawPtr(
    _Atomic(uintptr_t) *vtRootSlot, MockCapturedStack *vtCap) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);

    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    MockSuspendedStacks *vtOwner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(vtOwner != NULL);
    memset(vtCap, 0, sizeof(*vtCap));
    vtOwner->capturedStackBuf = (void *)vtCap;
    (void)scalanative_GC_trace_owned(vtOwner, mockVThreadStackTracer,
                                     mockVThreadStackTracer);
    atomic_store(vtRootSlot, (uintptr_t)vtOwner);

    // Allocate target `byte[]` in its own unpinned Young region, and an
    // unescaped stack-ephemeral `BoxedPtr` via `alloc_raw_ptr_box` (NO
    // `register_raw_ptr_owner`, matching a local `Ptr` sitting on a parked
    // VirtualThread coroutine stack).
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *targetBytes =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(targetBytes != NULL);
    memset(targetBytes + 1, 0xA5, 4096U);

    TestRawPtrHolder *ephemeralBp =
        (TestRawPtrHolder *)scalanative_GC_helix_alloc_raw_ptr_box(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(ephemeralBp != NULL);
    uint32_t bpR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ephemeralBp);
    uint32_t targetR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)targetBytes);
    assert(HelixRegion_HasFlag(&helixHeap.regions[bpR],
                               HELIX_REGION_FLAG_RAW_PTR));
    assert(bpR != targetR);
    ephemeralBp->rawPtr = (void *)((uint8_t *)(targetBytes + 1) + 2048U);
    ephemeralBp->tag = 840301ULL;
    vtCap->words[2] = (uintptr_t)ephemeralBp;

    uintptr_t bpMasked = (uintptr_t)ephemeralBp ^ UINTPTR_MAX;
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
    return bpMasked;
}

static NOINLINE void test90AttachFreshYoungToOldVtRawPtr(uintptr_t bpMasked) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *freshTarget =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(freshTarget != NULL);
    memset(freshTarget + 1, 0x5A, 4096U);
    uint32_t freshR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)freshTarget);
    assert(atomic_load_explicit(&helixHeap.regions[freshR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    TestRawPtrHolder *oldBp = (TestRawPtrHolder *)(bpMasked ^ UINTPTR_MAX);
    uint32_t bpR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldBp);
    assert(atomic_load_explicit(&helixHeap.regions[bpR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(HelixRegion_HasFlag(&helixHeap.regions[bpR],
                               HELIX_REGION_FLAG_RAW_PTR));
    assert(oldBp->tag == 840301ULL);
    oldBp->rawPtr = (void *)((uint8_t *)(freshTarget + 1) + 1024U);
    // Allocate one additional unpinned Young region so `CollectYoung` has a
    // non-empty CSet (`csetCount >= 1`) while `freshTarget`'s region stays
    // cycle-pinned via the Old `RAW_PTR` `oldBp` on `vtCap`!
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(840399ULL);
    HelixMutatorThread_RetireBuffers(self);
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

typedef struct Test90CrossDomainFwdInfo {
    uintptr_t fromMasked;
    uintptr_t toMasked;
    uintptr_t origFromHeader;
    uint32_t fromRIdx;
    uint32_t targetRIdx;
} Test90CrossDomainFwdInfo;

static NOINLINE void
test90SetupCrossDomainForwardedRawPtr(_Atomic(uintptr_t) *roots,
                                      Test90CrossDomainFwdInfo *out) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);

    TestRawPtrHolder *bpFrom = (TestRawPtrHolder *)HelixHeap_AllocSmall(
        &helixHeap, rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(bpFrom != NULL);
    bpFrom->rawPtr = NULL;
    bpFrom->tag = 850401ULL;
    atomic_store(&roots[0], (uintptr_t)bpFrom);

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(850410ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(self);
        bool yOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(yOk);
        (void)yOk;
    }
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);

    TestRawPtrHolder *bpTo = (TestRawPtrHolder *)HelixHeap_AllocSmall(
        &helixHeap, rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(bpTo != NULL);
    bpTo->rawPtr = NULL;
    bpTo->tag = 850402ULL;
    atomic_store(&roots[1], (uintptr_t)bpTo);

    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(850420ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(self);
        bool yOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(yOk);
        (void)yOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);

    bpFrom = (TestRawPtrHolder *)atomic_load(&roots[0]);
    bpTo = (TestRawPtrHolder *)atomic_load(&roots[1]);
    assert(bpFrom != NULL && bpTo != NULL);
    uint32_t rFrom = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bpFrom);
    uint32_t rTo = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bpTo);
    assert(rFrom != rTo);
    assert(atomic_load_explicit(&helixHeap.regions[rFrom].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[rTo].state,
                                memory_order_acquire) == HELIX_REGION_OLD);

    // Register `bpFrom` in `specialObjects` and partition into
    // `specialOldPrefix`.
    bool regOk = HelixHeap_RegisterSpecialObject(&helixHeap, (Object *)bpFrom);
    assert(regOk);
    (void)regOk;
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(850430ULL);
    HelixMutatorThread_RetireBuffers(self);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool partYOk = HelixCollector_CollectYoung(&helixHeap, true);
    assert(partYOk);
    (void)partYOk;
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(helixHeap.specialOldPrefix >= 1U);

    // Allocate an unpinned Young target `byte[]` referenced ONLY by
    // `bpTo->rawPtr` plus a separate dummy Young region so `CollectYoung` runs
    // with `csetCount >= 1`.
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *crossTarget =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(crossTarget != NULL);
    memset(crossTarget + 1, 0x3C, 4096U);
    uint32_t targetR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)crossTarget);
    assert(atomic_load_explicit(&helixHeap.regions[targetR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    bpTo->rawPtr = (void *)((uint8_t *)(crossTarget + 1) + 512U);

    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(850439ULL);
    HelixMutatorThread_RetireBuffers(self);

    // Simulate co-running Old Phase 4 Group Evacuation having already forwarded
    // `bpFrom -> bpTo` in `rFrom` before `Init-Young STW` preempts it (before
    // `Finish-Group-g STW` rewrites `specialObjects`).
    HelixActivePool_ClearRegion(&helixHeap.activeOldCopyPool, rFrom);
    out->fromMasked = (uintptr_t)bpFrom ^ UINTPTR_MAX;
    out->toMasked = (uintptr_t)bpTo ^ UINTPTR_MAX;
    out->origFromHeader = HelixObject_LoadHeaderAcquire((const Object *)bpFrom);
    out->fromRIdx = rFrom;
    out->targetRIdx = targetR;
    atomic_store(&roots[0], 0U);

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rFrom],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)bpFrom)->header,
                          HelixObject_MakeForwardingWord((Object *)bpTo),
                          memory_order_release);

    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

static NOINLINE void test90SetupCheckmarkFilterRoots(
    _Atomic(uintptr_t) *roots, uintptr_t *outStableMasked,
    uintptr_t *outTransMasked, void **outSrOnlyHandle,
    uintptr_t *outSrOnlyMasked) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    TestNode *stableRoot = allocNode(880501ULL);
    TestNode *transientScratch = allocNode(880502ULL);
    TestNode *srOnlyNode = allocNode(880503ULL);
    *outSrOnlyHandle = scalanative_GC_stable_ref_create(srOnlyNode);
    assert(*outSrOnlyHandle != NULL);
    atomic_store(&roots[0], (uintptr_t)stableRoot);
    atomic_store(&roots[1], (uintptr_t)transientScratch);
    srOnlyNode = NULL;
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(880510ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(self);
        bool yOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(yOk);
        (void)yOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    *outStableMasked = atomic_load(&roots[0]) ^ UINTPTR_MAX;
    *outTransMasked = atomic_load(&roots[1]) ^ UINTPTR_MAX;
    *outSrOnlyMasked =
        (uintptr_t)scalanative_GC_stable_ref_get(*outSrOnlyHandle) ^
        UINTPTR_MAX;
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

// Run Subtests 1–4 in an isolated frame so stack-local structs (`pinCap`,
// `cInfo`, `vtCap`, `fwdInfo`) and compiler-spilled raw pointers from recycled
// regions cannot collide conservatively with Subtest 5's `transientScratch`
// object (especially on 32-bit `i386` with tight register allocation).
static NOINLINE void
test90RunPreCheckmarkSubtests(_Atomic(uintptr_t) *t90Roots) {
    // 1. Failed `atomic_cas_intptr` & `atomic_cas_ref` in-heap `expectedPtr`
    //    card-table & delta-card dirtying + Young GC survival under Verify.
    test90RunFailedCasSubtests(t90Roots);
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    {
        bool gcOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
#ifndef SCALANATIVE_HELIX_COMPRESSED_REFS
    {
        TestNode *oldHolder = (TestNode *)atomic_load(&t90Roots[1]);
        assert(oldHolder != NULL);
        verifyNode((const TestNode *)oldHolder->next, 840021ULL);
        verifyNode((const TestNode *)oldHolder->aux, 840022ULL);
    }
#endif
    for (int i = 0; i < 4; i++) {
        atomic_store(&t90Roots[i], 0U);
    }

    // 2. Post-Final-Mark pre-TAMS dead corpse `allocBitmap` pruning across BOTH
    //    `HELIX_BM_FULL` Old regions AND cycle-pinned `HELIX_BM_ANCHORS_ONLY`
    //    Young regions (with `(gTams & 63) != 0` partial tail words).
    MockCapturedStack pinCap;
    memset(&pinCap, 0, sizeof(pinCap));
    Test90CorpseInfo cInfo;
    memset(&cInfo, 0, sizeof(cInfo));
    test90SetupPreTamsCorpses(t90Roots, &pinCap, &cInfo);
    scrubStackFrame();
    quiesceBgGcEnd();
    {
        bool gcOk = HelixCollector_CollectOld(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    quiesceBgGcBegin();

    assert(HelixBitmap_Test(&helixHeap.liveBitmap, cInfo.gLiveOld));
    assert(HelixBitmap_Test(&helixHeap.allocBitmap, cInfo.gLiveOld));
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap, cInfo.gDeadOld));
    assert(!HelixBitmap_Test(&helixHeap.allocBitmap, cInfo.gDeadOld));
    assert(HelixHeap_FindObjectContaining(&helixHeap, cInfo.deadOldMasked ^
                                                          UINTPTR_MAX) == NULL);

    assert(atomic_load_explicit(
               &helixHeap.regions[cInfo.pinnedYoungRIdx].bitmapState,
               memory_order_acquire) == HELIX_BM_FULL);
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, cInfo.gLiveYoung));
    assert(HelixBitmap_Test(&helixHeap.allocBitmap, cInfo.gLiveYoung));
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap, cInfo.gDeadYoung));
    assert(!HelixBitmap_Test(&helixHeap.allocBitmap, cInfo.gDeadYoung));
    assert(HelixHeap_FindObjectContaining(&helixHeap, cInfo.deadYoungMasked ^
                                                          UINTPTR_MAX) == NULL);

    assert(HelixBitmap_Test(&helixHeap.liveBitmap, cInfo.gLiveTail));
    assert(HelixBitmap_Test(&helixHeap.allocBitmap, cInfo.gLiveTail));
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap, cInfo.gDeadTail));
    assert(!HelixBitmap_Test(&helixHeap.allocBitmap, cInfo.gDeadTail));
    assert(HelixHeap_FindObjectContaining(&helixHeap, cInfo.deadTailMasked ^
                                                          UINTPTR_MAX) == NULL);

    // Detach stack-local `pinCap` from `pinVt` before clearing root/leaving
    // scope, then run a post-mark Young GC on the pruned pinned Young region.
    pinCap.words[1] = 0U;
    {
        MockSuspendedStacks *pinVt =
            (MockSuspendedStacks *)atomic_load(&t90Roots[2]);
        if (pinVt != NULL) {
            pinVt->capturedStackBuf = NULL;
        }
    }
    for (int i = 0; i < 4; i++) {
        atomic_store(&t90Roots[i], 0U);
    }
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    {
        bool gcOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);

    // 3. Parked `MockSuspendedStacks` holding an unescaped stack-ephemeral
    //    `BoxedPtr` in a `HELIX_REGION_FLAG_RAW_PTR` region pins its target
    //    Young/Old-Group region across Young GC (both while `BoxedPtr` is in
    //    Young `RAW_PTR` and after `BoxedPtr` promotes to Old `RAW_PTR`!) and
    //    across `CollectOld` under `HelixVerify`.
    MockCapturedStack vtCap;
    memset(&vtCap, 0, sizeof(vtCap));
    uintptr_t bpMasked = test90SetupParkedVtRawPtr(&t90Roots[0], &vtCap);
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    for (int i = 0; i < 3; i++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(840310ULL + (uint64_t)i);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        bool gcOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
        const TestRawPtrHolder *bpCheck =
            (const TestRawPtrHolder *)(bpMasked ^ UINTPTR_MAX);
        const uint8_t *p = (const uint8_t *)bpCheck->rawPtr;
        assert(p != NULL && p[0] == 0xA5U && (p - 2048U)[0] == 0xA5U &&
               (p + 2047U)[0] == 0xA5U);
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);

    // Now `ephemeralBp` is in an Old `RAW_PTR` region while `vtCap.words[2]`
    // still holds it on a parked VT stack: point it at a brand-new Young
    // `byte[]` and verify both `CollectYoung` (no false `youngCleanHandle`
    // skip!) and `CollectOld` pin and preserve the target!
    test90AttachFreshYoungToOldVtRawPtr(bpMasked);
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    {
        bool gcOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    {
        const TestRawPtrHolder *bpCheck =
            (const TestRawPtrHolder *)(bpMasked ^ UINTPTR_MAX);
        const uint8_t *p = (const uint8_t *)bpCheck->rawPtr;
        assert(p != NULL && p[0] == 0x5AU && (p - 1024U)[0] == 0x5AU &&
               (p + 3071U)[0] == 0x5AU);
    }
    quiesceBgGcEnd();
    {
        bool gcOk = HelixCollector_CollectOld(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    quiesceBgGcBegin();
    {
        const TestRawPtrHolder *bpCheck =
            (const TestRawPtrHolder *)(bpMasked ^ UINTPTR_MAX);
        const uint8_t *p = (const uint8_t *)bpCheck->rawPtr;
        assert(p != NULL && p[0] == 0x5AU && (p - 1024U)[0] == 0x5AU &&
               (p + 3071U)[0] == 0x5AU);
    }

    vtCap.words[2] = 0U;
    {
        MockSuspendedStacks *vtOwner =
            (MockSuspendedStacks *)atomic_load(&t90Roots[0]);
        if (vtOwner != NULL) {
            vtOwner->capturedStackBuf = NULL;
        }
    }
    for (int i = 0; i < 4; i++) {
        atomic_store(&t90Roots[i], 0U);
    }

    // 4. Cross-domain forwarded `specialObjects` `RAW_PTR` entry during
    //    co-running Old Phase 4 Group Evacuation + `CollectYoung`:
    //    `Init-Young STW` resolves `bpFrom -> bpTo` and cycle-pins `bpTo`'s
    //    Young target region so `Finish-Young` `HelixVerify` succeeds.
    Test90CrossDomainFwdInfo fwdInfo;
    memset(&fwdInfo, 0, sizeof(fwdInfo));
    test90SetupCrossDomainForwardedRawPtr(t90Roots, &fwdInfo);
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    {
        bool gcOk = HelixCollector_CollectYoung(&helixHeap, true);
        assert(gcOk);
        (void)gcOk;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    {
        TestRawPtrHolder *bpFrom =
            (TestRawPtrHolder *)(fwdInfo.fromMasked ^ UINTPTR_MAX);
        TestRawPtrHolder *bpTo =
            (TestRawPtrHolder *)(fwdInfo.toMasked ^ UINTPTR_MAX);
        const uint8_t *p = (const uint8_t *)bpTo->rawPtr;
        assert(p != NULL && p[0] == 0x3CU && (p - 512U)[0] == 0x3CU &&
               (p + 3583U)[0] == 0x3CU);
        assert(atomic_load_explicit(
                   &helixHeap.regions[fwdInfo.targetRIdx].state,
                   memory_order_acquire) == HELIX_REGION_YOUNG_SURVIVOR);
        bpTo->rawPtr = NULL;
        atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)bpFrom)->header,
                              fwdInfo.origFromHeader, memory_order_release);
        bpFrom->rawPtr = NULL;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.csetTable[fwdInfo.fromRIdx],
            HELIX_CSET_NONE, memory_order_release);
        atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.oldGcActive, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                              memory_order_release);
    }
    for (int i = 0; i < 4; i++) {
        atomic_store(&t90Roots[i], 0U);
    }
}

// Level-2 mutator-GC stack boundary matching `helixEnterMutatorGcBody` so
// direct STW root-filter checks in `[Test 90]` never scan `AcquireBlocking` /
// `CheckmarkRecordInitRootsSTW` / `ScanOldMarkRootsSTW`'s own dead stack
// frames when `HelixVerify_CheckmarkFilterPostInitRootsSTW` runs (which on
// 32-bit `i386` can otherwise retain `transObj` below the caller frame).
static NOINLINE NO_SANITIZE_ADDRESS void test90RunCheckmarkFilterStwBody(
    MutatorThread *self, _Atomic(uintptr_t) *t90Roots, uintptr_t stableMasked,
    uintptr_t srOnlyMasked, uintptr_t transMasked) {
    volatile word_t stackTopMark = 0;
    stackTopMark = (word_t)&stackTopMark;
    atomic_store_explicit(&self->gcEntryStackTop, (intptr_t)stackTopMark,
                          memory_order_release);

    HelixSynchronizer_AcquireBlocking(true);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0U,
                                  HelixHeap_CommittedGranules(&helixHeap));
    for (uint32_t r = 0U; r < commNow; r++) {
        uintptr_t rTop = atomic_load_explicit(&helixHeap.regions[r].top,
                                              memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[r].tams, rTop,
                              memory_order_release);
    }
    HelixVerify_CheckmarkRecordInitRootsSTW(&helixHeap);
    // Simulate an `Unmanaged` thread overwriting its transient C scratch
    // word below the frozen Scala frame before `ScanOldMarkRootsSTW`.
    atomic_store(&t90Roots[1], 0U);
    HelixRoots_ScanOldMarkRootsSTW(
        &helixHeap, false, true, HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG, false);
    HelixStableRef_MarkRootsSTW(&helixHeap);
    HelixVerify_CheckmarkFilterPostInitRootsSTW(&helixHeap);

    bool sawStable = false;
    bool sawSrOnly = false;
    bool sawTransient = false;
    for (size_t k = 0U; k < helixHeap.checkmarkInitRootCount; k++) {
        if (helixHeap.checkmarkInitRoots[k] == (stableMasked ^ UINTPTR_MAX)) {
            sawStable = true;
        }
        if (helixHeap.checkmarkInitRoots[k] == (srOnlyMasked ^ UINTPTR_MAX)) {
            sawSrOnly = true;
        }
        if (helixHeap.checkmarkInitRoots[k] == (transMasked ^ UINTPTR_MAX)) {
            sawTransient = true;
        }
    }
    assert(sawStable);
    assert(sawSrOnly);
    assert(!sawTransient);
    (void)sawStable;
    (void)sawSrOnly;
    (void)sawTransient;

    helixHeap.checkmarkInitRootCount = 0U;
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkRawYoungRoots);
    HelixSpanRingPool_ResetDomains(helixHeap.oldSpanRing);
    size_t commSpans = HelixHeap_CommittedSpans(&helixHeap);
    for (size_t s = 0U; s < commSpans; s++) {
        atomic_store_explicit(&helixHeap.spanQueueState[s], 0U,
                              memory_order_relaxed);
    }
    atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_release);
    HelixSynchronizer_Release(true);
}

NOINLINE void test_cas_witness_card_corpse_prune_and_special_raw_ptr_pin(void) {
    printf("[Test 90] Failed CAS Witness Card Mark, Pre-TAMS Corpse Bitmap "
           "Pruning & Parked/Cross-Domain RAW_PTR Pinning...\n");
    quiesceBgGcBegin();
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    bool savedYoungBlocked =
        atomic_load_explicit(&helixHeap.youngGcBlocked, memory_order_acquire);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);

    static _Atomic(uintptr_t) t90Roots[4];
    for (int i = 0; i < 4; i++) {
        atomic_store(&t90Roots[i], 0U);
    }
    scalanative_GC_add_roots(&t90Roots[0], &t90Roots[4]);

    test90RunPreCheckmarkSubtests(t90Roots);
    scrubStackFrame();

    // 5. `HelixVerify_CheckmarkFilterPostInitRootsSTW` (`R_pre ∩ R_post`)
    //    prunes transient `Unmanaged` C-frame words mutated during
    //    `Init-Old-Mark STW` while asserting stable pre-TAMS `HELIX_BM_FULL`
    //    roots (including `StableRef[T]` roots) already have `liveBitmap == 1`.
    {
        HelixHeap_EnsureOldMetadata(&helixHeap);
        uintptr_t stableMasked = 0U;
        uintptr_t transMasked = 0U;
        void *srOnlyHandle = NULL;
        uintptr_t srOnlyMasked = 0U;
        test90SetupCheckmarkFilterRoots(t90Roots, &stableMasked, &transMasked,
                                        &srOnlyHandle, &srOnlyMasked);
        scrubStackFrame();

        bool prevCm = atomic_load_explicit(&helixHeap.checkmarkEnabled,
                                           memory_order_acquire);
        HelixVerify_SetCheckmark(&helixHeap, true);
        MutatorThread *self = currentMutatorThread;
        assert(self != NULL);
        SpillCalleeSavedRegisters();
        RegistersCapture(self->gcEntryRegisters);
        test90RunCheckmarkFilterStwBody(self, t90Roots, stableMasked,
                                        srOnlyMasked, transMasked);
        memset(&self->gcEntryRegisters, 0, sizeof(self->gcEntryRegisters));
        HelixVerify_SetCheckmark(&helixHeap, prevCm);
        scalanative_GC_stable_ref_dispose(srOnlyHandle);
        atomic_store(&t90Roots[0], 0U);

        // 6. `HelixHeap_RegisterRawPtrOwnerForOldMark` must NEVER register a
        //    floating-garbage `BoxedPtr` targeting a Young/Survivor (or
        //    unpinned active CSet) region while still registering deferred
        //    `HELIX_REGION_OLD` targets during Old Mark.
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        ArrayHeader *yTgt =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 1024U, 1U);
        TestRawPtrHolder *fgYoungBp =
            (TestRawPtrHolder *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, sizeof(TestRawPtrHolder));
        fgYoungBp->rawPtr = (void *)((uint8_t *)(yTgt + 1) + 64U);
        fgYoungBp->tag = 850601ULL;

        TestNode *oTgt = (TestNode *)(stableMasked ^ UINTPTR_MAX);
        TestRawPtrHolder *oldTargetBp =
            (TestRawPtrHolder *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, sizeof(TestRawPtrHolder));
        oldTargetBp->rawPtr = (void *)((uint8_t *)oTgt + sizeof(ObjectHeader));
        oldTargetBp->tag = 850602ULL;

        size_t preSpecCount = helixHeap.specialObjectCount;
        atomic_store_explicit(&helixHeap.oldGcActive, true,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_MARK,
                              memory_order_release);
        HelixHeap_RegisterRawPtrOwnerForOldMark(&helixHeap,
                                                (Object *)fgYoungBp);
        assert(helixHeap.specialObjectCount == preSpecCount);
        HelixHeap_RegisterRawPtrOwnerForOldMark(&helixHeap,
                                                (Object *)oldTargetBp);
        assert(helixHeap.specialObjectCount == preSpecCount + 1U);
        atomic_store_explicit(&helixHeap.oldGcActive, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                              memory_order_release);
        fgYoungBp->rawPtr = NULL;
        oldTargetBp->rawPtr = NULL;
        fgYoungBp = NULL;
        oldTargetBp = NULL;
        yTgt = NULL;
        oTgt = NULL;
        scrubStackFrame();

        // Also exercise a cyclic `RAW_PTR` chain (`cycA <-> cycB` + self-cycle
        // `cycA` inside a `HELIX_REGION_FLAG_RAW_PTR` region referenced from a
        // conservative `BlobArray`) across both `CollectYoung` and `CollectOld`
        // to prove STW `helixPinRawPtrFromSpecialWord` terminates in O(1) depth
        // with zero stack overflow.
        {
            ArrayHeader *cycBlobA = (ArrayHeader *)scalanative_GC_alloc_array(
                blobArrayRtti, 4U, sizeof(uintptr_t));
            ArrayHeader *cycBlobB = (ArrayHeader *)scalanative_GC_alloc_array(
                blobArrayRtti, 4U, sizeof(uintptr_t));
            assert(cycBlobA != NULL && cycBlobB != NULL);
            uint32_t cycRA =
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cycBlobA);
            uint32_t cycRB =
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cycBlobB);
            HelixRegion_SetFlag(&helixHeap.regions[cycRA],
                                HELIX_REGION_FLAG_RAW_PTR);
            HelixRegion_SetFlag(&helixHeap.regions[cycRB],
                                HELIX_REGION_FLAG_RAW_PTR);
            if (helixHeap.rawPtrRegionBitmap != NULL) {
                atomic_fetch_or_explicit(
                    &helixHeap.rawPtrRegionBitmap[cycRA >> 6],
                    1ULL << (cycRA & 63U), memory_order_release);
                atomic_fetch_or_explicit(
                    &helixHeap.rawPtrRegionBitmap[cycRB >> 6],
                    1ULL << (cycRB & 63U), memory_order_release);
            }
            uintptr_t *wA = (uintptr_t *)(cycBlobA + 1);
            uintptr_t *wB = (uintptr_t *)(cycBlobB + 1);
            wA[0] = (uintptr_t)cycBlobA;
            wA[1] = (uintptr_t)cycBlobB;
            wA[2] = (uintptr_t)cycBlobB;
            wA[3] = 0U;
            wB[0] = (uintptr_t)cycBlobA;
            wB[1] = (uintptr_t)cycBlobB;
            wB[2] = 0U;
            wB[3] = 0U;
            atomic_store(&t90Roots[0], (uintptr_t)cycBlobA);
            atomic_store(&t90Roots[1], (uintptr_t)cycBlobB);
            atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                                  memory_order_seq_cst);
            // CollectYoung may skip evacuation (return false) when all Young
            // regions are pinned by `cycBlobA`/`cycBlobB` (e.g. under ASan
            // conservative stacks), but Init-Young STW always executes the
            // full cyclic RAW_PTR specialObjects scan first.
            (void)HelixCollector_CollectYoung(&helixHeap, true);
            assert(
                wA[0] == (uintptr_t)cycBlobA && wA[1] == (uintptr_t)cycBlobB &&
                wB[0] == (uintptr_t)cycBlobA && wB[1] == (uintptr_t)cycBlobB);
            atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                                  memory_order_seq_cst);
            quiesceBgGcEnd();
            {
                bool gcOk = HelixCollector_CollectOld(&helixHeap, true);
                assert(gcOk);
                (void)gcOk;
            }
            quiesceBgGcBegin();
            wA[0] = wA[1] = wA[2] = 0U;
            wB[0] = wB[1] = 0U;
            atomic_store(&t90Roots[0], 0U);
            atomic_store(&t90Roots[1], 0U);
        }

        quiesceBgGcEnd();
        {
            bool gcOk = HelixCollector_CollectOld(&helixHeap, true);
            assert(gcOk);
            (void)gcOk;
        }
        quiesceBgGcBegin();
    }

    scalanative_GC_remove_roots(&t90Roots[0], &t90Roots[4]);
    atomic_store_explicit(&helixHeap.youngGcBlocked, savedYoungBlocked,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.verifyEnabled, savedVerify,
                          memory_order_release);
    quiesceBgGcEnd();

    printf("  [Test 90] PASS (failed CAS in-heap expectedPtr card mark + "
           "pre-TAMS corpse bitmap pruning + parked/cross-domain RAW_PTR pin "
           "+ Checkmark R_pre^R_post OK)\n");
}

#if (defined(__APPLE__) || defined(__linux__)) &&                              \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&                                   \
    defined(SCALANATIVE_MULTITHREADING_ENABLED)
typedef struct T91TraceRaceCtx {
    _Atomic(int) stop;
} T91TraceRaceCtx;

static void *t91_traceWriterThread(void *arg) {
    T91TraceRaceCtx *ctx = (T91TraceRaceCtx *)arg;
    uint64_t iter = 1ULL;
    while (atomic_load_explicit(&ctx->stop, memory_order_relaxed) == 0) {
        HelixTrace_ConcBegin(HELIX_TRACE_CONC_OLD_MARK, iter);
        HelixTrace_ConcEnd(HELIX_TRACE_CONC_OLD_MARK, iter);
        HelixTrace_StwBegin("young_stw", iter);
        HelixTrace_TtspStraggler(iter, "young_stw", 750000ULL, 620000ULL,
                                 (uintptr_t)0x1234U, 2U, 4U);
        HelixTrace_StwStopped("young_stw", iter);
        HelixTrace_StwEnd(iter, "young_stw", 750000ULL, 120000ULL, 10U, 32U,
                          1U);
        iter++;
    }
    return NULL;
}
#endif

typedef struct T91WideHolder {
    ObjectHeader header;
    uintptr_t slot0;
    uintptr_t slot1;
} T91WideHolder;

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
#define T91_WIDE_OFF(off) ((int32_t)((off) | HELIX_REF_OFFSET_WIDE_BIT))
#else
#define T91_WIDE_OFF(off) ((int32_t)(off))
#endif

static int32_t t91WideOffsets[] = {
    T91_WIDE_OFF(offsetof(T91WideHolder, slot0)),
    T91_WIDE_OFF(offsetof(T91WideHolder, slot1)),
    LAST_FIELD_OFFSET,
    LAST_FIELD_OFFSET,
};
#ifndef USES_COMPACT_CLASS_REF
static Rtti t91WideRttiStorage;
#endif

static Rtti *t91InitWideRtti(void) {
#ifdef USES_COMPACT_CLASS_REF
    Rtti *r = (Rtti *)(__scalanative_class_base + 7168);
#else
    Rtti *r = &t91WideRttiStorage;
#endif
    memset(r, 0, sizeof(Rtti));
    r->size = (int32_t)sizeof(T91WideHolder);
    r->refFieldOffsets = t91WideOffsets;
    return r;
}

NOINLINE void
test_trace_close_race_shutdown_flush_and_atomic_clear_cards(void) {
    printf("[Test 91] HelixTrace Close-vs-Write Drain, Uninitialized Heap "
           "Flush Guards & Failed CAS In-Heap SATB Preservation...\n");
    quiesceBgGcBegin();

    {
        Rtti *wideRtti = t91InitWideRtti();
        void *roots[4] = {NULL, NULL, NULL, NULL};
        scalanative_GC_add_roots(&roots[0], &roots[4]);
        roots[0] = scalanative_GC_alloc(wideRtti, sizeof(T91WideHolder));
        roots[1] = scalanative_GC_alloc(nodeRtti, sizeof(TestNode));
        roots[2] = scalanative_GC_alloc(nodeRtti, sizeof(TestNode));
        roots[3] = scalanative_GC_alloc(nodeRtti, sizeof(TestNode));
        assert(roots[0] != NULL && roots[1] != NULL && roots[2] != NULL &&
               roots[3] != NULL);

        T91WideHolder *expHolder = (T91WideHolder *)roots[0];
        TestNode *slotHolder = (TestNode *)roots[1];
        TestNode *origExpNode = (TestNode *)roots[2];
        TestNode *witnessNode = (TestNode *)roots[3];
        helixStoreRef(&slotHolder->next, witnessNode);

        MutatorThread *self = currentMutatorThread;
        assert(self != NULL);
        HelixMutatorThread_RetireBuffers(self);
        HelixBarrier_FlushMutatorSatb(&helixHeap, self);
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        assert(self->satb.count == 0U);

        uint32_t origR =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)origExpNode);
        size_t origGranule =
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)origExpNode);
        uintptr_t prevTams = atomic_load_explicit(
            &helixHeap.regions[origR].tams, memory_order_acquire);
        uintptr_t curTop = atomic_load_explicit(&helixHeap.regions[origR].top,
                                                memory_order_acquire);
        bool hadLiveBit =
            HelixHeap_HasOldMetadata(&helixHeap) &&
            helixHeap.liveBitmap.words != NULL &&
            HelixBitmap_TestRelaxed(&helixHeap.liveBitmap, origGranule);
        if (hadLiveBit) {
            HelixBitmap_ClearBitAtomic(&helixHeap.liveBitmap, origGranule);
        }
        atomic_store_explicit(&helixHeap.regions[origR].tams, curTop,
                              memory_order_release);

        expHolder->slot0 = (uintptr_t)origExpNode;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
            memory_order_release);
        HelixBarrier_WriteFailedCasExpected(&helixHeap, &expHolder->slot0,
                                            (uintptr_t)slotHolder,
                                            (uintptr_t)witnessNode);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
            memory_order_release);
        atomic_store_explicit(&helixHeap.regions[origR].tams, prevTams,
                              memory_order_release);
        if (hadLiveBit) {
            HelixBitmap_SetAtomic(&helixHeap.liveBitmap, origGranule);
        }

        bool sawOrigExpInSatb = false;
        for (uint32_t i = 0; i < self->satb.count; i++) {
            if (self->satb.items[i] == (void *)origExpNode) {
                sawOrigExpInSatb = true;
                break;
            }
        }
        assert(sawOrigExpInSatb);
        assert(expHolder->slot0 == (uintptr_t)witnessNode);

        HelixBarrier_FlushMutatorSatb(&helixHeap, self);
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        helixStoreRef(&slotHolder->next, NULL);
        expHolder->slot0 = 0U;
        expHolder->slot1 = 0U;
        roots[0] = roots[1] = roots[2] = roots[3] = NULL;
        scalanative_GC_remove_roots(&roots[0], &roots[4]);
    }

#if defined(__APPLE__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    {
        const char *prevSp = getenv("GC_HELIX_SIGNPOST");
        const char *prevStrag = getenv("GC_HELIX_TRACE_STRAGGLER_US");
        char savedSp[64];
        char savedStrag[64];
        bool hadPrevSp = (prevSp != NULL);
        bool hadPrevStrag = (prevStrag != NULL);
        if (hadPrevSp) {
            int n = snprintf(savedSp, sizeof(savedSp), "%s", prevSp);
            assert(n >= 0 && (size_t)n < sizeof(savedSp));
            (void)n;
        }
        if (hadPrevStrag) {
            int n = snprintf(savedStrag, sizeof(savedStrag), "%s", prevStrag);
            assert(n >= 0 && (size_t)n < sizeof(savedStrag));
            (void)n;
        }

        // Three-state toggle: unset defaults OFF on macOS desktop/CLI when
        // `SCALANATIVE_GC_CONFIG_SIGNPOST` is not defined (explicit `"0"` /
        // `"false"` always overrides any compile-time default, so only the
        // unset check depends on `SCALANATIVE_GC_CONFIG_SIGNPOST`).
        int envRc = 0;
#if !defined(SCALANATIVE_GC_CONFIG_SIGNPOST) &&                                \
    (!defined(TARGET_OS_IPHONE) || !TARGET_OS_IPHONE)
        envRc = unsetenv("GC_HELIX_SIGNPOST");
        assert(envRc == 0);
        HelixTrace_Shutdown();
        HelixTrace_Init();
        assert(!HelixTrace_IsEnabled());
        assert(!HelixTrace_IsRecording());
#endif

        envRc = setenv("GC_HELIX_SIGNPOST", "0", 1);
        assert(envRc == 0);
        HelixTrace_Shutdown();
        HelixTrace_Init();
        assert(!HelixTrace_IsEnabled());

        envRc = setenv("GC_HELIX_SIGNPOST", "false", 1);
        assert(envRc == 0);
        HelixTrace_Shutdown();
        HelixTrace_Init();
        assert(!HelixTrace_IsEnabled());

        envRc = setenv("GC_HELIX_SIGNPOST", "1", 1);
        assert(envRc == 0);
        envRc = setenv("GC_HELIX_TRACE_STRAGGLER_US", "250", 1);
        assert(envRc == 0);
        HelixTrace_Shutdown();
        HelixTrace_Init();
        assert(HelixTrace_StragglerThresholdNs() == 250000ULL);
        bool signpostAvailable = false;
        if (__builtin_available(macOS 10.14, iOS 12.0, tvOS 12.0,
                                watchOS 5.0, *)) {
            signpostAvailable = true;
            assert(HelixTrace_IsEnabled());
        }
        (void)signpostAvailable;
        (void)HelixTrace_IsRecording();

        // Smoke-test phase-named STW intervals + straggler event across
        // normal, zero (`OS_SIGNPOST_ID_NULL`), and `UINT64_MAX`
        // (`OS_SIGNPOST_ID_INVALID`) IDs and NULL phaseName.
        const uint64_t testSids[] = {HelixTrace_NextId(), 0ULL, UINT64_MAX};
        const char *testPhases[] = {"young_stw", "old_group_stw", NULL};
        for (size_t i = 0U; i < 3U; i++) {
            HelixTrace_StwBegin(testPhases[i], testSids[i]);
            HelixTrace_TtspStraggler(testSids[i], testPhases[i], 750000ULL,
                                     620000ULL, (uintptr_t)0x1234U, 2U, 4U);
            HelixTrace_StwStopped(testPhases[i], testSids[i]);
            HelixTrace_StwEnd(testSids[i], testPhases[i], 750000ULL, 120000ULL,
                              10U, 32U, 1U);
        }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        // Verify concurrent Init/Shutdown vs signpost emission is race-free
        // under TSan on macOS.
        T91TraceRaceCtx ctx;
        atomic_init(&ctx.stop, 0);
        pthread_t writers[2];
        for (int i = 0; i < 2; i++) {
            int rc =
                pthread_create(&writers[i], NULL, t91_traceWriterThread, &ctx);
            assert(rc == 0);
            (void)rc;
        }
        for (int round = 0; round < 40; round++) {
            HelixTrace_Init();
            Helix_MicroYield();
            HelixTrace_Shutdown();
        }
        atomic_store_explicit(&ctx.stop, 1, memory_order_release);
        for (int i = 0; i < 2; i++) {
            pthread_join(writers[i], NULL);
        }
#endif

#if (!defined(TARGET_OS_IPHONE) || !TARGET_OS_IPHONE) &&                       \
    !defined(HELIX_TEST_HAS_TSAN)
        // Re-enable in parent, then verify POSIX `fork()` child permanently
        // fuses signposts OFF (skipped under TSan because TSan does not
        // support multithreaded `fork()`). In the child, `HelixTrace_Init()`
        // returns immediately via the lock-free `g_helixSignpostForkDisabled`
        // fast path without calling `getenv`/`os_log_create`.
        if (signpostAvailable) {
            quiesceBgGcBegin();
            HelixTrace_Init();
            assert(HelixTrace_IsEnabled());
            fflush(stdout);
            pid_t child = fork();
            assert(child >= 0);
            if (child == 0) {
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
                // Single-threaded builds intentionally omit `pthread_atfork`.
                HelixTrace_AfterForkChild();
#endif
                if (HelixTrace_IsEnabled()) {
                    _exit(1);
                }
                HelixTrace_Init();
                _exit(HelixTrace_IsEnabled() ? 2 : 0);
            }
            int status = 0;
            pid_t waited;
            do {
                waited = waitpid(child, &status, 0);
            } while (waited < 0 && errno == EINTR);
            assert(waited == child);
            assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
            assert(HelixTrace_IsEnabled());
            quiesceBgGcEnd();
        }
#endif

        HelixTrace_Shutdown();
        if (hadPrevSp) {
            envRc = setenv("GC_HELIX_SIGNPOST", savedSp, 1);
            assert(envRc == 0);
        } else {
            envRc = unsetenv("GC_HELIX_SIGNPOST");
            assert(envRc == 0);
        }
        if (hadPrevStrag) {
            envRc = setenv("GC_HELIX_TRACE_STRAGGLER_US", savedStrag, 1);
            assert(envRc == 0);
        } else {
            envRc = unsetenv("GC_HELIX_TRACE_STRAGGLER_US");
            assert(envRc == 0);
        }
        (void)envRc;
        HelixTrace_Init();
    }
#elif defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    {
        const char *tmpDir = getenv("TMPDIR");
        if (tmpDir == NULL || tmpDir[0] == '\0') {
            tmpDir = "/tmp";
        }
        char tracePath[512];
        char victimPath[512];
        int nTrace =
            snprintf(tracePath, sizeof(tracePath), "%s/helix_t91_trace_%ld.log",
                     tmpDir, (long)getpid());
        int nVictim =
            snprintf(victimPath, sizeof(victimPath),
                     "%s/helix_t91_victim_%ld.log", tmpDir, (long)getpid());
        assert(nTrace > 0 && (size_t)nTrace < sizeof(tracePath));
        assert(nVictim > 0 && (size_t)nVictim < sizeof(victimPath));
        (void)nTrace;
        (void)nVictim;
        unlink(tracePath);
        unlink(victimPath);

        const char *prevPath = getenv("GC_HELIX_FTRACE_PATH");
        const char *prevStrag = getenv("GC_HELIX_TRACE_STRAGGLER_US");
        char savedPath[512];
        char savedStrag[64];
        bool hadPrevPath = (prevPath != NULL);
        bool hadPrevStrag = (prevStrag != NULL);
        if (hadPrevPath) {
            int n = snprintf(savedPath, sizeof(savedPath), "%s", prevPath);
            assert(n >= 0 && (size_t)n < sizeof(savedPath));
            (void)n;
        }
        if (hadPrevStrag) {
            int n = snprintf(savedStrag, sizeof(savedStrag), "%s", prevStrag);
            assert(n >= 0 && (size_t)n < sizeof(savedStrag));
            (void)n;
        }
        int envRc = setenv("GC_HELIX_FTRACE_PATH", tracePath, 1);
        assert(envRc == 0);
        envRc = setenv("GC_HELIX_TRACE_STRAGGLER_US", "250", 1);
        assert(envRc == 0);

        // Deterministic smoke check of phase-named STW + straggler + counter
        // output and `fork()` child auto-disable (quiesced so bg GC does not
        // flood file).
        quiesceBgGcBegin();
        HelixTrace_Shutdown();
        HelixTrace_Init();
        assert(HelixTrace_IsEnabled());
        assert(HelixTrace_IsRecording());
        assert(HelixTrace_StragglerThresholdNs() == 250000ULL);
        uint64_t sid = HelixTrace_NextId();
        HelixTrace_StwBegin("young_stw", sid);
        HelixTrace_TtspStraggler(sid, "young_stw", 750000ULL, 620000ULL,
                                 (uintptr_t)0x1234U, 2U, 4U);
        HelixTrace_StwStopped("young_stw", sid);
        HelixTrace_StwEnd(sid, "young_stw", 750000ULL, 120000ULL, 10U, 32U, 1U);
        HelixTrace_RecordHeapCounters(4096U * 1024U, 2048U * 1024U,
                                      6144U * 1024U, 1U);
        HelixTrace_RecordNativeMemoryCounters(1024U * 1024U, 64U * 1024U,
                                              128U * 1024U, 512U * 1024U,
                                              256U * 1024U);

#if !defined(HELIX_TEST_HAS_TSAN)
        fflush(stdout);
        pid_t child = fork();
        assert(child >= 0);
        if (child == 0) {
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
            HelixTrace_AfterForkChild();
#endif
            _exit(HelixTrace_IsEnabled() ? 1 : 0);
        }
        int status = 0;
        pid_t waited;
        do {
            waited = waitpid(child, &status, 0);
        } while (waited < 0 && errno == EINTR);
        assert(waited == child);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
        assert(HelixTrace_IsEnabled());
#endif

        HelixTrace_Shutdown();
        quiesceBgGcEnd();

        FILE *fp = fopen(tracePath, "rb");
        assert(fp != NULL);
        assert(fseek(fp, 0, SEEK_END) == 0);
        long fileLen = ftell(fp);
        assert(fileLen > 0);
        assert(fseek(fp, 0, SEEK_SET) == 0);
        char *smokeBuf = (char *)malloc((size_t)fileLen + 1U);
        assert(smokeBuf != NULL);
        size_t nSmoke = fread(smokeBuf, 1U, (size_t)fileLen, fp);
        fclose(fp);
        smokeBuf[nSmoke] = '\0';
        assert(strstr(smokeBuf, "HelixSTW_TTSP:young_stw") != NULL);
        assert(strstr(smokeBuf, "HelixSTW_Straggler:young_stw") != NULL);
        assert(strstr(smokeBuf, "tid=0x1234 active=2/4 ktid=4660") != NULL);
        assert(strstr(smokeBuf, "HelixSTW_Work:young_stw") != NULL);
        assert(strstr(smokeBuf, "HelixSTW_End:young_stw") != NULL);
        assert(strstr(smokeBuf, "free_reg=10 comm_reg=32 pinned_reg=1") !=
               NULL);
        assert(strstr(smokeBuf, "|HelixHeap_UsedKiB|4096\n") != NULL);
        assert(strstr(smokeBuf, "|HelixMem_MetaKiB|1024\n") != NULL);
        assert(strstr(smokeBuf, "|HelixMem_FreeCleanKiB|256\n") != NULL);
        free(smokeBuf);
        unlink(tracePath);
        (void)envRc;

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        T91TraceRaceCtx ctx;
        atomic_init(&ctx.stop, 0);
        pthread_t writers[2];
        for (int i = 0; i < 2; i++) {
            int rc =
                pthread_create(&writers[i], NULL, t91_traceWriterThread, &ctx);
            assert(rc == 0);
            (void)rc;
        }

        size_t pollutedBytes = 0U;
        for (int round = 0; round < 80; round++) {
            HelixTrace_Init();
            Helix_MicroYield();
            HelixTrace_Shutdown();
            int vfd =
                open(victimPath, O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
            assert(vfd >= 0);
            for (int spin = 0; spin < 64; spin++) {
                Helix_CpuPause();
            }
            off_t vEnd = lseek(vfd, 0, SEEK_END);
            if (vEnd > 0) {
                pollutedBytes += (size_t)vEnd;
            }
            close(vfd);
            if (pollutedBytes > 0U) {
                break;
            }
        }

        atomic_store_explicit(&ctx.stop, 1, memory_order_release);
        for (int i = 0; i < 2; i++) {
            pthread_join(writers[i], NULL);
        }
        HelixTrace_Shutdown();
#endif
        if (hadPrevPath) {
            setenv("GC_HELIX_FTRACE_PATH", savedPath, 1);
        } else {
            unsetenv("GC_HELIX_FTRACE_PATH");
        }
        if (hadPrevStrag) {
            setenv("GC_HELIX_TRACE_STRAGGLER_US", savedStrag, 1);
        } else {
            unsetenv("GC_HELIX_TRACE_STRAGGLER_US");
        }
        HelixTrace_Init();
        unlink(tracePath);
        unlink(victimPath);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (pollutedBytes > 0U) {
            fprintf(stderr,
                    "FAIL [Test 91.2]: HelixTrace_Shutdown closed FD while "
                    "concurrent writer polluted reused victim FD (%zu bytes)\n",
                    pollutedBytes);
            abort();
        }
#endif
    }
#endif

    {
        HelixHeap *uninitHeap = helixTestAllocZeroedHeap();
        assert(!uninitHeap->initialized);
        MutatorThread dummy;
        memset(&dummy, 0, sizeof(dummy));
        dummy.satb.items[0] = (void *)(uintptr_t)0x1000U;
        dummy.satb.count = 1U;
        atomic_init(&dummy.satbHasPending, 1U);
        dummy.oldLvbBuf.items[0] = (void *)(uintptr_t)0x2000U;
        dummy.oldLvbBuf.count = 1U;

        HelixBarrier_FlushMutatorSatb(uninitHeap, &dummy);
        HelixBarrier_FlushMutatorOldLvb(uninitHeap, &dummy);

        if (dummy.satb.count != 0U ||
            atomic_load_explicit(&dummy.satbHasPending, memory_order_acquire) !=
                0U ||
            dummy.oldLvbBuf.count != 0U ||
            HelixWorkQueue_ChunkCount(&uninitHeap->satbQueue) != 0U ||
            HelixWorkQueue_ChunkCount(&uninitHeap->oldLvbCopyQueue) != 0U) {
            fprintf(stderr,
                    "FAIL [Test 91.3]: FlushMutator{Satb,OldLvb} pushed into "
                    "uninitialized/shutdown heap queues (satbChunks=%zu, "
                    "lvbChunks=%zu)\n",
                    HelixWorkQueue_ChunkCount(&uninitHeap->satbQueue),
                    HelixWorkQueue_ChunkCount(&uninitHeap->oldLvbCopyQueue));
            abort();
        }
        free(uninitHeap);
    }

    // 4. Conservative range scan across ASan-instrumented stack frames with
    //    live redzones between local buffers (`>= 64B` 8-word SIMD loop +
    //    4-word
    //    + scalar tails) must never trip `__asan_memcpy` shadow checks.
    {
        volatile uintptr_t redzoneBufA[9];
        volatile uintptr_t redzoneBufB[9];
        for (size_t i = 0U; i < 9U; i++) {
            redzoneBufA[i] = (uintptr_t)(0x100U + i);
            redzoneBufB[i] = (uintptr_t)(0x200U + i);
        }
        uintptr_t lo = (uintptr_t)&redzoneBufA[0];
        uintptr_t hi = (uintptr_t)&redzoneBufB[9];
        if (lo > hi) {
            uintptr_t tmp = lo;
            lo = hi;
            hi = tmp;
        }
        size_t spanWords = (hi - lo) / sizeof(word_t);
        if (spanWords >= 13U && spanWords <= 512U) {
            HelixRootScanCtx scanCtx;
            memset(&scanCtx, 0, sizeof(scanCtx));
            scanCtx.heap = &helixHeap;
            scanCtx.committed = HelixHeap_CommittedRegions(&helixHeap);
            scanCtx.filter = HELIX_ROOT_FILTER_YOUNG_ONLY;
            scanCtx.pinRegions = true;
            HelixRoots_ScanConservativeRange(&scanCtx, (word_t **)lo, spanWords,
                                             sizeof(word_t));
            scanCtx.filter = HELIX_ROOT_FILTER_ALL;
            scanCtx.pinRegions = false;
            HelixRoots_ScanConservativeRange(&scanCtx, (word_t **)lo, spanWords,
                                             sizeof(word_t));
        }
    }

    quiesceBgGcEnd();
    printf("  [Test 91] PASS (HelixTrace close-vs-write drain, shutdown flush "
           "guards, failed CAS SATB & ASan redzone conservative scan OK)\n");
}

static NOINLINE uint64_t test92ScrubRegsAndStack(uint64_t a, uint64_t b,
                                                 uint64_t c, uint64_t d,
                                                 uint64_t e, uint64_t f) {
    volatile uint64_t r[16];
    for (size_t i = 0U; i < 16U; i++) {
        r[i] = (a + i) ^ (b << 1) ^ (c >> 1) ^ d ^ e ^ f;
    }
    scrubStackFrame();
    return r[0] & 0ULL;
}

static _Atomic(uintptr_t) sT90HolderRoot = 0;
static _Atomic(uintptr_t) sT90PrevRoot = 0;

static NOINLINE void test92AllocHolder(Rtti *wideHolderRtti) {
    TestRawPtrHolder *holder = (TestRawPtrHolder *)scalanative_GC_alloc_small(
        wideHolderRtti, sizeof(TestRawPtrHolder));
    assert(holder != NULL);
    holder->rawPtr = NULL;
    holder->tag = 90ULL;
    helixStoreWideRef(&sT90HolderRoot, holder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test92AssertHolderIsOld(void) {
    TestRawPtrHolder *holder =
        (TestRawPtrHolder *)helixLoadWideRef(&sT90HolderRoot);
    assert(holder != NULL);
    uint32_t holderReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder);
    assert(atomic_load_explicit(&helixHeap.regions[holderReg].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
}

static NOINLINE uintptr_t test92FailedCasRefIntoOldHolder(uint64_t childId) {
    TestRawPtrHolder *oldHolder =
        (TestRawPtrHolder *)helixLoadWideRef(&sT90HolderRoot);
    assert(oldHolder != NULL);
    TestNode *youngWitness = allocNode(childId);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uintptr_t witnessAddr = (uintptr_t)youngWitness;
    uint32_t yReg = HelixHeap_RegionIndex(&helixHeap, witnessAddr);
    assert(atomic_load_explicit(&helixHeap.regions[yReg].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    HelixAtomicRef_t offHeapSlot;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    atomic_init(&offHeapSlot, HelixCompressed_Encode(witnessAddr));
#else
    atomic_init(&offHeapSlot, witnessAddr);
#endif

    oldHolder->rawPtr = NULL;
    size_t holderCard =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&oldHolder->rawPtr);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[holderCard],
                          HELIX_CARD_CLEAN, memory_order_release);

    bool ok = scalanative_GC_helix_atomic_cas_ref(
        (void *)&offHeapSlot, &oldHolder->rawPtr, NULL, -1, -1, false);
    assert(!ok);
    assert((uintptr_t)oldHolder->rawPtr == witnessAddr);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.cardTable[holderCard],
               memory_order_acquire) == HELIX_CARD_DIRTY);

    atomic_store_explicit(&offHeapSlot, 0U, memory_order_release);
    return witnessAddr ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
}

static NOINLINE uintptr_t test92FailedCasIntptrIntoOldHolder(uint64_t childId) {
    TestRawPtrHolder *oldHolder =
        (TestRawPtrHolder *)helixLoadWideRef(&sT90HolderRoot);
    assert(oldHolder != NULL);
    TestNode *youngWitness = allocNode(childId);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uintptr_t witnessAddr = (uintptr_t)youngWitness;
    uint32_t yReg = HelixHeap_RegionIndex(&helixHeap, witnessAddr);
    assert(atomic_load_explicit(&helixHeap.regions[yReg].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    _Atomic(intptr_t) offHeapSlot;
    atomic_init(&offHeapSlot, (intptr_t)witnessAddr);

    oldHolder->rawPtr = NULL;
    size_t holderCard =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&oldHolder->rawPtr);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[holderCard],
                          HELIX_CARD_CLEAN, memory_order_release);

    bool ok = scalanative_GC_helix_atomic_cas_intptr(
        (void *)&offHeapSlot, (intptr_t *)&oldHolder->rawPtr, 0, -1, -1, false);
    assert(!ok);
    assert((uintptr_t)oldHolder->rawPtr == witnessAddr);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.cardTable[holderCard],
               memory_order_acquire) == HELIX_CARD_DIRTY);

    atomic_store_explicit(&offHeapSlot, 0, memory_order_release);
    return witnessAddr ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
}

static NOINLINE void test92VerifySurvivedHolderChild(uint64_t expectedId,
                                                     uintptr_t xoredOrig) {
    TestRawPtrHolder *holder =
        (TestRawPtrHolder *)helixLoadWideRef(&sT90HolderRoot);
    assert(holder != NULL);
    TestNode *survived = (TestNode *)holder->rawPtr;
    assert(survived != NULL);
    assert((uintptr_t)survived !=
           (xoredOrig ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL));
    verifyNode(survived, expectedId);
}

static NOINLINE void test92AllocPrevRoot(uint64_t id) {
    TestNode *prevNode = allocNode(id);
    helixStoreWideRef(&sT90PrevRoot, prevNode);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_cas_expected_in_heap_usage_and_stage2_clean_zero(void) {
    printf("[Test 92] Failed-CAS in-heap expectedPtr barriers, coherent "
           "get_heap_usage & 2-stage CLEAN zeroing...\n");

    // 1. Failed `atomic_cas_ref` & `atomic_cas_intptr` where `expectedPtr` is
    //    an interior wide-ref slot of a tenured Old object:
    //    - Must mark the Old slot's card dirty so Young GC discovers,
    //      evacuates, and updates `*expectedPtr` when it holds the sole
    //      reference to a Young witness object.
    //    - Must record overwritten `*expectedPtr` into SATB when concurrent
    //      marking is active.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        static int32_t wideHolderOffsets[] = {
            (int32_t)offsetof(TestRawPtrHolder, rawPtr) |
                HELIX_REF_OFFSET_WIDE_BIT,
            LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
#ifdef USES_COMPACT_CLASS_REF
        extern char __scalanative_class_base[];
        Rtti *wideHolderRtti = (Rtti *)(__scalanative_class_base + 5120);
#else
        static Rtti sWideHolderRtti;
        Rtti *wideHolderRtti = &sWideHolderRtti;
#endif
        memset(wideHolderRtti, 0, sizeof(Rtti));
        wideHolderRtti->size = (int32_t)sizeof(TestRawPtrHolder);
        wideHolderRtti->refFieldOffsets = wideHolderOffsets;

        scalanative_GC_add_roots(&sT90HolderRoot, &sT90HolderRoot + 1);
        scalanative_GC_add_roots(&sT90PrevRoot, &sT90PrevRoot + 1);

        test92AllocHolder(wideHolderRtti);
        (void)test92ScrubRegsAndStack(1, 2, 3, 4, 5, 6);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
        test92AssertHolderIsOld();

        // 1a. Failed `atomic_cas_ref` sole-reference Young survival & update.
        uintptr_t xoredOrig1 = test92FailedCasRefIntoOldHolder(92001ULL);
        (void)test92ScrubRegsAndStack(11, 12, 13, 14, 15, 16);
        HelixCollector_CollectYoung(&helixHeap, true);
        test92VerifySurvivedHolderChild(92001ULL, xoredOrig1);

        // 1b. Failed `atomic_cas_intptr` sole-reference Young survival &
        // update.
        uintptr_t xoredOrig2 = test92FailedCasIntptrIntoOldHolder(92002ULL);
        (void)test92ScrubRegsAndStack(21, 22, 23, 24, 25, 26);
        HelixCollector_CollectYoung(&helixHeap, true);
        test92VerifySurvivedHolderChild(92002ULL, xoredOrig2);

        // 1c. SATB pre-write capture when `marking_active != 0` and failed CAS
        //     overwrites an in-heap `*expectedPtr` pointing to a pre-TAMS
        //     unmarked Old object.
        test92AllocPrevRoot(92003ULL);
        (void)test92ScrubRegsAndStack(31, 32, 33, 34, 35, 36);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
        quiesceBgGcBegin();
        TestNode *prevNode = (TestNode *)helixLoadWideRef(&sT90PrevRoot);
        TestRawPtrHolder *holder =
            (TestRawPtrHolder *)helixLoadWideRef(&sT90HolderRoot);
        assert(prevNode != NULL && holder != NULL);
        uint32_t prevReg =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)prevNode);
        uintptr_t savedTams = atomic_load_explicit(
            &helixHeap.regions[prevReg].tams, memory_order_acquire);
        uintptr_t prevTop = atomic_load_explicit(
            &helixHeap.regions[prevReg].top, memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[prevReg].tams, prevTop,
                              memory_order_release);
        if (helixHeap.liveBitmap.words != NULL) {
            HelixBitmap_ClearBitAtomic(
                &helixHeap.liveBitmap,
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)prevNode));
        }

        assert(currentMutatorThread != NULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        uint32_t curEpoch = atomic_load_explicit(&helixHeap.satbHandshakeEpoch,
                                                 memory_order_acquire);
        atomic_store_explicit(&currentMutatorThread->satbAckEpoch, curEpoch,
                              memory_order_release);
        atomic_store_explicit(&currentMutatorThread->satbHasPending, 0U,
                              memory_order_release);
        assert(currentMutatorThread->satb.count == 0U);

        holder->rawPtr = prevNode;
        _Atomic(intptr_t) zeroIntptrSlot;
        atomic_init(&zeroIntptrSlot, 0);
        HelixAtomicRef_t zeroRefSlot;
        atomic_init(&zeroRefSlot, 0U);

        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
            memory_order_release);
        bool casOk1 = scalanative_GC_helix_atomic_cas_intptr(
            (void *)&zeroIntptrSlot, (intptr_t *)&holder->rawPtr, 0, -1, -1,
            false);
        assert(!casOk1 && holder->rawPtr == NULL);
        bool foundIntptrSatb = false;
        for (size_t i = 0U; i < currentMutatorThread->satb.count; i++) {
            if (currentMutatorThread->satb.items[i] == (void *)prevNode) {
                foundIntptrSatb = true;
                break;
            }
        }
        currentMutatorThread->satb.count = 0U;
        atomic_store_explicit(&currentMutatorThread->satbHasPending, 0U,
                              memory_order_release);

        holder->rawPtr = prevNode;
        bool casOk2 = scalanative_GC_helix_atomic_cas_ref(
            (void *)&zeroRefSlot, &holder->rawPtr, NULL, -1, -1, false);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
            memory_order_release);
        assert(!casOk2 && holder->rawPtr == NULL);
        bool foundRefSatb = false;
        for (size_t i = 0U; i < currentMutatorThread->satb.count; i++) {
            if (currentMutatorThread->satb.items[i] == (void *)prevNode) {
                foundRefSatb = true;
                break;
            }
        }
        currentMutatorThread->satb.count = 0U;
        atomic_store_explicit(&currentMutatorThread->satbHasPending, 0U,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.regions[prevReg].tams, savedTams,
                              memory_order_release);
        quiesceBgGcEnd();
        assert(foundIntptrSatb);
        assert(foundRefSatb);

        atomic_store_explicit(&sT90HolderRoot, 0U, memory_order_release);
        atomic_store_explicit(&sT90PrevRoot, 0U, memory_order_release);
        scalanative_GC_remove_roots(&sT90HolderRoot, &sT90HolderRoot + 1);
        scalanative_GC_remove_roots(&sT90PrevRoot, &sT90PrevRoot + 1);
        (void)test92ScrubRegsAndStack(41, 42, 43, 44, 45, 46);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // 2. Coherent `scalanative_GC_get_heap_usage(&total, &freeBytes)` contract.
    {
        size_t total0 = 0U, free0 = 0U;
        scalanative_GC_get_heap_usage(&total0, &free0);
        assert(total0 > 0U);
        assert(free0 <= total0);
        assert(total0 <= scalanative_GC_get_heap_limit());
        size_t used0 = total0 - free0;

        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, false);
        assert(r != NULL);
        size_t total1 = 0U, free1 = 0U;
        scalanative_GC_get_heap_usage(&total1, &free1);
        assert(free1 <= total1);
        assert((total1 - free1) >= used0 + helixHeap.regionSize);

        HelixHeap_FreeRegion(&helixHeap, r->id);
        size_t total2 = 0U, free2 = 0U;
        scalanative_GC_get_heap_usage(&total2, &free2);
        assert(free2 <= total2);
        assert((total2 - free2) == used0);

        // NULL out-pointer tolerance (`(NULL, NULL)`, `(&t, NULL)`, `(NULL,
        // &f)`).
        scalanative_GC_get_heap_usage(NULL, NULL);
        size_t totalOnly = 0U;
        scalanative_GC_get_heap_usage(&totalOnly, NULL);
        assert(totalOnly == total2);
        size_t freeOnly = SIZE_MAX;
        scalanative_GC_get_heap_usage(NULL, &freeOnly);
        assert(freeOnly <= totalOnly);

        // 64-bit clamp before `size_t` cast (guards against 32-bit wraparound
        // when `freeRegionCount * regionSize >= 2^32`).
        HelixHeap *clampHeap = helixTestAllocZeroedHeap();
        mutex_init(&clampHeap->regionLock);
        clampHeap->regionSize = (size_t)262144U;
        atomic_init(&clampHeap->heapCommittedBytes, (size_t)1048576U);
        // 16384 * 262144 == 2^32 (wraps to 0 if cast to 32-bit `size_t` first).
        atomic_init(&clampHeap->freeRegionCount, 16384U);
        size_t clampTotal = 0U, clampFree = 0U;
        HelixHeap_GetUsage(clampHeap, &clampTotal, &clampFree);
        assert(clampTotal == (size_t)1048576U);
        assert(clampFree == (size_t)1048576U);
        HelixHeap_GetUsage(clampHeap, NULL, NULL);
#ifdef _WIN32
        CloseHandle(clampHeap->regionLock);
#else
        pthread_mutex_destroy(&clampHeap->regionLock);
#endif
        free(clampHeap);
    }

    // 3. Cross-platform Stage-2 `DIRTY -> MUZZY -> CLEAN` decay & OS zero-fill
    //    on reuse without software memset (`dirtyLimit == base`).
    if (helixHeap.backingStore == NULL ||
        (helixHeap.backingStore->supportsVirtualOvercommit &&
         helixHeap.backingStore->supportsPageRelease)) {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t ids[64];
        uint32_t count = 0U;
        while (count < 64U && count < committed) {
            HelixRegion *r =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, false);
            if (r == NULL) {
                break;
            }
            uintptr_t b = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, r->id);
            memset((void *)b, 0xA5, 16384U);
            atomic_store_explicit(&r->top, b + 16384U, memory_order_release);
            raiseTestDirtyLimit(r, b + 16384U);
            ids[count++] = r->id;
        }
        assert(count >= 4U);
        uint32_t targetId = ids[0];
        for (uint32_t i = 1U; i < count; i++) {
            if (ids[i] > targetId) {
                targetId = ids[i];
            }
        }

        mutex_lock(&helixHeap.regionLock);
        HelixFreqSketch_Reset(&helixHeap.decayChurnSketch);
        mutex_unlock(&helixHeap.regionLock);
        for (uint32_t i = 0U; i < count; i++) {
            HelixHeap_FreeRegion(&helixHeap, ids[i]);
        }
        mutex_lock(&helixHeap.regionLock);
        HelixHeap_DrainHotFreeMagLocked(&helixHeap);
        mutex_unlock(&helixHeap.regionLock);

        // Aggressive decay promotes free dirty/muzzy regions above warmFloor
        // all the way to Stage-2 CLEAN (`dirtyLimit == base`, removed from
        // `freeMuzzyBitmap` and retained in `freeColdBitmap`).
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        HelixRegion *targetR = &helixHeap.regions[targetId];
        uintptr_t targetBase = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, targetId);
        uint32_t tw = targetId >> 6;
        uint64_t tb = 1ULL << (targetId & 63U);
        if (targetR->decayState == HELIX_REGION_DECAY_CLEAN) {
            mutex_lock(&helixHeap.regionLock);
            assert((helixHeap.freeMuzzyBitmap[tw] & tb) == 0ULL);
            assert((helixHeap.freeColdBitmap[tw] & tb) != 0ULL);
            mutex_unlock(&helixHeap.regionLock);
            assert(atomic_load_explicit(&targetR->dirtyLimit,
                                        memory_order_acquire) == targetBase);

            // Re-allocate until `targetId` is rescued from CLEAN and assert
            // all 16 KiB of previously 0xA5-poisoned memory read back as 0x00.
            uint32_t rescued[128];
            uint32_t rescuedCount = 0U;
            bool gotTarget = false;
            while (rescuedCount < 128U) {
                HelixRegion *ar = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_OLD, 0U, true);
                if (ar == NULL) {
                    break;
                }
                rescued[rescuedCount++] = ar->id;
                if (ar->id == targetId) {
                    gotTarget = true;
                    break;
                }
            }
            assert(gotTarget);
            assert(atomic_load_explicit(&targetR->dirtyLimit,
                                        memory_order_acquire) == targetBase);
            const uint8_t *bytes = (const uint8_t *)targetBase;
            for (size_t k = 0U; k < 16384U; k++) {
                if (bytes[k] != 0U) {
                    fprintf(stderr,
                            "FAIL [Test 92.3]: Stage-2 CLEAN region %u byte "
                            "%zu = 0x%02x (expected 0x00)\n",
                            targetId, k, (unsigned)bytes[k]);
                    abort();
                }
            }
            for (uint32_t i = 0U; i < rescuedCount; i++) {
                HelixHeap_FreeRegion(&helixHeap, rescued[i]);
            }
        }
        quiesceBgGcEnd();
    }

    printf("  [Test 92] PASS (failed-CAS in-heap expectedPtr card+SATB, "
           "coherent get_heap_usage & Stage-2 CLEAN OS zeroing OK)\n");
}

// =============================================================================
// Test 93: Perfetto JSON Exporter, Zero-Fast-Path TLAB Allocation Sampler &
//          On-Demand Retention / Pin Forensics Explainer
// =============================================================================
#if (UINTPTR_MAX == UINT64_MAX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static _Atomic(uintptr_t) sT93ParentRoot = 0U;
static _Atomic(uintptr_t) sT93DirectRoot = 0U;

static NOINLINE uint64_t test93AllocBurst(size_t count) {
    uint64_t sum = 0ULL;
    for (size_t i = 0U; i < count; i++) {
        TestNode *n =
            (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
        assert(n != NULL);
        n->id = (uint64_t)(i + 1U);
        sum += n->id;
    }
    return sum;
}

static NOINLINE size_t test93CheckInteriorStackRetention(uintptr_t rawBase,
                                                         char *buf,
                                                         size_t bufCap) {
    volatile uintptr_t interiorOnStack = rawBase + 8U;
    size_t hits = scalanative_GC_explain_retention((const void *)rawBase, 0U,
                                                   buf, bufCap);
    assert(interiorOnStack == rawBase + 8U);
    return hits;
}
#endif

void test_perfetto_trace_tlab_alloc_sampler_and_retention_forensics(void) {
    printf("[Test 93] Perfetto JSON exporter, zero-fast-path TLAB allocation "
           "sampler & retention forensics...\n");

#if (UINTPTR_MAX == UINT64_MAX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "/tmp";
    }
    char perfettoPath[512];
    char allocPath[512];
    snprintf(perfettoPath, sizeof(perfettoPath),
             "%s/helix_test93_perfetto_%d.json", tmpDir, (int)getpid());
    snprintf(allocPath, sizeof(allocPath), "%s/helix_test93_alloc_%d.prof",
             tmpDir, (int)getpid());
    (void)unlink(perfettoPath);
    (void)unlink(allocPath);

    // 1. Enable Perfetto ring + 1 KiB mean TLAB-boundary allocation sampling.
#if defined(__APPLE__) || defined(__linux__)
    assert(!scalanative_GC_is_perfetto_trace_enabled());
    assert(scalanative_GC_set_perfetto_trace_enabled(true));
    assert(scalanative_GC_is_perfetto_trace_enabled());
#endif

    assert(scalanative_GC_get_alloc_sample_rate() == 0U);
    assert(scalanative_GC_set_alloc_sample_rate(1024U));
    assert(scalanative_GC_get_alloc_sample_rate() == 1024U);

    uint64_t beforeBytes = scalanative_GC_get_current_thread_allocated_bytes();
    uint64_t burstSum = test93AllocBurst(2048U);
    assert(burstSum == (2048ULL * 2049ULL) / 2ULL);

    // Allocate a humongous array while sampling & Perfetto are active, and run
    // Young + Old GC cycles to exercise AlignTlabForSnapshot / RetireBuffers
    // with clamped TLAB limits plus concurrent Old-Mark Perfetto spans.
    size_t humLen = (helixHeap.regionSize / sizeof(HelixRef_t)) + 16U;
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, humLen, sizeof(HelixRef_t));
    assert(hum != NULL);
    uint64_t afterBytes = scalanative_GC_get_current_thread_allocated_bytes();
    size_t expectedMin =
        2048U * Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT) +
        Helix_AlignUp(sizeof(ArrayHeader) + humLen * sizeof(HelixRef_t),
                      HELIX_ALLOC_ALIGNMENT);
    assert(afterBytes - beforeBytes >= (uint64_t)expectedMin);

    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    assert(scalanative_GC_dump_alloc_profile(allocPath));
    assert(scalanative_GC_set_alloc_sample_rate(0U));
    assert(scalanative_GC_get_alloc_sample_rate() == 0U);
    if (currentMutatorThread != NULL) {
        assert(currentMutatorThread->tlabSampleEnd == 0U);
    }

    FILE *afp = fopen(allocPath, "rb");
    assert(afp != NULL);
    char *abuf = (char *)calloc(1U, 65536U);
    assert(abuf != NULL);
    size_t an = fread(abuf, 1U, 65535U, afp);
    fclose(afp);
    (void)unlink(allocPath);
    assert(an > 64U);
    assert(strstr(abuf, "# Helix GC Allocation Profile") != NULL);
#if defined(__linux__)
    assert(strstr(abuf, "# Image: base=0x") != NULL);
#endif
    assert(strstr(abuf, "# Top Allocation Sites:") != NULL);
    assert(strstr(abuf, "totalSamples=") != NULL);
    assert(strstr(abuf, "totalSamples=0,") == NULL);
    free(abuf);

#if defined(__APPLE__) || defined(__linux__)
    assert(scalanative_GC_dump_perfetto_trace(perfettoPath));
    assert(scalanative_GC_set_perfetto_trace_enabled(false));
    assert(!scalanative_GC_is_perfetto_trace_enabled());

    FILE *pfp = fopen(perfettoPath, "rb");
    assert(pfp != NULL);
    char *pbuf = (char *)calloc(1U, 262144U);
    assert(pbuf != NULL);
    size_t pn = fread(pbuf, 1U, 262143U, pfp);
    fclose(pfp);
    (void)unlink(perfettoPath);
    assert(pn > 64U);
    assert(strstr(pbuf, "\"displayTimeUnit\":\"ms\"") != NULL);
    assert(strstr(pbuf, "\"traceEvents\":[") != NULL);
#if defined(__linux__)
    assert(strstr(pbuf, "\"name\":\"thread_name\"") != NULL);
#endif
    assert(strstr(pbuf, "\"HelixSTW_TTSP\"") != NULL);
    assert(strstr(pbuf, "\"HelixSTW_Work\"") != NULL);
    assert(strstr(pbuf, "\"HelixHeap\"") != NULL);
    assert(strstr(pbuf, "\"AllocSample\"") != NULL);
    assert(pbuf[pn - 2U] == ']' || pbuf[pn - 3U] == ']');
    free(pbuf);
#endif

    // 2. On-demand retention & pin forensics explainer across custom roots,
    //    heap parent references, StableRef, scoped pins, and interior stack
    //    words.
    scalanative_GC_add_roots(&sT93ParentRoot, &sT93ParentRoot + 1);
    scalanative_GC_add_roots(&sT93DirectRoot, &sT93DirectRoot + 1);

    TestNode *child =
        (TestNode *)scalanative_GC_alloc(nodeRtti, sizeof(TestNode));
    TestNode *parent =
        (TestNode *)scalanative_GC_alloc(nodeRtti, sizeof(TestNode));
    assert(child != NULL && parent != NULL);
    child->id = 9301ULL;
    parent->id = 9302ULL;
    helixStoreRef((_Atomic(HelixRef_t) *)&parent->next, child);
    helixStoreWideRef(&sT93ParentRoot, parent);
    helixStoreWideRef(&sT93DirectRoot, child);

    void *stable = scalanative_GC_stable_ref_create(child);
    assert(stable != NULL);
    void *pinnedChild = scalanative_GC_pin_scoped(child);
    assert(pinnedChild != NULL);
    uintptr_t childAddr = (uintptr_t)pinnedChild;
    uint32_t childRegion = HelixHeap_RegionIndex(&helixHeap, childAddr);

    char report[8192];
    size_t hits =
        test93CheckInteriorStackRetention(childAddr, report, sizeof(report));
    assert(hits >= 4U);
    assert(strstr(report, "[Helix Forensics]") != NULL);
    assert(strstr(report, "SCOPED_TRANSIENT_PIN") != NULL);
    assert(strstr(report, "ROOT_CUSTOM") != NULL);
    assert(strstr(report, "ROOT_STABLE_REF") != NULL);
    assert(strstr(report, "HEAP_REF") != NULL);
    assert(strstr(report, "ROOT_THREAD_STACK") != NULL);
    assert(strstr(report, "(interior)") != NULL);

    char regionReport[8192];
    size_t regHits = scalanative_GC_explain_region_retention(
        childRegion, regionReport, sizeof(regionReport));
    assert(regHits >= 3U);
    assert(strstr(regionReport, "SCOPED_TRANSIENT_PIN") != NULL);

    scalanative_GC_unpin_scoped(pinnedChild);
    scalanative_GC_stable_ref_dispose(stable);
    atomic_store_explicit(&sT93ParentRoot, 0U, memory_order_release);
    atomic_store_explicit(&sT93DirectRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&sT93ParentRoot, &sT93ParentRoot + 1);
    scalanative_GC_remove_roots(&sT93DirectRoot, &sT93DirectRoot + 1);
    child = NULL;
    parent = NULL;
    pinnedChild = NULL;
    (void)test92ScrubRegsAndStack(91, 92, 93, 94, 95, 96);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
#endif

    printf("  [Test 93] PASS (Perfetto JSON ring, zero-fast-path TLAB "
           "allocation sampler & retention forensics OK)\n");
}

// =============================================================================
// Test 96: Native Memory Footprint Accounting, Three-State Page Ledger,
// Backing Metadata Attribution, Perfetto Counter & Shutdown Zero-Leak Guard
// =============================================================================
void test_native_memory_footprint_accounting_and_zero_leak_guard(void) {
    printf("[Test 96] Native memory footprint accounting, Dirty/Muzzy/Clean "
           "page ledger, metadata breakdown & shutdown zero-leak guard...\n");

    // 1. Trigger Young + Old + Group RSet mapping + aggressive decay so all
    //    metadata categories are non-zero and cold FREE regions transition
    //    into MUZZY / CLEAN states.
    HelixHeap_EnsureYoungMetadata(&helixHeap);
    HelixHeap_EnsureOldMetadata(&helixHeap);
    (void)HelixHeap_EnsureGroupRSet(&helixHeap, 0U);

    // Burst-allocate throwaway medium byte arrays so committed regions expand
    // past the decay warm floor, then collect and aggressively decay twice
    // (Stage-1 DIRTY -> MUZZY, Stage-2 MUZZY -> CLEAN).
    for (uint32_t i = 0U; i < 48U; i++) {
        void *arr = scalanative_GC_alloc_array(byteArrayRtti, 196608U, 1U);
        assert(arr != NULL);
    }
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);

    // 2. Verify every backing mapping has a non-empty static literal tag and
    //    valid category whose sum matches `backingCategoryBytes`.
    uint64_t expectedCatBytes[HELIX_BACKING_CAT_COUNT] = {0};
    assert(helixHeap.backingMappingCount > 0U);
    for (uint32_t i = 0U; i < helixHeap.backingMappingCount; i++) {
        const HelixBackingMapping *m = &helixHeap.backingMappings[i];
        assert(m->alignedAddr != NULL);
        assert(m->size > 0U);
        assert(m->tag != NULL && m->tag[0] != '\0');
        assert((unsigned)m->category < (unsigned)HELIX_BACKING_CAT_COUNT);
        expectedCatBytes[m->category] += (uint64_t)m->size;
    }
    for (uint32_t c = 0U; c < (uint32_t)HELIX_BACKING_CAT_COUNT; c++) {
        assert(atomic_load_explicit(&helixHeap.backingCategoryBytes[c],
                                    memory_order_acquire) ==
               expectedCatBytes[c]);
    }

    // 3. Verify 24-slot snapshot ABI & exact heap conservation invariants.
    int64_t f[HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT];
    memset(f, 0x5A, sizeof(f));
    assert(scalanative_GC_get_native_memory_summary(
        f, HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT));
    assert(!scalanative_GC_get_native_memory_summary(NULL, 8U));
    assert(!scalanative_GC_get_native_memory_summary(f, 0U));

    assert(f[HELIX_MEM_HEAP_RESERVED] >= f[HELIX_MEM_HEAP_COMMITTED]);
    assert(f[HELIX_MEM_HEAP_COMMITTED] > 0LL);
    assert(f[HELIX_MEM_HEAP_USED] >= 0LL);
    assert(f[HELIX_MEM_HEAP_FREE_DIRTY] >= 0LL);
    assert(f[HELIX_MEM_HEAP_FREE_MUZZY] >= 0LL);
    assert(f[HELIX_MEM_HEAP_FREE_CLEAN] >= 0LL);
    assert(f[HELIX_MEM_HEAP_USED] + f[HELIX_MEM_HEAP_FREE_DIRTY] +
               f[HELIX_MEM_HEAP_FREE_MUZZY] + f[HELIX_MEM_HEAP_FREE_CLEAN] ==
           f[HELIX_MEM_HEAP_COMMITTED]);

    // Verify metadata categories are all populated and match backing records.
    assert(f[HELIX_MEM_META_REGION_TABLE] ==
           (int64_t)expectedCatBytes[HELIX_BACKING_CAT_REGION_TABLE]);
    assert(f[HELIX_MEM_META_CARD_TABLES] ==
           (int64_t)expectedCatBytes[HELIX_BACKING_CAT_CARD_TABLES]);
    assert(f[HELIX_MEM_META_BITMAPS] ==
           (int64_t)expectedCatBytes[HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS]);
    assert(f[HELIX_MEM_META_RSETS] ==
           (int64_t)expectedCatBytes[HELIX_BACKING_CAT_REMEMBERED_SETS]);
    assert(f[HELIX_MEM_META_OTHER] ==
           (int64_t)expectedCatBytes[HELIX_BACKING_CAT_OTHER_METADATA]);
    assert(f[HELIX_MEM_META_REGION_TABLE] > 0LL);
    assert(f[HELIX_MEM_META_CARD_TABLES] > 0LL);
    assert(f[HELIX_MEM_META_BITMAPS] > 0LL);
    assert(f[HELIX_MEM_META_RSETS] > 0LL);
    assert(f[HELIX_MEM_META_OTHER] > 0LL);

    // Verify runtime buffer accounting (current & peak).
    assert(f[HELIX_MEM_RUNTIME_BUFFERS_CURRENT] > 0LL);
    assert(f[HELIX_MEM_RUNTIME_BUFFERS_PEAK] >=
           f[HELIX_MEM_RUNTIME_BUFFERS_CURRENT]);
    assert(f[HELIX_MEM_DIAGNOSTICS_CURRENT] >= 0LL);
    assert(f[HELIX_MEM_DIAGNOSTICS_PEAK] >= f[HELIX_MEM_DIAGNOSTICS_CURRENT]);

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // Zones & OS RSS must be populated on MMU platforms.
    assert(f[HELIX_MEM_ZONE_COUNT] >= 0LL);
    assert(f[HELIX_MEM_ZONE_CLAIMED] >= 0LL);
    assert(f[HELIX_MEM_ZONE_RESERVED] >= 0LL);
#if defined(__APPLE__) || defined(__linux__) || defined(_WIN32)
    assert(f[HELIX_MEM_PROCESS_RSS_CURRENT] > 0LL);
    assert(f[HELIX_MEM_PROCESS_RSS_PEAK] >= f[HELIX_MEM_PROCESS_RSS_CURRENT]);
    assert(f[HELIX_MEM_OTHER_NATIVE] >= 0LL);
#endif
#endif

    // Verify bitmap-vs-counter exact parity for MUZZY and CLEAN regions.
    mutex_lock(&helixHeap.regionLock);
    uint32_t bmMuzzy = 0U;
    uint32_t bmClean = 0U;
    uint32_t wordLimit = (HelixHeap_CommittedRegions(&helixHeap) + 63U) >> 6;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t m = helixHeap.freeMuzzyBitmap[w];
        uint64_t c = helixHeap.freeColdBitmap[w];
        bmMuzzy += (uint32_t)HelixSwar_Popcount64(m);
        bmClean += (uint32_t)HelixSwar_Popcount64(c & ~m);
    }
    assert(atomic_load_explicit(&helixHeap.freeMuzzyRegionCount,
                                memory_order_acquire) == bmMuzzy);
    assert(atomic_load_explicit(&helixHeap.freeCleanRegionCount,
                                memory_order_acquire) == bmClean);
    mutex_unlock(&helixHeap.regionLock);

    // 4. Verify pure-stack text report formatter:
    //    (a) Exact 0-tolerance length-query, buffer-boundary, and zero-overrun
    //        contracts using `includeExternalProbes=false` while background
    //        GC, idle decay, and pretouch are quiesced via `gcCycleLock` +
    //        `youngGcBlocked` + `bgOldRunning == false`.
    char detReport[2048];
    char report[2048];
    memset(detReport, 0, sizeof(detReport));
    memset(report, 0, sizeof(report));

    uint32_t bgWaitIters = 0U;
    for (;;) {
        while (atomic_load_explicit(&helixHeap.bgOldRunning,
                                    memory_order_acquire)) {
            assert(++bgWaitIters < 1000000U);
            scalanative_GC_yield();
            thread_yield();
        }
        quiesceBgGcBegin();
        if (!atomic_load_explicit(&helixHeap.bgOldRunning,
                                  memory_order_acquire)) {
            break;
        }
        quiesceBgGcEnd();
        assert(++bgWaitIters < 1000000U);
        scalanative_GC_yield();
        thread_yield();
    }

    size_t detReqLen = HelixFootprint_FormatSummary(NULL, 0U, false);
    assert(detReqLen > 128U && detReqLen + 2U < sizeof(detReport) &&
           detReqLen + 2U < sizeof(report));
    size_t nullCapLen = HelixFootprint_FormatSummary(NULL, 99U, false);
    assert(nullCapLen == detReqLen);
    detReport[0] = 'W';
    size_t zeroCapLen = HelixFootprint_FormatSummary(detReport, 0U, false);
    assert(zeroCapLen == detReqLen && detReport[0] == 'W');

    size_t detWritten =
        HelixFootprint_FormatSummary(detReport, sizeof(detReport), false);
    assert(detWritten == detReqLen);
    assert(strlen(detReport) == detReqLen);
    assert(detReport[detReqLen] == '\0');

    // Exact-fit capacity (`detReqLen + 1`) must copy all bytes with no overrun.
    report[detReqLen + 1U] = 'Z';
    size_t exactWritten =
        HelixFootprint_FormatSummary(report, detReqLen + 1U, false);
    assert(exactWritten == detReqLen);
    assert(report[detReqLen] == '\0' && report[detReqLen + 1U] == 'Z');
    assert(memcmp(report, detReport, detReqLen + 1U) == 0);

    // Off-by-one capacity (`detReqLen`) must truncate to `detReqLen - 1` + NUL.
    report[detReqLen] = 'Q';
    size_t shortWritten =
        HelixFootprint_FormatSummary(report, detReqLen, false);
    assert(shortWritten == detReqLen - 1U);
    assert(report[detReqLen - 1U] == '\0' && report[detReqLen] == 'Q');
    assert(memcmp(report, detReport, detReqLen - 1U) == 0);

    // 1-byte buffer must write only NUL and return 0 without touching byte [1].
    char oneByte[2] = {'X', 'Y'};
    size_t oneWritten = HelixFootprint_FormatSummary(oneByte, 1U, false);
    assert(oneWritten == 0U && oneByte[0] == '\0' && oneByte[1] == 'Y');

    quiesceBgGcEnd();

    //    (b) Live public API (`includeExternalProbes=true`): each call takes
    //        an independent OS RSS / libc snapshot, so assert flake-free
    //        per-call invariants (valid length query, untruncated exact
    //        `strlen` parity, required section headers, and truncation /
    //        zero-overrun safety).
    size_t reqLen = scalanative_GC_format_native_memory_summary(NULL, 0U);
    assert(reqLen > 128U && reqLen + 1U < sizeof(report));
    size_t written =
        scalanative_GC_format_native_memory_summary(report, sizeof(report));
    assert(written > 128U && written + 1U < sizeof(report));
    assert(written == strlen(report) && report[written] == '\0');
    assert(strstr(report, "[Helix Memory Footprint]") != NULL);
    assert(strstr(report, "Heap       :") != NULL);
    assert(strstr(report, "Heap Free  :") != NULL);
    assert(strstr(report, "Metadata   :") != NULL);
    assert(strstr(report, "GC Buffers :") != NULL);
    assert(strstr(report, "Zones/Libc :") != NULL);
    assert(strstr(report, "Process OS :") != NULL);

    // Verify public-API truncation and 1-byte zero-overrun safety.
    char tiny[16];
    size_t tinyLen =
        scalanative_GC_format_native_memory_summary(tiny, sizeof(tiny));
    assert(tinyLen == sizeof(tiny) - 1U && tiny[sizeof(tiny) - 1U] == '\0');
    char oneLive[2] = {'A', 'B'};
    size_t oneLiveWritten =
        scalanative_GC_format_native_memory_summary(oneLive, 1U);
    assert(oneLiveWritten == 0U && oneLive[0] == '\0' && oneLive[1] == 'B');

    // 5. Verify Perfetto + AllocProfile diagnostics byte rise, Perfetto
    //    `HelixNativeMemory` counter emission, and exact return to baseline on
    //    shutdown (prior tests may retain heap-owned `checkmarkInitRoots` /
    //    `stressUniqueTable` until `HelixHeap_Shutdown` in Step 6).
#if (UINTPTR_MAX == UINT64_MAX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&    \
    (defined(__APPLE__) || defined(__linux__))
    HelixAllocProfile_Shutdown();
    HelixTrace_Shutdown();
    uint64_t expectedBaseDiag =
        (uint64_t)(helixHeap.checkmarkInitRootCap * sizeof(uintptr_t));
    if (atomic_load_explicit(&helixHeap.stressUniqueTable,
                             memory_order_acquire) != 0U) {
        expectedBaseDiag +=
            (uint64_t)(HELIX_STRESS_UNIQUE_CAP * sizeof(_Atomic(uint64_t)));
    }
    uint64_t baseDiag =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS);
    assert(baseDiag == expectedBaseDiag);

    assert(scalanative_GC_set_perfetto_trace_enabled(true));
    uint64_t afterPerfetto =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS);
    assert(afterPerfetto >= baseDiag + (uint64_t)(1024U * 64U));

    assert(scalanative_GC_set_alloc_sample_rate(4096U));
    uint64_t afterAllocProf =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS);
    assert(afterAllocProf > afterPerfetto);

    HelixCollector_CollectYoung(&helixHeap, true);

    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char nmPerfPath[512];
    snprintf(nmPerfPath, sizeof(nmPerfPath), "%s/helix_test96_perfetto_%d.json",
             tmpDir, (int)getpid());
    (void)unlink(nmPerfPath);
    assert(scalanative_GC_dump_perfetto_trace(nmPerfPath));

    FILE *pfp = fopen(nmPerfPath, "rb");
    assert(pfp != NULL);
    char *pbuf = (char *)calloc(1U, 262144U);
    assert(pbuf != NULL);
    size_t pn = fread(pbuf, 1U, 262143U, pfp);
    fclose(pfp);
    (void)unlink(nmPerfPath);
    assert(pn > 64U);
    assert(strstr(pbuf, "\"HelixNativeMemory\"") != NULL);
    assert(strstr(pbuf, "\"metaBytes\":") != NULL);
    assert(strstr(pbuf, "\"runtimeBuffersBytes\":") != NULL);
    assert(strstr(pbuf, "\"diagnosticsBytes\":") != NULL);
    assert(strstr(pbuf, "\"heapFreeMuzzyBytes\":") != NULL);
    assert(strstr(pbuf, "\"heapFreeCleanBytes\":") != NULL);
    free(pbuf);

    assert(scalanative_GC_set_alloc_sample_rate(0U));
    assert(scalanative_GC_set_perfetto_trace_enabled(false));
    HelixAllocProfile_Shutdown();
    HelixTrace_Shutdown();
    assert(HelixFootprint_BucketCurrentBytes(
               HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == baseDiag);
    assert(HelixFootprint_BucketPeakBytes(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) >=
           afterAllocProf);
    // Re-init trace cleanly for remaining tests.
    HelixTrace_Init();
#endif

    // 6. Verify deterministic shutdown zero-leak guard across full heap
    //    teardown & re-init (both RUNTIME_BUFFERS and DIAGNOSTIC_BUFFERS must
    //    return to exact 0 bytes when `activeHeaps` reaches 0).
    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           0ULL);
    assert(HelixFootprint_BucketCurrentBytes(
               HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == 0ULL);
    // Summary returns false cleanly while heap is shut down.
    assert(!scalanative_GC_get_native_memory_summary(
        f, HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT));

    // Also verify No-MMU SRAM Arena backing compatibility for metadata ledger.
    const size_t arenaCap = (size_t)4U << 20;
    void *arenaBuf = deviceMemoryAlloc(arenaCap);
    assert(arenaBuf != NULL);
    HelixBackingStore arenaStore;
    HelixBackingArena arena;
    assert(
        HelixBackingStore_InitArena(&arenaStore, &arena, arenaBuf, arenaCap));
    HelixBackingStore_SetDefault(&arenaStore);
    HelixHeap_Init(&helixHeap, 1U << 20, 2U << 20);
    assert(scalanative_GC_get_native_memory_summary(
        f, HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT));
    assert(f[HELIX_MEM_HEAP_RESERVED] == (int64_t)(2U << 20));
    assert(f[HELIX_MEM_META_REGION_TABLE] > 0LL);
    assert(f[HELIX_MEM_META_CARD_TABLES] > 0LL);
    assert(f[HELIX_MEM_META_BITMAPS] > 0LL);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena.activeAllocCount == 0U && arena.usedBytes == 0U);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           0ULL);
    assert(HelixFootprint_BucketCurrentBytes(
               HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == 0ULL);
    deviceMemoryFree(arenaBuf);

    // Restore default OS VM 8M..32M test heap cleanly.
    HelixBackingStore_SetDefault(NULL);
    HelixHeap_Init(&helixHeap, 8U << 20, 32U << 20);
    HelixTrace_Init();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    printf("  [Test 96] PASS (6-dim heap ledger + 5-cat metadata + Perfetto "
           "HelixNativeMemory + SRAM Arena + shutdown 0-byte leak guard OK)\n");
}

// =============================================================================
// Test 98: LAFF-Dual HAF Physical Page Decay, Bidirectional MIMD Active-Pool
// Stripe Contraction, Cgroup/Host Pressure Direct-CLEAN Bypass, and
// committed == minKeep Post-Young-GC Decay Liveness
// =============================================================================
static void test98AssertFreeBitmapParityLocked(const HelixHeap *heap) {
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t muzzyPop = 0U;
    uint32_t cleanPop = 0U;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t mask = (w + 1U == wordLimit && (committed & 63U) != 0U)
                            ? ((1ULL << (committed & 63U)) - 1ULL)
                            : ~0ULL;
        uint64_t mBits = heap->freeMuzzyBitmap[w] & mask;
        uint64_t cBits =
            (heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w]) & mask;
        // Every MUZZY bit must also be set in freeColdBitmap and absent from
        // freeHotBitmap.
        assert((mBits & ~heap->freeColdBitmap[w]) == 0ULL);
        assert(((heap->freeHotBitmap[w] & mask) &
                (heap->freeColdBitmap[w] & mask)) == 0ULL);
        muzzyPop += (uint32_t)__builtin_popcountll(mBits);
        cleanPop += (uint32_t)__builtin_popcountll(cBits);
    }
    assert(atomic_load_explicit(&heap->freeMuzzyRegionCount,
                                memory_order_relaxed) == muzzyPop);
    assert(atomic_load_explicit(&heap->freeCleanRegionCount,
                                memory_order_relaxed) == cleanPop);
}

static void test98SortU32Ascending(uint32_t *arr, uint32_t n) {
    for (uint32_t i = 1U; i < n; i++) {
        uint32_t key = arr[i];
        uint32_t j = i;
        while (j > 0U && arr[j - 1U] > key) {
            arr[j] = arr[j - 1U];
            j--;
        }
        arr[j] = key;
    }
}

NOINLINE void test_haf_decay_mimd_stripe_contraction_and_pressure_bypass(void) {
    printf("[Test 98] LAFF-Dual HAF Decay, Bidirectional MIMD Stripe "
           "Contraction, Cgroup/Host Direct-CLEAN Bypass & minKeep Decay "
           "Liveness...\n");

    // -------------------------------------------------------------------------
    // 1. Bidirectional MIMD active-pool stripe contraction, zero-RFO
    //    anti-sawtooth at maxAllowed, exact reachable-bytes accounting,
    //    in-flight stripeRefillMask guard, and pinned-pool immunity.
    // -------------------------------------------------------------------------
    {
        // 1a. Pure state-step logarithmic convergence: 16 -> 8 -> 4 -> 2 -> 1
        //     in exact 2 * log2(16) = 8 quiet ticks, reset on any contention.
        uint32_t s = 16U;
        uint32_t q = 0U;
        s = HelixActivePool_ComputeNextIdleStripes(s, 0U, q, &q);
        assert(s == 16U && q == 1U);
        // Contention resets quiet ticks without contracting.
        s = HelixActivePool_ComputeNextIdleStripes(s, 1U, q, &q);
        assert(s == 16U && q == 0U);
        const uint32_t expectedSeq[4] = {8U, 4U, 2U, 1U};
        for (int step = 0; step < 4; step++) {
            s = HelixActivePool_ComputeNextIdleStripes(s, 0U, q, &q);
            assert(q == 1U);
            s = HelixActivePool_ComputeNextIdleStripes(s, 0U, q, &q);
            assert(s == expectedSeq[step] && q == 0U);
        }
        // Single-tick threshold (`requiredQuietTicks == 0` -> clamped to 1).
        q = 0U;
        assert(HelixActivePool_ComputeNextIdleStripesEx(4U, 0U, q, 0U, &q) ==
                   2U &&
               q == 0U);

        // 1b. Lock-free runtime pool with 8 real committed YOUNG regions.
        quiesceBgGcBegin();
        HelixRegion *poolRegs[8];
        size_t regRem[8];
        for (int i = 0; i < 8; i++) {
            poolRegs[i] =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, false);
            assert(poolRegs[i] != NULL);
            uintptr_t base = HelixRegion_Base(
                helixHeap.heapBase, helixHeap.regionShift, poolRegs[i]->id);
            uintptr_t end = base + helixHeap.regionSize;
            size_t bump = (size_t)(i + 1) * 4096U;
            atomic_store_explicit(&poolRegs[i]->top, base + bump,
                                  memory_order_release);
            regRem[i] = (size_t)(end - (base + bump));
        }

        HelixActiveRegionPool pool;
        HelixActivePool_Init(&pool);
        atomic_store_explicit(&pool.stripeCount, 8U, memory_order_release);
        for (int i = 0; i < 8; i++) {
            atomic_store_explicit(&pool.slots[i], poolRegs[i]->id,
                                  memory_order_release);
        }
        size_t sum8 = 0U, sum4 = 0U, sum2 = 0U, sum1 = regRem[0];
        for (int i = 0; i < 8; i++) {
            sum8 += regRem[i];
            if (i < 4)
                sum4 += regRem[i];
            if (i < 2)
                sum2 += regRem[i];
        }
        assert(HelixActivePool_TotalRemainingBytes(&helixHeap, &pool) == sum8);

        // Anti-sawtooth at `maxAllowed`: mock a 1 GiB / 256-region heap where
        // MUTATOR_YOUNG maxAllowed == 8. Calling NoteContention while already
        // saturated at 8 must mark `contentionActive = 1` before returning
        // early so sustained load never sawtooth-contracts.
        HelixHeap *mockCap = helixTestAllocZeroedHeap();
        mockCap->regionShift = 22U; // 4 MiB regions
        atomic_init(&mockCap->committedRegions, 256U);
        assert(HelixActivePool_MaxStripesFor(mockCap, &pool, 256U) == 8U);
        HelixActivePool_NoteContention(mockCap, &pool, 2U);
        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               8U);
        assert(atomic_load_explicit(&pool.idleQuietTicks,
                                    memory_order_relaxed) == 0U);
        HelixActivePool_NoteContention(mockCap, &pool, 2U);
        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               8U);
        free(mockCap);

        // In-flight `stripeRefillMask` suppresses contraction.
        atomic_store_explicit(&pool.stripeRefillMask, (1U << 7),
                              memory_order_release);
        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               8U);
        atomic_store_explicit(&pool.stripeRefillMask, 0U, memory_order_release);

        // Quiet contraction 8 -> 4 -> 2 -> 1 with upper-slot clearing and
        // exact reachable-bytes tracking.
        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               8U);
        assert(HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               4U);
        for (int i = 0; i < 4; i++) {
            assert(atomic_load_explicit(&pool.slots[i], memory_order_acquire) ==
                   poolRegs[i]->id);
        }
        for (int i = 4; i < 8; i++) {
            assert(atomic_load_explicit(&pool.slots[i], memory_order_acquire) ==
                   UINT32_MAX);
        }
        assert(HelixActivePool_TotalRemainingBytes(&helixHeap, &pool) == sum4);

        // Deferred sweep skips a retired slot locked by `stripeRefillMask` and
        // clears it once the lock bit is released.
        atomic_store_explicit(&pool.slots[5], poolRegs[5]->id,
                              memory_order_release);
        atomic_store_explicit(&pool.stripeRefillMask, (1U << 5),
                              memory_order_release);
        assert(!HelixActivePool_SweepRetiredSlots(&pool, 4U));
        assert(atomic_load_explicit(&pool.slots[5], memory_order_acquire) ==
               poolRegs[5]->id);
        atomic_store_explicit(&pool.stripeRefillMask, 0U, memory_order_release);
        assert(HelixActivePool_SweepRetiredSlots(&pool, 4U));
        assert(atomic_load_explicit(&pool.slots[5], memory_order_acquire) ==
               UINT32_MAX);

        // 4 -> 2 -> 1.
        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               2U);
        assert(atomic_load_explicit(&pool.slots[2], memory_order_acquire) ==
               UINT32_MAX);
        assert(atomic_load_explicit(&pool.slots[3], memory_order_acquire) ==
               UINT32_MAX);
        assert(HelixActivePool_TotalRemainingBytes(&helixHeap, &pool) == sum2);

        assert(!HelixActivePool_ContractOnIdle(&pool));
        assert(HelixActivePool_ContractOnIdle(&pool));
        assert(atomic_load_explicit(&pool.stripeCount, memory_order_acquire) ==
               1U);
        assert(atomic_load_explicit(&pool.slots[1], memory_order_acquire) ==
               UINT32_MAX);
        assert(HelixActivePool_TotalRemainingBytes(&helixHeap, &pool) == sum1);
        assert(!HelixActivePool_ContractOnIdle(&pool));

        // Pinned pool is strictly immune to idle contraction.
        HelixActiveRegionPool pinnedPool;
        HelixActivePool_InitPinned(&pinnedPool);
        atomic_store_explicit(&pinnedPool.stripeCount, 4U,
                              memory_order_release);
        for (int i = 0; i < 4; i++) {
            atomic_store_explicit(&pinnedPool.slots[i], poolRegs[i]->id,
                                  memory_order_release);
        }
        for (int t = 0; t < 6; t++) {
            assert(!HelixActivePool_ContractOnIdle(&pinnedPool));
        }
        assert(atomic_load_explicit(&pinnedPool.stripeCount,
                                    memory_order_acquire) == 4U);
        for (int i = 0; i < 4; i++) {
            assert(atomic_load_explicit(&pinnedPool.slots[i],
                                        memory_order_acquire) ==
                   poolRegs[i]->id);
        }

        // Live `HelixMemoryControl_OnIdleTick` contracts activeYoungPool &
        // activeOldCopyPool when idle.
        atomic_store_explicit(&helixHeap.activeYoungPool.stripeCount, 4U,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeYoungPool.contentionActive, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.activeYoungPool.contentionCounter, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.activeYoungPool.idleQuietTicks, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.activeOldCopyPool.stripeCount, 2U,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeOldCopyPool.contentionActive, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.activeOldCopyPool.contentionCounter,
                              0U, memory_order_relaxed);
        atomic_store_explicit(&helixHeap.activeOldCopyPool.idleQuietTicks, 0U,
                              memory_order_relaxed);
        HelixMemoryControl_OnIdleTick(&helixHeap);
        HelixMemoryControl_OnIdleTick(&helixHeap);
        assert(atomic_load_explicit(&helixHeap.activeYoungPool.stripeCount,
                                    memory_order_acquire) == 2U);
        assert(atomic_load_explicit(&helixHeap.activeOldCopyPool.stripeCount,
                                    memory_order_acquire) == 1U);
        HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
        HelixActivePool_ResetAll(&helixHeap.activeOldCopyPool);

        for (int i = 0; i < 8; i++) {
            HelixHeap_FreeRegion(&helixHeap, poolRegs[i]->id);
        }
        quiesceBgGcEnd();
    }

    // -------------------------------------------------------------------------
    // 2. Pure Cgroup/Host Pressure Direct-CLEAN Bypass Boundary Matrix
    // -------------------------------------------------------------------------
    {
        const uint32_t pms[6] = {100U, 239U, 240U, 349U, 350U, 800U};
        for (int i = 0; i < 6; i++) {
            uint32_t pm = pms[i];
            // mode == 0 (disabled MUZZY): always bypasses to CLEAN.
            assert(HelixMemoryControl_ShouldBypassMuzzyPure(0, false, pm));
            assert(HelixMemoryControl_ShouldBypassMuzzyPure(0, true, pm));
            // mode == 1 (forced MUZZY): never bypasses.
            assert(!HelixMemoryControl_ShouldBypassMuzzyPure(1, false, pm));
            assert(!HelixMemoryControl_ShouldBypassMuzzyPure(1, true, pm));
            // mode == -1 (auto) matches ShouldBypassMuzzyStage:
            bool expHost = (pm < HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
            bool expCg = (pm < HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE);
            assert(HelixMemoryControl_ShouldBypassMuzzyPure(-1, false, pm) ==
                   expHost);
            assert(HelixMemoryControl_ShouldBypassMuzzyStage(pm, false) ==
                   expHost);
            assert(HelixMemoryControl_ShouldBypassMuzzyPure(-1, true, pm) ==
                   expCg);
            assert(HelixMemoryControl_ShouldBypassMuzzyStage(pm, true) ==
                   expCg);
        }
    }

    // -------------------------------------------------------------------------
    // 3. LAFF-Dual Highest-Address-First (HAF) Stage-1 & Stage-2 Decay,
    //    Bitmap-Counter Parity, Explicit `SetMuzzyDecayMode(0)` Direct-CLEAN,
    //    and Auto `< 24%` Pressure 1-Tick Bypass
    // -------------------------------------------------------------------------
    {
        quiesceBgGcBegin();
        size_t savedMinHeap = helixHeap.minHeapSize;
        HelixPowerMode savedPower = helixHeap.powerMode;
        helixHeap.powerMode = HELIX_POWER_MODE_PERFORMANCE;

        // Ensure >= 64 committed regions so we have plenty of headroom above
        // `warmFloor` (8) and `minSafeFree` (6) to observe bounded maxBatch=16
        // partial decay in strict HAF order.
        uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
        if (curComm < 64U && helixHeap.maxRegions >= 64U) {
            assert(HelixHeap_TryGrow(&helixHeap, 64U - curComm));
        }
        curComm = HelixHeap_CommittedRegions(&helixHeap);
        assert(curComm >= 48U);
        helixHeap.minHeapSize = (size_t)8U * helixHeap.regionSize;
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_seq_cst);

        // Start from all-CLEAN baseline so only our 32 test regions are DIRTY.
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        mutex_lock(&helixHeap.regionLock);
        HelixFreqSketch_Reset(&helixHeap.decayChurnSketch);
        test98AssertFreeBitmapParityLocked(&helixHeap);
        mutex_unlock(&helixHeap.regionLock);

        // Force MUZZY enabled so host RAM never alters Stage-1 MUZZY ordering.
        HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, 1);

        uint32_t ids[32];
        for (uint32_t i = 0U; i < 32U; i++) {
            HelixRegion *r =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, false);
            assert(r != NULL);
            uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                              helixHeap.regionShift, r->id);
            atomic_store_explicit(&r->dirtyLimit, base + 8192U,
                                  memory_order_release);
            ids[i] = r->id;
        }
        test98SortU32Ascending(ids, 32U);
        for (uint32_t i = 0U; i < 32U; i++) {
            HelixHeap_FreeRegion(&helixHeap, ids[i]);
            assert(helixHeap.regions[ids[i]].decayState ==
                   HELIX_REGION_DECAY_DIRTY);
        }

        // Advance non-aggressive ticks until the first Stage-1 expiry batch
        // fires (bounded at maxBatch=16 out of 24 excess dirty regions).
        uint32_t decayedStage1 = 0U;
        for (int tick = 0; tick < 4 && decayedStage1 == 0U; tick++) {
            HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
            for (uint32_t i = 0U; i < 32U; i++) {
                if (helixHeap.regions[ids[i]].decayState !=
                    HELIX_REGION_DECAY_DIRTY) {
                    decayedStage1++;
                }
            }
        }
        assert(decayedStage1 == 16U);
        uint32_t maxStillDirtyId = 0U;
        uint32_t minDecayedId = UINT32_MAX;
        for (uint32_t i = 0U; i < 32U; i++) {
            uint32_t id = ids[i];
            if (helixHeap.regions[id].decayState == HELIX_REGION_DECAY_DIRTY) {
                if (id > maxStillDirtyId) {
                    maxStillDirtyId = id;
                }
            } else {
                if (id < minDecayedId) {
                    minDecayedId = id;
                }
            }
        }
        // Strict HAF prefix-majorization: every still-DIRTY region has strictly
        // smaller ID than every decayed region!
        assert(maxStillDirtyId < minDecayedId);
        mutex_lock(&helixHeap.regionLock);
        test98AssertFreeBitmapParityLocked(&helixHeap);
        mutex_unlock(&helixHeap.regionLock);

        // Stage-2 HAF (`MUZZY -> CLEAN`): run 1 more tick so the remaining 8
        // rescheduled excess DIRTY regions also become MUZZY (total >= 20
        // MUZZY regions), set uniform `idleCycles = 3`, then run 1 tick and
        // assert ONLY the 16 HIGHEST-ID MUZZY regions promote to CLEAN while
        // the lower-ID MUZZY regions remain MUZZY!
        HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
        uint32_t muzzyIds[32];
        uint32_t muzzyCount = 0U;
        mutex_lock(&helixHeap.regionLock);
        for (uint32_t i = 0U; i < 32U; i++) {
            HelixRegion *r = &helixHeap.regions[ids[i]];
            if (r->decayState == HELIX_REGION_DECAY_MUZZY) {
                r->idleCycles = 3U;
                muzzyIds[muzzyCount++] = ids[i];
            }
        }
        test98AssertFreeBitmapParityLocked(&helixHeap);
        mutex_unlock(&helixHeap.regionLock);
        // Probe whether this kernel/emulator zeroes anonymous pages on
        // `MADV_DONTNEED` (mirrors
        // `HelixDecay.c:helixLinuxMadviseDontNeedZeroes`: true on native
        // Linux/macOS/Windows; false under `NO_MMU`, `mmap` failure, or
        // user-mode QEMU where `HelixDecay.c` intentionally preserves
        // `dirtyLimit` and stays in `MUZZY` for memory safety).
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
        bool osSupportsZeroingClean = false;
#elif defined(__linux__)
        bool osSupportsZeroingClean = false;
        {
            long ps = sysconf(_SC_PAGESIZE);
            size_t pageSz =
                (ps > 0 && (size_t)ps >= sizeof(uint64_t)) ? (size_t)ps : 4096U;
            size_t probeSz = 2U * pageSz;
            void *probe = mmap(NULL, probeSz, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (probe != MAP_FAILED) {
                volatile uint64_t *w = (volatile uint64_t *)probe;
                size_t pageWords = pageSz / sizeof(uint64_t);
                size_t lastIdx = (probeSz / sizeof(uint64_t)) - 1U;
                w[0] = 0xCAFEBABEDEADBEEFULL;
                w[pageWords - 1U] = 0xCAFEBABEDEADBEEFULL;
                w[pageWords] = 0xCAFEBABEDEADBEEFULL;
                w[lastIdx] = 0xCAFEBABEDEADBEEFULL;
                int mrc = madvise(probe, probeSz, MADV_DONTNEED);
                osSupportsZeroingClean =
                    (mrc == 0 && w[0] == 0ULL && w[pageWords - 1U] == 0ULL &&
                     w[pageWords] == 0ULL && w[lastIdx] == 0ULL);
                munmap(probe, probeSz);
            }
        }
#else
        bool osSupportsZeroingClean = true;
#endif
        if (muzzyCount > 16U) {
            HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
            uint32_t promotedClean = 0U;
            uint32_t maxStillMuzzy = 0U;
            uint32_t minPromotedClean = UINT32_MAX;
            for (uint32_t i = 0U; i < muzzyCount; i++) {
                uint32_t id = muzzyIds[i];
                if (helixHeap.regions[id].decayState ==
                    HELIX_REGION_DECAY_CLEAN) {
                    promotedClean++;
                    if (id < minPromotedClean) {
                        minPromotedClean = id;
                    }
                } else if (helixHeap.regions[id].decayState ==
                           HELIX_REGION_DECAY_MUZZY) {
                    if (id > maxStillMuzzy) {
                        maxStillMuzzy = id;
                    }
                }
            }
            if (osSupportsZeroingClean) {
                assert(promotedClean == 16U);
                assert(maxStillMuzzy < minPromotedClean);
            } else {
                // Non-zeroing emulator: must stay MUZZY with dirtyLimit intact.
                assert(promotedClean == 0U);
                for (uint32_t i = 0U; i < muzzyCount; i++) {
                    uint32_t id = muzzyIds[i];
                    uintptr_t base = HelixRegion_Base(
                        helixHeap.heapBase, helixHeap.regionShift, id);
                    assert(helixHeap.regions[id].decayState ==
                           HELIX_REGION_DECAY_MUZZY);
                    assert(
                        atomic_load_explicit(&helixHeap.regions[id].dirtyLimit,
                                             memory_order_acquire) > base);
                }
            }
            mutex_lock(&helixHeap.regionLock);
            test98AssertFreeBitmapParityLocked(&helixHeap);
            mutex_unlock(&helixHeap.regionLock);
        }

        // Explicit `SetMuzzyDecayMode(0)`: Stage-1 expiry transitions excess
        // DIRTY regions directly to CLEAN (`dirtyLimit == base`,
        // `freeMuzzyRegionCount == 0`, exact `freeCleanRegionCount` increment)
        // on all OSes that support zeroing CLEAN promotion (native Linux,
        // macOS, Windows).
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        bool osPromotesClean =
            (atomic_load_explicit(&helixHeap.freeMuzzyRegionCount,
                                  memory_order_acquire) == 0U);
        if (osPromotesClean) {
            HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, 0);
            mutex_lock(&helixHeap.regionLock);
            HelixFreqSketch_Reset(&helixHeap.decayChurnSketch);
            mutex_unlock(&helixHeap.regionLock);

            uint32_t cleanIds[20];
            for (uint32_t i = 0U; i < 20U; i++) {
                HelixRegion *r = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_YOUNG, 0, false);
                assert(r != NULL);
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, r->id);
                atomic_store_explicit(&r->dirtyLimit, base + 8192U,
                                      memory_order_release);
                cleanIds[i] = r->id;
            }
            test98SortU32Ascending(cleanIds, 20U);
            for (uint32_t i = 0U; i < 20U; i++) {
                HelixHeap_FreeRegion(&helixHeap, cleanIds[i]);
            }
            uint32_t cleanBefore = atomic_load_explicit(
                &helixHeap.freeCleanRegionCount, memory_order_acquire);
            uint32_t directCleanCount = 0U;
            for (int tick = 0; tick < 4 && directCleanCount == 0U; tick++) {
                HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
                for (uint32_t i = 0U; i < 20U; i++) {
                    if (helixHeap.regions[cleanIds[i]].decayState ==
                        HELIX_REGION_DECAY_CLEAN) {
                        directCleanCount++;
                    }
                }
            }
            assert(directCleanCount > 0U);
            assert(atomic_load_explicit(&helixHeap.freeMuzzyRegionCount,
                                        memory_order_acquire) == 0U);
            assert(atomic_load_explicit(&helixHeap.freeCleanRegionCount,
                                        memory_order_acquire) ==
                   cleanBefore + directCleanCount);
            for (uint32_t i = 0U; i < 20U; i++) {
                HelixRegion *r = &helixHeap.regions[cleanIds[i]];
                if (r->decayState == HELIX_REGION_DECAY_CLEAN) {
                    uintptr_t base = HelixRegion_Base(
                        helixHeap.heapBase, helixHeap.regionShift, cleanIds[i]);
                    assert(atomic_load_explicit(&r->dirtyLimit,
                                                memory_order_acquire) == base);
                }
            }
            mutex_lock(&helixHeap.regionLock);
            test98AssertFreeBitmapParityLocked(&helixHeap);
            mutex_unlock(&helixHeap.regionLock);

            // Auto-mode `< 24%` host-pressure 1-tick bypass: BOTH fresh excess
            // DIRTY regions above warmFloor AND fresh `idleCycles == 0` MUZZY
            // regions drop to CLEAN in a SINGLE non-aggressive tick while
            // lowest warmFloor DIRTY regions stay hot.
            HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
            HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, 1);
            uint32_t pIds[16];
            for (uint32_t i = 0U; i < 16U; i++) {
                HelixRegion *r = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_YOUNG, 0, false);
                assert(r != NULL);
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, r->id);
                atomic_store_explicit(&r->dirtyLimit, base + 8192U,
                                      memory_order_release);
                pIds[i] = r->id;
            }
            test98SortU32Ascending(pIds, 16U);
            for (uint32_t i = 0U; i < 16U; i++) {
                HelixHeap_FreeRegion(&helixHeap, pIds[i]);
            }
            // Let the top 8 excess regions enter MUZZY first
            // (with idleCycles==0).
            uint32_t muzzySeeded = 0U;
            for (int tick = 0; tick < 4 && muzzySeeded == 0U; tick++) {
                HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
                for (uint32_t i = 0U; i < 16U; i++) {
                    if (helixHeap.regions[pIds[i]].decayState ==
                        HELIX_REGION_DECAY_MUZZY) {
                        muzzySeeded++;
                    }
                }
            }
            assert(muzzySeeded > 0U);
            // Now dirty & free 2 more fresh regions (above warmFloor) so we
            // have BOTH fresh DIRTY excess AND fresh MUZZY (`idleCycles == 0`).
            uint32_t freshDirty[2];
            for (int k = 0; k < 2; k++) {
                HelixRegion *r = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_YOUNG, 0, false);
                assert(r != NULL);
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, r->id);
                atomic_store_explicit(&r->dirtyLimit, base + 8192U,
                                      memory_order_release);
                freshDirty[k] = r->id;
            }
            for (int k = 0; k < 2; k++) {
                HelixHeap_FreeRegion(&helixHeap, freshDirty[k]);
            }
            // Switch back to auto (-1) and inject cached 18% free host RAM
            // (< 24%).
            HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, -1);
            atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 180U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.lastHostMemProbeNs,
                                  Time_current_nanos(), memory_order_release);
            // Single non-aggressive tick must drain BOTH excess DIRTY and MUZZY
            // directly to CLEAN while keeping the lowest warmFloor DIRTY
            // regions!
            HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
            assert(atomic_load_explicit(&helixHeap.freeMuzzyRegionCount,
                                        memory_order_acquire) == 0U);
            uint32_t keptWarmDirty = 0U;
            for (uint32_t i = 0U; i < 8U; i++) {
                if (helixHeap.regions[pIds[i]].decayState ==
                    HELIX_REGION_DECAY_DIRTY) {
                    keptWarmDirty++;
                }
            }
            assert(keptWarmDirty == 8U);
            mutex_lock(&helixHeap.regionLock);
            test98AssertFreeBitmapParityLocked(&helixHeap);
            mutex_unlock(&helixHeap.regionLock);
        }
        HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, -1);

        // Reset cached memory probe & restore settings.
        atomic_store_explicit(&helixHeap.memCtrl.lastHostMemProbeNs, 0ULL,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 1000U,
                              memory_order_relaxed);
        helixHeap.minHeapSize = savedMinHeap;
        helixHeap.powerMode = savedPower;
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_seq_cst);
        quiesceBgGcEnd();
    }

    // -------------------------------------------------------------------------
    // 4. `committed == minKeep` Decay Liveness (Eco & Elastic minKeep) vs
    //    Fixed-Cap Performance Zero-Decayable Preservation
    // -------------------------------------------------------------------------
    {
        quiesceBgGcBegin();
        size_t savedMinHeap = helixHeap.minHeapSize;
        size_t savedMaxHeap = helixHeap.maxHeapSize;
        HelixPowerMode savedPower = helixHeap.powerMode;

        // Clean slate, then dirty `dirtyTarget` DISTINCT regions (allocated
        // together before freeing so LAFF hot reuse does not alias them).
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
        size_t commBytes = (size_t)comm * helixHeap.regionSize;
        uint32_t dirtyTarget = (comm / 2U) + 6U;
        if (dirtyTarget < 24U) {
            dirtyTarget = 24U;
        }
        assert(dirtyTarget + 4U < comm);
        uint32_t *dIds =
            (uint32_t *)malloc((size_t)dirtyTarget * sizeof(uint32_t));
        assert(dIds != NULL);
        for (uint32_t i = 0U; i < dirtyTarget; i++) {
            HelixRegion *r =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, false);
            assert(r != NULL);
            uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                              helixHeap.regionShift, r->id);
            atomic_store_explicit(&r->dirtyLimit, base + 8192U,
                                  memory_order_release);
            dIds[i] = r->id;
        }
        for (uint32_t i = 0U; i < dirtyTarget; i++) {
            HelixHeap_FreeRegion(&helixHeap, dIds[i]);
        }
        free(dIds);

        // 4a. Fixed-cap PERFORMANCE (`min == max == committed`) must keep
        //     `HasDecayableFreeRegions == false` (zero unnecessary oldBgThread
        //     spawns on fixed-cap performance servers).
        helixHeap.powerMode = HELIX_POWER_MODE_PERFORMANCE;
        helixHeap.minHeapSize = commBytes;
        helixHeap.maxHeapSize = commBytes;
        assert(!HelixHeap_HasDecayableFreeRegions(&helixHeap));

        // 4b. Fixed-cap ECO mode with `committed == minKeep`: warmFloor is
        //     `usedR * 1.25 + 4` (~4 < dirtyTarget) ->
        //     `HasDecayableFreeRegions` MUST be true!
        helixHeap.powerMode = HELIX_POWER_MODE_ECO;
        assert(HelixHeap_HasDecayableFreeRegions(&helixHeap));

        // 4c. Elastic PERFORMANCE with `committed == minKeep` and
        //     `minHeapSize < maxHeapSize`: warmFloor is `comm / 2` (<
        //     dirtyTarget) -> `HasDecayableFreeRegions` MUST be true!
        helixHeap.powerMode = HELIX_POWER_MODE_PERFORMANCE;
        helixHeap.minHeapSize = commBytes;
        helixHeap.maxHeapSize = savedMaxHeap > commBytes
                                    ? savedMaxHeap
                                    : (commBytes + 8U * helixHeap.regionSize);
        assert(HelixHeap_HasDecayableFreeRegions(&helixHeap));

        // 4d. Exercise the real post-Young-GC coordinator path in
        //     `HelixWorkers.c` while `committed == minKeep` (elastic
        //     PERFORMANCE `min == committed < max` where `warmFloor = comm/2
        //     < dirtyTarget`) and verify `oldBgThread` transitions
        //     `UNINIT -> RUNNING` without needing any Old GC!
        uint64_t youngBefore =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t oldBefore =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        assert(atomic_load_explicit(&helixHeap.oldBgInitState,
                                    memory_order_acquire) == HELIX_BG_UNINIT);
        quiesceBgGcEnd();

        // Allocate transient Young garbage and request async Young GC via
        // `bgThread`.
        for (int i = 0; i < 64; i++) {
            ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 4096, 1);
            assert(arr != NULL);
            ((uint8_t *)(arr + 1))[0] = (uint8_t)i;
        }
        HelixHeap_RequestAsyncGC(&helixHeap, true, false);
        for (int spin = 0; spin < 200; spin++) {
            if (atomic_load_explicit(&helixHeap.youngGcCount,
                                     memory_order_acquire) > youngBefore) {
                break;
            }
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Unmanaged);
#ifdef _WIN32
            Sleep(5);
#else
            struct timespec ts = {0, 5000000L};
            nanosleep(&ts, NULL);
#endif
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Managed);
        }
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) > youngBefore);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == oldBefore);
        // Wait briefly for `bgThread`'s post-Young-GC block to start
        // `oldBgThread` (now no longer blocked by `committedNow > minKeep`).
        for (int spin = 0; spin < 100; spin++) {
            if (atomic_load_explicit(&helixHeap.oldBgInitState,
                                     memory_order_acquire) ==
                HELIX_BG_RUNNING) {
                break;
            }
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Unmanaged);
#ifdef _WIN32
            Sleep(5);
#else
            struct timespec ts = {0, 5000000L};
            nanosleep(&ts, NULL);
#endif
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Managed);
        }
        assert(atomic_load_explicit(&helixHeap.oldBgInitState,
                                    memory_order_acquire) == HELIX_BG_RUNNING);

        // Shut down cleanly (joining the newly spawned `oldBgThread` and
        // verifying 0-byte native footprint leak) before restoring the default
        // 8M..32M test heap so startup-immutable config fields never race with
        // `oldBgThread` under TSan.
        resetCurrentMutatorForHeapReinit();
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        HelixHeap_Shutdown(&helixHeap);
        assert(HelixFootprint_BucketCurrentBytes(
                   HELIX_FOOTPRINT_RUNTIME_BUFFERS) == 0ULL);
        HelixHeap_Init(&helixHeap, savedMinHeap, savedMaxHeap);
        helixHeap.powerMode = savedPower;
        HelixMemoryControl_SetMuzzyDecayMode(&helixHeap, -1);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    }

    printf("  [Test 98] PASS (LAFF-HAF Stage-1/2 decay + bitmap parity + "
           "bidirectional MIMD stripe contraction + anti-sawtooth + cgroup/"
           "host direct-CLEAN bypass + minKeep post-Young decay OK)\n");
}

// =============================================================================
// Test 99: Exit Diagnostics atexit() Flush (Perfetto, AllocProfile, Memory
// Footprint), Bounded Timeouts, AB-BA Safepoint Safety, Once-Latch & Fork
// Silence
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test99BgStwArgs {
    _Atomic(bool) started;
    _Atomic(bool) enteredStw;
    _Atomic(bool) completed;
} Test99BgStwArgs;

static void *test99BgStwWorker(void *arg) {
    Test99BgStwArgs *st = (Test99BgStwArgs *)arg;
    atomic_store_explicit(&st->started, true, memory_order_release);
    HelixSynchronizer_AcquireBlocking(false);
    atomic_store_explicit(&st->enteredStw, true, memory_order_release);
    HelixSynchronizer_Release(false);
    atomic_store_explicit(&st->completed, true, memory_order_release);
    return NULL;
}
#endif

static size_t test99CountOccurrences(const char *haystack, const char *needle) {
    size_t count = 0U;
    size_t nlen = strlen(needle);
    if (haystack == NULL || nlen == 0U) {
        return 0U;
    }
    const char *p = haystack;
    while ((p = strstr(p, needle)) != NULL) {
        count++;
        p += nlen;
    }
    return count;
}

static size_t test99ReadTextFile(const char *path, char *buf, size_t cap) {
    if (buf != NULL && cap > 0U) {
        buf[0] = '\0';
    }
    FILE *fp = fopen(path, "rb");
    if (fp == NULL) {
        return 0U;
    }
    size_t n = fread(buf, 1U, cap - 1U, fp);
    buf[n] = '\0';
    fclose(fp);
    return n;
}

NOINLINE void test_exit_diagnostics_atexit_flush_and_fork_safety(void) {
    printf("[Test 99] Exit diagnostics atexit() flush (Perfetto, AllocProfile, "
           "Memory Footprint), AB-BA safety & fork silence...\n");

#if defined(_WIN32) || defined(SCALANATIVE_GC_HELIX_NO_MMU)
    printf("  [Test 99] SKIP (POSIX fd/fork capture)\n");
    return;
#else
    quiesceBgGcBegin();
    quiesceBgGcEnd();
    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char perfPath[512];
    char allocPath[512];
    char stderrPath[512];
    char forkStderrPath[512];
    int pidVal = (int)getpid();
    snprintf(perfPath, sizeof(perfPath), "%s/helix_test99_perfetto_%d.json",
             tmpDir, pidVal);
    snprintf(allocPath, sizeof(allocPath), "%s/helix_test99_alloc_%d.txt",
             tmpDir, pidVal);
    snprintf(stderrPath, sizeof(stderrPath), "%s/helix_test99_stderr_%d.log",
             tmpDir, pidVal);
    snprintf(forkStderrPath, sizeof(forkStderrPath),
             "%s/helix_test99_fork_stderr_%d.log", tmpDir, pidVal);
    (void)unlink(perfPath);
    (void)unlink(allocPath);
    (void)unlink(stderrPath);
    (void)unlink(forkStderrPath);

    // 1. Arm all three exit diagnostics via env vars, exercise allocations +
    //    Young GC, then invoke `HelixHeap_FlushDiagnosticsOnExit()` from a
    //    Managed thread while a background STW is trying to acquire safepoint
    //    (verifies AB-BA deadlock freedom + exact 1x flush without freeing
    //    live diagnostic buffers).
    setenv("GC_HELIX_MEMORY_SUMMARY_ON_EXIT", "1", 1);
    setenv("GC_HELIX_PERFETTO_PATH", perfPath, 1);
    setenv("GC_HELIX_ALLOC_PROFILE_PATH", allocPath, 1);
    setenv("GC_HELIX_ALLOC_SAMPLE_BYTES", "4096", 1);

    HelixFootprint_ResetExitPrintLatch();
    HelixAllocProfile_InitFromEnv();
    HelixTrace_Init();

    assert(HelixFootprint_HasPendingExitPrint());
#if (UINTPTR_MAX == UINT64_MAX) && (defined(__APPLE__) || defined(__linux__))
    assert(HelixTrace_HasPendingAutoDump());
    assert(HelixAllocProfile_HasPendingAutoDump());
#endif

    for (int i = 0; i < 64; i++) {
        TestNode *n = allocNode(99000 + i);
        assert(n != NULL);
    }
    HelixCollector_CollectYoung(&helixHeap, true);

    fflush(stderr);
    int savedStderr = dup(STDERR_FILENO);
    assert(savedStderr >= 0);
    int capFd = open(stderrPath, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    assert(capFd >= 0);
    int dupRc = dup2(capFd, STDERR_FILENO);
    assert(dupRc >= 0);
    close(capFd);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    Test99BgStwArgs bgArgs;
    atomic_init(&bgArgs.started, false);
    atomic_init(&bgArgs.enteredStw, false);
    atomic_init(&bgArgs.completed, false);
    pthread_t bgTid;
    int ptRc = pthread_create(&bgTid, NULL, test99BgStwWorker, &bgArgs);
    assert(ptRc == 0);
    while (!atomic_load_explicit(&bgArgs.started, memory_order_acquire) ||
           !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_acquire)) {
        thread_yield();
    }
    assert(!atomic_load_explicit(&bgArgs.enteredStw, memory_order_acquire));
    uint64_t t0 = Time_current_millis();
#endif

    HelixHeap_FlushDiagnosticsOnExit();
    assert(HelixMutatorThread_IsAtSafepoint(currentMutatorThread));

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    pthread_join(bgTid, NULL);
    uint64_t elapsedMs = Time_current_millis() - t0;
    assert(atomic_load_explicit(&bgArgs.enteredStw, memory_order_acquire));
    assert(atomic_load_explicit(&bgArgs.completed, memory_order_acquire));
    assert(elapsedMs < 1000ULL);
#endif

    fflush(stderr);
    dupRc = dup2(savedStderr, STDERR_FILENO);
    assert(dupRc >= 0);
    close(savedStderr);

    HelixMutatorThread_Admit(currentMutatorThread);

    char *buf = (char *)calloc(1U, 262144U);
    assert(buf != NULL);
    size_t errLen = test99ReadTextFile(stderrPath, buf, 262144U);
    assert(errLen > 32U);
    assert(test99CountOccurrences(buf, "[Helix Memory Footprint]") == 1U);
    assert(!HelixFootprint_HasPendingExitPrint());

#if (UINTPTR_MAX == UINT64_MAX) && (defined(__APPLE__) || defined(__linux__))
    size_t perfLen = test99ReadTextFile(perfPath, buf, 262144U);
    assert(perfLen > 64U);
    assert(strstr(buf, "\"traceEvents\"") != NULL);
    assert(strstr(buf, "\"HelixSTW_Work\"") != NULL);
    assert(strstr(buf, "\"HelixNativeMemory\"") != NULL);
    assert(!HelixTrace_HasPendingAutoDump());
    // Buffers must remain live after atexit flush (daemon threads may still
    // run).
    assert(HelixTrace_IsPerfettoEnabled());

    size_t allocLen = test99ReadTextFile(allocPath, buf, 262144U);
    assert(allocLen > 32U);
    assert(strstr(buf, "# Helix GC Allocation Profile") != NULL);
    assert(!HelixAllocProfile_HasPendingAutoDump());
    assert(HelixAllocProfile_IsEnabled());
#endif

    // Verify surviving mutator / GC activity after flush has zero UAF.
    for (int i = 0; i < 32; i++) {
        TestNode *n = allocNode(99500 + i);
        assert(n != NULL);
    }
    HelixCollector_CollectYoung(&helixHeap, true);

    // 2. Verify second atexit flush AND subsequent `HelixHeap_Shutdown` emit
    //    zero duplicate summaries / zero re-dumps, and still hit 0-byte leak
    //    guard upon full shutdown.
    (void)unlink(perfPath);
    (void)unlink(allocPath);
    (void)unlink(stderrPath);

    fflush(stderr);
    savedStderr = dup(STDERR_FILENO);
    assert(savedStderr >= 0);
    capFd = open(stderrPath, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    assert(capFd >= 0);
    dupRc = dup2(capFd, STDERR_FILENO);
    assert(dupRc >= 0);
    close(capFd);

    HelixHeap_FlushDiagnosticsOnExit();
    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);

    fflush(stderr);
    dupRc = dup2(savedStderr, STDERR_FILENO);
    assert(dupRc >= 0);
    close(savedStderr);

    size_t dupErrLen = test99ReadTextFile(stderrPath, buf, 262144U);
    assert(test99CountOccurrences(buf, "[Helix Memory Footprint]") == 0U);
    (void)dupErrLen;
    assert(access(perfPath, F_OK) != 0);
    assert(access(allocPath, F_OK) != 0);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           0ULL);
    assert(HelixFootprint_BucketCurrentBytes(
               HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == 0ULL);

    // Restore default 8M..32M test heap for Subtest 3 and remaining tests.
    unsetenv("GC_HELIX_MEMORY_SUMMARY_ON_EXIT");
    unsetenv("GC_HELIX_PERFETTO_PATH");
    unsetenv("GC_HELIX_ALLOC_PROFILE_PATH");
    unsetenv("GC_HELIX_ALLOC_SAMPLE_BYTES");
    HelixHeap_Init(&helixHeap, 8U << 20, 32U << 20);
    HelixTrace_Init();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

#if !defined(HELIX_TEST_HAS_TSAN)
    // 3. Real POSIX `fork()` child calling `exit(0)` must NOT run parent's
    //    inherited exit dumps or print parent's memory footprint summary (in
    //    both MT and ST POSIX builds via owner-PID guard + AfterForkChild).
    setenv("GC_HELIX_MEMORY_SUMMARY_ON_EXIT", "1", 1);
    setenv("GC_HELIX_PERFETTO_PATH", perfPath, 1);
    setenv("GC_HELIX_ALLOC_PROFILE_PATH", allocPath, 1);
    setenv("GC_HELIX_ALLOC_SAMPLE_BYTES", "4096", 1);
    HelixFootprint_ResetExitPrintLatch();
    HelixAllocProfile_InitFromEnv();
    HelixTrace_Init();
    for (int i = 0; i < 16; i++) {
        (void)allocNode(99900 + i);
    }
    HelixCollector_CollectYoung(&helixHeap, true);
    (void)unlink(perfPath);
    (void)unlink(allocPath);
    (void)unlink(forkStderrPath);

    quiesceBgGcBegin();
    quiesceBgGcEnd();
    fflush(NULL);
    pid_t child = fork();
    assert(child >= 0);
    if (child == 0) {
        int cfd = open(forkStderrPath, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (cfd >= 0) {
            (void)dup2(cfd, STDERR_FILENO);
            close(cfd);
        }
        exit(0);
    }
    int status = 0;
    pid_t waited = waitpid(child, &status, 0);
    assert(waited == child);
    assert(WIFEXITED(status));
    (void)test99ReadTextFile(forkStderrPath, buf, 262144U);
#if defined(HELIX_TEST_HAS_ASAN_OR_LSAN)
    // In a POSIX fork() child, AfterForkChild intentionally drops pointers to
    // parent-owned diagnostic buffers without calling non-async-signal-safe
    // free(). When exit(0) runs under LeakSanitizer, LSan's exit check flags
    // those inherited buffers after atexit handlers complete; tolerate only an
    // LSan-only non-zero exit while still rejecting any AddressSanitizer error.
    assert(strstr(buf, "ERROR: AddressSanitizer:") == NULL);
    assert(WEXITSTATUS(status) == 0 ||
           strstr(buf, "ERROR: LeakSanitizer:") != NULL);
#else
    assert(WEXITSTATUS(status) == 0);
#endif
    assert(access(perfPath, F_OK) != 0);
    assert(access(allocPath, F_OK) != 0);
    assert(test99CountOccurrences(buf, "[Helix Memory Footprint]") == 0U);

    // Cleanly tear down parent's re-armed diagnostic buffers without leaving
    // env vars or extra allocations behind for later tests.
    unsetenv("GC_HELIX_MEMORY_SUMMARY_ON_EXIT");
    unsetenv("GC_HELIX_PERFETTO_PATH");
    unsetenv("GC_HELIX_ALLOC_PROFILE_PATH");
    unsetenv("GC_HELIX_ALLOC_SAMPLE_BYTES");
    HelixAllocProfile_Shutdown();
    HelixTrace_Shutdown();
    (void)unlink(perfPath);
    (void)unlink(allocPath);
    HelixTrace_Init();
#endif

    free(buf);
    (void)unlink(perfPath);
    (void)unlink(allocPath);
    (void)unlink(stderrPath);
    (void)unlink(forkStderrPath);
    printf(
        "  [Test 99] PASS (atexit flush for Perfetto/AllocProfile/Footprint, "
        "AB-BA deadlock-free safepoint transition, once-latch & fork() "
        "silence OK)\n");
#endif
}

// =============================================================================
// Test 100: Baseline SSE2 64-bit InHeapMask4/8 Parity, Demand-Armed STW Trap
//          Quiescent/Active Handshake & Young-GC-Draining Full-STW OOM Abort
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test100YoungDrainArgs {
    HelixHeap *heap;
    atomic_bool started;
} Test100YoungDrainArgs;

static void *test100SimulatedYoungDrainThread(void *raw) {
    Test100YoungDrainArgs *a = (Test100YoungDrainArgs *)raw;
    atomic_store_explicit(&a->started, true, memory_order_release);
    // Wait briefly until `CollectFullSTWOnOOM` blocks new Young GCs and enters
    // `helix_waitYoungGcIdle`, then release the transient To-Space reserve and
    // finish the simulated Young GC.
    for (int i = 0; i < 200; i++) {
        if (atomic_load_explicit(&a->heap->youngGcBlocked,
                                 memory_order_acquire)) {
            break;
        }
#ifdef _WIN32
        Sleep(1);
#else
        struct timespec ts = {0, 200000L};
        nanosleep(&ts, NULL);
#endif
    }
    atomic_store_explicit(&a->heap->activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    atomic_store_explicit(&a->heap->youngGcActive, false, memory_order_release);
    HelixHeap_NotifyGcProgress(a->heap);
    return NULL;
}

typedef struct Test100TrapWorkerArgs {
    atomic_int *readyCount;
    atomic_bool *stopFlag;
    atomic_int *inManagedCS;
    uint64_t *managedWord;
} Test100TrapWorkerArgs;

static void *test100DemandTrapMutator(void *raw) {
    Test100TrapWorkerArgs *a = (Test100TrapWorkerArgs *)raw;
    volatile word_t anchor = 0;
    assert(HelixMutatorThread_Init((word_t **)&anchor));
    MutatorThread *self = currentMutatorThread;
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_release);
    uint64_t iter = 0ULL;
    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        // Alternate between active Managed loops (exercising trap arming) and
        // Unmanaged->Admit transitions (exercising seq_cst CAS Dekker).
        atomic_store_explicit(a->inManagedCS, 1, memory_order_relaxed);
        (*a->managedWord)++;
        atomic_store_explicit(a->inManagedCS, 0, memory_order_relaxed);
        scalanative_GC_yield();
        if ((iter & 7U) == 0U) {
            HelixMutatorThread_SwitchState(self,
                                           GC_MutatorThreadState_Unmanaged);
            HelixMutatorThread_Admit(self);
        }
        iter++;
    }
    HelixMutatorThread_Delete(self);
    return NULL;
}
#endif

NOINLINE void test_demand_trap_arm_sse2_filter_and_young_oom_abort(void) {
    printf("[Test 100] Baseline SSE2 64-bit InHeapMask4/8 Parity, Demand-Armed "
           "STW Trap & Young-GC-Draining OOM Abort...\n");

    // -------------------------------------------------------------------------
    // 1. Exhaustive edge-case parity between HelixSimd_InHeapMask4/8 and
    //    scalar HelixSwar_InHeapMask4/8 (including signed 32-bit half boundary
    //    `0x7FFFFFFF / 0x80000000`, 4 GiB boundary, zero-size, and wraparound).
    // -------------------------------------------------------------------------
    const struct {
        uintptr_t base;
        size_t size;
    } ranges[] = {
        {(uintptr_t)0x10000000U, (size_t)0x04000000U},
        {(uintptr_t)0x10000000U, (size_t)0U},
        {(uintptr_t)0x00010000U, (size_t)0x7FFFFFFFU},
        {(uintptr_t)0x00010000U, (size_t)0x80000000U},
        {(uintptr_t)0x00010000U, (size_t)0x80000001U},
#if UINTPTR_MAX == UINT64_MAX
        {(uintptr_t)0x00007F0000000000ULL, (size_t)0x00000000FFFFFFFFULL},
        {(uintptr_t)0x00007F0000000000ULL, (size_t)0x0000000100000000ULL},
        {(uintptr_t)0x00007F0000000000ULL, (size_t)0x0000000100000001ULL},
        {(uintptr_t)0x00007F007FFFFFFFULL, (size_t)0x0000000180000001ULL},
        {(uintptr_t)0xFFFFFFFFFFF00000ULL, (size_t)0x0000000000080000ULL},
        {(uintptr_t)0x0000000000000001ULL, (size_t)0xFFFFFFFFFFFFFFFEULL},
#endif
    };
    const size_t numRanges = sizeof(ranges) / sizeof(ranges[0]);
    for (size_t r = 0U; r < numRanges; r++) {
        uintptr_t base = ranges[r].base;
        size_t size = ranges[r].size;
        uintptr_t candidates[16] = {
            (uintptr_t)0U,
            (uintptr_t)(base - 1U),
            base,
            (uintptr_t)(base + 1U),
            (uintptr_t)(base + (size > 0U ? (size - 1U) : 0U)),
            (uintptr_t)(base + size),
            (uintptr_t)(base + size + 1U),
            (uintptr_t)(base + (uintptr_t)0x7FFFFFFFU),
            (uintptr_t)(base + (uintptr_t)0x80000000U),
            (uintptr_t)(base + (uintptr_t)0x80000001U),
            (uintptr_t)(base + (uintptr_t)0xFFFFFFFFU),
            (uintptr_t)UINTPTR_MAX,
            (uintptr_t)(UINTPTR_MAX - 1U),
            (uintptr_t)0xDEADBEEFU,
            (uintptr_t)(base ^ (uintptr_t)0x80000000U),
            (uintptr_t)(base + (size >> 1)),
        };
        for (size_t off = 0U; off <= 8U; off++) {
            uint32_t simd8 =
                HelixSimd_InHeapMask8(&candidates[off], base, size);
            uint32_t swar8 =
                HelixSwar_InHeapMask8(&candidates[off], base, size);
            assert(simd8 == swar8);
            uint32_t simd4 =
                HelixSimd_InHeapMask4(&candidates[off], base, size);
            uint32_t swar4 =
                HelixSwar_InHeapMask4(&candidates[off], base, size);
            assert(simd4 == swar4);
        }
        // All-miss cache line (exercises SSE2 zero-hit early exit).
        uintptr_t allZero[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        assert(HelixSimd_InHeapMask8(allZero, base, size) ==
               HelixSwar_InHeapMask8(allZero, base, size));
    }

    // -------------------------------------------------------------------------
    // 2. Demand-armed STW trap: quiescent skip + active Managed stop exclusion.
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    for (int i = 0; i < 16; i++) {
        HelixSynchronizer_AcquireBlocking(true);
        HelixSynchronizer_Release(true);
    }
    quiesceBgGcEnd();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        atomic_int readyCount;
        atomic_bool stopFlag;
        atomic_int inManagedCS[2];
        uint64_t managedWord[2] = {0ULL, 0ULL};
        uint64_t lastSeen[2] = {0ULL, 0ULL};
        atomic_init(&readyCount, 0);
        atomic_init(&stopFlag, false);
        atomic_init(&inManagedCS[0], 0);
        atomic_init(&inManagedCS[1], 0);
        pthread_t workers[2];
        Test100TrapWorkerArgs wargs[2];
        for (int i = 0; i < 2; i++) {
            wargs[i].readyCount = &readyCount;
            wargs[i].stopFlag = &stopFlag;
            wargs[i].inManagedCS = &inManagedCS[i];
            wargs[i].managedWord = &managedWord[i];
            assert(pthread_create(&workers[i], NULL, test100DemandTrapMutator,
                                  &wargs[i]) == 0);
        }
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        while (atomic_load_explicit(&readyCount, memory_order_acquire) < 2) {
            thread_yield();
        }
        HelixMutatorThread_Admit(currentMutatorThread);
        for (int round = 0; round < 32; round++) {
            HelixSynchronizer_AcquireBlocking(true);
            for (int i = 0; i < 2; i++) {
                assert(atomic_load_explicit(&inManagedCS[i],
                                            memory_order_relaxed) == 0);
                uint64_t v = managedWord[i];
                assert(v >= lastSeen[i]);
                lastSeen[i] = v;
            }
            HelixSynchronizer_Release(true);
            thread_yield();
        }
        atomic_store_explicit(&stopFlag, true, memory_order_release);
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        for (int i = 0; i < 2; i++) {
            assert(pthread_join(workers[i], NULL) == 0);
        }
        HelixMutatorThread_Admit(currentMutatorThread);
    }

    // -------------------------------------------------------------------------
    // 3. `HelixCollector_CollectFullSTWOnOOM` drains an in-flight Young GC and
    //    aborts Full-STW escalation once Young GC releases its To-Space
    //    reserve and exposes free headroom above `MinFreeReserveRegions`.
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    uint32_t freeNow =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    uint32_t baseMinFree = HelixHeap_MinFreeReserveRegions(&helixHeap);
    bool runDrainTest = (freeNow > baseMinFree);
    uint64_t fullBefore =
        atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
    if (runDrainTest) {
        atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve,
                              freeNow + 4U, memory_order_release);
        atomic_store_explicit(&helixHeap.youngGcActive, true,
                              memory_order_release);
    }
    quiesceBgGcEnd();
    if (runDrainTest) {
        Test100YoungDrainArgs drainArgs = {.heap = &helixHeap};
        atomic_init(&drainArgs.started, false);
        pthread_t drainTid;
        assert(pthread_create(&drainTid, NULL, test100SimulatedYoungDrainThread,
                              &drainArgs) == 0);
        while (
            !atomic_load_explicit(&drainArgs.started, memory_order_acquire)) {
            thread_yield();
        }
        bool ranFull =
            HelixCollector_CollectFullSTWOnOOM(&helixHeap, fullBefore);
        assert(!ranFull);
        assert(atomic_load_explicit(&helixHeap.fullGcCount,
                                    memory_order_acquire) == fullBefore);
        assert(!atomic_load_explicit(&helixHeap.youngGcBlocked,
                                     memory_order_acquire));
        assert(pthread_join(drainTid, NULL) == 0);
    }
#endif

    printf("  [Test 100] PASS (baseline SSE2 64-bit InHeapMask4/8 parity + "
           "demand-armed STW trap quiescent/active exclusion + Young-GC-"
           "draining OOM Full-STW abort OK)\n");
}

// =============================================================================
// Test 121: SATB Ragged-Handshake Fallback CSV/Stderr Parity & Cumulative
//           Young-GC Promotion Summary Telemetry (`satb_fallback`,
//           `gc_summary`)
// =============================================================================
static NOINLINE void test121BuildUnpinnedChain(_Atomic(uintptr_t) *holderSlot) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *holder = allocNode(121000ULL);
    atomic_store(holderSlot, (uintptr_t)holder);
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *prev = holder;
    for (int c = 0; c < 32; c++) {
        TestNode *child = allocNode(121010ULL + (uint64_t)c);
        helixStoreRef(&prev->next, child);
        scalanative_GC_helix_card_fast(&prev->next);
        prev = child;
    }
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

NOINLINE void test_satb_fallback_and_cumulative_yc_csv_telemetry(void) {
    printf("[Test 122] SATB fallback CSV/stderr parity & cumulative Young "
           "promotion telemetry...\n");
    if (getenv("GC_STATS_FILE") != NULL) {
        printf("  SKIP (GC_STATS_FILE is set in environment)\n");
        return;
    }

    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char csvPath[512];
    char errPath[512];
    snprintf(csvPath, sizeof(csvPath), "%s/helix_test121_stats_%lu.csv", tmpDir,
             (unsigned long)process_getid());
    snprintf(errPath, sizeof(errPath), "%s/helix_test121_stderr_%lu.log",
             tmpDir, (unsigned long)process_getid());

    uint64_t ycBefore =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    uint64_t promoBefore = atomic_load_explicit(&helixHeap.totalPromotedBytes,
                                                memory_order_acquire);
    uint64_t fbBefore = atomic_load_explicit(&helixHeap.satbRaggedFallbacks,
                                             memory_order_acquire);

    assert(HelixSynchronizer_OpenStatsFile(csvPath));

    static _Atomic(uintptr_t) t121Roots[4];
    for (int i = 0; i < 4; i++) {
        atomic_store(&t121Roots[i], 0U);
    }
    scalanative_GC_add_roots(&t121Roots[0], &t121Roots[4]);

#ifndef _WIN32
    char savedDiagUs[64] = {0};
    char savedYcAll[64] = {0};
    bool hadDiagUs = false;
    bool hadYcAll = false;
    const char *prevDiagUs = getenv("GC_HELIX_DIAG_STW_US");
    if (prevDiagUs != NULL) {
        hadDiagUs = true;
        snprintf(savedDiagUs, sizeof(savedDiagUs), "%s", prevDiagUs);
    }
    const char *prevYcAll = getenv("GC_HELIX_DIAG_YC_ALL");
    if (prevYcAll != NULL) {
        hadYcAll = true;
        snprintf(savedYcAll, sizeof(savedYcAll), "%s", prevYcAll);
    }

    fflush(stderr);
    int savedStderrFd = dup(STDERR_FILENO);
    assert(savedStderrFd >= 0);
    int capFd = open(errPath, O_WRONLY | O_CREAT | O_TRUNC, 0666);
    assert(capFd >= 0);
    assert(dup2(capFd, STDERR_FILENO) >= 0);
    close(capFd);

    // Enable diagnostic gate with a high STW threshold (1000 ms) and default
    // GC_HELIX_DIAG_YC_ALL=0 so fast Young cycles remain quiet while SATB
    // fallback diagnostics remain active.
    assert(setenv("GC_HELIX_DIAG_STW_US", "1000000", 1) == 0);
    assert(setenv("GC_HELIX_DIAG_YC_ALL", "0", 1) == 0);
    HelixSynchronizer_ReloadDiagEnv();
#endif

    // 1. Allocate a rooted holder in its own region, retire TLAB, and link an
    //    unpinned child chain in a fresh Young region so Young GCs evacuate
    //    and copy-promote the unpinned children into Old regions.
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    test121BuildUnpinnedChain(&t121Roots[0]);
    scrubStackFrame();
    for (int y = 0; y < 5; y++) {
        HelixMutatorThread_RetireBuffers(self);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(121100ULL + (uint64_t)y);
        HelixMutatorThread_RetireBuffers(self);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
    }

#ifndef _WIN32
    // 2. Enable explicit opt-in GC_HELIX_DIAG_YC_ALL=1 for 1 fast Young cycle
    //    and verify [HELIX_DIAG_YC] emits cumulative yc= & totalPromoKB=.
    assert(setenv("GC_HELIX_DIAG_YC_ALL", "1", 1) == 0);
    HelixSynchronizer_ReloadDiagEnv();
    HelixMutatorThread_RetireBuffers(self);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(121200ULL);
    HelixMutatorThread_RetireBuffers(self);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(setenv("GC_HELIX_DIAG_YC_ALL", "0", 1) == 0);
    HelixSynchronizer_ReloadDiagEnv();
#endif

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 3. Deterministically trigger 1 ragged SATB handshake fallback via an
    //    already-Unmanaged mutator holding a pending SATB entry.
    quiesceBgGcBegin();
    uintptr_t liveMasked =
        test83PrepareMaskedOldWeakTarget(&t121Roots[2], 121300ULL);
    scrubStackFrame();

    Test83UnmgdSatbCtx uCtx;
    uCtx.maskedTarget = liveMasked;
    uCtx.peerThread = NULL;
    atomic_init(&uCtx.parked, false);
    atomic_init(&uCtx.release, false);
    pthread_t uThread;
    assert(pthread_create(&uThread, NULL, test83UnmanagedSatbThread, &uCtx) ==
           0);
    while (!atomic_load_explicit(&uCtx.parked, memory_order_acquire)) {
        Helix_MicroYield();
    }
    quiesceBgGcEnd();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    atomic_store_explicit(&uCtx.release, true, memory_order_release);
    assert(pthread_join(uThread, NULL) == 0);
#endif

    HelixSynchronizer_FlushStatsOnExit();
    HelixMutatorThread_Admit(currentMutatorThread);

#ifndef _WIN32
    fflush(stderr);
    assert(dup2(savedStderrFd, STDERR_FILENO) >= 0);
    close(savedStderrFd);
    if (hadDiagUs) {
        (void)setenv("GC_HELIX_DIAG_STW_US", savedDiagUs, 1);
    } else {
        (void)unsetenv("GC_HELIX_DIAG_STW_US");
    }
    if (hadYcAll) {
        (void)setenv("GC_HELIX_DIAG_YC_ALL", savedYcAll, 1);
    } else {
        (void)unsetenv("GC_HELIX_DIAG_YC_ALL");
    }
    HelixSynchronizer_ReloadDiagEnv();
#endif

    uint64_t ycAfter =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    uint64_t promoAfter = atomic_load_explicit(&helixHeap.totalPromotedBytes,
                                               memory_order_acquire);
    uint64_t fbAfter = atomic_load_explicit(&helixHeap.satbRaggedFallbacks,
                                            memory_order_acquire);
    assert(ycAfter >= ycBefore + 4ULL);
    assert(promoAfter > promoBefore);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(fbAfter == fbBefore + 1ULL);
#endif

    // Verify CSV contains matching satb_fallback and gc_summary,young_gc rows.
    FILE *cf = fopen(csvPath, "r");
    assert(cf != NULL);
    size_t csvSatbRows = 0U;
    bool sawSummary = false;
    unsigned long long sumYc = 0ULL;
    unsigned long long sumPromo = 0ULL;
    unsigned long long sumFb = 0ULL;
    char line[512];
    while (fgets(line, sizeof(line), cf) != NULL) {
        if (strncmp(line, "satb_fallback,old_mark_predrain,", 32) == 0) {
            csvSatbRows++;
        } else if (strncmp(line, "gc_summary,young_gc,", 20) == 0) {
            unsigned long long ts = 0ULL, c1 = 0ULL, c2 = 0ULL, c3 = 0ULL;
            int matched =
                sscanf(line + 20, "%llu,%llu,%llu,%llu", &ts, &c1, &c2, &c3);
            assert(matched == 4);
            sawSummary = true;
            if (c1 > sumYc)
                sumYc = c1;
            if (c2 > sumPromo)
                sumPromo = c2;
            if (c3 > sumFb)
                sumFb = c3;
        }
    }
    fclose(cf);
    remove(csvPath);

    assert(sawSummary);
    assert(sumYc == (unsigned long long)ycAfter);
    assert(sumPromo == (unsigned long long)promoAfter);
    assert(sumFb == (unsigned long long)fbAfter);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(csvSatbRows == 1U);
#endif

#ifndef _WIN32
    FILE *ef = fopen(errPath, "r");
    assert(ef != NULL);
    size_t stderrSatbRows = 0U;
    size_t stderrYcRows = 0U;
    bool sawYcCumulativeFields = false;
    while (fgets(line, sizeof(line), ef) != NULL) {
        if (strstr(line, "[HELIX_DIAG_SATB] fallback=1") != NULL) {
            stderrSatbRows++;
        }
        if (strstr(line, "[HELIX_DIAG_YC]") != NULL) {
            stderrYcRows++;
            if (strstr(line, "yc=") != NULL &&
                strstr(line, "totalPromoKB=") != NULL) {
                sawYcCumulativeFields = true;
            }
        }
    }
    fclose(ef);
    remove(errPath);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(stderrSatbRows == csvSatbRows);
#endif
    assert(stderrYcRows >= 1U);
    assert(sawYcCumulativeFields);
#endif

    for (int i = 0; i < 4; i++) {
        atomic_store(&t121Roots[i], 0U);
    }
    scalanative_GC_remove_roots(&t121Roots[0], &t121Roots[4]);
    scrubStackFrame();

    printf("  [Test 122] PASS (CSV satb_fallbacks=%zu == stderr, gc_summary "
           "yc=%llu totalPromotedBytes=%llu verified)\n",
           csvSatbRows, sumYc, sumPromo);
}

NOINLINE void test_symmetric_cas_stale_expected_and_offheap_slots(void) {
    printf("[Test 134] Symmetric CAS stale expected, off-heap slot retry & "
           "canonical witness (wide + ref)...\n");

    static _Atomic(uintptr_t) casRoots[7];
    for (int i = 0; i < 7; i++) {
        atomic_init(&casRoots[i], 0U);
    }
    scalanative_GC_add_roots(&casRoots[0], &casRoots[7]);

    // Allocate and tenure long-lived To-Space targets, desired node, and
    // in-heap slot holders so their regions are disjoint from fresh Young
    // From-Space nodes.
    TestNode *toA = allocNode(134001ULL);
    TestNode *toB = allocNode(134002ULL);
    TestNode *desired = allocNode(134003ULL);
    TestNode *refHolder = allocNode(134004ULL);
    TestRawPtrHolder *wideHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(toA && toB && desired && refHolder && wideHolder);
    wideHolder->rawPtr = NULL;

    helixStoreWideRef(&casRoots[0], toA);
    helixStoreWideRef(&casRoots[1], toB);
    helixStoreWideRef(&casRoots[2], desired);
    helixStoreWideRef(&casRoots[3], refHolder);
    helixStoreWideRef(&casRoots[4], wideHolder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    toA = (TestNode *)helixLoadWideRef(&casRoots[0]);
    toB = (TestNode *)helixLoadWideRef(&casRoots[1]);
    desired = (TestNode *)helixLoadWideRef(&casRoots[2]);
    refHolder = (TestNode *)helixLoadWideRef(&casRoots[3]);
    wideHolder = (TestRawPtrHolder *)helixLoadWideRef(&casRoots[4]);
    assert(toA && toB && desired && refHolder && wideHolder);

    TestNode *fromA = allocNode(134011ULL);
    TestNode *fromB = allocNode(134012ULL);
    assert(fromA && fromB);
    helixStoreWideRef(&casRoots[5], fromA);
    helixStoreWideRef(&casRoots[6], fromB);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    uint32_t regA = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fromA);
    uint32_t regB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fromB);
    assert(regA != HelixHeap_RegionIndex(&helixHeap, (uintptr_t)toA));
    assert(regB != HelixHeap_RegionIndex(&helixHeap, (uintptr_t)toB));

    quiesceBgGcBegin();

    uintptr_t savedHdrA = HelixObject_LoadHeaderAcquire((Object *)fromA);
    uintptr_t savedHdrB = HelixObject_LoadHeaderAcquire((Object *)fromB);
    uint8_t savedCsetA = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[regA], memory_order_relaxed);
    uint8_t savedCsetB = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[regB], memory_order_relaxed);
    uint8_t savedEvac = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        memory_order_relaxed);

    atomic_store_explicit((_Atomic(uintptr_t) *)&fromA->header,
                          (uintptr_t)toA | HELIX_FORWARDING_TAG,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uintptr_t) *)&fromB->header,
                          (uintptr_t)toB | HELIX_FORWARDING_TAG,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regA],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regB],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

    // 1. Asymmetric stale `origExpected = fromA` against an already-healed
    //    in-heap slot holding `toA`: BOTH `atomic_cas_intptr` (wide) and
    //    `atomic_cas_ref` (compressed/wide) must canonicalize `origExpected`
    //    and succeed without overwriting `*expectedPtr`.
    {
        wideHolder->rawPtr = toA;
        intptr_t expWide = (intptr_t)(uintptr_t)fromA;
        bool okWide = scalanative_GC_helix_atomic_cas_intptr(
            &wideHolder->rawPtr, &expWide, (intptr_t)(uintptr_t)desired, -1, -1,
            false);
        assert(okWide);
        assert(wideHolder->rawPtr == desired);
        assert(expWide == (intptr_t)(uintptr_t)fromA);

        helixRawStoreField(&refHolder->next, toA);
        void *expRef = (void *)fromA;
        bool okRef = scalanative_GC_helix_atomic_cas_ref(
            &refHolder->next, &expRef, desired, -1, -1, false);
        assert(okRef);
        assert(helixRawLoadField(&refHolder->next) == desired);
        assert(expRef == (void *)fromA);
    }

    // 2. Classic in-heap stale slot (`*slot = fromA`, `origExpected = toA`):
    //    must self-heal `*slot` and succeed on retry.
    {
        wideHolder->rawPtr = fromA;
        intptr_t expWide = (intptr_t)(uintptr_t)toA;
        bool okWide = scalanative_GC_helix_atomic_cas_intptr(
            &wideHolder->rawPtr, &expWide, (intptr_t)(uintptr_t)desired, -1, -1,
            false);
        assert(okWide);
        assert(wideHolder->rawPtr == desired);

        helixRawStoreField(&refHolder->next, fromA);
        void *expRef = (void *)toA;
        bool okRef = scalanative_GC_helix_atomic_cas_ref(
            &refHolder->next, &expRef, desired, -1, -1, false);
        assert(okRef);
        assert(helixRawLoadField(&refHolder->next) == desired);
    }

    // 3. Off-heap/stack slot holding stale `fromA` with `origExpected = toA`:
    //    LVB does not self-heal off-heap slots, so CAS targets `witness =
    //    fromA` on retry and succeeds in 1 shot.
    {
        _Atomic(intptr_t) offWideSlot;
        atomic_init(&offWideSlot, (intptr_t)(uintptr_t)fromA);
        intptr_t expWide = (intptr_t)(uintptr_t)toA;
        bool okWide = scalanative_GC_helix_atomic_cas_intptr(
            (void *)&offWideSlot, &expWide, (intptr_t)(uintptr_t)desired, -1,
            -1, false);
        assert(okWide);
        assert(atomic_load_explicit(&offWideSlot, memory_order_acquire) ==
               (intptr_t)(uintptr_t)desired);

        HelixAtomicRef_t offRefSlot;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
        atomic_init(&offRefSlot, HelixCompressed_Encode((uintptr_t)fromA));
#else
        atomic_init(&offRefSlot, (uintptr_t)fromA);
#endif
        void *expRef = (void *)toA;
        bool okRef = scalanative_GC_helix_atomic_cas_ref(
            (void *)&offRefSlot, &expRef, desired, -1, -1, false);
        assert(okRef);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
        assert(HelixCompressed_Decode(atomic_load_explicit(
                   &offRefSlot, memory_order_acquire)) == (uintptr_t)desired);
#else
        assert(atomic_load_explicit(&offRefSlot, memory_order_acquire) ==
               (uintptr_t)desired);
#endif
    }

    // 4. Genuine mismatch on off-heap slot holding `fromB` with
    //    `origExpected = toA` (both strong and weak CAS): must return `false`,
    //    terminate cleanly, and write canonical To-Space `toB` (never bare
    //    `fromB`) into `*expectedPtr`.
    {
        for (int isWeak = 0; isWeak <= 1; isWeak++) {
            _Atomic(intptr_t) offWideSlot;
            atomic_init(&offWideSlot, (intptr_t)(uintptr_t)fromB);
            intptr_t expWide = (intptr_t)(uintptr_t)toA;
            bool okWide = scalanative_GC_helix_atomic_cas_intptr(
                (void *)&offWideSlot, &expWide, (intptr_t)(uintptr_t)desired,
                -1, -1, isWeak != 0);
            assert(!okWide);
            assert(expWide == (intptr_t)(uintptr_t)toB);

            HelixAtomicRef_t offRefSlot;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
            atomic_init(&offRefSlot, HelixCompressed_Encode((uintptr_t)fromB));
#else
            atomic_init(&offRefSlot, (uintptr_t)fromB);
#endif
            void *expRef = (void *)toA;
            bool okRef = scalanative_GC_helix_atomic_cas_ref(
                (void *)&offRefSlot, &expRef, desired, -1, -1, isWeak != 0);
            assert(!okRef);
            assert(expRef == (void *)toB);
        }
    }

    // Restore object headers, cset table, and evac flag before resuming BG GC.
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          savedEvac, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regA],
                          savedCsetA, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regB],
                          savedCsetB, memory_order_release);
    atomic_store_explicit((_Atomic(uintptr_t) *)&fromA->header, savedHdrA,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uintptr_t) *)&fromB->header, savedHdrB,
                          memory_order_release);

    quiesceBgGcEnd();

    wideHolder->rawPtr = NULL;
    helixRawStoreField(&refHolder->next, NULL);
    for (int i = 0; i < 7; i++) {
        atomic_store_explicit(&casRoots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&casRoots[0], &casRoots[7]);
    scrubStackFrame();

    printf("  [Test 134] PASS (stale origExpected, in-heap self-heal, "
           "off-heap retry & canonical mismatch verified)\n");
}

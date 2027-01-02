// Helix GC C tests: scaling, skew oracle, STW stealing, compressed refs, Wave 1
// (Tests 37-54).
#include "helix_test_common.h"

// =============================================================================
// Test 37: Power-of-2 WorkQueue Chunks & Medium-Object TLAB Bypass (D1)
// =============================================================================
NOINLINE void test_power_of_2_work_chunks_and_medium_tlab_bypass(void) {
    printf("[Test 37] Power-of-2 WorkQueue Chunks & Medium-Object TLAB "
           "Bypass...\n");

    // 1. Verify exact power-of-2 chunk sizes (2048B & 256B -> zero allocator
    // size-class internal waste) and lossless half-chunk overflow split.
#if UINTPTR_MAX == UINT64_MAX
    assert(sizeof(HelixWorkChunk) == 2048U);
#else
    assert(sizeof(HelixWorkChunk) == 1024U);
#endif
    assert(sizeof(HelixSpanOverflowChunk) == 256U);
    HelixWorkQueue wq;
    HelixWorkQueue_Init(&wq);
    HelixLocalStack ls;
    HelixLocalStack_Init(&ls, &wq);
    for (uintptr_t i = 1; i <= HELIX_WORK_CHUNK_SIZE; i++) {
        HelixLocalStack_Push(&ls, (void *)(i * 8U));
    }
    assert(HelixWorkQueue_ChunkCount(&wq) == 1U);
    assert(ls.cur != NULL && ls.cur->count == HELIX_WORK_CHUNK_SIZE / 2U);
    size_t popped = 0;
    uintptr_t xorSum = 0;
    void *item;
    while ((item = HelixLocalStack_Pop(&ls)) != NULL) {
        popped++;
        xorSum ^= (uintptr_t)item;
    }
    HelixLocalStack_Flush(&ls);
    HelixWorkQueue_Clear(&wq);
    HelixWorkQueue_Destroy(&wq);
    uintptr_t expectedXor = 0;
    for (uintptr_t i = 1; i <= HELIX_WORK_CHUNK_SIZE; i++) {
        expectedXor ^= (i * 8U);
    }
    assert(popped == HELIX_WORK_CHUNK_SIZE);
    assert(xorSum == expectedXor);

    // 2. Verify medium-object TLAB bypass preserves the active small-object
    // TLAB across medium array allocations (>= tlabRefillSize / 2) and across
    // tail-preserving allocations (tlabRemaining >= tlabRefillSize / 4).
    // Temporarily suspend `GC_HELIX_NOCACHE=1` TLAB clamping for this
    // buffered-TLAB unit sub-check and restore on exit.
    const bool savedNocache37 = HelixVerify_IsNocache(&helixHeap);
    if (savedNocache37) {
        HelixVerify_SetNocache(&helixHeap, false);
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    TestNode *smallFirst = allocNode(370001ULL);
    assert(smallFirst != NULL);
    uint32_t savedRegionId = self->tlab.regionId;
    uintptr_t savedCursor = self->tlab.cursor;
    uintptr_t savedLimit = self->tlab.limit;
    assert(savedRegionId != UINT32_MAX);
    assert(savedLimit > savedCursor);
    size_t baseRefill = helixHeap.tlabRefillSize;
    assert((size_t)(savedLimit - savedCursor) >= (baseRefill >> 1));

    // Allocate a 48 KiB medium byte[] (>= baseRefill / 2, <= regionSize / 2).
    // Must bypass TLAB directly onto r->top without discarding self->tlab!
    const size_t medLen = 49152U; // 48 KiB
    uint64_t bytesBefore = HelixMutatorThread_AllocatedBytesExact(self);
    ArrayHeader *medArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, medLen, 1);
    assert(medArr != NULL);
    assert(self->tlab.regionId == savedRegionId);
    assert(self->tlab.cursor == savedCursor);
    assert(self->tlab.limit == savedLimit);
    assert(((uintptr_t)medArr & 511U) == 0U);
    assert(HelixBitmap_Test(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)medArr)));
#if GC_METRICS_ENABLED
    uint64_t bytesAfter = HelixMutatorThread_AllocatedBytesExact(self);
    assert(bytesAfter >= bytesBefore + medLen);
#else
    (void)bytesBefore;
#endif
    uint8_t *medBytes = (uint8_t *)(medArr + 1);
    for (size_t b = 0; b < medLen; b += 256U) {
        assert(medBytes[b] == 0U);
        medBytes[b] = (uint8_t)((b >> 8) ^ 0x5AU);
    }
    // Interior pointer lookup on bypassed medium array must resolve cleanly.
    Object *foundMed = HelixHeap_FindObjectContaining(
        &helixHeap, (uintptr_t)medArr + medLen / 2U);
    assert(foundMed == (Object *)medArr);

    // Trim remaining TLAB to just above baseRefill / 4 (e.g. ~5 KiB on 16K
    // TLAB), then allocate a 6 KiB array (does not fit, yet < baseRefill / 2):
    // TLAB tail >= baseRefill / 4 must still be preserved!
    size_t keepTail = (baseRefill >> 2) + 1024U;
    while (self->tlab.regionId == savedRegionId &&
           (size_t)(self->tlab.limit - self->tlab.cursor) > keepTail) {
        (void)allocNode(370002ULL);
    }
    uintptr_t tailCursor = self->tlab.cursor;
    uintptr_t tailLimit = self->tlab.limit;
    assert(self->tlab.regionId == savedRegionId);
    assert((size_t)(tailLimit - tailCursor) >= (baseRefill >> 2));
    size_t tailOverLen = (size_t)(tailLimit - tailCursor) + 512U;
    ArrayHeader *tailOverArr = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, tailOverLen, 1);
    assert(tailOverArr != NULL);
    assert(self->tlab.regionId == savedRegionId);
    assert(self->tlab.cursor == tailCursor);
    assert(self->tlab.limit == tailLimit);

    // 3. Allocate 8 consecutive 48 KiB medium arrays (384 KiB total) and verify
    // they pack densely into <= 2 regions (instead of wasting TLAB cliffs) and
    // survive Young GC intact when rooted.
    static _Atomic(uintptr_t) medRoots[8];
    for (int i = 0; i < 8; i++)
        atomic_store(&medRoots[i], 0);
    scalanative_GC_add_roots(&medRoots[0], &medRoots[8]);
    uint32_t youngBefore =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    for (int i = 0; i < 8; i++) {
        ArrayHeader *a =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, medLen, 1);
        assert(a != NULL);
        uint8_t *p = (uint8_t *)(a + 1);
        p[0] = (uint8_t)(0xA0U + i);
        p[medLen - 1U] = (uint8_t)(0xB0U + i);
        atomic_store_explicit(&medRoots[i], (uintptr_t)a, memory_order_release);
    }
    uint32_t youngAfter =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    assert(youngAfter - youngBefore <= 3U);
    assert(self->tlab.regionId == savedRegionId);
    assert(self->tlab.cursor == tailCursor);
    quiesceBgGcEnd();

    // Run Young GC and verify all 8 rooted medium arrays survived with intact
    // payloads.
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    for (int i = 0; i < 8; i++) {
        ArrayHeader *a = (ArrayHeader *)helixLoadRef(&medRoots[i]);
        assert(a != NULL && a->length == (int32_t)medLen);
        uint8_t *p = (uint8_t *)(a + 1);
        assert(p[0] == (uint8_t)(0xA0U + i));
        assert(p[medLen - 1U] == (uint8_t)(0xB0U + i));
    }
    scalanative_GC_remove_roots(&medRoots[0], &medRoots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    if (savedNocache37) {
        HelixVerify_SetNocache(&helixHeap, true);
    }

    printf("  PASS (WorkChunk=%zuB, SpanChunk=%zuB, TLAB preserved across "
           "48KB & tail-guard arrays, dense youngRegions +%u)\n",
           sizeof(HelixWorkChunk), sizeof(HelixSpanOverflowChunk),
           youngAfter - youngBefore);
}

// =============================================================================
// Test 38: Contention-Adaptive Striped Active Region Pool & Anti-Orphan Race
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test38ColdStartArgs {
    int tid;
    atomic_int *readyCount;
    atomic_bool *goFlag;
    atomic_int *doneCount;
    atomic_bool *exitFlag;
    uint32_t allocatedRegionId;
} Test38ColdStartArgs;

static void *test38ColdStartWorker(void *raw) {
    Test38ColdStartArgs *a = (Test38ColdStartArgs *)raw;
    word_t *stackAnchor = NULL;
    HelixMutatorThread_Init(&stackAnchor);
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->goFlag, memory_order_acquire)) {
        thread_yield();
    }
    // Simultaneous cold-start allocation on empty activeYoungPool: all 8
    // carrier threads should pack into 1 single Young region (zero orphans).
    TestNode *n = allocNode(380000ULL + (uint64_t)a->tid);
    assert(n != NULL);
    verifyNode(n, 380000ULL + (uint64_t)a->tid);
    a->allocatedRegionId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
    atomic_fetch_add_explicit(a->doneCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->exitFlag, memory_order_acquire)) {
        thread_yield();
    }
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

NOINLINE void test_striped_active_region_pool_and_anti_orphan_race(void) {
    printf("[Test 38] Contention-Adaptive Striped Active Region Pool & "
           "Anti-Orphan Race...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Compact-heap guard: while committedRegions < 64, NoteContention MUST
    //    keep stripeCount == 1 so ultra-small embedded heaps stay 100% compact.
    HelixActiveRegionPool probePool;
    HelixActivePool_Init(&probePool);
    assert(atomic_load(&probePool.stripeCount) == 1U);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    if (commNow < 64U) {
        for (int i = 0; i < 16; i++) {
            HelixActivePool_NoteContention(&helixHeap, &probePool, 4U);
        }
        assert(atomic_load(&probePool.stripeCount) == 1U);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 2. Size-gated auto-fission:
    //    - Compact <= 32 MiB heaps (even at 128 regions) stay single-striped
    //      so active pools never scatter across small reserve budgets.
    //    - Medium 64 MiB heaps (>= 64 regions) expand 1 -> 2 stripes.
    //    - Server >= 128 MiB heaps (>= 128 regions) expand 2 -> 4 stripes.
    if (commNow < 128U) {
        assert(HelixHeap_TryGrow(&helixHeap, 128U - commNow));
    }
    assert(HelixHeap_CommittedRegions(&helixHeap) == 128U);
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(&helixHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 1U);

    // Probe adaptive 16-stripe ladder without allocating 4 GiB of virtual
    // memory in this 32 MiB unit-test harness:
    //   64 MiB (256 x 256 KB)   -> 2 stripes
    //   128 MiB (512 x 256 KB)  -> 4 stripes
    //   1 GiB (4096 x 256 KB)   -> 8 stripes
    //   4 GiB (16384 x 256 KB)  -> 16 stripes (HELIX_ACTIVE_REGION_STRIPES)
    HelixActivePool_Init(&probePool);
    HelixHeap *sizedHeap = helixTestAllocZeroedHeap();
    assert(sizedHeap != NULL);
    sizedHeap->regionShift = 18U;                    // 256 KB
    atomic_init(&sizedHeap->committedRegions, 256U); // 64 MiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 2U);

    atomic_store_explicit(&sizedHeap->committedRegions, 512U,
                          memory_order_release); // 128 MiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 4U);

    atomic_store_explicit(&sizedHeap->committedRegions, 4096U,
                          memory_order_release); // 1 GiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 8U);

    atomic_store_explicit(&sizedHeap->committedRegions, 16384U,
                          memory_order_release); // 4 GiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == HELIX_ACTIVE_REGION_STRIPES);
    free(sizedHeap);
    if (HelixHeap_CurrentCpuId() < 0) {
        uint32_t seenMask = 0U;
        for (uintptr_t salt = 0x10000U; salt < 0x10000U + 256U * 256U;
             salt += 256U) {
            uint32_t st = HelixActivePool_PreferredStripe(&probePool, salt);
            assert(st < HELIX_ACTIVE_REGION_STRIPES);
            seenMask |= (1U << st);
        }
        assert(seenMask == ((1U << HELIX_ACTIVE_REGION_STRIPES) - 1U));
    } else {
        // End-to-end pool CPU-affinity check on Linux MT: verify
        // HelixActivePool_PreferredStripe routes through the live CPU ID
        // rather than salt, and when sched_setaffinity can migrate across
        // distinct online CPU stripe classes, verify real multi-stripe fanout
        // through HelixActivePool_PreferredStripe with a constant salt.
        bool matchedStableCpu = false;
        for (int attempt = 0; attempt < 32; attempt++) {
            int cpuBefore = HelixHeap_CurrentCpuId();
            uint32_t st = HelixActivePool_PreferredStripe(
                &probePool, 0x10000U + (uintptr_t)attempt * 256U);
            int cpuAfter = HelixHeap_CurrentCpuId();
            assert(st < HELIX_ACTIVE_REGION_STRIPES);
            if (cpuBefore >= 0 && cpuBefore == cpuAfter) {
                assert(st == ((uint32_t)cpuBefore &
                              (HELIX_ACTIVE_REGION_STRIPES - 1U)));
                matchedStableCpu = true;
                break;
            }
        }
        assert(matchedStableCpu);
#ifdef __linux__
        cpu_set_t origMask;
        CPU_ZERO(&origMask);
        if (sched_getaffinity(0, sizeof(origMask), &origMask) == 0) {
            uint32_t expectedCpuMask = 0U;
            uint32_t observedPoolMask = 0U;
            for (int cpu = 0;
                 cpu < CPU_SETSIZE &&
                 expectedCpuMask != ((1U << HELIX_ACTIVE_REGION_STRIPES) - 1U);
                 cpu++) {
                if (!CPU_ISSET(cpu, &origMask))
                    continue;
                uint32_t bit =
                    1U << ((uint32_t)cpu & (HELIX_ACTIVE_REGION_STRIPES - 1U));
                if ((expectedCpuMask & bit) != 0U)
                    continue;
                cpu_set_t one;
                CPU_ZERO(&one);
                CPU_SET(cpu, &one);
                if (sched_setaffinity(0, sizeof(one), &one) == 0 &&
                    HelixHeap_CurrentCpuId() == cpu) {
                    expectedCpuMask |= bit;
                    uint32_t st =
                        HelixActivePool_PreferredStripe(&probePool, 0x10000U);
                    assert(st == ((uint32_t)cpu &
                                  (HELIX_ACTIVE_REGION_STRIPES - 1U)));
                    observedPoolMask |= (1U << st);
                }
            }
            (void)sched_setaffinity(0, sizeof(origMask), &origMask);
            assert(observedPoolMask == expectedCpuMask);
        }
#endif
    }

    // Shrink heap back down below 64 regions via TryShrinkTail: heap pools
    // must automatically reset stripeCount back to 1.
    atomic_store_explicit(&helixHeap.activeYoungPool.stripeCount, 4U,
                          memory_order_release);
    uint32_t shrank = HelixHeap_TryShrinkTail(&helixHeap);
    (void)shrank;
    if (HelixHeap_CommittedRegions(&helixHeap) < 64U) {
        assert(atomic_load(&helixHeap.activeYoungPool.stripeCount) == 1U);
    }

    // 3. Simultaneous 8-thread cold-start Anti-Orphan Race verification:
    //    reset activeYoungPool (stripeCount=1, all slots UINT32_MAX), wake
    //    8 mutator threads behind a barrier -> all 8 threads must share 1
    //    Young region instead of stranding 7 orphaned regions!
    HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
    uint32_t youngBefore =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    atomic_int readyCount = 0;
    atomic_bool goFlag = false;
    atomic_int doneCount = 0;
    atomic_bool exitFlag = false;
    Test38ColdStartArgs args[8];
    pthread_t ths[8];
    for (int i = 0; i < 8; i++) {
        args[i].tid = i;
        args[i].readyCount = &readyCount;
        args[i].goFlag = &goFlag;
        args[i].doneCount = &doneCount;
        args[i].exitFlag = &exitFlag;
        args[i].allocatedRegionId = UINT32_MAX;
        assert(scalanative_GC_pthread_create(
                   &ths[i], NULL, test38ColdStartWorker, &args[i]) == 0);
    }
    while (atomic_load_explicit(&readyCount, memory_order_acquire) < 8) {
        thread_yield();
    }
    atomic_store_explicit(&goFlag, true, memory_order_release);
    while (atomic_load_explicit(&doneCount, memory_order_acquire) < 8) {
        thread_yield();
    }
    uint32_t youngAfter =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    uint32_t deltaRegions = youngAfter - youngBefore;
    assert(deltaRegions == 1U);
    uint32_t firstId = args[0].allocatedRegionId;
    for (int i = 1; i < 8; i++) {
        assert(args[i].allocatedRegionId == firstId);
    }
    atomic_store_explicit(&exitFlag, true, memory_order_release);
    for (int i = 0; i < 8; i++) {
        assert(pthread_join(ths[i], NULL) == 0);
    }
#else
    uint32_t deltaRegions = 1U;
#endif

    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (compact<64 stays 1-stripe, >=64/128 auto-fissions "
           "1->2->4, 8-thread cold-start allocated +%u Young region)\n",
           deltaRegions);
}

// =============================================================================
// Test 39: Lowest-Address First-Fit Free Bitmaps (Hot/Cold) & Cross-Word Run
// =============================================================================
static void verifyFreeBitmapInvariants(void) {
    mutex_lock(&helixHeap.regionLock);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t totalPop = 0U;
    for (uint32_t w = 0; w < helixHeap.freeBitmapWords; w++) {
        uint64_t h = helixHeap.freeHotBitmap[w];
        uint64_t c = helixHeap.freeColdBitmap[w];
        assert((h & c) == 0ULL);
        totalPop += (uint32_t)__builtin_popcountll(h | c);
    }
    assert(totalPop == atomic_load_explicit(&helixHeap.freeRegionCount,
                                            memory_order_acquire));
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[i].state, memory_order_relaxed);
        bool inHot =
            (helixHeap.freeHotBitmap[i >> 6] & (1ULL << (i & 63U))) != 0ULL;
        bool inCold =
            (helixHeap.freeColdBitmap[i >> 6] & (1ULL << (i & 63U))) != 0ULL;
        if (st == HELIX_REGION_FREE) {
            assert(inHot != inCold);
        } else {
            assert(!inHot && !inCold);
        }
    }
    mutex_unlock(&helixHeap.regionLock);
}

static uint32_t computeExpectedShrinkFloor(void) {
    uint32_t minKeep =
        (uint32_t)(helixHeap.minHeapSize >> helixHeap.regionShift);
    uint32_t usedR =
        atomic_load_explicit(&helixHeap.youngRegionCount,
                             memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.humongousRegionCount,
                             memory_order_relaxed);
    uint32_t floor = usedR * 2U + 8U;
    if (floor < minKeep) {
        floor = minKeep;
    }
    mutex_lock(&helixHeap.regionLock);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t highestHeld = committed;
    while (highestHeld > floor) {
        HelixRegion *r = &helixHeap.regions[highestHeld - 1U];
        if ((HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed) != HELIX_REGION_FREE ||
            atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) !=
                0U ||
            atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) != 0U) {
            break;
        }
        highestHeld--;
    }
    mutex_unlock(&helixHeap.regionLock);
    return highestHeld;
}

NOINLINE void test_lowest_address_free_bitmaps_and_humongous_run(void) {
    printf("[Test 39] Lowest-Address First-Fit Free Bitmaps (Hot/Cold) & "
           "Cross-Word Humongous Run...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    verifyFreeBitmapInvariants();

    // Record the exact shrink floor after the initial Full STW so Step 2
    // grows strictly above any retained/pinned baseline regions.
    uint32_t expectedAfterShrink = computeExpectedShrinkFloor();

    // 1. Allocate 10 regions, dirty them, and free in scrambled order.
    //    Lowest-address first-fit must re-allocate them in strict ascending ID
    //    order (unlike LIFO free lists) while preferring hot over cold.
    uint32_t ids[10];
    for (int i = 0; i < 10; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, r->id);
        atomic_store_explicit(&r->top, base + 4096U, memory_order_release);
        ids[i] = r->id;
    }
    // Sort expected ascending IDs, free in scrambled order.
    uint32_t sorted[10];
    memcpy(sorted, ids, sizeof(sorted));
    for (int i = 0; i < 10; i++) {
        for (int j = i + 1; j < 10; j++) {
            if (sorted[j] < sorted[i]) {
                uint32_t tmp = sorted[i];
                sorted[i] = sorted[j];
                sorted[j] = tmp;
            }
        }
    }
    int scramble[10] = {9, 2, 7, 0, 5, 8, 1, 6, 3, 4};
    for (int i = 0; i < 10; i++) {
        HelixHeap_FreeRegion(&helixHeap, ids[scramble[i]]);
    }
    verifyFreeBitmapInvariants();

    // Re-allocate 10 regions: every popped ID must strictly equal sorted[i]!
    // Wait: other lower-ID hot regions from earlier tests could also be in
    // freeHotBitmap, so verify strictly monotonic ascending order <= sorted[i]!
    uint32_t reIds[10];
    for (int i = 0; i < 10; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        reIds[i] = r->id;
        if (i > 0) {
            assert(reIds[i] > reIds[i - 1]);
        }
        assert(reIds[i] <= sorted[i]);
    }
    for (int i = 0; i < 10; i++) {
        HelixHeap_FreeRegion(&helixHeap, reIds[i]);
    }
    verifyFreeBitmapInvariants();

    // 2. Cross-word (64-bit boundary: regions 62..66) Humongous contiguous run:
    //    grow to at least max(80, expectedAfterShrink + 16) regions, occupy
    //    every region in [0..61], then allocate a 5-region Humongous span ->
    //    must land at exact cross-word run [62..66].
    uint32_t targetGrow = 80U;
    if (expectedAfterShrink + 16U > targetGrow) {
        targetGrow = expectedAfterShrink + 16U;
    }
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    if (comm < targetGrow) {
        assert(HelixHeap_TryGrow(&helixHeap, targetGrow - comm));
    }
    uint32_t held[64];
    uint32_t heldCount = 0U;
    uint32_t highHeld[128];
    uint32_t highHeldCount = 0U;
    const uint64_t low62Mask = (1ULL << 62) - 1ULL;
    for (;;) {
        mutex_lock(&helixHeap.regionLock);
        uint64_t lowFree =
            (helixHeap.freeHotBitmap[0] | helixHeap.freeColdBitmap[0]) &
            low62Mask;
        mutex_unlock(&helixHeap.regionLock);
        if (lowFree == 0ULL)
            break;
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        if (r->id < 62U) {
            held[heldCount++] = r->id;
        } else {
            highHeld[highHeldCount++] = r->id;
        }
    }
    for (uint32_t i = 0; i < highHeldCount; i++) {
        HelixHeap_FreeRegion(&helixHeap, highHeld[i]);
    }
    // Now every region in [0..61] is occupied (either held or pinned/reserved);
    // regions [62..79] are FREE, spanning the w=0/w=1 64-bit word boundary!
    HelixRegion *hum = HelixHeap_AllocHumongousRegions(&helixHeap, 5U);
    assert(hum != NULL);
    assert(hum->id == 62U);
    assert(hum->humongousSpan == 5U);
    verifyFreeBitmapInvariants();

    HelixHeap_FreeHumongous(&helixHeap, hum->id);
    for (uint32_t i = 0; i < heldCount; i++) {
        HelixHeap_FreeRegion(&helixHeap, held[i]);
    }
    verifyFreeBitmapInvariants();

    // 3. With lowest-address packing, all high-tail regions are FREE so
    //    HelixHeap_TryShrinkTail must cleanly shrink committedRegions back to
    //    the exact shrink-time floor (`max(minKeep, usedR * 2 + 8,
    //    highestHeld)` scanned from current committed top under regionLock).
    uint32_t beforeShrink = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t shrinkTimeExpected = computeExpectedShrinkFloor();
    uint32_t shrank = HelixHeap_TryShrinkTail(&helixHeap);
    uint32_t afterShrink = HelixHeap_CommittedRegions(&helixHeap);
    assert(shrank > 0U);
    assert(afterShrink == beforeShrink - shrank);
    assert(afterShrink == shrinkTimeExpected);
    verifyFreeBitmapInvariants();

    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (strict ascending hot-first pop, cross-word [62..66] "
           "5-region Humongous run, tail shrunk %u->%u == floor %u)\n",
           beforeShrink, afterShrink, shrinkTimeExpected);
}

// =============================================================================
// Test 40: Dynamic Tenuring Threshold (Age 1..8) & Thread-Adaptive TLAB Sizing
// =============================================================================
static NOINLINE void setupTest40MailboxHolder(_Atomic(uintptr_t) *holderRoot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 16, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(arr);
    helixStoreRef(holderRoot, arr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void attachTest40Envelope(_Atomic(uintptr_t) *holderRoot,
                                          size_t idx, uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *env = allocNode(id);
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&slots[idx], env);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void attachTest40StickyArrays(_Atomic(uintptr_t) *holderRoot,
                                              size_t startIdx, size_t count,
                                              size_t elemBytes) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (size_t i = 0; i < count; i++) {
        ArrayHeader *a = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, elemBytes, 1);
        ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
        helixStoreRef(&slots[startIdx + i], a);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void clearTest40HolderSlots(_Atomic(uintptr_t) *holderRoot,
                                            size_t startIdx, size_t count) {
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
    for (size_t i = 0; i < count; i++) {
        helixStoreRef(&slots[startIdx + i], NULL);
    }
}

NOINLINE void test_dynamic_tenuring_and_adaptive_tlab(void) {
    printf("[Test 40] Dynamic Tenuring Threshold (Age 1..8) & Thread-Adaptive "
           "TLAB Sizing...\n");

    const bool savedNocache40 = HelixVerify_IsNocache(&helixHeap);
    if (savedNocache40) {
        HelixVerify_SetNocache(&helixHeap, false);
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Thread-Adaptive TLAB sizing (jemalloc tcache fill/underuse pattern):
    //    - Cold thread starts at tlabMinRefillSize (16 KiB on 32MB heap).
    //    - Consecutive refills double up to tlabMaxRefillSize (32 KiB).
    //    - Idle retire (<50% used) halves nextPlabSize; busy retire (>=50%)
    //      preserves hot TLAB sizing across Young GC boundaries.
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);
    self->tlab.nextPlabSize = 0U;

    TestNode *t0 = allocNode(400001ULL);
    assert(t0 != NULL);
    size_t firstCap = (size_t)(self->tlab.limit - self->tlab.spanStart);
    assert(firstCap == helixHeap.tlabMinRefillSize);
    assert(self->tlab.nextPlabSize == helixHeap.tlabMaxRefillSize);

    // Burn through the first 16 KiB TLAB -> next refill must jump to 32 KiB!
    uint32_t firstReg = self->tlab.regionId;
    uintptr_t firstLim = self->tlab.limit;
    while (self->tlab.regionId == firstReg && self->tlab.limit == firstLim) {
        (void)allocNode(400002ULL);
    }
    size_t secondCap = (size_t)(self->tlab.limit - self->tlab.spanStart);
    assert(secondCap == helixHeap.tlabMaxRefillSize);

    // Idle retire (<50% of 32 KiB used): nextPlabSize must halve back down!
    HelixMutatorThread_RetireBuffers(self);
    assert(self->tlab.nextPlabSize == (helixHeap.tlabMaxRefillSize >> 1));

    // Re-ramp to max, then consume >=60% and retire: hot size must stay intact!
    self->tlab.nextPlabSize = (uint32_t)helixHeap.tlabMaxRefillSize;
    (void)allocNode(400003ULL);
    assert((size_t)(self->tlab.limit - self->tlab.spanStart) ==
           helixHeap.tlabMaxRefillSize);
    while ((size_t)(self->tlab.cursor - self->tlab.spanStart) <
           (helixHeap.tlabMaxRefillSize * 3U) / 5U) {
        (void)allocNode(400004ULL);
    }
    HelixMutatorThread_RetireBuffers(self);
    assert(self->tlab.nextPlabSize == helixHeap.tlabMaxRefillSize);
    quiesceBgGcEnd();
    if (savedNocache40) {
        HelixVerify_SetNocache(&helixHeap, true);
    }

    // 2. Dynamic Tenuring Threshold (Pekko Actor mailbox burst protection):
    //    Simulate a >=64-region server heap with maxPromotionAge = 8.
    uint8_t savedMaxAge = helixHeap.maxPromotionAge;
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    if (curComm < 64U) {
        assert(HelixHeap_TryGrow(&helixHeap, 64U - curComm));
    }
    helixHeap.maxPromotionAge = (uint8_t)HELIX_MAX_PROMOTION_AGE;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    HelixPolicy_TenuringAgeGuardInit(&helixHeap.tenuringAgeGuard);

    static _Atomic(uintptr_t) mailboxHolderRoot = 0;
    scalanative_GC_add_roots(&mailboxHolderRoot, &mailboxHolderRoot + 1);
    setupTest40MailboxHolder(&mailboxHolderRoot);
    scrubStackFrame();
    // Promote pinned mailboxHolder to Old (age 0 -> 1 -> Old).
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Attach 1 small Young envelope (negligible Survivor volume << 25% budget)
    // and run 4 consecutive Young GCs: dynamic tenuring must climb smoothly
    // (2 -> 3 -> 4 -> 5+) and keep the queued envelope in YOUNG_SURVIVOR
    // (age >= 3) instead of prematurely promoting it to HELIX_REGION_OLD!
    attachTest40Envelope(&mailboxHolderRoot, 0, 401001ULL);
    scrubStackFrame();
    for (int c = 0; c < 4; c++) {
        // Ensure a fresh unpinned Young region exists alongside the survivor.
        (void)allocNode(402000ULL + (uint64_t)c);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
    }
    uint8_t climbedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                                 memory_order_acquire);
    assert(climbedThresh >= 4U);
    {
        ArrayHeader *holder = (ArrayHeader *)helixLoadRef(&mailboxHolderRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
        TestNode *env = (TestNode *)helixLoadRef(&slots[0]);
        verifyNode(env, 401001ULL);
        uint32_t envR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)env);
        HelixRegionState envSt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[envR].state, memory_order_acquire);
        uint8_t envAge = atomic_load_explicit(&helixHeap.regions[envR].age,
                                              memory_order_acquire);
        assert(envSt == HELIX_REGION_YOUNG_SURVIVOR);
        assert(envAge >= 3U);
    }

    // Verify mortality-aware cohort retention: attach >= 1 full region (~320 KB
    // on 256 KB regionSize, << 25% of 16 MB targetSurvBytes budget) to Old
    // `mailboxHolderRoot` alongside dead Eden garbage so overall survival EWMA
    // stays strictly < 350 permille, evacuate unpinned across 2 consecutive
    // Young GCs (100% age-1->2 cohort retention, matching long-lived Old cache
    // updates on 8-12 GB heaps), and verify tenuringThreshold snaps to 1 via
    // the per-age age-1 retention guard (while EffectiveYoungEagerLeafTenuring
    // still returns 2 so large pointer-free arrays keep normal Young lifetime).
    quiesceBgGcBegin();
    attachTest40StickyArrays(&mailboxHolderRoot, 1U, 4U, 81920U);
    for (int d = 0; d < 6; d++) {
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(402100ULL + (uint64_t)d);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    // Allocate 6 dead unpinned Young regions so YGC #2 runs Finish-Young with
    // cohortPrev (~320 KB >= 256 KB regionSize), 100% retention into age 2,
    // and youngSurvivalPermille strictly < 350 permille.
    quiesceBgGcBegin();
    for (int d = 0; d < 6; d++) {
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(402500ULL + (uint64_t)d);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t retentionSurvEwma = atomic_load_explicit(
        &helixHeap.youngSurvivalPermille, memory_order_acquire);
    assert(HelixHeap_CommittedRegions(&helixHeap) >= 64U);
    assert(retentionSurvEwma < 350ULL);
    uint8_t retentionSnappedThresh = atomic_load_explicit(
        &helixHeap.tenuringThreshold, memory_order_acquire);
    assert(retentionSnappedThresh == 1U);
    assert(HelixPolicy_EffectiveYoungEagerLeafTenuring(
               retentionSnappedThresh, &helixHeap.tenuringAgeGuard) ==
           (uint8_t)HELIX_PROMOTION_AGE);
    clearTest40HolderSlots(&mailboxHolderRoot, 1U, 4U);
    // Reset age-guard hold and re-climb once so the >25% Survivor-budget burst
    // drop path below is exercised non-vacuously.
    HelixPolicy_TenuringAgeGuardInit(&helixHeap.tenuringAgeGuard);
    atomic_store_explicit(&helixHeap.tenuringThreshold, 5U,
                          memory_order_release);

    // Now test downward pressure adaptation: keep >25% of non-Old space as
    // age-1 Survivors (24 roots * 200KB = 4.8MB > 4MB budget on 16MB heap),
    // run a Young GC, and verify tenuringThreshold drops immediately to <= 2!
    quiesceBgGcBegin();
    static _Atomic(uintptr_t) burstRoots[24];
    for (int i = 0; i < 24; i++)
        atomic_store(&burstRoots[i], 0);
    scalanative_GC_add_roots(&burstRoots[0], &burstRoots[24]);
    for (int i = 0; i < 24; i++) {
        // Two 100KB medium arrays per root -> ~200KB live per region.
        ArrayHeader *a1 =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 102400, 1);
        ArrayHeader *a2 =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 102400, 1);
        TestNode *pair = allocNode(403000ULL + (uint64_t)i);
        helixStoreRef((HelixAtomicRef_t *)&pair->next, a1);
        helixStoreRef((HelixAtomicRef_t *)&pair->aux, a2);
        helixStoreRef(&burstRoots[i], pair);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    // Allocate 1 unpinned Young region so CollectYoung always has csetCount>=1
    // and runs Finish-Young STW to recompute tenuringThreshold.
    {
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(403999ULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint8_t droppedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                                 memory_order_acquire);
    assert(droppedThresh <= 2U);

    // Clean up and restore test-heap promotion defaults.
    for (int i = 0; i < 24; i++)
        atomic_store(&burstRoots[i], 0);
    scalanative_GC_remove_roots(&burstRoots[0], &burstRoots[24]);
    atomic_store(&mailboxHolderRoot, 0);
    scalanative_GC_remove_roots(&mailboxHolderRoot, &mailboxHolderRoot + 1);
    helixHeap.maxPromotionAge = savedMaxAge;
    HelixPolicy_TenuringAgeGuardInit(&helixHeap.tenuringAgeGuard);
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_TryShrinkTail(&helixHeap);

    printf("  PASS (adaptive TLAB %zuK->%zuK ramp + idle halve/hot preserve, "
           "dynamic tenuring climbed to %u & dropped to %u under burst)\n",
           firstCap / 1024U, secondCap / 1024U, (unsigned)climbedThresh,
           (unsigned)droppedThresh);
}

static NOINLINE void
allocPinFragmentedRegionWithInteriorAndTailDead(uintptr_t *outPinnedRoot,
                                                int idx, bool highPin) {
    // Allocate a small pinned anchor either before or after 180 KB of dead
    // garbage so Full STW must reclaim BOTH tail gaps and interior gaps while
    // keeping pinned anchors intact and evacuating unpinned children cleanly.
    TestNode *child = allocNode(1000 + idx);
    TestNode *anchor = NULL;
    if (!highPin) {
        // Place dead small nodes at cardStart + 0 so `anchor` sits at a
        // non-512B-aligned offset inside the SAME 512B card after a zeroed
        // dead hole (regression for helix_scanYoungRangePreciseSlots).
        volatile TestNode *deadPrefix1 = allocNode(880000 + idx * 2);
        volatile TestNode *deadPrefix2 = allocNode(880001 + idx * 2);
        (void)deadPrefix1;
        (void)deadPrefix2;
        anchor = allocNode(5000 + idx);
        helixRawStoreField(&anchor->next, child);
        scalanative_GC_helix_pin(anchor);
        // Dead tail filler (~180 KB)
        for (int k = 0; k < 15; k++) {
            volatile Object *dead = (Object *)scalanative_GC_alloc_array(
                objArrayRtti, (12U * 1024U) / sizeof(HelixRef_t),
                sizeof(HelixRef_t));
            (void)dead;
        }
    } else {
        // Dead interior filler (~180 KB) before the pinned anchor
        for (int k = 0; k < 15; k++) {
            volatile Object *dead = (Object *)scalanative_GC_alloc_array(
                objArrayRtti, (12U * 1024U) / sizeof(HelixRef_t),
                sizeof(HelixRef_t));
            (void)dead;
        }
        anchor = allocNode(5000 + idx);
        helixRawStoreField(&anchor->next, child);
        scalanative_GC_helix_pin(anchor);
    }
    atomic_store((_Atomic(uintptr_t) *)outPinnedRoot, (uintptr_t)anchor);
}

static const uintptr_t TEST41_ADDR_XOR = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

static NOINLINE void
setupB1MovedHolderForTest41(uintptr_t *pinRoots, uintptr_t *outRawWrapperRoot,
                            uintptr_t *outMaskedTargetAddr,
                            uintptr_t *outMaskedHolderAddr) {
    // Region A: rawTarget + dead filler (no permanent pin; cycle-pinned ONLY
    // by rawHolder->rawPtr during Full Mark).
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *rawTarget = allocNode(555001ULL);
    *outMaskedTargetAddr = (uintptr_t)rawTarget ^ TEST41_ADDR_XOR;
    for (int k = 0; k < 15; k++) {
        volatile Object *dead = (Object *)scalanative_GC_alloc_array(
            objArrayRtti, (12U * 1024U) / sizeof(HelixRef_t),
            sizeof(HelixRef_t));
        (void)dead;
    }
    // Region B: UNPINNED sparse region containing `rawHolder` (reachable ONLY
    // through `a0->aux`, never directly from roots/stack, so normal Full STW
    // compaction MUST move `rawHolder` into a fresh To-Space OLD region with
    // allocBitmap=1, liveBitmap=0).
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestRawPtrHolder *rawHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    rawHolder->rawPtr = (void *)rawTarget;
    rawHolder->tag = 555002ULL;
    *outMaskedHolderAddr = (uintptr_t)rawHolder ^ TEST41_ADDR_XOR;
    for (int k = 0; k < 15; k++) {
        volatile Object *dead = (Object *)scalanative_GC_alloc_array(
            objArrayRtti, (12U * 1024U) / sizeof(HelixRef_t),
            sizeof(HelixRef_t));
        (void)dead;
    }
    TestNode *a0 = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&pinRoots[0], memory_order_acquire);
    helixRawStoreField(&a0->aux, rawHolder);
    atomic_store((_Atomic(uintptr_t) *)outRawWrapperRoot, (uintptr_t)a0);
}

static NOINLINE uint32_t setupB2IntraCardRegionForTest41(uintptr_t b2Roots[3]) {
    // Dedicated cycle-pinned (permanentPinCount == 0) region containing:
    //   card 0: [objA (live), deadMid (dead -> zeroed), anchorB (live)]
    //   ~34.5 KB (~69 cards = 64 + 5): anchorTail (live), guaranteeing
    //           `usedCards >= 65 && (usedCards % 64) in [1..15]` in BOTH
    //           compact and non-compact modes so lowSurvival Young GC
    //           deterministically exercises BOTH the `runLen >= 16` slice
    //           [0..64) AND the final-tail `(c == cur && runEnd == activeEnd)`
    //           remainder slice [64..69) via helix_scanYoungRangePreciseSlots
    //           without materializing to HELIX_BM_FULL!
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *objA = allocNode(810001ULL);
    volatile TestNode *deadMid = allocNode(810002ULL);
    (void)deadMid;
    TestNode *anchorB = allocNode(810003ULL);
    size_t gapCount = (34U * 1024U) / sizeof(TestNode);
    for (size_t k = 0; k < gapCount; k++) {
        volatile TestNode *deadGap = allocNode(815000ULL + (uint64_t)k);
        (void)deadGap;
    }
    TestNode *anchorTail = allocNode(810004ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)anchorTail) ==
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objA));
    for (int k = 0; k < 14; k++) {
        volatile Object *dead = (Object *)scalanative_GC_alloc_array(
            objArrayRtti, (12U * 1024U) / sizeof(HelixRef_t),
            sizeof(HelixRef_t));
        (void)dead;
    }
    atomic_store((_Atomic(uintptr_t) *)&b2Roots[0], (uintptr_t)objA);
    atomic_store((_Atomic(uintptr_t) *)&b2Roots[1], (uintptr_t)anchorB);
    atomic_store((_Atomic(uintptr_t) *)&b2Roots[2], (uintptr_t)anchorTail);
    return HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objA);
}

static NOINLINE uint32_t
setupD2DenseUnpinnedOldRegionForTest41(uintptr_t pinRoots[40]) {
    // Dedicated UNPINNED >85%-live OLD region (224 KB live + 32 KB free tail),
    // reachable ONLY via pinRoots[1]->aux (never directly from roots/stack so
    // it stays strictly UNPINNED!): normal compaction skips (>85% live),
    // partial evac skips (!isPinned), and D2's pinned/sparsity filter MUST NOT
    // sweep or demote this dense unpinned OLD region to YOUNG / ANCHORS_ONLY.
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *head = allocNode(820000ULL);
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)head);
    // 2 * 110 KB live object arrays = ~220 KB live (>85% of 256 KB region),
    // both allocated inside non-leaf `rIdx` via medium direct-alloc, leaving
    // ~20 KB tail (>= 16 KB minGap).
    size_t elems110k = (110U * 1024U) / sizeof(HelixRef_t);
    void *arr1 =
        scalanative_GC_alloc_array(objArrayRtti, elems110k, sizeof(HelixRef_t));
    void *arr2 =
        scalanative_GC_alloc_array(objArrayRtti, elems110k, sizeof(HelixRef_t));
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr1) == rIdx);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr2) == rIdx);
    helixRawStoreField(&head->next, arr1);
    helixRawStoreField(&head->aux, arr2);
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *p1 = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&pinRoots[1], memory_order_acquire);
    helixRawStoreField(&p1->aux, head);
    return rIdx;
}

static NOINLINE uint32_t attachFreshYoungChildToB2(uintptr_t b2Roots[3],
                                                   uint32_t b2RIdx) {
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *anchorB = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&b2Roots[1], memory_order_acquire);
    TestNode *freshYoungChild = allocNode(770999ULL);
    uint32_t childRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)freshYoungChild);
    assert(childRIdx != b2RIdx);
    helixStoreRef((HelixAtomicRef_t *)&anchorB->next, (void *)freshYoungChild);
    return childRIdx;
}

NOINLINE void test_full_stw_pin_aware_sweep_and_recycled_gaps(void) {
    printf("[Test 41] Full STW Pin-Aware Evacuation, Dead Sweep & Recycled "
           "Gaps...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_TryShrinkTail(&helixHeap);
    quiesceBgGcBegin();

    // Pin enough regions across the committed heap (preventing growth and
    // premature sync Young GC during setup so freeRegionCount drops below
    // minFreeTarget = committed/4 in both ST and MT configs), leaving ~90%
    // dead garbage stranded in pinned regions while reserving 6 regions for
    // the D2 dense unpinned region, B1 moved-holder, B2 intra-card region,
    // and normal compaction To-Space.
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t savedMax = helixHeap.maxRegions;
    bool savedTriggerExplicit = helixHeap.youngTriggerExplicit;
    double savedTriggerRatio = helixHeap.youngTriggerRatio;
    helixHeap.maxRegions = committed;
    helixHeap.youngTriggerExplicit = true;
    helixHeap.youngTriggerRatio = 1.1;
    uint32_t targetCount = committed > 6U ? (committed - 5U) : committed;
    if (targetCount > 40U) {
        targetCount = 40U;
    }
    static uintptr_t pinRoots[40];
    static uintptr_t rawWrapperRoot = 0;
    static uintptr_t b2Roots[3];
    memset(pinRoots, 0, sizeof(pinRoots));
    memset(b2Roots, 0, sizeof(b2Roots));
    scalanative_GC_add_roots(&pinRoots[0], &pinRoots[targetCount]);
    scalanative_GC_add_roots(&rawWrapperRoot, &rawWrapperRoot + 1);
    scalanative_GC_add_roots(&b2Roots[0], &b2Roots[3]);

    uintptr_t origAddrs[40];
    memset(origAddrs, 0, sizeof(origAddrs));
    uint32_t created = 0U;
    uint32_t b2RIdx = UINT32_MAX;
    for (uint32_t i = 0; i < targetCount; i++) {
        if (currentMutatorThread != NULL) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        uint32_t freeNow = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                memory_order_acquire);
        if (freeNow <= 5U) {
            break;
        }
        allocPinFragmentedRegionWithInteriorAndTailDead(&pinRoots[i], (int)i,
                                                        (i & 1U) != 0U);
        origAddrs[i] = atomic_load_explicit((_Atomic(uintptr_t) *)&pinRoots[i],
                                            memory_order_acquire);
        created++;
        // Place B2's cycle-pinned region in the interior of the committed
        // range (neither index 0 nor tail) so the 320 KB recycled-gap alloc
        // loop below consumes other regions' gaps first and leaves b2RIdx at
        // its exact 69-card (`69 % 64 == 5 in [1..15]`) populated prefix.
        if (i == 2U) {
            b2RIdx = setupB2IntraCardRegionForTest41(b2Roots);
        }
    }
    assert(created >= 12U);
    assert(b2RIdx != UINT32_MAX);

    // D2 regression setup: dense unpinned >85%-live region with >=16 KB tail.
    uint32_t denseRIdx = setupD2DenseUnpinnedOldRegionForTest41(pinRoots);
    assert(!HelixRegion_IsPinned(&helixHeap.regions[denseRIdx]));
    // Mark denseRIdx OLD so Full STW tests the exact D2 guard (must NOT be
    // swept or demoted to YOUNG/ANCHORS_ONLY).
    HelixHeap_AccountRegionStateChange(&helixHeap, HELIX_REGION_YOUNG,
                                       HELIX_REGION_OLD);
    atomic_store_explicit(&helixHeap.regions[denseRIdx].state, HELIX_REGION_OLD,
                          memory_order_release);
    atomic_fetch_and_explicit(&helixHeap.youngRegionBitmap[denseRIdx >> 6],
                              ~(1ULL << (denseRIdx & 63U)),
                              memory_order_release);

    // B1 regression setup: unpinned sparse Region B holding `rawHolder` ->
    // `rawTarget` in non-permanently-pinned Region A. Store masked addresses on
    // stack so conservative stack scanning never cycle-pins Region A or B!
    uintptr_t maskedRawTargetAddr = 0;
    uintptr_t maskedRawHolderAddr = 0;
    setupB1MovedHolderForTest41(pinRoots, &rawWrapperRoot, &maskedRawTargetAddr,
                                &maskedRawHolderAddr);

    // Verify B2 intra-card addresses before Full STW.
    uintptr_t origObjA = atomic_load_explicit((_Atomic(uintptr_t) *)&b2Roots[0],
                                              memory_order_acquire);
    uintptr_t origAnchorB = atomic_load_explicit(
        (_Atomic(uintptr_t) *)&b2Roots[1], memory_order_acquire);
    assert(HelixHeap_CardIndex(&helixHeap, origObjA) ==
           HelixHeap_CardIndex(&helixHeap, origAnchorB));
    size_t nodeAligned41 =
        Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    assert(origAnchorB >= origObjA + 2U * nodeAligned41);
    scrubStackFrame();

    // Restore proactive Young trigger settings before running Full STW.
    helixHeap.youngTriggerExplicit = savedTriggerExplicit;
    helixHeap.youngTriggerRatio = savedTriggerRatio;

    // Verify Blocker #1 fix: even if hasRecycledRegions starts false (e.g. a
    // tight first Full STW with zero whole regions freed), in-region dead sweep
    // MUST set hasRecycledRegions = true.
    atomic_store_explicit(&helixHeap.hasRecycledRegions, false,
                          memory_order_release);

    // Release quiesce lock BEFORE running Full STW (never hold gcCycleLock
    // across CollectFullSTW on non-recursive mutexes).
    quiesceBgGcEnd();

    // Run Full STW while freeRegionCount is below minFreeTarget: must compact
    // Region B (ACTUALLY moving rawHolder into To-Space), keep rawTarget pinned
    // in place (B1 fix), keep denseRIdx in HELIX_REGION_OLD + HELIX_BM_FULL
    // (D2 fix), sweep dead interior/tail space in pinned regions (including
    // B2's Region P), set hasRecycledRegions=true, and publish recycledGaps.
    uint64_t fullBefore =
        atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.hasRecycledRegions,
                                memory_order_acquire));
    uint32_t gapsAfterFull =
        atomic_load_explicit(&helixHeap.recycledGapHint, memory_order_acquire);
    assert(gapsAfterFull > 0U);
    assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));

    // Verify D2 STRICTLY: dense unpinned >85%-live OLD region was NOT swept
    // or demoted to YOUNG / ANCHORS_ONLY.
    assert(atomic_load_explicit(&helixHeap.regions[denseRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[denseRIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    assert(atomic_load_explicit(&helixHeap.regions[denseRIdx].liveBytes,
                                memory_order_acquire) >= 220U * 1024U);
    {
        TestNode *p1 = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&pinRoots[1], memory_order_acquire);
        TestNode *p1Aux = (TestNode *)helixRawLoadField(&p1->aux);
        assert(p1 != NULL && p1Aux != NULL && p1Aux->id == 820000ULL);
        assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p1Aux) ==
               denseRIdx);
        helixRawStoreField(&p1->aux, NULL);
    }

    // Verify D3 + background TOCTOU STRICTLY: both stale in-flight mutator
    // Young/Old GC (`expectedFullGcCount == fullBefore`) AND a woken background
    // coordinator (`callerIsMutator == false`, even with current `fullGcCount`,
    // e.g. after a gap hit flipped `recycledGapMisses` 4 -> 0) MUST abort
    // cleanly without clearing freshly published `recycledGaps`!
    assert(!HelixCollector_CollectYoungIfNoFull(&helixHeap, true, fullBefore));
    assert(!HelixCollector_CollectOldIfNoFull(&helixHeap, true, fullBefore));
    assert(!HelixCollector_CollectYoung(&helixHeap, false));
    assert(!HelixCollector_CollectOld(&helixHeap, false));
    assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                memory_order_acquire) == gapsAfterFull);
    assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));

    // Verify B1 STRICTLY: rawHolder ACTUALLY moved during normal compaction
    // (allocBitmap=1, liveBitmap=0 in To-Space), and rawTarget stayed at its
    // exact original address with intact payload!
    {
        TestNode *a0 = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&rawWrapperRoot, memory_order_acquire);
        TestRawPtrHolder *movedHolder =
            (TestRawPtrHolder *)helixRawLoadField(&a0->aux);
        assert(movedHolder != NULL && movedHolder->tag == 555002ULL);
        assert(((uintptr_t)movedHolder ^ TEST41_ADDR_XOR) !=
               maskedRawHolderAddr);
        assert(((uintptr_t)movedHolder->rawPtr ^ TEST41_ADDR_XOR) ==
               maskedRawTargetAddr);
        TestNode *rawTarget = (TestNode *)movedHolder->rawPtr;
        assert(rawTarget->id == 555001ULL);
        helixRawStoreField(&a0->aux, NULL);
    }
    atomic_store((_Atomic(uintptr_t) *)&rawWrapperRoot, 0);
    scalanative_GC_remove_roots(&rawWrapperRoot, &rawWrapperRoot + 1);

    // Verify B2 pre-condition STRICTLY: Region P was swept to YOUNG +
    // HELIX_BM_ANCHORS_ONLY with a zeroed dead hole strictly between objA and
    // anchorB inside the SAME 512B card 0!
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(*(const uintptr_t *)(origObjA + nodeAligned41) == 0U);

    // Verify every pinned anchor stayed at its exact address with intact
    // payload AND its unpinned child stayed valid.
    for (uint32_t i = 0; i < created; i++) {
        TestNode *anchor = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&pinRoots[i], memory_order_acquire);
        assert((uintptr_t)anchor == origAddrs[i]);
        assert(anchor->id == (uint64_t)(5000U + i));
        TestNode *child = (TestNode *)helixRawLoadField(&anchor->next);
        assert(child != NULL);
        assert(child->id == (uint64_t)(1000U + i));
    }

    // Exercise allocations directly out of recycled gaps (both small TLAB
    // allocations and 16 KB medium objects) while preventing heap growth.
    static uintptr_t freshRoot = 0;
    scalanative_GC_add_roots(&freshRoot, &freshRoot + 1);
    TestNode *head = NULL;
    for (int k = 0; k < 2000; k++) {
        TestNode *n = allocNode(90000 + k);
        helixRawStoreField(&n->next, head);
        head = n;
        atomic_store((_Atomic(uintptr_t) *)&freshRoot, (uintptr_t)head);
        if ((k % 200) == 0) {
            uint8_t *med = (uint8_t *)scalanative_GC_alloc_array(byteArrayRtti,
                                                                 16 * 1024, 1);
            assert(med != NULL);
            med[sizeof(ArrayHeader)] = (uint8_t)(k & 0xFF);
        }
    }
    uint32_t gapsAfterAlloc =
        atomic_load_explicit(&helixHeap.recycledGapHint, memory_order_acquire);
    helixHeap.maxRegions = savedMax;

    // Verify D4 + Major #2 end-to-end: after 4 consecutive Humongous
    // allocations that cannot consume recycled gaps, recycledGapMisses advances
    // by EXACTLY +1 per allocation (zero retry double-counting) and
    // HelixHeap_HasUsableRecycledGapHeadroom() flips to false on miss #4.
    // Size the 4th allocation so the heap grows with comfortable free headroom
    // (> reserve+2) and does not trigger a stealth Young GC inside
    // attachFreshYoungChildToB2.
    assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));
    assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                memory_order_acquire) == 0U);
    helixHeap.youngTriggerExplicit = true;
    helixHeap.youngTriggerRatio = 1.1;
    uint64_t yBeforeMiss =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    for (int m = 0; m < 4; m++) {
        size_t humLen = (m == 3) ? (7U * 256U * 1024U - 64U) : (192U * 1024U);
        volatile uint8_t *hum =
            (uint8_t *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1);
        assert(hum != NULL);
        assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                    memory_order_acquire) == (uint32_t)(m + 1));
        if (m < 3) {
            assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));
        }
    }
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == yBeforeMiss);
    assert(atomic_load_explicit(&helixHeap.recycledGapBytes,
                                memory_order_acquire) >=
           helixHeap.tlabMinRefillSize);
    assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                memory_order_acquire) == 4U);
    assert(!HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));
    helixHeap.youngTriggerExplicit = savedTriggerExplicit;
    helixHeap.youngTriggerRatio = savedTriggerRatio;

    // B2 STRICT END-TO-END CHECK: clear recycledGaps directly (keeping Region P
    // strictly in HELIX_REGION_YOUNG + HELIX_BM_ANCHORS_ONLY with
    // `(usedCards % 64) in [1..15]`!), grow headroom so `freshYoungChild` lands
    // in a brand-new UNPINNED Young region, attach it to `anchorB->next`
    // (behind `[objA, zeroedHole]` inside card 0!), force `lowSurvival`
    // (`youngSurvivalPermille = 50`), and run Young GC!
    HelixHeap_ClearRecycledGaps(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.recycledGapBytes,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                memory_order_acquire) == 0U);

    // Guarantee b2RIdx's populated prefix has `(usedCards % 64) in [1..15]` so
    // HelixYoungGC.c's final-tail `(c == cur && runEnd == activeEnd)` clause is
    // deterministically exercised (not just `runLen >= 16U`).
    {
        uintptr_t b2Base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, b2RIdx);
        uintptr_t b2Top = atomic_load_explicit(&helixHeap.regions[b2RIdx].top,
                                               memory_order_acquire);
        size_t b2UsedCards =
            ((size_t)(b2Top - b2Base) + HELIX_CARD_SIZE - 1U) >>
            HELIX_CARD_SHIFT;
        assert(b2UsedCards >= 65U);
        assert((b2UsedCards & 63U) > 0U && (b2UsedCards & 63U) < 16U);
    }

    helixHeap.youngTriggerExplicit = true;
    helixHeap.youngTriggerRatio = 1.1;
    uint32_t childRIdx = attachFreshYoungChildToB2(b2Roots, b2RIdx);
    helixHeap.youngTriggerExplicit = savedTriggerExplicit;
    helixHeap.youngTriggerRatio = savedTriggerRatio;
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == yBeforeMiss);
    assert(!HelixRegion_IsPinned(&helixHeap.regions[childRIdx]));
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    scrubStackFrame();

    uint64_t savedSurv = atomic_load_explicit(&helixHeap.youngSurvivalPermille,
                                              memory_order_relaxed);
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, 50ULL,
                          memory_order_relaxed);
    uint64_t yBefore =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    // Hold a scoped transient pin on `b2Roots[1]` (inside `b2RIdx`) so
    // Init-Young deterministically routes `b2RIdx` through the unmaterialized
    // `YOUNG_FULL_SCAN` (`helix_scanYoungRangePreciseSlots`) path instead of
    // exact non-leaf `HELIX_CSET_YOUNG_PINNED` bitmap pruning (Test 150).
    void *b2ScopedPin = scalanative_GC_pin_scoped((void *)b2Roots[1]);
    HelixCollector_CollectYoung(&helixHeap, true);
    scalanative_GC_unpin_scoped(b2ScopedPin);
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, savedSurv,
                          memory_order_relaxed);
    assert(atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire) >
           yBefore);
    // Proves workerYoungEvac scanned Region P via
    // helix_scanYoungRangePreciseSlots WITHOUT materializing to HELIX_BM_FULL!
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    // Overwrite freed Young regions with churn so any missed intra-card scan
    // corrupts `anchorB->next->id` immediately.
    for (int k = 0; k < 4000; k++) {
        volatile TestNode *churn = allocNode(660000ULL + (uint64_t)k);
        (void)churn;
    }
    TestNode *anchorB = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&b2Roots[1], memory_order_acquire);
    assert((uintptr_t)anchorB == origAnchorB && anchorB->id == 810003ULL);
    TestNode *b2Child = (TestNode *)helixRawLoadField(&anchorB->next);
    assert(b2Child != NULL && b2Child->id == 770999ULL);
    uint32_t b2ChildRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)b2Child);
    assert(!HelixRegion_IsInactiveState(
        (HelixRegionState)atomic_load(&helixHeap.regions[b2ChildRIdx].state)));

    TestNode *cur = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&freshRoot, memory_order_acquire);
    int verified = 0;
    while (cur != NULL) {
        assert(cur->id == (uint64_t)(90000 + (1999 - verified)));
        cur = (TestNode *)helixRawLoadField(&cur->next);
        verified++;
    }
    assert(verified == 2000);

    for (uint32_t i = 0; i < created; i++) {
        TestNode *anchor = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&pinRoots[i], memory_order_acquire);
        assert((uintptr_t)anchor == origAddrs[i]);
        assert(anchor->id == (uint64_t)(5000U + i));
        anchor = NULL;
    }

    // Release roots, clear local stack pointers (`head`, `cur`, `origAddrs`)
    // so conservative `-O0` stack scanning does not keep Test 41's 23 pinned
    // anchors or 2,000-node linked list alive across Full STW into later tests.
    head = NULL;
    cur = NULL;
    memset(origAddrs, 0, sizeof(origAddrs));
    atomic_store((_Atomic(uintptr_t) *)&freshRoot, 0);
    scalanative_GC_remove_roots(&freshRoot, &freshRoot + 1);
    for (int i = 0; i < 3; i++) {
        atomic_store((_Atomic(uintptr_t) *)&b2Roots[i], 0);
    }
    scalanative_GC_remove_roots(&b2Roots[0], &b2Roots[3]);
    for (uint32_t i = 0; i < targetCount; i++) {
        atomic_store((_Atomic(uintptr_t) *)&pinRoots[i], 0);
    }
    scalanative_GC_remove_roots(&pinRoots[0], &pinRoots[targetCount]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_TryShrinkTail(&helixHeap);

    printf("  PASS (pinned %u regions -> Full STW published %u recycled gaps, "
           "B1 moved-holder & B2 ANCHORS_ONLY intra-card scan verified, "
           "survived 2000+ allocs without growth -> %u gaps remaining)\n",
           created, gapsAfterFull, gapsAfterAlloc);
}

// =============================================================================
// Test 42: Full-Phase HelixWorkerMetrics Skew Oracle & Cache-Line Isolation
// Audit
// =============================================================================
static NOINLINE void test42_allocObjArray(_Atomic(uintptr_t) *outRoot,
                                          size_t len) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, len, sizeof(HelixRef_t));
    assert(arr != NULL);
    helixStoreRef(outRoot, arr);
}

static NOINLINE void test42_populateOldGraph(_Atomic(uintptr_t) *anchorRoot,
                                             size_t totalSlots) {
    for (size_t i = 0; i < totalSlots; i++) {
        TestNode *keep = allocNode(420000ULL + i);
        TestNode *trash = allocNode(429000ULL + i);
        (void)trash;
        ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(anchorRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
        helixStoreRef(&slots[i], keep);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test42_populateYoungBatch(_Atomic(uintptr_t) *anchorRoot,
                                               size_t totalSlots,
                                               size_t strideSlots) {
    ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(anchorRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
    for (size_t i = 0; i < totalSlots; i += strideSlots) {
        TestNode *yn = allocNode(430000ULL + i);
        helixStoreRef(&slots[i], yn);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
test42_buildSingleRootYoungTree(_Atomic(uintptr_t) *singleRootHolder) {
    // 3-level Young fanout reachable strictly from 1 Old card slot:
    // 1 Object[32] -> 32 Object[16] non-leaf branches -> 512 byte[4096] leaves
    // (~2.1 MB total) so HelixLocalStack_ShareHalf + youngEvacWorkingWorkers
    // rendezvous must fan out the 32 non-leaf branches across parallel workers.
    ArrayHeader *fanout = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 32U, sizeof(HelixRef_t));
    assert(fanout != NULL);
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(singleRootHolder);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&hSlots[0], fanout);
    for (size_t i = 0; i < 32U; i++) {
        ArrayHeader *branch = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 16U, sizeof(HelixRef_t));
        assert(branch != NULL);
        ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(singleRootHolder);
        ArrayHeader *fCur =
            (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)(hCur + 1));
        HelixAtomicRef_t *fSlots = (HelixAtomicRef_t *)(fCur + 1);
        helixStoreRef(&fSlots[i], branch);
        for (size_t j = 0; j < 16U; j++) {
            void *leaf = scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
            assert(leaf != NULL);
            hCur = (ArrayHeader *)helixLoadRef(singleRootHolder);
            fCur = (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)(hCur + 1));
            ArrayHeader *bCur = (ArrayHeader *)helixLoadRef(
                &((HelixAtomicRef_t *)(fCur + 1))[i]);
            HelixAtomicRef_t *bSlots = (HelixAtomicRef_t *)(bCur + 1);
            helixStoreRef(&bSlots[j], leaf);
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test42_allocDummyYoung(uint64_t id) {
    (void)allocNode(id);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
// Workers can only share the work if the host runs them at the same time.
// A busy host may need a moment to do so: the first retries follow at once, the
// later ones wait a little.
static void test42_giveHostTime(int attempt) {
#ifndef _WIN32
    if (attempt >= 4) {
        usleep(100000);
        return;
    }
#endif
    (void)attempt;
    thread_yield();
}
#endif

NOINLINE void test_worker_slot_skew_oracle_and_cache_line_audit(void) {
    printf("[Test 42] Full-Phase HelixWorkerMetrics Skew Oracle & Cache-Line "
           "Isolation Audit...\n");

    // 1. Hardware cache-line false-sharing layout invariants:
    // Verify hot concurrent write structures & cursors are padded and isolated
    // on distinct HELIX_CACHE_LINE_SIZE lines (64B x86/ARM64, 128B Apple
    // Silicon) so mutators & GC workers never bounce MESI HITM lines.
    assert(sizeof(HelixRegion) == 64U);
    assert((sizeof(HelixWorkerMetrics) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((sizeof(HelixActiveRegionPool) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((sizeof(HelixEvacCopierStripe) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((HELIX_CARD_FINE_BATCH % 64U) == 0U);
    assert(HELIX_CARD_CSET_CLEAR_BATCH == 8192U);

    assert((offsetof(HelixHeap, activeYoungPool) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, activeOldCopyPool) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, activeSurvivorCopyPool) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert(offsetof(HelixHeap, activeOldCopyPool) -
               offsetof(HelixHeap, activeYoungPool) >=
           HELIX_CACHE_LINE_SIZE);
    assert(offsetof(HelixHeap, activeSurvivorCopyPool) -
               offsetof(HelixHeap, activeOldCopyPool) >=
           HELIX_CACHE_LINE_SIZE);

    assert((offsetof(HelixHeap, oldMarkWorkingWorkers) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixHeap, youngEvacWorkingWorkers) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert(offsetof(HelixHeap, youngEvacWorkingWorkers) -
               offsetof(HelixHeap, oldMarkWorkingWorkers) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, taskCursor) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixHeap, oldPhase4Cursor) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, youngCardCursor) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert(offsetof(HelixHeap, oldPhase4Cursor) -
               offsetof(HelixHeap, taskCursor) >=
           HELIX_CACHE_LINE_SIZE);
    assert(offsetof(HelixHeap, youngCardCursor) -
               offsetof(HelixHeap, oldPhase4Cursor) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, workerMetrics) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert(((uintptr_t)&helixHeap.workerMetrics[1] -
            (uintptr_t)&helixHeap.workerMetrics[0]) >= HELIX_CACHE_LINE_SIZE);
    assert(((uintptr_t)&helixHeap.evacCopierStripes[0][1] -
            (uintptr_t)&helixHeap.evacCopierStripes[0][0]) >=
           HELIX_CACHE_LINE_SIZE);

    // Hot atomic counter cache-line isolation (prevent cross-core false
    // sharing between read-mostly metadata/triggers and concurrent writers).
    assert((offsetof(HelixHeap, freeRegionCount) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, oldRegionCount) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert(
        (offsetof(HelixHeap, scannableRegionBitmap) / HELIX_CACHE_LINE_SIZE) !=
        (offsetof(HelixHeap, freeRegionCount) / HELIX_CACHE_LINE_SIZE));
    assert(offsetof(HelixHeap, oldRegionCount) -
               offsetof(HelixHeap, freeRegionCount) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, mediumSuperRegionAllocs) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixHeap, hasRecycledRegions) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, stalledMutators) / HELIX_CACHE_LINE_SIZE) !=
           (offsetof(HelixHeap, hasRecycledRegions) / HELIX_CACHE_LINE_SIZE));
    assert(offsetof(HelixHeap, hasRecycledRegions) -
               offsetof(HelixHeap, mediumSuperRegionAllocs) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, youngPromotedBytes) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, directOldAllocBytes) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, youngAllocatedRegions) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixHeap, promotionRateBps) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert(offsetof(HelixHeap, directOldAllocBytes) -
               offsetof(HelixHeap, youngPromotedBytes) >=
           HELIX_CACHE_LINE_SIZE);
    assert(offsetof(HelixHeap, youngAllocatedRegions) -
               offsetof(HelixHeap, directOldAllocBytes) >=
           HELIX_CACHE_LINE_SIZE);
    assert(offsetof(HelixHeap, promotionRateBps) -
               offsetof(HelixHeap, youngAllocatedRegions) >=
           HELIX_CACHE_LINE_SIZE);

    // Multi-CPU cache-line isolation for mutator TLAB vs safepoint state,
    // ActiveRegionPool read-mostly slots/count vs write-hot refill/contention
    // line, and workerSignalEpoch vs runningWorkersHint.
    assert((offsetof(HelixHeap, workerSignalEpoch) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, runningWorkersHint) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert(offsetof(HelixHeap, runningWorkersHint) -
               offsetof(HelixHeap, workerSignalEpoch) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, workerSlots) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert(offsetof(HelixHeap, workerSlots) -
               offsetof(HelixHeap, runningWorkersHint) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixActiveRegionPool, stripeRefillMask) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert(
        (offsetof(HelixActiveRegionPool, stripeRefillMask) /
         HELIX_CACHE_LINE_SIZE) >
        (offsetof(HelixActiveRegionPool, stripeCount) / HELIX_CACHE_LINE_SIZE));
    assert((offsetof(HelixMutatorThread, state) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixMutatorThread, satbAckEpoch) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    {
        size_t rtCl = HelixFootprint_RuntimeCacheLineSize();
        assert(rtCl >= (size_t)HELIX_CACHE_LINE_SIZE && rtCl <= 256U &&
               (rtCl & (rtCl - 1U)) == 0U);
        assert(((uintptr_t)currentMutatorThread & (rtCl - 1U)) == 0U);
        assert(HelixFootprint_AlignedCalloc(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS,
                                            8192U, 512U) == NULL);
        uint64_t curBefore = HelixFootprint_BucketCurrentBytes(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS);
        const size_t probeAligns[4] = {32U, 64U, 128U, 256U};
        for (size_t ai = 0U; ai < 4U; ai++) {
            size_t reqAlign = probeAligns[ai];
            size_t effAlign = reqAlign < (size_t)HELIX_CACHE_LINE_SIZE
                                  ? (size_t)HELIX_CACHE_LINE_SIZE
                                  : reqAlign;
            void *p = HelixFootprint_AlignedCalloc(
                HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, reqAlign, 512U);
            assert(p != NULL);
            assert(((uintptr_t)p & (effAlign - 1U)) == 0U);
            assert(((const uint8_t *)p)[0] == 0U &&
                   ((const uint8_t *)p)[511] == 0U);
            assert(HelixFootprint_BucketCurrentBytes(
                       HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == curBefore + 512U);
            HelixFootprint_AlignedFree(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, p,
                                       512U);
            assert(HelixFootprint_BucketCurrentBytes(
                       HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == curBefore);
        }
    }

    // 2. Verify HELIX_WORKER_ID_FALLBACK (-1) is a strict no-op on BOTH
    // workerMetrics[0] and workerMetrics[HELIX_WORKER_ID_COORDINATOR] across
    // all 3 counters AND when running real `helix_workerYoungEvac(heap, -1)`.
    {
        HelixWorkerMetrics saved0 = helixHeap.workerMetrics[0];
        HelixWorkerMetrics savedC =
            helixHeap.workerMetrics[HELIX_WORKER_ID_COORDINATOR];
        HelixHeap_RecordWorkerMetrics(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                                      999999U, 888888U, 777777U);
        assert(memcmp(&helixHeap.workerMetrics[0], &saved0,
                      sizeof(HelixWorkerMetrics)) == 0);
        assert(memcmp(&helixHeap.workerMetrics[HELIX_WORKER_ID_COORDINATOR],
                      &savedC, sizeof(HelixWorkerMetrics)) == 0);
        helixHeap.youngCardLimit = 0U;
        atomic_store_explicit(&helixHeap.youngCardCursor, 0U,
                              memory_order_release);
        HelixCollector_ExecuteWorkerTask(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                                         HELIX_TASK_YOUNG_EVAC);
        assert(memcmp(&helixHeap.workerMetrics[0], &saved0,
                      sizeof(HelixWorkerMetrics)) == 0);
        assert(memcmp(&helixHeap.workerMetrics[HELIX_WORKER_ID_COORDINATOR],
                      &savedC, sizeof(HelixWorkerMetrics)) == 0);
    }

    // 3. Build a multi-region fragmented Old + Humongous dirty-card workload
    // large enough to exceed per-task skew floors (`yWork >= 4*P*64`,
    // `omWork >= 64*P`) with multi-worker fanout (`workers >= 2` under MT) so
    // the full-phase skew oracle assertions are strictly non-vacuous.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);

    static _Atomic(uintptr_t) anchorRoot = 0;
    static _Atomic(uintptr_t) dirtyHumRoot = 0;
    scalanative_GC_add_roots(&anchorRoot, &anchorRoot + 1);
    scalanative_GC_add_roots(&dirtyHumRoot, &dirtyHumRoot + 1);

    const size_t totalSlots = 8192U;
    test42_allocObjArray(&anchorRoot, totalSlots);

    // Populate 4,096 live + 4,096 dead nodes (~50% survival across ~4 Old
    // regions -> guaranteed eligible for Old Group evacuation and >= 4,096
    // live Old objects across ~64 spans for non-vacuous OldMark IF checking).
    test42_populateOldGraph(&anchorRoot, totalSlots);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Drop half the Old nodes to create fragmented Old regions (< 85% live)
    // and trigger a full Old Mark -> BuildRSet -> EvacGroup -> UpdateRefs ->
    // MergeCards cycle.
    quiesceBgGcBegin();
    {
        ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(&anchorRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
        for (size_t i = 0; i < totalSlots; i += 2U) {
            atomic_store_explicit(&slots[i], 0U, memory_order_release);
        }
    }
    quiesceBgGcEnd();
    scrubStackFrame();

    assert(HelixCollector_CollectOld(&helixHeap, true));

    uint64_t rsetWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_BUILD_RSET].lastWorkTotal,
        memory_order_acquire);
    uint64_t oeWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_EVAC_GROUP].lastWorkTotal,
        memory_order_acquire);
    uint64_t urWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_UPDATE_REFS].lastWorkTotal,
        memory_order_acquire);
    uint64_t mcWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MERGE_CARDS].lastWorkTotal,
        memory_order_acquire);
    assert(rsetWork > 0ULL && oeWork > 0ULL && urWork > 0ULL && mcWork > 0ULL);

    uint64_t omWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastWorkTotal,
        memory_order_acquire);
    uint64_t omBytes = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
        memory_order_acquire);
    uint32_t omWorkers = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastWorkerCount,
        memory_order_acquire);
    uint32_t omWorkIF =
        atomic_load_explicit(&helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK]
                                  .lastWorkImbalancePermille,
                             memory_order_acquire);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Under heavy host CPU contention, allow bounded warm retries for OldMark
    // parallel fanout without relaxing `omWorkers >= 2U` or `omWorkIF <=
    // 2500U`.
    if (helixHeap.normalGcThreads >= 3) {
        for (int omRetry = 0;
             omRetry < 39 && (omWorkers < 2U || omWorkIF > 2500U); omRetry++) {
            printf("  [Note] Test 42 OldMark retry %d/39 (workers=%u IF=%u)\n",
                   omRetry + 1, omWorkers, omWorkIF);
            test42_giveHostTime(omRetry);
            scrubStackFrame();
            assert(HelixCollector_CollectOld(&helixHeap, true));
            omWork = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastWorkTotal,
                memory_order_acquire);
            omBytes = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
                memory_order_acquire);
            omWorkers = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastWorkerCount,
                memory_order_acquire);
            omWorkIF = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK]
                     .lastWorkImbalancePermille,
                memory_order_acquire);
        }
    }
#endif

    // 1 MiB Humongous Object[] (2,048 512B cards) allocated after CollectOld
    // so `taskSkewReports[HELIX_TASK_YOUNG_EVAC]` exceeds `minWork` (1024 cards
    // on 4 threads) and exercises genuine multi-worker Two-Gear IF computation
    // without skewing OldMark with a single 1 MiB zeroed array.
    const size_t cardStrideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t humSlots = 2048U * cardStrideSlots;
    test42_allocObjArray(&dirtyHumRoot, humSlots);
    uint64_t yWork = 0ULL;
    uint64_t yBytes = 0ULL;
    uint32_t yWorkers = 0U;
    uint32_t yWorkIF = 0U;
    uint32_t yBytesIF = 0U;
    uint32_t expectedMinY = 2U;
    uint64_t cardSum = 0ULL;
    uint64_t cardMax = 0ULL;
    uint64_t pubCardTotal = 0ULL;
    uint32_t pubCardIF = 0U;
    for (int yAttempt = 0; yAttempt < 40; yAttempt++) {
        if (yAttempt > 0) {
            printf("  [Note] Test 42 YoungEvac retry %d/39 (workers=%u "
                   "workIF=%u bytesIF=%u)\n",
                   yAttempt, yWorkers, yWorkIF, yBytesIF);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
            test42_giveHostTime(yAttempt);
#endif
        }
        quiesceBgGcBegin();
        test42_populateYoungBatch(&dirtyHumRoot, humSlots, cardStrideSlots);
        quiesceBgGcEnd();
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));

        quiesceBgGcBegin();
        yWork = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkTotal,
            memory_order_acquire);
        yBytes = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastBytesTotal,
            memory_order_acquire);
        yWorkers = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkerCount,
            memory_order_acquire);
        yWorkIF = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                 .lastWorkImbalancePermille,
            memory_order_acquire);
        yBytesIF = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                 .lastBytesImbalancePermille,
            memory_order_acquire);
        cardSum = 0ULL;
        cardMax = 0ULL;
        for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
            uint64_t sc = (uint64_t)atomic_load_explicit(
                &helixHeap.youngWorkerCardsScanned[w], memory_order_acquire);
            cardSum += sc;
            if (sc > cardMax) {
                cardMax = sc;
            }
        }
        pubCardTotal = (uint64_t)atomic_load_explicit(
            &helixHeap.lastYoungCardTotalScanned, memory_order_acquire);
        pubCardIF = atomic_load_explicit(
            &helixHeap.lastYoungCardImbalancePermille, memory_order_acquire);
        size_t commBytes42 = (size_t)HelixHeap_CommittedRegions(&helixHeap)
                             << helixHeap.regionShift;
        quiesceBgGcEnd();
        expectedMinY = (commBytes42 <= ((size_t)32U << 20)) ? 2U : 3U;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (helixHeap.normalGcThreads < 3 ||
            (yWorkers >= expectedMinY && yWorkIF <= 2500U &&
             yBytesIF <= 2500U)) {
            break;
        }
#else
        break;
#endif
    }

    assert(yWork >= 2048ULL && yBytes > 0ULL);
    assert(omWork >= 1024ULL && omBytes > 0ULL);
    // Independently verify per-worker `youngWorkerCardsScanned[]` aggregation
    // matches `lastYoungCardTotalScanned` and exact `P * max / sum` IF math
    // (unaffected by trailing `ReclaimRegions` overwriting `workerMetrics[]`),
    // and confirm YoungEvac & OldMark exceeded their `minWork` floors so
    // `IF <= 2500U` assertions are strictly non-vacuous.
    {
        assert(cardSum == pubCardTotal && cardSum == yWork);
        uint64_t minYoungFloor =
            (uint64_t)yWorkers * 4ULL * (uint64_t)HELIX_CARD_FINE_BATCH;
        if (yWorkers >= 2U && cardSum >= minYoungFloor) {
            uint32_t expectedIF =
                (uint32_t)(((uint64_t)yWorkers * cardMax * 1000ULL) / cardSum);
            assert(yWorkIF == expectedIF && pubCardIF == expectedIF);
        }
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (helixHeap.normalGcThreads >= 3) {
        assert(yWorkers >= expectedMinY);
        assert(omWorkers >= 2U);
    }
#else
    (void)expectedMinY;
#endif
    if (yWorkers <= 8U) {
        assert(yWork >=
               (uint64_t)yWorkers * 4ULL * (uint64_t)HELIX_CARD_FINE_BATCH);
    }
    assert(omWork >= (uint64_t)omWorkers * 64ULL);
    assert(yWorkIF <= 2500U && yBytesIF <= 2500U);
    assert(omWorkIF <= 2500U);

    // Verify surviving graph integrity after full Old + Young cycles.
    ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(&anchorRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
    for (size_t i = 0; i < totalSlots; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        if ((i % 2U) == 1U) {
            verifyNode(n, 420000ULL + i);
        } else {
            assert(n == NULL);
        }
    }
    ArrayHeader *humCheck = (ArrayHeader *)helixLoadRef(&dirtyHumRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(humCheck + 1);
    for (size_t i = 0; i < humSlots; i += cardStrideSlots) {
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[i]);
        verifyNode(n, 430000ULL + i);
    }

    atomic_store_explicit(&anchorRoot, 0U, memory_order_release);
    atomic_store_explicit(&dirtyHumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&dirtyHumRoot, &dirtyHumRoot + 1);
    scalanative_GC_remove_roots(&anchorRoot, &anchorRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Verify concentrated single-root deep Young graph evacuation fans out
    // across parallel GC workers via HelixLocalStack_ShareHalf +
    // youngEvacWorkingWorkers rendezvous (strictly seeded by 1 dirty Old card,
    // bytesIF <= 2.50, zero skew).
    uint64_t srWork = 0ULL;
    uint32_t srBytesIF = 1000U;
    {
        static _Atomic(uintptr_t) singleRootHolder = 0;
        scalanative_GC_add_roots(&singleRootHolder, &singleRootHolder + 1);
        test42_allocObjArray(&singleRootHolder, 1U);
        scrubStackFrame();
        // Promote/tenure singleRootHolder into Old, then run 1 dummy Young GC
        // (csetCount >= 1) to swap & clear its in-place tenuring dirty cards so
        // ONLY 1 dirty card seeds the entire 2.1 MB Young tree.
        for (int p = 0; p < HELIX_PROMOTION_AGE + 1; p++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        test42_allocDummyYoung(428888ULL);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        {
            Object *holderObj = helixLoadRef(&singleRootHolder);
            uint32_t holderR =
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holderObj);
            assert(atomic_load_explicit(&helixHeap.regions[holderR].state,
                                        memory_order_acquire) ==
                   HELIX_REGION_OLD);
        }
        uint64_t srBytes = 0ULL;
        uint32_t srWorkers = 0U;
        for (int srAttempt = 0; srAttempt < 100; srAttempt++) {
            if (srAttempt > 0) {
                // Wait longer each time: the other worker may not have had a
                // CPU at all.
                usleep(1000U * (unsigned)srAttempt);
                quiesceBgGcBegin();
                ArrayHeader *hArr =
                    (ArrayHeader *)helixLoadRef(&singleRootHolder);
                HelixAtomicRef_t *hS = (HelixAtomicRef_t *)(hArr + 1);
                helixStoreRef(&hS[0], NULL);
                HelixMutatorThread_RetireBuffers(currentMutatorThread);
                quiesceBgGcEnd();
                scrubStackFrame();
                assert(HelixCollector_CollectYoung(&helixHeap, true));
            }
            quiesceBgGcBegin();
            test42_buildSingleRootYoungTree(&singleRootHolder);
            // Reset skew report & pending bg flags before measured CollectYoung
            // so metrics strictly reflect this single-root Young evacuation.
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkTotal,
                0ULL, memory_order_release);
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesTotal,
                0ULL, memory_order_release);
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastWorkerCount,
                0U, memory_order_release);
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesImbalancePermille,
                0U, memory_order_release);
            atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                                  memory_order_release);
            atomic_store_explicit(&helixHeap.bgRequestOld, false,
                                  memory_order_release);
            quiesceBgGcEnd();
            scrubStackFrame();
            assert(HelixCollector_CollectYoung(&helixHeap, true));
            srWork = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkTotal,
                memory_order_acquire);
            srBytes = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesTotal,
                memory_order_acquire);
            srWorkers = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastWorkerCount,
                memory_order_acquire);
            srBytesIF = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesImbalancePermille,
                memory_order_acquire);
            uint32_t srPinned = atomic_load_explicit(
                &helixHeap.lastYoungPinnedRegions, memory_order_acquire);
            if (srPinned == 0U) {
                assert(srWork >= 1ULL && srWork <= 4ULL);
            }
            assert(srBytes >= 1500000ULL);
            if (srWorkers >= 2U && srBytesIF <= 2500U) {
                break;
            }
        }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (helixHeap.normalGcThreads >= 2) {
            assert(srWorkers >= 2U);
            assert(srBytesIF <= 2500U);
        }
#endif
        atomic_store_explicit(&singleRootHolder, 0U, memory_order_release);
        scalanative_GC_remove_roots(&singleRootHolder, &singleRootHolder + 1);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  PASS (cache-line=%uB isolated pools/cursors/metrics; Young "
           "w=%u work=%llu/bytes=%llu IF=%.2f/%.2f; 1-card tree cards=%llu "
           "bytesIF=%.2f; OldMark w=%u work=%llu IF=%.2f; RSet=%llu Evac=%llu "
           "UpdRef=%llu Merge=%llu)\n",
           (unsigned)HELIX_CACHE_LINE_SIZE, yWorkers, (unsigned long long)yWork,
           (unsigned long long)yBytes, (double)yWorkIF / 1000.0,
           (double)yBytesIF / 1000.0, (unsigned long long)srWork,
           (double)srBytesIF / 1000.0, omWorkers, (unsigned long long)omWork,
           (double)omWorkIF / 1000.0, (unsigned long long)rsetWork,
           (unsigned long long)oeWork, (unsigned long long)urWork,
           (unsigned long long)mcWork);
}

// =============================================================================
// Test 43: Phase 4 Double-Buffered Delta-to-RSet Demotion & 3-State Cards
// =============================================================================
static NOINLINE void test43_populateOldRegions(_Atomic(uintptr_t) *oldListRoot,
                                               size_t numPairs) {
    for (size_t i = 0; i < numPairs; i++) {
        TestNode *n = allocNode(430000ULL + i);
        ArrayHeader *payload = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 2000U, sizeof(uint8_t));
        assert(n != NULL && payload != NULL);
        helixStoreRef((HelixAtomicRef_t *)&n->next, payload);
        ArrayHeader *ol = (ArrayHeader *)helixLoadRef(oldListRoot);
        HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(ol + 1);
        helixStoreRef(&olSlots[i], n);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test43_dropThirdOldNodes(_Atomic(uintptr_t) *oldListRoot,
                                              size_t numPairs) {
    ArrayHeader *ol = (ArrayHeader *)helixLoadRef(oldListRoot);
    HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(ol + 1);
    for (size_t i = 0; i < numPairs; i += 3U) {
        helixStoreRef(&olSlots[i], NULL);
    }
}

static NOINLINE void test43_wireHolderCards(_Atomic(uintptr_t) *holderRoot,
                                            _Atomic(uintptr_t) *oldListRoot,
                                            size_t holderCards,
                                            size_t cardStrideSlots,
                                            size_t numPairs) {
    for (size_t card = 0; card < holderCards; card++) {
        size_t slotIdx = card * cardStrideSlots;
        if ((card & 1U) == 0U) {
            TestNode *yNode = allocNode(440000ULL + card);
            assert(yNode != NULL);
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
            HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(hCur + 1);
            helixStoreRef(&hSlots[slotIdx], yNode);
        } else {
            // Point to surviving non-multiple-of-3 Old nodes spread across all
            // candidate Old regions (including future groups g >= 1).
            size_t idx = (card * 17U) % numPairs;
            if ((idx % 3U) == 0U) {
                idx = (idx + 1U) % numPairs;
            }
            ArrayHeader *olCur = (ArrayHeader *)helixLoadRef(oldListRoot);
            HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(olCur + 1);
            TestNode *oTarget = (TestNode *)helixLoadRef(&olSlots[idx]);
            assert(oTarget != NULL);
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
            HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(hCur + 1);
            helixStoreRef(&hSlots[slotIdx], oTarget);
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_phase4_delta_to_rset_demotion(void) {
    printf("[Test 43] Phase 4 Double-Buffered Delta-to-RSet Demotion & 3-State "
           "Cards...\n");

    // 1. Unit audit of 3-state card CAS (`HelixBarrier_MarkCardYoungOnly`) and
    //    3-way SIMD card scan (`HelixSimd_FindNextDirtyCardTriple`).
    uint8_t cardA[256];
    uint8_t cardB[256];
    uint8_t cardD[256];
    memset(cardA, 0, sizeof(cardA));
    memset(cardB, 0, sizeof(cardB));
    memset(cardD, 0, sizeof(cardD));
    HelixBarrier_MarkCardYoungOnly(cardA, 7);
    assert(cardA[7] == HELIX_CARD_YOUNG_ONLY);
    // Must NEVER downgrade a concurrent mutator `HELIX_CARD_DIRTY (1)` write!
    cardA[19] = HELIX_CARD_DIRTY;
    HelixBarrier_MarkCardYoungOnly(cardA, 19);
    assert(cardA[19] == HELIX_CARD_DIRTY);

    memset(cardA, 0, sizeof(cardA));
    cardA[73] = HELIX_CARD_DIRTY;
    cardB[141] = HELIX_CARD_YOUNG_ONLY;
    cardD[219] = HELIX_CARD_DIRTY;
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 0, 256) ==
           73U);
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 74, 256) ==
           141U);
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 142, 256) ==
           219U);
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 220, 256) ==
           256U);

    // 2. End-to-end multi-group Phase 4 demotion verification:
    //    Build ~77 sparse Old regions (~67% live, forcing Hand-Over-Hand
    //    Grouping into >= 2 groups on the 32 MB / 128-region test heap), plus
    //    a 768 KiB (1536-card) Humongous `holderArr` holding BOTH persistent
    //    Old->Young refs and cross-group Old->Old refs dirtied in `cardTable`
    //    right before CollectOld.
    _Static_assert(8U <= HELIX_MAX_GROUPS,
                   "Test 43 requires HELIX_MAX_GROUPS >= 8");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Synchronize test knob mutations (`tenuringThreshold`, `maxGroups`,
    // `oldTriggerMinRegions`) strictly under `gcCycleLock` so background GC
    // threads never race on non-atomic heap config fields or fire a proactive
    // Old GC before Test 43's explicit `CollectOld`.
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint32_t savedMaxGroups = helixHeap.maxGroups;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    helixHeap.maxGroups = 8U;
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) holderRoot;
    static _Atomic(uintptr_t) oldListRoot;
    atomic_store_explicit(&holderRoot, 0U, memory_order_release);
    atomic_store_explicit(&oldListRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&holderRoot, &holderRoot + 1);
    scalanative_GC_add_roots(&oldListRoot, &oldListRoot + 1);

    const size_t cardStrideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t holderCards = 1536U;
    const size_t holderSlots = holderCards * cardStrideSlots;
    test42_allocObjArray(&holderRoot, holderSlots);

    const size_t numPairs = 9600U;
    test42_allocObjArray(&oldListRoot, numPairs);
    test43_populateOldRegions(&oldListRoot, numPairs);

    // Promote all 9,600 nodes + 2 KB payloads (~19 MB = ~77 Old regions) into
    // Old regions until `youngRegionCount == 0` so no leftover Young regions
    // trigger a pre-group Young GC during CollectOld, then drop every 3rd entry
    // so ~77 Old regions sit at ~67% live density (~51 live regions vs <= 45
    // free regions -> forces Hand-Over-Hand Grouping into >= 2 groups
    // deterministically in ST & MT!).
    for (int c = 0; c < 12; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        if (atomic_load_explicit(&helixHeap.youngRegionCount,
                                 memory_order_acquire) == 0U) {
            break;
        }
    }
    assert(atomic_load_explicit(&helixHeap.oldRegionCount,
                                memory_order_acquire) >= 40U);
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);
    test43_dropThirdOldNodes(&oldListRoot, numPairs);

    // Clear any stale async GC flags before wiring fresh Young & Old refs into
    // `holderArr` (which allocates only ~64 KiB = 1 Young region, well below
    // Young GC trigger thresholds so `yNode` stays Young throughout
    // CollectOld).
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    // Wire fresh Young & Old refs into `holderArr` OUTSIDE `quiesceBgGcBegin`
    // (never allocate while holding `gcCycleLock`), and assert neither a
    // Young GC nor a background Old GC intervened before our `CollectOld`.
    uint64_t ygcBeforeWire =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    uint64_t oldBeforeWire =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    test43_wireHolderCards(&holderRoot, &oldListRoot, holderCards,
                           cardStrideSlots, numPairs);
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == ygcBeforeWire);
    assert(atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire) ==
           oldBeforeWire);
    scrubStackFrame();

    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == ygcBeforeWire);

    // Read `groupPlan.groupCount`, restore test config knobs, check auxiliary
    // card-table zero-invariants, and directly verify `YOUNG_ONLY (2)` card
    // demotion strictly under `gcCycleLock` (100% TSan race-free).
    quiesceBgGcBegin();
    uint32_t gCount = helixHeap.groupPlan.groupCount;
    helixHeap.maxGroups = savedMaxGroups;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    uint64_t g0Delta = atomic_load_explicit(
        &helixHeap.lastOldGroupDeltaScans[0], memory_order_acquire);
    uint64_t laterDeltaSum = 0ULL;
    for (uint32_t g = 1; g < gCount && g < HELIX_MAX_GROUPS; g++) {
        laterDeltaSum += atomic_load_explicit(
            &helixHeap.lastOldGroupDeltaScans[g], memory_order_acquire);
    }
    uint64_t demotedEdges = atomic_load_explicit(
        &helixHeap.lastOldGroupDemotedEdges, memory_order_acquire);

    // Non-vacuous multi-group verification: Group 0 scanned the pre-Group-0
    // dirty cards, demoted future-group edges (`demotedEdges > 0`), and
    // subsequent groups did NOT rescan the quiet YOUNG_ONLY cards (eliminating
    // O(G * |DeltaCards|) amplification).
    assert(gCount >= 2U);
    assert(g0Delta >= holderCards / 2U);
    assert(demotedEdges > 0ULL);
    assert(laterDeltaSum < g0Delta);

    // Auxiliary Old Phase 4 card buffers must satisfy strict zero-invariants!
    size_t commCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < commCards; c++) {
        assert(helixHeap.oldGroupDeltaSnap[c] == HELIX_CARD_CLEAN);
        assert(helixHeap.oldGroupCardSnapshot[c] == HELIX_CARD_CLEAN);
        assert(helixHeap.oldGroupDrainCards[c] == HELIX_CARD_CLEAN);
    }

    // Directly verify end-to-end 3-state card demotion: even cards of
    // `holderArr` (which carry persistent Old->Young refs and saw no mutator
    // writes after CollectOld began) must now be `HELIX_CARD_YOUNG_ONLY (2)`.
    {
        ArrayHeader *hSnap = (ArrayHeader *)helixLoadRef(&holderRoot);
        HelixAtomicRef_t *hSnapSlots = (HelixAtomicRef_t *)(hSnap + 1);
        for (size_t card = 0; card < holderCards; card += 2U) {
            size_t cIdx = HelixHeap_CardIndex(
                &helixHeap, (uintptr_t)&hSnapSlots[card * cardStrideSlots]);
            assert(helixHeap.cardTable[cIdx] == HELIX_CARD_YOUNG_ONLY);
        }
    }
    quiesceBgGcEnd();

    // Verify 100% of Old->Young cards (demoted to `HELIX_CARD_YOUNG_ONLY = 2`)
    // are still preserved across a subsequent Young GC, AND 100% of cross-group
    // Old->Old pointers survived multi-group evacuation with zero dangling
    // refs!
    HelixCollector_CollectYoung(&helixHeap, true);

    ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&holderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(hCur + 1);
    for (size_t card = 0; card < holderCards; card++) {
        size_t slotIdx = card * cardStrideSlots;
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[slotIdx]);
        if ((card & 1U) == 0U) {
            verifyNode(n, 440000ULL + card);
        } else {
            size_t idx = (card * 17U) % numPairs;
            if ((idx % 3U) == 0U) {
                idx = (idx + 1U) % numPairs;
            }
            verifyNode(n, 430000ULL + idx);
        }
    }
    ArrayHeader *olCur = (ArrayHeader *)helixLoadRef(&oldListRoot);
    HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(olCur + 1);
    for (size_t i = 0; i < numPairs; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&olSlots[i]);
        if ((i % 3U) == 0U) {
            assert(n == NULL);
        } else {
            verifyNode(n, 430000ULL + i);
            ArrayHeader *p =
                (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&n->next);
            assert(p != NULL && p->length == 2000U);
        }
    }

    atomic_store_explicit(&holderRoot, 0U, memory_order_release);
    atomic_store_explicit(&oldListRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&oldListRoot, &oldListRoot + 1);
    scalanative_GC_remove_roots(&holderRoot, &holderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (groups=%u, G0_deltaCards=%llu, G1..G%u_deltaCards=%llu, "
           "demotedEdges=%llu, 100%% Old->Young & cross-group refs intact)\n",
           gCount, (unsigned long long)g0Delta, gCount > 0 ? gCount - 1U : 0U,
           (unsigned long long)laterDeltaSum, (unsigned long long)demotedEdges);
}

// =============================================================================
// Test 44: STW Parallel Root Stealing, O(1) Young-Clean VT Stack Skipping,
//          Shared-Pinned-Region Soundness & Parallel Final-Mark VT Tracing
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test44StackMutatorArgs {
    uint64_t id;
    atomic_int *readyCount;
    atomic_bool *stopFlag;
    atomic_uintptr_t origYoungAddr;
    atomic_bool verifiedOk;
} Test44StackMutatorArgs;

static NOINLINE void *test44StackMutatorThread(void *raw) {
    Test44StackMutatorArgs *a = (Test44StackMutatorArgs *)raw;
    // Keep a Young node live SOLELY on this carrier thread's C stack across
    // multiple parallel STW root scans (proving parallel stack-stealing pins
    // every mutator thread's stack root without dropping any thread).
    TestNode *volatile stackYoung = allocNode(449000ULL + a->id);
    assert(stackYoung != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uintptr_t origAddr = (uintptr_t)stackYoung;
    atomic_store_explicit(&a->origYoungAddr, origAddr, memory_order_release);
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);

    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        scalanative_GC_yield();
        thread_yield();
    }

    TestNode *after = stackYoung;
    assert((uintptr_t)after == origAddr);
    verifyNode(after, 449000ULL + a->id);
    atomic_store_explicit(&a->verifiedOk, true, memory_order_release);
    return NULL;
}
#endif

static NOINLINE void test44_allocFreshUnpinnedYoungDummy(uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(id);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void test44_allocRaceOwner(_Atomic(uintptr_t) *raceOwnerRoot,
                                           MockCapturedStack *raceStack) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    MockSuspendedStacks *raceOwner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    raceOwner->capturedStackBuf = (void *)raceStack;
    scalanative_GC_trace_owned(raceOwner, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(raceOwnerRoot, raceOwner);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

#define TEST44_ADDR_MASK ((uintptr_t)0x5A5A5A5A5A5A5A5AULL)

NOINLINE static uintptr_t
test44_setupCaptureRaceYoungTarget(MockCapturedStack *raceStack,
                                   uint32_t *outReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yRace = allocNode(445100ULL);
    assert(yRace != NULL);
    uintptr_t origAddr = (uintptr_t)yRace;
    *outReg = HelixHeap_RegionIndex(&helixHeap, origAddr);
    raceStack->words[2] = origAddr;
    raceStack->skipScan = false;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return origAddr ^ TEST44_ADDR_MASK;
}

static NOINLINE void test44_setupSharedPinnedPair(
    _Atomic(uintptr_t) *vtARoot, _Atomic(uintptr_t) *vtBRoot,
    MockCapturedStack *stackA, MockCapturedStack *stackB, uintptr_t *outMaskA,
    uintptr_t *outMaskB, uint32_t *outSharedRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yA = allocNode(446100ULL);
    TestNode *yB = allocNode(446200ULL);
    assert(yA != NULL && yB != NULL);
    uint32_t regA = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yA);
    uint32_t regB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yB);
    assert(regA == regB);
    *outMaskA = (uintptr_t)yA ^ TEST44_ADDR_MASK;
    *outMaskB = (uintptr_t)yB ^ TEST44_ADDR_MASK;
    *outSharedRegion = regA;
    stackA->words[1] = (uintptr_t)yA;
    stackB->words[5] = (uintptr_t)yB;
    // Isolate `vtA`/`vtB` into a separate Young region so ONLY
    // `stackA`/`stackB` can keep `regA` alive & pinned!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    MockSuspendedStacks *vtA =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    MockSuspendedStacks *vtB =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtA->capturedStackBuf = (void *)stackA;
    vtB->capturedStackBuf = (void *)stackB;
    // Register both vtA and vtB (work-stealing scan order is arbitrary;
    // whichever runs second must record hitYoungGen BEFORE IsPinned!).
    scalanative_GC_trace_owned(vtA, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    scalanative_GC_trace_owned(vtB, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(vtARoot, vtA);
    helixStoreRef(vtBRoot, vtB);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void test44_verifyStackWord(const MockCapturedStack *st,
                                            size_t slot, uintptr_t maskedAddr,
                                            uint64_t expectedId) {
    uintptr_t actual = st->words[slot];
    assert((actual ^ TEST44_ADDR_MASK) == maskedAddr);
    verifyNode((TestNode *)actual, expectedId);
}

static NOINLINE void test44_populateOldTargets(_Atomic(uintptr_t) *oldRoot,
                                               size_t nOldTargets) {
    for (size_t i = 0; i < nOldTargets; i++) {
        TestNode *n = allocNode(441000ULL + i);
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(oldRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        helixStoreRef(&slots[i], n);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE uintptr_t
test44_setupEvacControl(_Atomic(uintptr_t) *oldTargetsRoot, uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *ctrl = allocNode(id);
    assert(ctrl != NULL);
    uintptr_t masked = (uintptr_t)ctrl ^ TEST44_ADDR_MASK;
    // Anchor `ctrl` strictly from an already-Old object (`oldTargets[0]->next`)
    // rather than a conservative root so `ctrl`'s Young region stays UNPINNED
    // in Young CSet and MUST actually evacuate & relocate on the next Young GC!
    ArrayHeader *oldArr = (ArrayHeader *)helixLoadRef(oldTargetsRoot);
    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(oldArr + 1);
    TestNode *oldAnchor = (TestNode *)helixLoadRef(&oldSlots[0]);
    assert(oldAnchor != NULL);
    helixStoreRef((HelixAtomicRef_t *)&oldAnchor->next, ctrl);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return masked;
}

static NOINLINE void
test44_verifyEvacControlMoved(_Atomic(uintptr_t) *oldTargetsRoot,
                              uintptr_t origMask, uint64_t expectedId) {
    ArrayHeader *oldArr = (ArrayHeader *)helixLoadRef(oldTargetsRoot);
    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(oldArr + 1);
    TestNode *oldAnchor = (TestNode *)helixLoadRef(&oldSlots[0]);
    assert(oldAnchor != NULL);
    TestNode *moved =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&oldAnchor->next);
    assert(moved != NULL);
    assert(((uintptr_t)moved ^ TEST44_ADDR_MASK) != origMask);
    verifyNode(moved, expectedId);
    helixStoreRef((HelixAtomicRef_t *)&oldAnchor->next, NULL);
}

static NOINLINE uintptr_t test44_reRegisterWithExtraTailYoung(
    _Atomic(uintptr_t) *ownersRoot, size_t idx, MockCapturedStack *stackSlot,
    size_t extraTailIdx, uint32_t *outReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yFresh = allocNode(447100ULL);
    assert(yFresh != NULL);
    uintptr_t origAddr = (uintptr_t)yFresh;
    *outReg = HelixHeap_RegionIndex(&helixHeap, origAddr);
    // Place the Young target SOLELY in the trailing `extraWords` scalar/SIMD
    // tail slot so we exercise BOTH `RegisterSpecialObjectUnique` cache
    // invalidation AND Young discovery via `extraWords`!
    stackSlot->extraWords[extraTailIdx] = origAddr;
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(ownersRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)helixLoadRef(&slots[idx]);
    assert(owner != NULL);
    scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return origAddr ^ TEST44_ADDR_MASK;
}

static NOINLINE void test44_verifyExtraWord(const MockCapturedStack *st,
                                            size_t extraIdx,
                                            uintptr_t maskedAddr,
                                            uint64_t expectedId) {
    uintptr_t actual = st->extraWords[extraIdx];
    assert((actual ^ TEST44_ADDR_MASK) == maskedAddr);
    verifyNode((TestNode *)actual, expectedId);
}

static NOINLINE void test44_setupNestedAndCyclicVtChains(
    _Atomic(uintptr_t) *outerRoot, MockCapturedStack *outerStack,
    MockCapturedStack *innerStack, MockCapturedStack *cycleAStack,
    MockCapturedStack *cycleBStack) {
    TestNode *nestedTarget = allocNode(448100ULL);
    TestNode *cycleTarget = allocNode(448200ULL);
    assert(nestedTarget != NULL && cycleTarget != NULL);
    innerStack->words[7] = (uintptr_t)nestedTarget;
    cycleBStack->words[6] = (uintptr_t)cycleTarget;

    MockSuspendedStacks *vtInner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtInner->capturedStackBuf = (void *)innerStack;
    scalanative_GC_trace_owned(vtInner, mockVThreadStackTracer,
                               mockVThreadStackTracer);

    // Mutual VT-to-VT cycle (`vtCycleA <-> vtCycleB`) reachable ONLY via
    // `vtInner`, proving Final-Mark fixpoint terminates cleanly on cycles.
    MockSuspendedStacks *vtCycleA =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    MockSuspendedStacks *vtCycleB =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtCycleA->capturedStackBuf = (void *)cycleAStack;
    vtCycleB->capturedStackBuf = (void *)cycleBStack;
    scalanative_GC_trace_owned(vtCycleA, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    scalanative_GC_trace_owned(vtCycleB, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    cycleAStack->words[2] = (uintptr_t)vtCycleB;
    cycleBStack->words[2] = (uintptr_t)vtCycleA;
    innerStack->words[4] = (uintptr_t)vtCycleA;

    // vtInner is reachable ONLY via vtOuter's suspended stack (never rooted!).
    outerStack->words[3] = (uintptr_t)vtInner;

    MockSuspendedStacks *vtOuter =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtOuter->capturedStackBuf = (void *)outerStack;
    scalanative_GC_trace_owned(vtOuter, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(outerRoot, vtOuter);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_stw_parallel_root_stealing_and_vt_young_clean_skip(void) {
    printf("[Test 44] STW Parallel Root Stealing, O(1) VT Young-Clean Skip & "
           "Parallel Final-Mark VT Tracing...\n");

    // 0. Unit audit of 4-wide & 8-wide 64B cache-line SIMD heap filters
    //    (`HelixSimd_InHeapMask4` / `HelixSimd_InHeapMask8`), covering zero,
    //    span==0, base==0, all-hit, individual lanes, exact bounds, high-bit
    //    (>2^63) values, and 256-iteration PRNG cross-check vs scalar SWAR.
    {
#if UINTPTR_MAX == UINT64_MAX
        const uintptr_t base = (uintptr_t)0x0000100000000000ULL;
        const size_t span = (size_t)0x0000000100000000ULL; // 4 GiB
#else
        const uintptr_t base = (uintptr_t)0x10000000U;
        const size_t span = (size_t)0x10000000U; // 256 MiB
#endif
        uintptr_t zeros[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        assert(HelixSimd_InHeapMask4(zeros, base, span) == 0U);
        assert(HelixSimd_InHeapMask8(zeros, base, span) == 0U);
        // span == 0 rejects all values; base == 0 matches 0 when span > 0.
        assert(HelixSimd_InHeapMask4(zeros, base, 0U) == 0U);
        assert(HelixSimd_InHeapMask8(zeros, base, 0U) == 0U);
        assert(HelixSimd_InHeapMask8(zeros, 0U, 0U) == 0U);
        assert(HelixSimd_InHeapMask4(zeros, 0U, 64U) == 0x0FU);
        assert(HelixSimd_InHeapMask8(zeros, 0U, 64U) == 0xFFU);

        uintptr_t nonHeap[8] = {
            0U,
            base - 1U,
            base + span,
            (uintptr_t)(UINTPTR_MAX >> 1),
            (uintptr_t)((UINTPTR_MAX >> 1) + 1U),
            UINTPTR_MAX,
            0x12345U,
            base - 8U,
        };
        assert(HelixSimd_InHeapMask4(&nonHeap[0], base, span) == 0U);
        assert(HelixSimd_InHeapMask4(&nonHeap[4], base, span) == 0U);
        assert(HelixSimd_InHeapMask8(nonHeap, base, span) == 0U);

        uintptr_t allHits[8] = {
            base,      base + 8U,          base + 0x10000U,  base + span - 1U,
            base + 1U, base + (span >> 1), base + span - 8U, base + 0xDEAD000U,
        };
        assert(HelixSimd_InHeapMask4(&allHits[0], base, span) == 0x0FU);
        assert(HelixSimd_InHeapMask4(&allHits[4], base, span) == 0x0FU);
        assert(HelixSimd_InHeapMask8(allHits, base, span) == 0xFFU);

        for (unsigned lane = 0U; lane < 8U; lane++) {
            uintptr_t single[8];
            memcpy(single, nonHeap, sizeof(single));
            single[lane] = base + (uintptr_t)lane * 64U;
            assert(HelixSimd_InHeapMask8(single, base, span) == (1U << lane));
            if (lane < 4U) {
                assert(HelixSimd_InHeapMask4(&single[0], base, span) ==
                       (1U << lane));
            } else {
                assert(HelixSimd_InHeapMask4(&single[4], base, span) ==
                       (1U << (lane - 4U)));
            }
        }
        // High-bit (> 2^(W-1)) heap base verifies unsigned/signed-xor compare.
#if UINTPTR_MAX == UINT64_MAX
        const uintptr_t hiBase = (uintptr_t)0x8000100000000000ULL;
        const uintptr_t nonHeapHi = (uintptr_t)0x7FFF000000000000ULL;
#else
        const uintptr_t hiBase = (uintptr_t)0x80001000U;
        const uintptr_t nonHeapHi = (uintptr_t)0x7FFF0000U;
#endif
        uintptr_t hiVals[8] = {
            hiBase - 1U, hiBase,       hiBase + span - 1U, hiBase + span,
            0U,          hiBase + 16U, nonHeapHi,          hiBase + 0x1000U,
        };
        assert(HelixSimd_InHeapMask8(hiVals, hiBase, span) == 0xA6U);
        assert(HelixSimd_InHeapMask4(&hiVals[0], hiBase, span) == 0x06U);
        assert(HelixSimd_InHeapMask4(&hiVals[4], hiBase, span) == 0x0AU);

        // 256-iteration deterministic PRNG cross-check against scalar SWAR.
        uint64_t rng = 0x9E3779B97F4A7C15ULL;
        for (int it = 0; it < 256; it++) {
            rng ^= rng >> 12;
            rng ^= rng << 25;
            rng ^= rng >> 27;
            uintptr_t rBase = (uintptr_t)(rng * 0x2545F4914F6CDD1DULL);
            size_t rSpan = (size_t)(((rng >> 16) & 0xFFFFULL) << 12);
            uintptr_t rVals[8];
            for (int k = 0; k < 8; k++) {
                rng ^= rng >> 12;
                rng ^= rng << 25;
                rng ^= rng >> 27;
                uint64_t v = rng * 0x2545F4914F6CDD1DULL;
                rVals[k] = ((k + it) & 1)
                               ? (uintptr_t)(rBase + (v % (rSpan + 1U)))
                               : (uintptr_t)v;
            }
            assert(HelixSimd_InHeapMask8(rVals, rBase, rSpan) ==
                   HelixSwar_InHeapMask8(rVals, rBase, rSpan));
            assert(HelixSimd_InHeapMask4(&rVals[0], rBase, rSpan) ==
                   HelixSwar_InHeapMask4(&rVals[0], rBase, rSpan));
            assert(HelixSimd_InHeapMask4(&rVals[4], rBase, rSpan) ==
                   HelixSwar_InHeapMask4(&rVals[4], rBase, rSpan));
        }
    }

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint8_t savedMaxPromoAge = helixHeap.maxPromotionAge;
    uint32_t savedOldTrig = atomic_load_explicit(
        &helixHeap.oldTriggerMinRegions, memory_order_acquire);
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) oldTargetsRoot;
    static _Atomic(uintptr_t) vtOwnersRoot;
    static _Atomic(uintptr_t) raceOwnerRoot;
    static _Atomic(uintptr_t) emptyRangeOwnerRoot;
    static _Atomic(uintptr_t) sharedVtARoot;
    static _Atomic(uintptr_t) sharedVtBRoot;
    static _Atomic(uintptr_t) nestedOuterRoot;
    atomic_store_explicit(&oldTargetsRoot, 0U, memory_order_release);
    atomic_store_explicit(&vtOwnersRoot, 0U, memory_order_release);
    atomic_store_explicit(&raceOwnerRoot, 0U, memory_order_release);
    atomic_store_explicit(&emptyRangeOwnerRoot, 0U, memory_order_release);
    atomic_store_explicit(&sharedVtARoot, 0U, memory_order_release);
    atomic_store_explicit(&sharedVtBRoot, 0U, memory_order_release);
    atomic_store_explicit(&nestedOuterRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&oldTargetsRoot, &oldTargetsRoot + 1);
    scalanative_GC_add_roots(&vtOwnersRoot, &vtOwnersRoot + 1);
    scalanative_GC_add_roots(&raceOwnerRoot, &raceOwnerRoot + 1);
    scalanative_GC_add_roots(&emptyRangeOwnerRoot, &emptyRangeOwnerRoot + 1);
    scalanative_GC_add_roots(&sharedVtARoot, &sharedVtARoot + 1);
    scalanative_GC_add_roots(&sharedVtBRoot, &sharedVtBRoot + 1);
    scalanative_GC_add_roots(&nestedOuterRoot, &nestedOuterRoot + 1);

    // 1. Build 128 Old target nodes in a NOINLINE helper + scrub stack before
    //    promotion so no stale Young pointer lingers on main stack.
    const size_t nOldTargets = 128U;
    test42_allocObjArray(&oldTargetsRoot, nOldTargets);
    test44_populateOldTargets(&oldTargetsRoot, nOldTargets);
    scrubStackFrame();
    for (int c = 0; c < 12; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        if (atomic_load_explicit(&helixHeap.youngRegionCount,
                                 memory_order_acquire) == 0U) {
            break;
        }
    }
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);

    // 2. Allocate 512 sleeping Old-only VT stacks (each with a 515-word buffer
    //    exercising 8-wide 64B SIMD + 4-wide tail + 3-word scalar tail across
    //    32 batches of 16 -> reliably exercises parallel STW root stealing!).
    const size_t nSleepVts = 512U;
    const size_t extraWordsPerVt = 515U;
    MockCapturedStack *sleepStacks =
        (MockCapturedStack *)calloc(nSleepVts, sizeof(MockCapturedStack));
    uintptr_t *extraBuf =
        (uintptr_t *)calloc(nSleepVts * extraWordsPerVt, sizeof(uintptr_t));
    assert(sleepStacks != NULL && extraBuf != NULL);

    test42_allocObjArray(&vtOwnersRoot, nSleepVts);
    ArrayHeader *oldArrSnap = (ArrayHeader *)helixLoadRef(&oldTargetsRoot);
    HelixAtomicRef_t *oldSlotsSnap = (HelixAtomicRef_t *)(oldArrSnap + 1);
    for (size_t i = 0; i < nSleepVts; i++) {
        sleepStacks[i].capturedIn = scalanative_GC_completed_mark_cycle();
        uintptr_t *wbuf = &extraBuf[i * extraWordsPerVt];
        for (size_t k = 0; k < extraWordsPerVt; k++) {
            wbuf[k] = 0x10000ULL + k;
        }
        uintptr_t oldTargetAddr =
            (uintptr_t)helixLoadRef(&oldSlotsSnap[i % nOldTargets]);
        sleepStacks[i].words[i & 15U] = oldTargetAddr;
        wbuf[(i & 7U) + 16U] = oldTargetAddr;
        wbuf[extraWordsPerVt - 1U] = oldTargetAddr;
        sleepStacks[i].extraWords = wbuf;
        sleepStacks[i].extraWordCount = extraWordsPerVt;

        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)scalanative_GC_alloc_small(
                suspendedStacksRtti, sizeof(MockSuspendedStacks));
        owner->capturedStackBuf = (void *)&sleepStacks[i];
        scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                   mockVThreadStackTracer);
        ArrayHeader *vtArr = (ArrayHeader *)helixLoadRef(&vtOwnersRoot);
        HelixAtomicRef_t *vtSlots = (HelixAtomicRef_t *)(vtArr + 1);
        helixStoreRef(&vtSlots[i], owner);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Spawn 3 MT mutator threads holding live Young stack roots across STWs.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    const int nMutators = 3;
    atomic_int mutatorsReady;
    atomic_bool mutatorsStop;
    atomic_init(&mutatorsReady, 0);
    atomic_init(&mutatorsStop, false);
    Test44StackMutatorArgs mutArgs[3];
    pthread_t mutThreads[3];
    for (int m = 0; m < nMutators; m++) {
        mutArgs[m].id = (uint64_t)m;
        mutArgs[m].readyCount = &mutatorsReady;
        mutArgs[m].stopFlag = &mutatorsStop;
        atomic_init(&mutArgs[m].origYoungAddr, 0U);
        atomic_init(&mutArgs[m].verifiedOk, false);
        assert(scalanative_GC_pthread_create(&mutThreads[m], NULL,
                                             test44StackMutatorThread,
                                             &mutArgs[m]) == 0);
    }
    while (atomic_load_explicit(&mutatorsReady, memory_order_acquire) <
           nMutators) {
        scalanative_GC_yield();
        thread_yield();
    }
#endif

    // Young GC #1: scans all 512 sleeping Old-only VT stacks EXACTLY ONCE,
    // caches `youngCleanHandle`, and fans out across parallel STW workers.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(442001ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t yg1Calls =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t yg1Skipped = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    uint32_t stwWorkers = atomic_load_explicit(&helixHeap.lastStwRootWorkers,
                                               memory_order_acquire);
    uint64_t stwScanWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_SCAN_ROOTS].lastWorkTotal,
        memory_order_acquire);
    assert(yg1Calls == nSleepVts);
    assert(yg1Skipped == 0ULL);
    assert(stwScanWork >=
           (sizeof(uintptr_t) == 8U ? nSleepVts : (nSleepVts / 2U)));

    // Young GC #2: all 512 sleeping Old-only VT stacks MUST be O(1)-skipped
    // with ZERO tracer callbacks invoked!
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(442002ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t yg2Calls =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t yg2Skipped = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    assert(yg2Skipped == nSleepVts);
    assert(yg2Calls == 0ULL);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Under busy CI host contention, retry STW root-stealing fanout up to 50
    // times by invalidating `youngCleanHandle` via re-registration while
    // keeping `stwWorkers >= 2U` strict.
    if (helixHeap.normalGcThreads >= 2) {
        for (int stwRetry = 0; stwRetry < 50 && stwWorkers < 2U; stwRetry++) {
            printf("  [Note] Test 44 STW root-steal retry %d/50 "
                   "(workers=%u)\n",
                   stwRetry + 1, stwWorkers);
            ArrayHeader *vtArr = (ArrayHeader *)helixLoadRef(&vtOwnersRoot);
            HelixAtomicRef_t *vtSlots = (HelixAtomicRef_t *)(vtArr + 1);
            for (size_t i = 0; i < nSleepVts; i++) {
                MockSuspendedStacks *owner =
                    (MockSuspendedStacks *)helixLoadRef(&vtSlots[i]);
                scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                           mockVThreadStackTracer);
            }
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            thread_yield();
            test44_allocFreshUnpinnedYoungDummy(442010ULL + (uint64_t)stwRetry);
            scrubStackFrame();
            assert(HelixCollector_CollectYoung(&helixHeap, true));
            stwWorkers = atomic_load_explicit(&helixHeap.lastStwRootWorkers,
                                              memory_order_acquire);
        }
        assert(stwWorkers >= 2U);
    }
#endif

    // 3. Invariant 2: `scannedAnyRange == false` capture-race & zero-length
    //    range guards (delimcc_oneshot.c:1443 before stacks->top set, and
    //    empty `scan(ctx, p, p)` calls). Raise
    //    tenuringThreshold/maxPromotionAge to 4 so pinned Young test regions
    //    remain in YOUNG_SURVIVOR across 2-3 cycles and reclaim to FREE upon
    //    unpinning, while a co-allocated unpinned `evacCtrlRoot` proves Young
    //    evacuation was genuinely active!
    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = 4U;
    atomic_store_explicit(&helixHeap.tenuringThreshold, 4U,
                          memory_order_release);
    quiesceBgGcEnd();

    MockCapturedStack *raceStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *emptyRangeStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(raceStack != NULL && emptyRangeStack != NULL);
    raceStack->capturedIn = scalanative_GC_completed_mark_cycle();
    raceStack->skipScan = true;
    emptyRangeStack->capturedIn = scalanative_GC_completed_mark_cycle();
    emptyRangeStack->emptyRange = true;
    test44_allocRaceOwner(&raceOwnerRoot, raceStack);
    test44_allocRaceOwner(&emptyRangeOwnerRoot, emptyRangeStack);
    test44_allocFreshUnpinnedYoungDummy(445001ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    // Publish fresh Young targets onto both `raceStack` (no-call) and
    // `emptyRangeStack` (zero-length range) with NO re-registration: next Young
    // GC MUST scan & pin BOTH while evacuating `evacCtrlRoot`!
    uint32_t raceYoungReg = UINT32_MAX;
    uint32_t emptyRangeYoungReg = UINT32_MAX;
    uintptr_t raceYoungMask =
        test44_setupCaptureRaceYoungTarget(raceStack, &raceYoungReg);
    emptyRangeStack->emptyRange = false;
    uintptr_t emptyRangeYoungMask = test44_setupCaptureRaceYoungTarget(
        emptyRangeStack, &emptyRangeYoungReg);
    uintptr_t ctrlMask2 = test44_setupEvacControl(&oldTargetsRoot, 445901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask2, 445901ULL);
    assert(atomic_load(&helixHeap.regions[raceYoungReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load(&helixHeap.regions[emptyRangeYoungReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyStackWord(raceStack, 2U, raceYoungMask, 445100ULL);
    test44_verifyStackWord(emptyRangeStack, 2U, emptyRangeYoungMask, 445100ULL);
    // Resume & retire both -> next Young GC must reclaim both regions to FREE!
    {
        MockSuspendedStacks *ro =
            (MockSuspendedStacks *)helixLoadRef(&raceOwnerRoot);
        MockSuspendedStacks *eo =
            (MockSuspendedStacks *)helixLoadRef(&emptyRangeOwnerRoot);
        atomic_store_explicit((_Atomic(uintptr_t) *)&ro->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&eo->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit(&raceOwnerRoot, 0U, memory_order_release);
        atomic_store_explicit(&emptyRangeOwnerRoot, 0U, memory_order_release);
    }
    // Safe: `capturedStackBuf` was cleared above before zeroing stack words.
    raceStack->words[2] = 0U;
    emptyRangeStack->words[2] = 0U;
    test44_allocFreshUnpinnedYoungDummy(445003ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load(&helixHeap.regions[raceYoungReg].state) ==
           HELIX_REGION_FREE);
    assert(atomic_load(&helixHeap.regions[emptyRangeYoungReg].state) ==
           HELIX_REGION_FREE);

    // 4. Invariant 3: Shared-pinned-Young-region soundness (`hitYoungGen`
    //    recorded BEFORE `HelixRegion_IsPinned`), with positive evac control.
    MockCapturedStack *stackA =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *stackB =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(stackA != NULL && stackB != NULL);
    stackA->capturedIn = scalanative_GC_completed_mark_cycle();
    stackB->capturedIn = scalanative_GC_completed_mark_cycle();
    uintptr_t sharedMaskA = 0, sharedMaskB = 0;
    uint32_t sharedReg = UINT32_MAX;
    test44_setupSharedPinnedPair(&sharedVtARoot, &sharedVtBRoot, stackA, stackB,
                                 &sharedMaskA, &sharedMaskB, &sharedReg);
    uintptr_t ctrlMask3a = test44_setupEvacControl(&oldTargetsRoot, 446901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask3a, 446901ULL);
    assert(atomic_load(&helixHeap.regions[sharedReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyStackWord(stackA, 1U, sharedMaskA, 446100ULL);
    test44_verifyStackWord(stackB, 5U, sharedMaskB, 446200ULL);

    // Resume vtA so ONLY vtB keeps `sharedReg` alive; vtB MUST NOT have cached
    // `youngCleanHandle` when sharing `sharedReg`!
    {
        MockSuspendedStacks *va =
            (MockSuspendedStacks *)helixLoadRef(&sharedVtARoot);
        atomic_store_explicit((_Atomic(uintptr_t) *)&va->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit(&sharedVtARoot, 0U, memory_order_release);
    }
    stackA->words[1] = 0U;
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 4U,
                          memory_order_release);
    quiesceBgGcEnd();
    uintptr_t ctrlMask3b = test44_setupEvacControl(&oldTargetsRoot, 446902ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask3b, 446902ULL);
    assert(atomic_load(&helixHeap.regions[sharedReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyStackWord(stackB, 5U, sharedMaskB, 446200ULL);
    // Resume & retire vtB -> prove ONLY vtB was keeping `sharedReg` pinned!
    {
        MockSuspendedStacks *vb =
            (MockSuspendedStacks *)helixLoadRef(&sharedVtBRoot);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vb->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit(&sharedVtBRoot, 0U, memory_order_release);
    }
    stackB->words[5] = 0U;
    test44_allocFreshUnpinnedYoungDummy(446400ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load(&helixHeap.regions[sharedReg].state) ==
           HELIX_REGION_FREE);

    // 5. Invariant 4: Explicit re-registration (`RegisterSpecialObjectUnique`)
    //    must invalidate `youngCleanHandle` for reused `(owner, handle)`, AND
    //    Young targets discovered solely in `extraWords` scalar tail must pin!
    uintptr_t savedTailOldAddr =
        sleepStacks[0].extraWords[extraWordsPerVt - 1U];
    uint32_t reusedYoungReg = UINT32_MAX;
    uintptr_t reusedYoungMask = test44_reRegisterWithExtraTailYoung(
        &vtOwnersRoot, 0U, &sleepStacks[0], extraWordsPerVt - 1U,
        &reusedYoungReg);
    uintptr_t ctrlMask4 = test44_setupEvacControl(&oldTargetsRoot, 447901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask4, 447901ULL);
    assert(atomic_load(&helixHeap.regions[reusedYoungReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyExtraWord(&sleepStacks[0], extraWordsPerVt - 1U,
                           reusedYoungMask, 447100ULL);
    // Restore Old target in `sleepStacks[0]` tail and re-register the owner
    // (matching one-shot immutability: explicit re-registration invalidates
    // the cached `(youngCleanHandle, youngPinR0)` pin-replay entry so
    // `reusedYoungReg` reclaims cleanly to FREE).
    quiesceBgGcBegin();
    sleepStacks[0].extraWords[extraWordsPerVt - 1U] = savedTailOldAddr;
    quiesceBgGcEnd();
    {
        ArrayHeader *vtArr = (ArrayHeader *)helixLoadRef(&vtOwnersRoot);
        HelixAtomicRef_t *vtSlots = (HelixAtomicRef_t *)(vtArr + 1);
        MockSuspendedStacks *owner0 =
            (MockSuspendedStacks *)helixLoadRef(&vtSlots[0]);
        assert(owner0 != NULL);
        scalanative_GC_trace_owned(owner0, mockVThreadStackTracer,
                                   mockVThreadStackTracer);
    }
    test44_allocFreshUnpinnedYoungDummy(447002ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load(&helixHeap.regions[reusedYoungReg].state) ==
           HELIX_REGION_FREE);
    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = savedMaxPromoAge;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    quiesceBgGcEnd();

    // 6. Invariant 5: Full STW MUST reset all cached `youngCleanHandle`s so
    //    the next Young GC rescans all sleeping VTs once, and the following
    //    Young GC re-caches and skips all 512 at O(1) again!
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(447201ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t postFullCalls1 =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t postFullSkip1 = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    assert(postFullSkip1 == 0ULL);
    assert(postFullCalls1 == nSleepVts);

    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(447202ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t postFullCalls2 =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t postFullSkip2 = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    assert(postFullSkip2 == nSleepVts);
    assert(postFullCalls2 == 0ULL);

    // 7. Invariant 6: Parallel Final-Mark STW VT Tracing
    //    (`HELIX_TASK_STW_TRACE_VT_STACKS`) + nested & cyclic VT-to-VT
    //    fixpoint + Layer 4 parallel worker fanout & metrics verification!
    MockCapturedStack *outerStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *innerStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *cycleAStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *cycleBStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(outerStack != NULL && innerStack != NULL && cycleAStack != NULL &&
           cycleBStack != NULL);
    outerStack->capturedIn = scalanative_GC_completed_mark_cycle();
    innerStack->capturedIn = scalanative_GC_completed_mark_cycle();
    cycleAStack->capturedIn = scalanative_GC_completed_mark_cycle();
    cycleBStack->capturedIn = scalanative_GC_completed_mark_cycle();
    test44_setupNestedAndCyclicVtChains(&nestedOuterRoot, outerStack,
                                        innerStack, cycleAStack, cycleBStack);
    // Promote nested/cyclic VT chain to Old with bg requests cleared first.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    for (int c = 0; c < HELIX_PROMOTION_AGE + 2; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    uint64_t completedCycle = scalanative_GC_completed_mark_cycle();
    for (size_t i = 0; i < nSleepVts; i++) {
        assert(atomic_load(&sleepStacks[i].markedIn) == completedCycle);
    }
    assert(atomic_load(&outerStack->markedIn) == completedCycle);
    assert(atomic_load(&innerStack->markedIn) == completedCycle);
    assert(atomic_load(&cycleAStack->markedIn) == completedCycle);
    assert(atomic_load(&cycleBStack->markedIn) == completedCycle);
    verifyNode((TestNode *)innerStack->words[7], 448100ULL);
    verifyNode((TestNode *)cycleBStack->words[6], 448200ULL);

    uint64_t vtTraceWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_TRACE_VT_STACKS]
             .lastWorkTotal,
        memory_order_acquire);
    uint32_t vtTraceWorkers = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_TRACE_VT_STACKS]
             .lastWorkerCount,
        memory_order_acquire);
    uint64_t finalMarkSkipped = atomic_load_explicit(
        &helixHeap.lastOldFinalMarkVtSkipped, memory_order_acquire);
    uint64_t oldGroupSkipped = atomic_load_explicit(
        &helixHeap.lastStwSpecialOldGroupSkipped, memory_order_acquire);
    // PITFALL: Do NOT read `taskSkewReports[HELIX_TASK_STW_SCAN_ROOTS]
    // .lastWorkerCount` after `CollectOld`: Init-Group-0 STW runs AFTER
    // Init-Old-Mark STW and now replays all 516 dormant VTs in ~10us via O(1)
    // `oldPinR[6]` caching on a single worker (avoiding futex wakeup overhead),
    // overwriting `lastWorkerCount` with 1. Check `lastOldInitMarkStwWorkers`
    // for Init-Old-Mark's parallel fanout and `lastStwSpecialOldGroupSkipped`
    // for Init-Group-0's O(1) replay skip!
    uint32_t stwOldWorkers = atomic_load_explicit(
        &helixHeap.lastOldInitMarkStwWorkers, memory_order_acquire);
    // All 512+ dormant VTs were captured in parallel at Init-Old-Mark STW,
    // take the O(1) zero-byte `markedIn`-stamp path in Final-Mark STW, and
    // replay `oldPinR[6]` at O(1) in Init-Group-0 STW. Verify all three!
    assert(vtTraceWork >= nSleepVts);
    assert(vtTraceWorkers >= 1U);
    assert(finalMarkSkipped >= nSleepVts);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    // Builds with precise stacks scan them again: the references in the frames
    // can be updated in between.
    assert(oldGroupSkipped == 0ULL);
#else
    assert(oldGroupSkipped >= nSleepVts);
#endif
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (helixHeap.normalGcThreads >= 2) {
        for (int oldStwRetry = 0; oldStwRetry < 50 && stwOldWorkers < 2U;
             oldStwRetry++) {
            printf("  [Note] Test 44 Old STW root-steal retry %d/50 "
                   "(workers=%u)\n",
                   oldStwRetry + 1, stwOldWorkers);
            thread_yield();
            scrubStackFrame();
            assert(HelixCollector_CollectOld(&helixHeap, true));
            stwOldWorkers = atomic_load_explicit(
                &helixHeap.lastOldInitMarkStwWorkers, memory_order_acquire);
        }
        assert(stwOldWorkers >= 2U);
    }
#else
    (void)stwOldWorkers;
#endif

    // Verify all 128 Old targets survived intact across all STWs.
    {
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&oldTargetsRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0; i < nOldTargets; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
            verifyNode(n, 441000ULL + i);
        }
    }

    // Stop and verify MT stack-root mutator threads.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&mutatorsStop, true, memory_order_release);
    for (int m = 0; m < nMutators; m++) {
        assert(pthread_join(mutThreads[m], NULL) == 0);
        assert(
            atomic_load_explicit(&mutArgs[m].verifiedOk, memory_order_acquire));
    }
#endif

    // Clean up all suspended VT owners & off-heap mock stacks before final GC.
    {
        ArrayHeader *vtArr = (ArrayHeader *)helixLoadRef(&vtOwnersRoot);
        HelixAtomicRef_t *vtSlots = (HelixAtomicRef_t *)(vtArr + 1);
        for (size_t i = 0; i < nSleepVts; i++) {
            MockSuspendedStacks *owner =
                (MockSuspendedStacks *)helixLoadRef(&vtSlots[i]);
            atomic_store_explicit(
                (_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0U,
                memory_order_release);
        }
        MockSuspendedStacks *vtOuter =
            (MockSuspendedStacks *)helixLoadRef(&nestedOuterRoot);
        MockSuspendedStacks *vtInner =
            (MockSuspendedStacks *)outerStack->words[3];
        MockSuspendedStacks *vtCycleA =
            (MockSuspendedStacks *)innerStack->words[4];
        MockSuspendedStacks *vtCycleB =
            (MockSuspendedStacks *)cycleAStack->words[2];
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtCycleB->capturedStackBuf,
                              0U, memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtCycleA->capturedStackBuf,
                              0U, memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtInner->capturedStackBuf,
                              0U, memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtOuter->capturedStackBuf,
                              0U, memory_order_release);
    }

    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = savedMaxPromoAge;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldTrig,
                          memory_order_release);
    quiesceBgGcEnd();

    atomic_store_explicit(&oldTargetsRoot, 0U, memory_order_release);
    atomic_store_explicit(&vtOwnersRoot, 0U, memory_order_release);
    atomic_store_explicit(&nestedOuterRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&nestedOuterRoot, &nestedOuterRoot + 1);
    scalanative_GC_remove_roots(&sharedVtBRoot, &sharedVtBRoot + 1);
    scalanative_GC_remove_roots(&sharedVtARoot, &sharedVtARoot + 1);
    scalanative_GC_remove_roots(&emptyRangeOwnerRoot, &emptyRangeOwnerRoot + 1);
    scalanative_GC_remove_roots(&raceOwnerRoot, &raceOwnerRoot + 1);
    scalanative_GC_remove_roots(&vtOwnersRoot, &vtOwnersRoot + 1);
    scalanative_GC_remove_roots(&oldTargetsRoot, &oldTargetsRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    free(cycleBStack);
    free(cycleAStack);
    free(outerStack);
    free(innerStack);
    free(stackA);
    free(stackB);
    free(emptyRangeStack);
    free(raceStack);
    free(extraBuf);
    free(sleepStacks);

    // Verify tiny 8-byte customRoots (512 global singletons = 4 KiB total) with
    // minimal specialObjects do NOT wake idle STW helper threads (Roofline
    // 128 KiB wakeup gate keeps Init-Young STW single-threaded on tiny root
    // sets even when multi-worker STW pool is active, as proved by stwWorkers
    // >= 2 above).
    {
        static _Atomic(uintptr_t) tinyGlobals[512];
        assert(helixHeap.specialObjectCount < 16U);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (helixHeap.normalGcThreads >= 2) {
            assert(stwWorkers >= 2U);
        }
#endif
        quiesceBgGcBegin();
        for (size_t i = 0; i < 512U; i++) {
            atomic_store_explicit(&tinyGlobals[i], 0U, memory_order_relaxed);
            scalanative_GC_add_roots(&tinyGlobals[i], &tinyGlobals[i] + 1);
        }
        test44_allocFreshUnpinnedYoungDummy(449901ULL);
        atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_release);
        quiesceBgGcEnd();
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        uint32_t tinyStwWorkers = atomic_load_explicit(
            &helixHeap.lastStwRootWorkers, memory_order_acquire);
        assert(tinyStwWorkers == 1U);
        for (size_t i = 0; i < 512U; i++) {
            scalanative_GC_remove_roots(&tinyGlobals[i], &tinyGlobals[i] + 1);
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // Verify optional GC_HELIX_PERIODIC_GC_SEC idle collection:
    // 1) Disabled control arm (interval == 0) stays completely flat;
    // 2) Enabled arm (30ms) fires an automatic background collection while
    //    mutators are idle;
    // 3) Disabling (0) drains any in-flight cycle and stays strictly flat
    //    across > 3x intervals (zero leaked periodic wakeups).
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        test44_allocFreshUnpinnedYoungDummy(449955ULL);
        scrubStackFrame();
        // Disable periodic GC first, then wait for any pre-existing async/
        // periodic cycle to settle before running the flat control window.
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
        // Control arm: interval == 0 for 60ms -> zero spurious GCs.
        uint64_t yCtrl =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t oCtrl =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint64_t ctrlStart = Time_current_nanos();
        while ((Time_current_nanos() - ctrlStart) < 60000000ULL) {
            scalanative_GC_yield();
            thread_yield();
        }
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == yCtrl);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == oCtrl);

        // Enabled arm: snapshot AFTER allocation & control, enable 30ms timer.
        uint64_t yBefore = yCtrl;
        uint64_t oBefore = oCtrl;
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 30000000ULL); // 30ms
        uint64_t waitStart = Time_current_nanos();
        bool triggered = false;
        while ((Time_current_nanos() - waitStart) < 5000000000ULL) {
            scalanative_GC_yield();
            uint64_t yNow = atomic_load_explicit(&helixHeap.youngGcCount,
                                                 memory_order_acquire);
            uint64_t oNow = atomic_load_explicit(&helixHeap.oldGcCount,
                                                 memory_order_acquire);
            if (yNow > yBefore || oNow > oBefore) {
                triggered = true;
                break;
            }
            thread_yield();
        }
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 0ULL);
        assert(triggered);

        // Post-disable quiescence arm: wait for any in-flight periodic tick
        // (including CollectYoung -> CollectOld handoff or queued async follow-
        // up) to finish using the exact same 5-flag predicate, then confirm
        // zero further ticks over 100ms (> 3x 30ms).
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
        uint64_t yDis =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t oDis =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint64_t disStart = Time_current_nanos();
        while ((Time_current_nanos() - disStart) < 100000000ULL) {
            scalanative_GC_yield();
            thread_yield();
        }
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == yDis);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == oDis);
    }
#endif

    printf("  PASS (stwWorkers=%u vtTraceW=%u, yg1Calls=%llu/skip=%llu -> "
           "yg2Calls=%llu/skip=%llu, postFullRescan=%llu -> reSkip=%llu, "
           "evac-ctrl + capture/empty-range + shared-pin + tail-rereg + cyclic "
           "VT Final-Mark OK)\n",
           stwWorkers, vtTraceWorkers, (unsigned long long)yg1Calls,
           (unsigned long long)yg1Skipped, (unsigned long long)yg2Calls,
           (unsigned long long)yg2Skipped, (unsigned long long)postFullCalls1,
           (unsigned long long)postFullSkip2);
}

// =============================================================================
// Test 45: Young->Old Promotion from YOUNG_ONLY (2) Card Marks oldDeltaCards
//          (Both Worker youngVisitSlot and Mutator LVB Self-Heal Paths)
// =============================================================================
static NOINLINE void test45_allocAndStoreNode(_Atomic(uintptr_t) *holderRoot,
                                              size_t slotIdx, uint64_t nodeId) {
    TestNode *n = allocNode(nodeId);
    ArrayHeader *h = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(h + 1);
    helixStoreRef(&slots[slotIdx], n);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static const uintptr_t TEST45_ADDR_MASK = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

static NOINLINE void test45_runPromoPaths(_Atomic(uintptr_t) *holderRoot,
                                          size_t slotWorker, size_t slotQuiet,
                                          size_t slotLvb,
                                          uintptr_t *outMaskedWorker,
                                          uintptr_t *outMaskedLvb) {
    ArrayHeader *holderArr = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holderArr + 1);
    size_t cWorker =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[slotWorker]);
    size_t cQuiet =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[slotQuiet]);
    size_t cLvb = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[slotLvb]);
    assert(cWorker != cQuiet && cQuiet != cLvb && cWorker != cLvb);

    // 2. Path A (workerYoungEvac / youngVisitSlot):
    //    Simulate an active Old GC cycle where both `cWorker` and `cQuiet`
    //    were carried over as `HELIX_CARD_YOUNG_ONLY (2)` (NOT DIRTY) with
    //    `oldDeltaCards == 0`. Run a co-running Young GC:
    //    - `slotWorker` promotes age 1 -> Old and MUST mark
    //      `oldDeltaCards[cWorker] == HELIX_CARD_DIRTY (1)`.
    //    - `slotQuiet` evacuates age 0 -> Survivor (age 1) and MUST keep
    //      `oldDeltaCards[cQuiet] == HELIX_CARD_CLEAN (0)` and
    //      `cardTable[cQuiet] == HELIX_CARD_YOUNG_ONLY (2)`.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    memset(helixHeap.oldDeltaCards, 0, committedCards);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cWorker],
                          HELIX_CARD_YOUNG_ONLY, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cQuiet],
                          HELIX_CARD_YOUNG_ONLY, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_seq_cst)) {
        scalanative_GC_yield();
        thread_yield();
    }
    assert(ranYoung);

    TestNode *promotedW = (TestNode *)helixRawLoadField(&hSlots[slotWorker]);
    uint32_t wR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promotedW);
    assert(atomic_load_explicit(&helixHeap.regions[wR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    verifyNode(promotedW, 450001ULL);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cWorker],
               memory_order_acquire) == HELIX_CARD_DIRTY);

    TestNode *survQ = (TestNode *)helixRawLoadField(&hSlots[slotQuiet]);
    uint32_t qR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)survQ);
    assert(atomic_load_explicit(&helixHeap.regions[qR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[qR].age,
                                memory_order_acquire) == 1U);
    verifyNode(survQ, 450002ULL);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cQuiet],
               memory_order_acquire) == HELIX_CARD_CLEAN);
    assert(
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cQuiet],
                             memory_order_acquire) == HELIX_CARD_YOUNG_ONLY);

    // 3. Path B (mutator LVB self-heal `helixLoadBarrierEvacSlow`):
    //    Point `slotLvb` at age-1 Survivor `survQ`, clear `oldDeltaCards[cLvb]`
    //    and set `cardTable[cLvb] = HELIX_CARD_YOUNG_ONLY`, arm `qR` as
    //    `HELIX_CSET_YOUNG` while `oldGcActive == true`, and invoke the LVB.
    //    LVB must promote `survQ` to Old, self-heal `slotLvb`, AND mark
    //    `oldDeltaCards[cLvb] == HELIX_CARD_DIRTY (1)`.
    atomic_store_explicit(&hSlots[slotQuiet], 0U, memory_order_release);
    helixRawStoreField(&hSlots[slotLvb], survQ);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cLvb],
                          HELIX_CARD_YOUNG_ONLY, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cLvb],
                          HELIX_CARD_CLEAN, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[qR],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

    TestNode *lvbPromoted = (TestNode *)helixTestCallLoadBarrier(
        scalanative_GC_helix_load_barrier, (void *)survQ,
        (void *)&hSlots[slotLvb]);
    assert(lvbPromoted != survQ);
    assert((TestNode *)helixRawLoadField(&hSlots[slotLvb]) == lvbPromoted);
    uint32_t lvbR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)lvbPromoted);
    assert(atomic_load_explicit(&helixHeap.regions[lvbR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    verifyNode(lvbPromoted, 450002ULL);
    assert(
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cLvb],
                             memory_order_acquire) == HELIX_CARD_DIRTY);

    // The same for a slot of 64 bits, for which two compressed slots serve
    // here. The object has moved already, so the barrier heals the slot only.
    {
        _Atomic(uint64_t) *wideSlot =
            (_Atomic(uint64_t) *)((uintptr_t)&hSlots[slotLvb] & ~(uintptr_t)7U);
        uint64_t before = atomic_load_explicit(wideSlot, memory_order_relaxed);
        atomic_store_explicit(wideSlot, (uint64_t)(uintptr_t)survQ,
                              memory_order_release);
        assert(helixTestCallLoadBarrier(scalanative_GC_helix_load_barrier_wide,
                                        (void *)survQ,
                                        (void *)wideSlot) == lvbPromoted);
        assert(atomic_load_explicit(wideSlot, memory_order_acquire) ==
               (uint64_t)(uintptr_t)lvbPromoted);
        atomic_store_explicit(wideSlot, before, memory_order_release);
    }

    *outMaskedWorker = (uintptr_t)promotedW ^ TEST45_ADDR_MASK;
    *outMaskedLvb = (uintptr_t)lvbPromoted ^ TEST45_ADDR_MASK;

    // Clean up synthetic CSet/oldGcActive state and scrub the single forwarded
    // shell in `qR` so no 0b11 header remains outside active evacuation.
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[qR],
                          HELIX_CSET_NONE, memory_order_release);
    HelixObject_StoreHeaderRelaxed((Object *)survQ, 0U);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)survQ));
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
}

NOINLINE void test_young_promo_from_young_only_card_marks_old_delta(void) {
    printf("[Test 45] Young->Old Promotion from YOUNG_ONLY Card Marks "
           "oldDeltaCards (Worker & LVB)...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint8_t savedMaxPromo = helixHeap.maxPromotionAge;
    uint32_t savedOldMin = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                                memory_order_acquire);
    helixHeap.maxPromotionAge = (uint8_t)HELIX_PROMOTION_AGE;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) holderRoot;
    atomic_store_explicit(&holderRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&holderRoot, &holderRoot + 1);

    const size_t cardStrideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t slotWorker = 0U;
    const size_t slotQuiet = cardStrideSlots;
    const size_t slotLvb = cardStrideSlots * 2U;

    // Allocate a permanently pinned Old holder spanning 3 distinct 512B cards.
    {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, cardStrideSlots * 3U, sizeof(HelixRef_t));
        scalanative_GC_helix_pin(arr);
        helixStoreRef(&holderRoot, arr);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    {
        ArrayHeader *holderArr = (ArrayHeader *)helixLoadRef(&holderRoot);
        uint32_t holderR =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holderArr);
        assert(atomic_load_explicit(&helixHeap.regions[holderR].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
    }

    // 1. Place a Survivor (age 1) node in `slotWorker` and a fresh Eden
    //    (age 0) node in `slotQuiet`.
    test45_allocAndStoreNode(&holderRoot, slotWorker, 450001ULL);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    test45_allocAndStoreNode(&holderRoot, slotQuiet, 450002ULL);
    scrubStackFrame();

    uintptr_t maskedWorkerAddr = 0U;
    uintptr_t maskedLvbAddr = 0U;
    test45_runPromoPaths(&holderRoot, slotWorker, slotQuiet, slotLvb,
                         &maskedWorkerAddr, &maskedLvbAddr);

    helixHeap.maxPromotionAge = savedMaxPromo;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldMin,
                          memory_order_release);
    quiesceBgGcEnd();

    // End-to-end Old GC check: inner promo frame is popped & scrubbed so
    // conservative stack scanning does NOT pin the sparse promoted Old
    // regions; CollectOld must select, evacuate both promoted nodes to new
    // addresses, and update both holder slots cleanly.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    ArrayHeader *holderArr = (ArrayHeader *)helixLoadRef(&holderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holderArr + 1);
    TestNode *afterW = (TestNode *)helixLoadRef(&hSlots[slotWorker]);
    TestNode *afterLvb = (TestNode *)helixLoadRef(&hSlots[slotLvb]);
    assert(((uintptr_t)afterW ^ TEST45_ADDR_MASK) != maskedWorkerAddr);
    assert(((uintptr_t)afterLvb ^ TEST45_ADDR_MASK) != maskedLvbAddr);
    verifyNode(afterW, 450001ULL);
    verifyNode(afterLvb, 450002ULL);

    helixStoreRef(&holderRoot, NULL);
    scalanative_GC_remove_roots(&holderRoot, &holderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (worker promo -> oldDelta=1, quiet Y->S -> oldDelta=0 & "
           "card=2, LVB promo -> oldDelta=1)\n");
}

// =============================================================================
// Test 46: Chasing-Mode Multi-Mutator Exit Lifecycle & Concurrent Emergency
//          Reserve Refill CAS (Zero Leak / Zero Premature Clear)
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test46RefillArgs {
    atomic_int *readyCount;
    atomic_bool *goFlag;
} Test46RefillArgs;

static void *test46RefillWorker(void *raw) {
    Test46RefillArgs *a = (Test46RefillArgs *)raw;
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->goFlag, memory_order_acquire)) {
        thread_yield();
    }
    HelixHeap_RefillEmergencyReserve(&helixHeap);
    return NULL;
}

typedef struct Test46StallArgs {
    int tid;
    atomic_int *readyCount;
    atomic_bool *goFlag;
} Test46StallArgs;

static void *test46StallMutator(void *raw) {
    Test46StallArgs *a = (Test46StallArgs *)raw;
    word_t *stackAnchor = NULL;
    HelixMutatorThread_Init(&stackAnchor);
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->goFlag, memory_order_acquire)) {
        // Poll: a pending collection blocks the threads still registering, and
        // the gate opens only once all of them are ready.
        scalanative_GC_yield();
        thread_yield();
    }
    // Rapidly allocate 32 KiB byte arrays in bursts to exercise real
    // multi-mutator allocation stalls and chasing-mode entry/exit under load.
    for (int i = 0; i < 400; i++) {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 32768U, 1U);
        assert(arr != NULL);
        uint8_t *b = (uint8_t *)(arr + 1);
        b[0] = (uint8_t)(a->tid + i);
        b[32767] = (uint8_t)(a->tid ^ i);
    }
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

NOINLINE void test_chasing_mode_lifecycle_and_emergency_reserve_cas(void) {
    printf("[Test 46] Chasing-Mode Multi-Mutator Lifecycle & Concurrent "
           "Emergency Reserve Refill CAS...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Deterministic chasing-mode multi-mutator exit-order regression:
    //    Mutator A enters stall (`prevStalled == 0`, `enteredChasing = false`),
    //    Mutator B enters stall (`prevStalled == 1`, calls EnterChasingMode),
    //    Mutator B exits first (`fetch_sub == 2`), and Mutator A exits on
    //    step 0 (`fetch_sub == 1`).
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    uint64_t prevA = atomic_fetch_add_explicit(&helixHeap.stalledMutators, 1U,
                                               memory_order_acq_rel);
    assert(prevA == 0U);
    uint64_t prevB = atomic_fetch_add_explicit(&helixHeap.stalledMutators, 1U,
                                               memory_order_acq_rel);
    assert(prevB == 1U);
    HelixHeap_EnterChasingMode(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    // Mutator B exits while A is still stalled: LeaveChasingMode must NOT
    // clear chasingMode even if called while `stalledMutators > 0`.
    assert(atomic_fetch_sub_explicit(&helixHeap.stalledMutators, 1U,
                                     memory_order_acq_rel) == 2U);
    HelixHeap_LeaveChasingMode(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    // Mutator A exits (`1 -> 0`) without having entered chasing itself:
    // observing `chasingMode == true` must invoke LeaveChasingMode and clear
    // chasingMode cleanly (zero leak).
    assert(atomic_fetch_sub_explicit(&helixHeap.stalledMutators, 1U,
                                     memory_order_acq_rel) == 1U);
    assert(atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));
    HelixHeap_LeaveChasingMode(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    // 2. Concurrent `HelixHeap_RefillEmergencyReserve` CAS zero-leak check:
    //    Clear the current reserve cleanly and race 4 refill callers.
    uint32_t oldReserve = atomic_exchange_explicit(
        &helixHeap.emergencyRegionId, UINT32_MAX, memory_order_acq_rel);
    assert(oldReserve != UINT32_MAX);
    atomic_store_explicit(&helixHeap.emergencyClaimed, true,
                          memory_order_release);
    HelixHeap_FreeRegion(&helixHeap, oldReserve);
    uint32_t freeWithEmptyReserve =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        enum { N_REFILL = 4 };
        pthread_t threads[N_REFILL];
        atomic_int readyCount;
        atomic_bool goFlag;
        atomic_init(&readyCount, 0);
        atomic_init(&goFlag, false);
        Test46RefillArgs args = {&readyCount, &goFlag};
        for (int i = 0; i < N_REFILL; i++) {
            assert(pthread_create(&threads[i], NULL, test46RefillWorker,
                                  &args) == 0);
        }
        while (atomic_load_explicit(&readyCount, memory_order_acquire) <
               N_REFILL) {
            thread_yield();
        }
        atomic_store_explicit(&goFlag, true, memory_order_release);
        for (int i = 0; i < N_REFILL; i++) {
            assert(pthread_join(threads[i], NULL) == 0);
        }
    }
#else
    HelixHeap_RefillEmergencyReserve(&helixHeap);
    HelixHeap_RefillEmergencyReserve(&helixHeap);
#endif

    uint32_t newReserve = atomic_load_explicit(&helixHeap.emergencyRegionId,
                                               memory_order_acquire);
    assert(newReserve != UINT32_MAX);
    assert(!atomic_load_explicit(&helixHeap.emergencyClaimed,
                                 memory_order_acquire));
    uint32_t freeAfterRefill =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    assert(freeAfterRefill + 1U == freeWithEmptyReserve);

    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t reservedCount = 0U;
    for (uint32_t i = 0; i < committed; i++) {
        if (atomic_load_explicit(&helixHeap.regions[i].state,
                                 memory_order_acquire) ==
            HELIX_REGION_RESERVED) {
            reservedCount++;
            assert(i == newReserve);
        }
    }
    assert(reservedCount == 1U);
    quiesceBgGcEnd();

    // 3. Real multi-threaded allocation pressure verifying chasingMode never
    //    remains leaked after concurrent mutators complete.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        enum { N_STALL = 4 };
        pthread_t stallThreads[N_STALL];
        Test46StallArgs stallArgs[N_STALL];
        atomic_int readyCount;
        atomic_bool goFlag;
        atomic_init(&readyCount, 0);
        atomic_init(&goFlag, false);
        for (int i = 0; i < N_STALL; i++) {
            stallArgs[i].tid = i;
            stallArgs[i].readyCount = &readyCount;
            stallArgs[i].goFlag = &goFlag;
            assert(pthread_create(&stallThreads[i], NULL, test46StallMutator,
                                  &stallArgs[i]) == 0);
        }
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        while (atomic_load_explicit(&readyCount, memory_order_acquire) <
               N_STALL) {
            thread_yield();
        }
        atomic_store_explicit(&goFlag, true, memory_order_release);
        for (int i = 0; i < N_STALL; i++) {
            assert(pthread_join(stallThreads[i], NULL) == 0);
        }
        HelixMutatorThread_Admit(currentMutatorThread);
    }
    quiesceBgGcBegin();
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));
    quiesceBgGcEnd();
#endif

    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (chasingMode exit leak & premature-clear guarded, "
           "concurrent reserve refill CAS leaked=0, reserved=%u)\n",
           reservedCount);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test47WorkerArgs {
    int tid;
    atomic_int *readyCount;
    atomic_bool *stopFlag;
    atomic_int *inManagedCS;
    uint64_t *managedWord;
    atomic_uint_fast64_t *totalAdmits;
} Test47WorkerArgs;

static void *test47AdmitWorker(void *arg) {
    volatile word_t stackBase = 0;
    Test47WorkerArgs *a = (Test47WorkerArgs *)arg;
    assert(HelixMutatorThread_Init((word_t **)&stackBase));
    MutatorThread *self = currentMutatorThread;
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_release);

    uint64_t count = 0ULL;
    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        // Odd workers alternate ReturnToHost (inHost=true slow path) with
        // SwitchState(Unmanaged) (membarrier fast path) so both branches of
        // HelixMutatorThread_IsAtSafepoint are stressed against concurrent STW.
        if ((a->tid & 1) != 0 && (count & 15ULL) == 0ULL) {
            HelixMutatorThread_ReturnToHost(self);
        } else {
            HelixMutatorThread_SwitchState(self,
                                           GC_MutatorThreadState_Unmanaged);
        }
        HelixMutatorThread_Admit(self);
        atomic_store_explicit(&a->inManagedCS[a->tid], 1, memory_order_relaxed);
        a->managedWord[a->tid] = ++count;
        atomic_store_explicit(&a->inManagedCS[a->tid], 0, memory_order_relaxed);
        scalanative_GC_yield();
    }
    atomic_fetch_add_explicit(a->totalAdmits, count, memory_order_relaxed);
    HelixMutatorThread_Delete(self);
    return NULL;
}
#endif

NOINLINE void test_asymmetric_membarrier_safepoint_handshake(void) {
    printf("[Test 47] Asymmetric Linux membarrier Safepoint Handshake & STW "
           "Exclusion...\n");
    bool mbEnabled = HelixSynchronizer_IsMembarrierEnabled();
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&       \
    defined(SYS_membarrier)
    const long needed = (long)(MEMBARRIER_CMD_PRIVATE_EXPEDITED |
                               MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED);
    long supported = syscall(SYS_membarrier, MEMBARRIER_CMD_QUERY, 0);
#if HELIX_ADMIT_CAS_IMPLIES_SEQ_CST
    bool envAllowed =
        (Parse_Env_Or_Default_Long("GC_HELIX_MEMBARRIER", 0L) > 1L);
#else
    bool envAllowed =
        (Parse_Env_Or_Default_Long("GC_HELIX_MEMBARRIER", 1L) != 0L);
#endif
    if (!envAllowed) {
        assert(!mbEnabled);
    } else if (supported >= 0 && (supported & needed) == needed) {
        assert(mbEnabled);
    }
#else
    assert(!mbEnabled);
#endif

    // Verify AsymmetricHeavyBarrier preserves errno cleanly on every platform.
    errno = ENOENT;
    HelixSynchronizer_AsymmetricHeavyBarrier();
    assert(errno == ENOENT);

    uint64_t admitsTotal = 0ULL;
    uint32_t stwRounds = 0U;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    enum { N_T47 = 4, N_STW_ROUNDS = 120 };
    pthread_t threads[N_T47];
    Test47WorkerArgs args[N_T47];
    atomic_int readyCount;
    atomic_bool stopFlag;
    atomic_int inManagedCS[N_T47];
    uint64_t managedWord[N_T47];
    atomic_uint_fast64_t totalAdmits;
    atomic_init(&readyCount, 0);
    atomic_init(&stopFlag, false);
    atomic_init(&totalAdmits, 0ULL);
    for (int i = 0; i < N_T47; i++) {
        atomic_init(&inManagedCS[i], 0);
        managedWord[i] = 0ULL;
        args[i].tid = i;
        args[i].readyCount = &readyCount;
        args[i].stopFlag = &stopFlag;
        args[i].inManagedCS = inManagedCS;
        args[i].managedWord = managedWord;
        args[i].totalAdmits = &totalAdmits;
        assert(pthread_create(&threads[i], NULL, test47AdmitWorker, &args[i]) ==
               0);
    }
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    while (atomic_load_explicit(&readyCount, memory_order_acquire) < N_T47) {
        thread_yield();
    }
    HelixMutatorThread_Admit(currentMutatorThread);

    uint64_t lastSeen[N_T47] = {0};
    for (uint32_t r = 0; r < N_STW_ROUNDS; r++) {
        HelixSynchronizer_AcquireBlocking(true);
        // Inside STW: every worker must be strictly outside Managed CS and its
        // non-atomic managedWord must be monotonically non-decreasing with
        // zero concurrent mutations.
        for (int i = 0; i < N_T47; i++) {
            assert(atomic_load_explicit(&inManagedCS[i],
                                        memory_order_relaxed) == 0);
            uint64_t v = managedWord[i];
            assert(v >= lastSeen[i]);
            lastSeen[i] = v;
        }
        HelixSynchronizer_Release(true);
        stwRounds++;
        thread_yield();
    }

    atomic_store_explicit(&stopFlag, true, memory_order_release);
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < N_T47; i++) {
        assert(pthread_join(threads[i], NULL) == 0);
    }
    HelixMutatorThread_Admit(currentMutatorThread);
    admitsTotal = atomic_load_explicit(&totalAdmits, memory_order_acquire);
    assert(admitsTotal > 0ULL);
#endif

#ifndef _WIN32
    // Verify post-fork child re-validates membarrier registration cleanly and
    // executes AsymmetricHeavyBarrier without failing or aborting.
    quiesceBgGcBegin();
    pid_t pid = fork();
    if (pid == 0) {
        errno = EINVAL;
        HelixSynchronizer_AsymmetricHeavyBarrier();
        assert(errno == EINVAL);
        assert(HelixSynchronizer_IsMembarrierEnabled() == mbEnabled);
        _exit(0);
    }
    assert(pid > 0);
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    quiesceBgGcEnd();
#endif

    printf(
        "  PASS (membarrier=%s, stwRounds=%u, admits=%llu, fork-reprobe OK)\n",
        mbEnabled ? "enabled" : "symmetric-seq_cst", stwRounds,
        (unsigned long long)admitsTotal);
}

// =============================================================================
// Test 48: Verified-Start Fast Evacuation, oldLiveBitmapValid Card Filtering,
//          In-Place Tenure TAMS Reset, Fixed-Cap Warm Decay & Preemptible Mark
// =============================================================================
static NOINLINE void
test48_allocateDeadAndLiveSharedCard(_Atomic(uintptr_t) *liveOldSlot,
                                     _Atomic(uintptr_t) *deadOldSlot,
                                     uint32_t *outDeadTargetRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Guarantee `deadOld` and `liveOld` land in the EXACT same 512B card
    // (avoiding card-straddle probability) and link `deadOld->next` to a
    // dedicated Humongous Object[] region so Old Final-Mark STW
    // deterministically frees `deadTargetRegion` to `HELIX_REGION_FREE`.
    TestNode *deadOld = NULL;
    TestNode *liveOld = NULL;
    for (int attempt = 0; attempt < 32; attempt++) {
        TestNode *a = allocNode(480001ULL);
        TestNode *b = allocNode(480002ULL);
        if (HelixHeap_CardIndex(&helixHeap, (uintptr_t)a) ==
            HelixHeap_CardIndex(&helixHeap, (uintptr_t)b)) {
            deadOld = a;
            liveOld = b;
            break;
        }
    }
    assert(deadOld != NULL && liveOld != NULL);
    assert(HelixHeap_CardIndex(&helixHeap, (uintptr_t)deadOld) ==
           HelixHeap_CardIndex(&helixHeap, (uintptr_t)liveOld));

    size_t humLen = ((2U * helixHeap.regionSize) / sizeof(HelixRef_t)) + 16U;
    ArrayHeader *deadTarget = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)humLen, sizeof(HelixRef_t));
    assert(deadTarget != NULL);
    uint32_t deadTargetR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadTarget);
    assert(deadTargetR !=
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOld));
    assert(atomic_load_explicit(&helixHeap.regions[deadTargetR].state,
                                memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_START);

    helixStoreRef((HelixAtomicRef_t *)&deadOld->next, deadTarget);
    helixStoreRef(liveOldSlot, liveOld);
    helixStoreRef(deadOldSlot, deadOld);
    *outDeadTargetRegion = deadTargetR;
}

static NOINLINE void test48_readPromotedGranules(
    _Atomic(uintptr_t) *liveOldSlot, _Atomic(uintptr_t) *deadOldSlot,
    uint32_t deadTargetRegion, size_t *outDeadOldGranule,
    size_t *outLiveOldGranule) {
    TestNode *liveOldPre = (TestNode *)helixLoadRef(liveOldSlot);
    TestNode *deadOldPre = (TestNode *)helixLoadRef(deadOldSlot);
    assert(liveOldPre != NULL && deadOldPre != NULL);
    uint32_t liveOldR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOldPre);
    uint32_t deadOldR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadOldPre);
    assert(atomic_load_explicit(&helixHeap.regions[liveOldR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[deadOldR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(deadTargetRegion != liveOldR && deadTargetRegion != deadOldR);
    *outDeadOldGranule =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)deadOldPre);
    *outLiveOldGranule =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveOldPre);
}

NOINLINE void test_verified_evac_live_old_filter_and_fixed_cap_decay(void) {
    printf("[Test 48] Verified-Start Evacuation, oldLiveBitmapValid Filter, "
           "Fixed-Cap Warm Floor & Preemptible OldMark...\n");

    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldReclaimedEver,
                                memory_order_acquire));

    static bool test48RootsRegistered = false;
    static _Atomic(uintptr_t) liveOldRoot = 0;
    static _Atomic(uintptr_t) tempDeadOldRoot = 0;
    static _Atomic(uintptr_t) humRoot = 0;
    if (!test48RootsRegistered) {
        scalanative_GC_add_roots(&liveOldRoot, &liveOldRoot + 1);
        scalanative_GC_add_roots(&tempDeadOldRoot, &tempDeadOldRoot + 1);
        scalanative_GC_add_roots(&humRoot, &humRoot + 1);
        test48RootsRegistered = true;
    }

    uint32_t deadTargetRegion = UINT32_MAX;
    test48_allocateDeadAndLiveSharedCard(&liveOldRoot, &tempDeadOldRoot,
                                         &deadTargetRegion);

    // Promote deadOld and liveOld into Old regions and verify both reside in
    // HELIX_REGION_OLD (and deadTarget stays in its own Humongous region).
    // Capture only small integer granule indices in a NOINLINE helper so no
    // raw pointer to `deadOld` remains on this stack frame across `CollectOld`.
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    size_t deadOldGranule = 0U;
    size_t liveOldGranule = 0U;
    test48_readPromotedGranules(&liveOldRoot, &tempDeadOldRoot,
                                deadTargetRegion, &deadOldGranule,
                                &liveOldGranule);

    // Drop `tempDeadOldRoot` so `deadOld` and Humongous `deadTarget` die, then
    // run Old GC: assert `deadTargetRegion` was actually reclaimed out of
    // HUMONGOUS_START (`humongousRegionCount == 0`; Phase 4 LAFF may reuse the
    // freed slot as OLD To-Space) and `oldLiveBitmapValid == true`.
    atomic_store_explicit(&tempDeadOldRoot, 0U, memory_order_release);
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[deadTargetRegion].state,
                                memory_order_acquire) !=
           HELIX_REGION_HUMONGOUS_START);
    assert(atomic_load_explicit(&helixHeap.humongousRegionCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.oldReclaimedEver,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    // Verify dead pre-TAMS `deadOld` is unmarked in `liveBitmap` while
    // `liveOld` is marked live (note: if `liveOld` was evacuated during Group
    // evacuation, re-read its live granule from `liveOldRoot`).
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap, deadOldGranule));
    TestNode *liveOldPost = (TestNode *)helixLoadRef(&liveOldRoot);
    assert(liveOldPost != NULL);
    uint32_t liveOldPostR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOldPost);
    uintptr_t liveOldPostTams = atomic_load_explicit(
        &helixHeap.regions[liveOldPostR].tams, memory_order_acquire);
    size_t liveOldPostGranule =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveOldPost);
    assert((uintptr_t)liveOldPost >= liveOldPostTams ||
           HelixBitmap_Test(&helixHeap.liveBitmap, liveOldPostGranule));
    (void)liveOldGranule;

    // 1. Allocate a fresh Humongous Object[] (region-size derived) and store
    //    Young children into both `liveOld` and the Humongous array, then run
    //    Young GC with `oldLiveBitmapValid == true` so verified-start fast
    //    evacuation + live-Old card filtering evacuate both cleanly.
    size_t humLen = ((2U * helixHeap.regionSize) / sizeof(HelixRef_t)) + 16U;
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)humLen, sizeof(HelixRef_t));
    assert(hum != NULL);
    helixStoreRef(&humRoot, hum);
    HelixAtomicRef_t *humSlots = (HelixAtomicRef_t *)(hum + 1);

    TestNode *liveOld = (TestNode *)helixLoadRef(&liveOldRoot);
    assert(liveOld != NULL);
    TestNode *youngChild1 = allocNode(481001ULL);
    TestNode *youngChild2 = allocNode(481002ULL);
    helixStoreRef((HelixAtomicRef_t *)&liveOld->aux, youngChild1);
    helixStoreRef(&humSlots[17], youngChild2);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));

    HelixCollector_CollectYoung(&helixHeap, true);
    liveOld = (TestNode *)helixLoadRef(&liveOldRoot);
    verifyNode(liveOld, 480002ULL);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&liveOld->aux),
               481001ULL);
    hum = (ArrayHeader *)helixLoadRef(&humRoot);
    humSlots = (HelixAtomicRef_t *)(hum + 1);
    verifyNode((TestNode *)helixLoadRef(&humSlots[17]), 481002ULL);

    // 1b. Non-vacuous regression test for zero-reclaim Old GC: temporarily bump
    //     `permanentPinCount` on every currently active OLD region so zero
    //     Old/Humongous regions are dead or evacuable (`groupCount == 0`, 0
    //     regions freed across default/ASan/UBSan/TSan), then verify Final-Mark
    //     STW unconditionally flips `oldReclaimedEver` false -> true alongside
    //     `oldLiveBitmapValid`.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint32_t pinnedOldIds[64];
    uint32_t pinnedOldCount = 0U;
    uint32_t commZeroRec = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t i = 0U; i < commZeroRec && pinnedOldCount < 64U; i++) {
        if (atomic_load_explicit(&helixHeap.regions[i].state,
                                 memory_order_acquire) == HELIX_REGION_OLD) {
            atomic_fetch_add_explicit(&helixHeap.regions[i].permanentPinCount,
                                      1U, memory_order_acq_rel);
            pinnedOldIds[pinnedOldCount++] = i;
        }
    }
    uint32_t oldBeforeZeroRec =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    uint32_t humBeforeZeroRec = atomic_load_explicit(
        &helixHeap.humongousRegionCount, memory_order_acquire);
    uint32_t freeBeforeZeroRec =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldReclaimedEver, false,
                          memory_order_release);
    quiesceBgGcEnd();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.oldRegionCount,
                                memory_order_acquire) == oldBeforeZeroRec);
    assert(atomic_load_explicit(&helixHeap.humongousRegionCount,
                                memory_order_acquire) == humBeforeZeroRec);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == freeBeforeZeroRec);
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldReclaimedEver,
                                memory_order_acquire));
    quiesceBgGcBegin();
    for (uint32_t k = 0U; k < pinnedOldCount; k++) {
        atomic_fetch_sub_explicit(
            &helixHeap.regions[pinnedOldIds[k]].permanentPinCount, 1U,
            memory_order_acq_rel);
    }
    quiesceBgGcEnd();

    // 2. Verify a post-Mark-Start permanently pinned Young region retains pure
    //    Mark-Epoch `r->tams == pinBase` even when Phase-4's decoupled
    //    `oldPhase4YoungLimitOff` is populated, so in-place tenuring to OLD
    //    never skips live post-Mark-Start objects under `oldLiveBitmapValid`.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pinnedParent = allocNode(482001ULL);
    scalanative_GC_helix_pin(pinnedParent);
    uint32_t pinRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedParent);
    uintptr_t pinBase =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, pinRIdx);
    // Simulate a Phase 4.3 Young scan-limit snapshot (`oldPhase4YoungLimitOff`)
    // without touching Mark-Epoch `r->tams`: `r->tams` must stay `pinBase`.
    quiesceBgGcBegin();
    assert(helixHeap.oldPhase4YoungLimitOff != NULL);
    atomic_store_explicit(&helixHeap.oldPhase4YoungLimitOff[pinRIdx],
                          (uint32_t)helixHeap.regionSize, memory_order_release);
    assert(atomic_load_explicit(&helixHeap.regions[pinRIdx].tams,
                                memory_order_acquire) == pinBase);
    quiesceBgGcEnd();
    TestNode *pinYoungChild = allocNode(482002ULL);
    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->next, pinYoungChild);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.regions[pinRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[pinRIdx].tams,
                                memory_order_acquire) == pinBase);
    // Re-assert `oldLiveBitmapValid == true` right before the second Young GC
    // so `filterLiveOld` is strictly exercised on the in-place tenured region.
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    TestNode *pinYoungChild2 = allocNode(482003ULL);
    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->aux, pinYoungChild2);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    verifyNode(
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&pinnedParent->next),
        482002ULL);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&pinnedParent->aux),
               482003ULL);

    // 3. Verify public `HelixCollector_EvacuateObject` (non-verified) rejects
    //    synthetic interior pointers and pushes untagged (bit-0 == 0) items
    //    into `youngWorkQueue`, whereas `HelixCollector_EvacuateObjectVerified`
    //    tags verified-live items with bit-0 == 1 for Step-2 quarantine.
    _Static_assert(offsetof(TestNode, next) >= sizeof(ObjectHeader) &&
                       offsetof(TestNode, next) < sizeof(TestNode),
                   "TestNode::next must be a valid interior offset");
    quiesceBgGcBegin();
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    TestNode *csetProbe = allocNode(483001ULL);
    TestNode *csetProbe2 = allocNode(483002ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t probeR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)csetProbe);
    uint32_t probeR2 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)csetProbe2);
    uint8_t savedCset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[probeR], memory_order_acquire);
    uint8_t savedCset2 =
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR2],
                             memory_order_acquire);
    uintptr_t origH1 = HelixObject_LoadHeaderAcquire((Object *)csetProbe);
    uintptr_t origH2 = HelixObject_LoadHeaderAcquire((Object *)csetProbe2);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR2],
                          HELIX_CSET_YOUNG, memory_order_release);
    Object *interiorPtr =
        (Object *)((uintptr_t)csetProbe + offsetof(TestNode, next));
    assert(HelixCollector_EvacuateObject(&helixHeap, interiorPtr, NULL, NULL) ==
           interiorPtr);

    Object *evacUnver = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)csetProbe, NULL, NULL);
    assert(evacUnver != (Object *)csetProbe);
    assert(currentMutatorThread->youngLvbBuf.count == 1U);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    HelixWorkChunk *ch1 = HelixWorkQueue_PopChunk(&helixHeap.youngWorkQueue);
    assert(ch1 != NULL && ch1->count == 1U);
    assert(((uintptr_t)ch1->items[0] & (uintptr_t)1U) == 0U);
    assert((Object *)ch1->items[0] == evacUnver);
    HelixWorkQueue_RecycleChunk(&helixHeap.youngWorkQueue, ch1);

    Object *evacVer = HelixCollector_EvacuateObjectVerified(
        &helixHeap, (Object *)csetProbe2, NULL, NULL);
    assert(evacVer != (Object *)csetProbe2);
    assert(currentMutatorThread->youngLvbBuf.count == 1U);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    HelixWorkChunk *ch2 = HelixWorkQueue_PopChunk(&helixHeap.youngWorkQueue);
    assert(ch2 != NULL && ch2->count == 1U);
    assert(((uintptr_t)ch2->items[0] & (uintptr_t)1U) == (uintptr_t)1U);
    assert((Object *)((uintptr_t)ch2->items[0] & ~(uintptr_t)1U) == evacVer);
    HelixWorkQueue_RecycleChunk(&helixHeap.youngWorkQueue, ch2);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));

    // Neutralize probe forwarding headers before restoring `csetTable` under
    // full single-threaded quiesce (`quiesceBgGcBegin()` holds `gcCycleLock`
    // and blocks Young GC; zero concurrent readers exist) so no `0b11` shell
    // or sealed separate `lockWord` remains after quiesce ends.
#ifdef USES_SEPARATE_LOCKWORD
    __atomic_store_n(&csetProbe->header.lockWord, 0U, __ATOMIC_RELAXED);
    __atomic_store_n(&csetProbe2->header.lockWord, 0U, __ATOMIC_RELAXED);
#endif
    atomic_store_explicit((_Atomic(uintptr_t) *)&csetProbe->header, origH1,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uintptr_t) *)&csetProbe2->header, origH2,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR],
                          savedCset, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR2],
                          savedCset2, memory_order_release);
    quiesceBgGcEnd();

    // 4. Verify fixed-cap warm floor (`minHeapSize == maxHeapSize`) suppresses
    //    steady-state non-aggressive madvise thrashing while preserving
    //    aggressive decay (cross-platform on both macOS and Linux).
    //    Drain Young regions via Full STW first so background Young GC has
    //    nothing to trigger while `youngGcBlocked` and `youngGcActive` are
    //    both false (`DecayFreeRegionsMode` intentionally defers during active
    //    evacuations so it never steals To-Space free regions).
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcActive, false,
                          memory_order_seq_cst);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    size_t savedMinHeap = helixHeap.minHeapSize;
    helixHeap.minHeapSize = helixHeap.maxHeapSize;
    uint32_t warmIds[128];
    uint32_t warmCount = 0U;
    // Elastic warmFloor is capped at committed / 2; re-read committed inside
    // the loop because allocating regions can trigger elastic heap growth
    // mid-loop, guaranteeing warmCount > post-alloc committed / 2.
    while (warmCount < 120U) {
        uint32_t commNow48 = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t wantWarm = (commNow48 >> 1) + 4U;
        if (wantWarm < 24U) {
            wantWarm = 24U;
        }
        if (wantWarm > 120U) {
            wantWarm = 120U;
        }
        if (warmCount >= wantWarm) {
            break;
        }
        HelixRegion *wr =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        if (wr == NULL)
            break;
        uintptr_t wb =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, wr->id);
        memset((void *)wb, 0xA5, 8192U);
        atomic_store_explicit(&wr->top, wb + 8192U, memory_order_release);
        uintptr_t prevDirty48 =
            atomic_load_explicit(&wr->dirtyLimit, memory_order_relaxed);
        while (wb + 8192U > prevDirty48 &&
               !atomic_compare_exchange_weak_explicit(
                   &wr->dirtyLimit, &prevDirty48, wb + 8192U,
                   memory_order_release, memory_order_relaxed)) {
        }
        warmIds[warmCount++] = wr->id;
    }
    assert(warmCount > (HelixHeap_CommittedRegions(&helixHeap) >> 1));
    for (uint32_t k = 0U; k < warmCount; k++) {
        HelixHeap_FreeRegion(&helixHeap, warmIds[k]);
        assert(helixHeap.regions[warmIds[k]].decayState ==
               HELIX_REGION_DECAY_DIRTY);
    }
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    if (helixHeap.powerMode == HELIX_POWER_MODE_ECO) {
        // Eco mode intentionally releases excess idle pages even on fixed-cap
        // heaps for mobile Android LMKD / iOS jetsam headroom.
        uint32_t decayedEcoFixed = 0U;
        for (uint32_t k = 0U; k < warmCount; k++) {
            if (helixHeap.regions[warmIds[k]].decayState !=
                HELIX_REGION_DECAY_DIRTY) {
                decayedEcoFixed++;
            }
        }
        assert(decayedEcoFixed > 0U);
    } else {
        for (uint32_t k = 0U; k < warmCount; k++) {
            assert(helixHeap.regions[warmIds[k]].decayState ==
                   HELIX_REGION_DECAY_DIRTY);
        }
    }
    // Positive control: restoring elastic `minHeapSize < maxHeapSize` allows
    // the exact same non-aggressive calls to decay excess regions (proving the
    // fixed-cap check above was not vacuously bypassed).
    helixHeap.minHeapSize = savedMinHeap;
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    uint32_t decayedElasticNonAggr = 0U;
    for (uint32_t k = 0U; k < warmCount; k++) {
        if (helixHeap.regions[warmIds[k]].decayState !=
            HELIX_REGION_DECAY_DIRTY) {
            decayedElasticNonAggr++;
        }
    }
    assert(decayedElasticNonAggr > 0U);
    // Aggressive decay (Old/Full/Periodic GC) must STILL release excess idle
    // pages even when `minHeapSize == maxHeapSize`.
    helixHeap.minHeapSize = helixHeap.maxHeapSize;
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    uint32_t decayedAfterAggressive = 0U;
    for (uint32_t k = 0U; k < warmCount; k++) {
        if (helixHeap.regions[warmIds[k]].decayState !=
            HELIX_REGION_DECAY_DIRTY) {
            decayedAfterAggressive++;
        }
    }
    assert(decayedAfterAggressive > decayedElasticNonAggr);
    helixHeap.minHeapSize = savedMinHeap;
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    atomic_store_explicit(&helixHeap.youngGcActive, false,
                          memory_order_seq_cst);

    // 5. Verify preemption flags remain cleanly disarmed inside the quiesced
    //    window (no race with background periodic GC).
    assert(!atomic_load_explicit(&helixHeap.oldMarkPreemptible,
                                 memory_order_acquire));
    assert(!atomic_load_explicit(&helixHeap.oldMarkPreemptRequested,
                                 memory_order_acquire));
    assert(!atomic_load_explicit(&helixHeap.taskSlicePreempted,
                                 memory_order_acquire));
    quiesceBgGcEnd();

    atomic_store_explicit(&liveOldRoot, 0U, memory_order_release);
    atomic_store_explicit(&humRoot, 0U, memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (oldReclaimed=%d, oldLiveValid=%d, 0-reclaim flip, in-place "
           "tenure TAMS reset, interior-ptr rejected, fixed-cap warm+aggr "
           "decay OK)\n",
           (int)atomic_load(&helixHeap.oldReclaimedEver),
           (int)atomic_load(&helixHeap.oldLiveBitmapValid));
}

// =============================================================================
// Test 49: Round-2 Co-Running OldMark x YoungGC SATB Bridge (Bug A), Pinned
//          Young Marking (Bug B), Pre-ResolveForwarded & Mid-Mark Raw-Ptr
//          Forwarding (Path A / Path B / Bug C), Full-STW free=0 Emergency
//          Borrow & Iterative Compaction, Immortal Alloc + Barrier, & Compact
//          1-Stripe Guard
// =============================================================================
// NOINLINE setup helper so no raw pointer to `dyingBridge`, `evacParent`, or
// `rawHolder` remains spilled on Test 49's stack frame when co-running Young
// GC scans roots.
static NOINLINE void setupTest49CoRunObjects(
    _Atomic(uintptr_t) *oldTargetRoot, _Atomic(uintptr_t) *oldPinChildRoot,
    _Atomic(uintptr_t) *oldRawChildRoot, _Atomic(uintptr_t) *pinnedYoungRoot,
    _Atomic(uintptr_t) *evacParentOldRoot, _Atomic(uintptr_t) *rawParentRoot,
    uintptr_t *outDyingXor, uint32_t *outDyingR, uint32_t *outPinYR,
    uintptr_t *outOldTargetXor, uintptr_t *outOldPinChildXor,
    uintptr_t *outOldRawChildXor, uintptr_t *outPinnedYoungXor,
    uintptr_t *outEvacParentXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestNode *oldTarget = (TestNode *)helixLoadRef(oldTargetRoot);
    TestNode *oldPinChild = (TestNode *)helixLoadRef(oldPinChildRoot);
    TestNode *oldRawChild = (TestNode *)helixLoadRef(oldRawChildRoot);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dyingBridge = allocNode(492001ULL);
    helixStoreRef((HelixAtomicRef_t *)&dyingBridge->next, oldTarget);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    TestNode *pinnedYoung = allocNode(492002ULL);
    helixStoreRef((HelixAtomicRef_t *)&pinnedYoung->next, oldPinChild);
    scalanative_GC_helix_pin(pinnedYoung);
    helixStoreRef(pinnedYoungRoot, pinnedYoung);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Bug B setup: `evacParent` MUST reside in an unpinned Young CSet region
    // (held via an OLD holder object, NOT a direct custom root that would pin
    // `evacR`!) so Young GC genuinely evacuates `evacParent -> To-Space` and
    // Step 2 (`fromEvacuatedCopy == true`) marks pre-TAMS `pinnedYoung` live.
    TestNode *evacParent = allocNode(492003ULL);
    helixStoreRef((HelixAtomicRef_t *)&evacParent->next, pinnedYoung);
    TestNode *evacHolderOld = (TestNode *)helixLoadRef(evacParentOldRoot);
    helixStoreRef((HelixAtomicRef_t *)&evacHolderOld->next, evacParent);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Path B setup: pre-TAMS movable Young CSet object carrying a raw pointer
    // field (`refFieldOffsets` section 2) to a pre-TAMS Old object. When Young
    // GC evacuates it to post-TAMS Survivor, `evacuateObjectImpl` must enqueue
    // the Survivor copy onto `oldMarkYoungQueue` so OldMark reaches
    // `oldRawChild`!
    TestRawPtrHolder *rawHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(rawHolder != NULL);
    rawHolder->rawPtr = (void *)oldRawChild;
    TestNode *rawParent = (TestNode *)helixLoadRef(rawParentRoot);
    helixStoreRef((HelixAtomicRef_t *)&rawParent->next, rawHolder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    uint32_t dyingR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dyingBridge);
    uint32_t pinYR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedYoung);
    uint32_t evacR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)evacParent);
    uint32_t rawR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawHolder);
    assert(dyingR != pinYR && evacR != pinYR && rawR != pinYR);

    // Verify `HelixHeap_IsValidRetiredObjectStart` materializes retired Young
    // slice O(1)-amortized and rejects interior offsets.
    assert(HelixHeap_IsValidRetiredObjectStart(&helixHeap, dyingR,
                                               (const Object *)dyingBridge));
    assert(!HelixHeap_IsValidRetiredObjectStart(
        &helixHeap, dyingR,
        (const Object *)((uintptr_t)dyingBridge + offsetof(TestNode, id))));

    *outDyingXor = (uintptr_t)dyingBridge ^ mask;
    *outDyingR = dyingR;
    *outPinYR = pinYR;
    *outOldTargetXor = (uintptr_t)oldTarget ^ mask;
    *outOldPinChildXor = (uintptr_t)oldPinChild ^ mask;
    *outOldRawChildXor = (uintptr_t)oldRawChild ^ mask;
    *outPinnedYoungXor = (uintptr_t)pinnedYoung ^ mask;
    *outEvacParentXor = (uintptr_t)evacParent ^ mask;
}

static NOINLINE void pushTest49SatbXor(uintptr_t dyingXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    void *item = (void *)(dyingXor ^ mask);
    HelixWorkQueue_PushItems(&helixHeap.satbQueue, &item, 1U);
}

NOINLINE void test_round2_satb_corun_bridge_full_oom_and_compact_pacing(void) {
    printf("[Test 49] Round-2 SATB dying-CSet bridge, Bug B/Path A/Path B, "
           "Full-STW free=0 compaction, immortal alloc & compact pacing...\n");
    const uintptr_t xorMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    static _Atomic(uintptr_t) r2OldTargetRoot = 0;
    static _Atomic(uintptr_t) r2OldPinChildRoot = 0;
    static _Atomic(uintptr_t) r2OldRawChildRoot = 0;
    static _Atomic(uintptr_t) r2OldMidFwdRoot = 0;
    static _Atomic(uintptr_t) r2RawParentOldRoot = 0;
    static _Atomic(uintptr_t) r2PinnedYoungRoot = 0;
    static _Atomic(uintptr_t) r2EvacParentRoot = 0;
    static _Atomic(uintptr_t) r2ImmortalRoot = 0;
    static _Atomic(uintptr_t) r2FullKeepRoot = 0;
    static bool r2RootsRegistered = false;
    if (!r2RootsRegistered) {
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldTargetRoot,
                                 &r2OldTargetRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldPinChildRoot,
                                 &r2OldPinChildRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldRawChildRoot,
                                 &r2OldRawChildRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldMidFwdRoot,
                                 &r2OldMidFwdRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2RawParentOldRoot,
                                 &r2RawParentOldRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2PinnedYoungRoot,
                                 &r2PinnedYoungRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2EvacParentRoot,
                                 &r2EvacParentRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2ImmortalRoot,
                                 &r2ImmortalRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2FullKeepRoot,
                                 &r2FullKeepRoot + 1);
        r2RootsRegistered = true;
    }

    // 1. Immortal allocation (`HelixHeap_AllocImmortal`) lands in a
    //    permanently-pinned OLD region, survives Young + Old + Full GCs at its
    //    exact original address, AND preserves Old->Young write-barrier edges.
    TestNode *immortalObj = (TestNode *)HelixHeap_AllocImmortal(
        &helixHeap, nodeRtti,
        Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(immortalObj != NULL);
    immortalObj->magic = 0xCAFEBABE12345678ULL ^ 490001ULL;
    immortalObj->id = 490001ULL;
    for (int i = 0; i < 4; i++) {
        immortalObj->payload[i] = 490001ULL * 31ULL + (uint64_t)i;
    }
    helixStoreRef(&r2ImmortalRoot, immortalObj);
    uint32_t immR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)immortalObj);
    assert(atomic_load_explicit(&helixHeap.regions[immR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[immR].permanentPinCount,
                                memory_order_acquire) >= 1U);
    // Verify Old->Young write barrier on immortal object updates moved Young
    // child cleanly across Young GC.
    {
        TestNode *immChild = allocNode(490002ULL);
        helixStoreRef((HelixAtomicRef_t *)&immortalObj->next, immChild);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&immortalObj->next),
               490002ULL);
    atomic_store_explicit((HelixAtomicRef_t *)&immortalObj->next, 0U,
                          memory_order_release);

    // 2. Bug A (SATB dying Young CSet bridge) + Bug B (pre-TAMS pinned Young
    //    child marked & drained to reach `oldPinChild`) + Path B (pre-TAMS
    //    `TestRawPtrHolder` evacuated to Survivor -> enqueued onto
    //    `oldMarkYoungQueue` so `oldRawChild` is marked live!):
    //    Promote Old targets and `rawParentOld` first via Full STW so they
    //    reside cleanly in HELIX_REGION_OLD.
    {
        TestNode *oldTarget = allocNode(491001ULL);
        TestNode *oldPinChild = allocNode(491002ULL);
        TestNode *oldRawChild = allocNode(491004ULL);
        TestNode *oldMidFwd = allocNode(491003ULL);
        TestNode *rawParentOld = allocNode(491005ULL);
        TestNode *evacParentHolderOld = allocNode(491006ULL);
        helixStoreRef(&r2OldTargetRoot, oldTarget);
        helixStoreRef(&r2OldPinChildRoot, oldPinChild);
        helixStoreRef(&r2OldRawChildRoot, oldRawChild);
        helixStoreRef(&r2OldMidFwdRoot, oldMidFwd);
        helixStoreRef(&r2RawParentOldRoot, rawParentOld);
        helixStoreRef(&r2EvacParentRoot, evacParentHolderOld);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyNode((TestNode *)helixLoadRef(&r2OldTargetRoot), 491001ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldPinChildRoot), 491002ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldRawChildRoot), 491004ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldMidFwdRoot), 491003ULL);
    verifyNode((TestNode *)helixLoadRef(&r2RawParentOldRoot), 491005ULL);
    verifyNode((TestNode *)helixLoadRef(&r2EvacParentRoot), 491006ULL);

    uintptr_t dyingXor = 0U, oldTargetXor = 0U, oldPinChildXor = 0U,
              oldRawChildXor = 0U, pinnedYoungXor = 0U, evacParentXor = 0U;
    uint32_t dyingR = 0U, pinYR = 0U;
    setupTest49CoRunObjects(&r2OldTargetRoot, &r2OldPinChildRoot,
                            &r2OldRawChildRoot, &r2PinnedYoungRoot,
                            &r2EvacParentRoot, &r2RawParentOldRoot, &dyingXor,
                            &dyingR, &pinYR, &oldTargetXor, &oldPinChildXor,
                            &oldRawChildXor, &pinnedYoungXor, &evacParentXor);
    (void)dyingR;

    // Simulate active Old Phase 1 Concurrent Mark window (`oldGcActive`,
    // `oldMarkingActive`, `oldLiveBitmapValid = false`, `tams = top`, clean
    // `liveBitmap` & Old Mark queues), drop roots to `oldTarget`,
    // `oldPinChild`, `oldRawChild`, and `pinnedYoung`, enqueue `dyingBridge`
    // onto `satbQueue`, and run a controlled co-running Young GC!
    HelixHeap_EnsureOldMetadata(&helixHeap);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldLiveBitmapValid, false,
                          memory_order_release);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    size_t commGran = HelixHeap_CommittedGranules(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0U, commGran);
    HelixBitmap_ClearAlignedRange(&helixHeap.scannedBitmap, 0U, commGran);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t i = 0U; i < commNow; i++) {
        uintptr_t t = atomic_load_explicit(&helixHeap.regions[i].top,
                                           memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[i].tams, t,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
        memory_order_release);

    pushTest49SatbXor(dyingXor);
    atomic_store_explicit(&r2OldTargetRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldPinChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldRawChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2PinnedYoungRoot, 0U, memory_order_release);
    scrubStackFrame();

    // Unblock Young GC right at the controlled synchronous CollectYoung call.
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranCoYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(ranCoYoung);

    // Drain `oldMarkYoungQueue` / `oldMarkQueue` / `oldSpanQueue` via the real
    // Old Mark worker to prove transitive reachability (non-vacuous Bug B &
    // Path B oracles!).
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK, false, false,
                        false, false, false);

    uintptr_t oldTargetAddr = oldTargetXor ^ xorMask;
    uintptr_t oldPinChildAddr = oldPinChildXor ^ xorMask;
    uintptr_t oldRawChildAddr = oldRawChildXor ^ xorMask;
    uintptr_t pinnedYoungAddr = pinnedYoungXor ^ xorMask;
    // Bug A assertion: `dyingBridge` was reclaimed unforwarded, yet
    // `preRewriteOldQueueOutsideSTW` / `drainSatbDyingCSetBridge` preserved
    // `oldTarget` in `liveBitmap`!
    assert(HelixBitmap_Test(&helixHeap.liveBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, oldTargetAddr)));
    // Non-vacuous check: `evacParent` MUST have actually evacuated to a fresh
    // post-TAMS Survivor copy so Step 2 (`fromEvacuatedCopy == true`) exercised
    // Bug B marking of `pinnedYoung`.
    {
        TestNode *evacHolderOld = (TestNode *)helixLoadRef(&r2EvacParentRoot);
        TestNode *movedEvacParent =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&evacHolderOld->next);
        assert(movedEvacParent != NULL);
        assert((uintptr_t)movedEvacParent != (evacParentXor ^ xorMask));
        verifyNode(movedEvacParent, 492003ULL);
    }
    // Bug B non-vacuous assertion: `youngVisitSlot` marked pre-TAMS
    // `pinnedYoung` live AND enqueued it so draining OldMark marked
    // `oldPinChild` live!
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, pinnedYoungAddr)));
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldPinChildAddr)));
    // Path B non-vacuous assertion: pre-TAMS `TestRawPtrHolder` evacuated to
    // post-TAMS Survivor was enqueued onto `oldMarkYoungQueue`, so draining
    // OldMark scanned its `rawPtr` field and marked `oldRawChild` live!
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldRawChildAddr)));

    // Restore custom roots.
    helixStoreRef(&r2OldTargetRoot, (Object *)oldTargetAddr);
    helixStoreRef(&r2OldPinChildRoot, (Object *)oldPinChildAddr);
    helixStoreRef(&r2OldRawChildRoot, (Object *)oldRawChildAddr);
    helixStoreRef(&r2PinnedYoungRoot, (Object *)pinnedYoungAddr);
    {
        TestNode *rawParentOld = (TestNode *)helixLoadRef(&r2RawParentOldRoot);
        atomic_store_explicit((HelixAtomicRef_t *)&rawParentOld->next, 0U,
                              memory_order_release);
        TestNode *evacHolderOld = (TestNode *)helixLoadRef(&r2EvacParentRoot);
        atomic_store_explicit((HelixAtomicRef_t *)&evacHolderOld->next, 0U,
                              memory_order_release);
    }

    // 3. Path A (pre-`ResolveForwarded` forwarding of pre-TAMS Young object ->
    //    post-TAMS `TestRawPtrHolder` copy) + idempotent deduplication:
    TestNode *oldMidFwd = (TestNode *)helixLoadRef(&r2OldMidFwdRoot);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *midFwdSrc = allocNode(493001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t mfSrcR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)midFwdSrc);
    atomic_store_explicit(&helixHeap.regions[mfSrcR].tams,
                          atomic_load_explicit(&helixHeap.regions[mfSrcR].top,
                                               memory_order_acquire),
                          memory_order_release);
    // Allocate `midFwdDst` in a fresh post-TAMS Young region (`tams == base`,
    // so `midFwdDst >= tams`) holding a raw pointer to `oldMidFwd`.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestRawPtrHolder *midFwdDst =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(midFwdDst != NULL);
    midFwdDst->rawPtr = (void *)oldMidFwd;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t mfDstR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)midFwdDst);
    assert(mfDstR != mfSrcR);
    atomic_store_explicit(
        &helixHeap.regions[mfDstR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, mfDstR),
        memory_order_release);
    // Install synthetic forwarding header on `midFwdSrc -> midFwdDst`.
    uintptr_t savedMidHdr = HelixObject_LoadHeaderAcquire((Object *)midFwdSrc);
    atomic_thread_fence(memory_order_release);
    HelixObject_StoreHeaderRelaxed((Object *)midFwdSrc,
                                   ((uintptr_t)midFwdDst) | 0x3U);
    atomic_thread_fence(memory_order_release);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldMidFwd));
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    HelixLocalStack mfOldSt, mfYoungSt, mfWeakSt;
    HelixSpanLocal mfSpans;
    HelixLiveBytesCache mfLiveCache;
    HelixLocalStack_Init(&mfOldSt, &helixHeap.oldMarkQueue);
    HelixLocalStack_Init(&mfYoungSt, &helixHeap.oldMarkYoungQueue);
    HelixLocalStack_Init(&mfWeakSt, &helixHeap.oldWeakRefQueue);
    HelixSpanLocal_Init(&mfSpans, helixHeap.oldSpanRing);
    HelixLiveBytesCache_Init(&mfLiveCache);
    // Call 1 must enqueue post-TAMS `midFwdDst` onto `oldMarkYoungQueue`; Call
    // 2 must be deduplicated cleanly via `liveBitmap(midFwdSrc)`.
    helix_markObjectLive(&helixHeap, (Object *)midFwdSrc, &mfOldSt, &mfYoungSt,
                         &mfWeakSt, &mfSpans, &mfLiveCache, true);
    helix_markObjectLive(&helixHeap, (Object *)midFwdSrc, &mfOldSt, &mfYoungSt,
                         &mfWeakSt, &mfSpans, &mfLiveCache, true);
    HelixLocalStack_Flush(&mfOldSt);
    HelixLocalStack_Flush(&mfYoungSt);
    HelixLocalStack_Flush(&mfWeakSt);
    HelixSpanLocal_Flush(&mfSpans);
    HelixLiveBytesCache_Flush(&helixHeap, &mfLiveCache);
    assert(HelixBitmap_Test(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)midFwdSrc)));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldMarkYoungQueue));
    assert(!HelixWorkQueue_CountAtLeast(&helixHeap.oldMarkYoungQueue, 2U));
    // Drain `oldMarkYoungQueue` -> must scan `midFwdDst->rawPtr` and mark
    // `oldMidFwd` live!
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK, false, false,
                        false, false, false);
    assert(HelixBitmap_Test(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldMidFwd)));
    // Restore original header on `midFwdSrc` before resuming GC.
    HelixObject_StoreHeaderRelaxed((Object *)midFwdSrc, savedMidHdr);
    atomic_thread_fence(memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);

    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    // Undo temporary permanent pin on `pinnedYoung` inside quiesced window.
    HelixBitmap_ClearBitAtomic(
        &helixHeap.pinBitmap,
        HelixHeap_GranuleIndex(&helixHeap, pinnedYoungAddr));
    atomic_fetch_sub_explicit(&helixHeap.regions[pinYR].permanentPinCount, 1U,
                              memory_order_acq_rel);
    quiesceBgGcEnd();

    atomic_store_explicit(&r2EvacParentRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2PinnedYoungRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2RawParentOldRoot, 0U, memory_order_release);

    // 4. Non-vacuous Full STW `freeRegionCount == 0` emergency-region borrow +
    //    iterative multi-round compaction: fill EVERY remaining free region
    //    with 1 tiny LIVE chained TestNode rooted at `r2FullKeepRoot` so empty
    //    region sweep reclaims 0 of them and `freeRegionCount == 0` genuinely
    //    reaches `HelixFullGC.c`'s emergency-reserve borrow + multi-round
    //    compaction!
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    TestNode *fullKeep = allocNode(494001ULL);
    uintptr_t nodeHdr = HelixObject_LoadHeaderAcquire((Object *)fullKeep);
    helixStoreRef(&r2FullKeepRoot, fullKeep);
    quiesceBgGcBegin();
    uint32_t maxR = helixHeap.maxRegions;
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    if (curComm < maxR) {
        bool grew = HelixHeap_TryGrow(&helixHeap, maxR - curComm);
        assert(grew);
    }
    TestNode *chainHead = (TestNode *)helixLoadRef(&r2FullKeepRoot);
    uint32_t drainedCnt = 0U;
    for (;;) {
        HelixRegion *fr =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, true);
        if (fr == NULL)
            break;
        uintptr_t fb =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, fr->id);
        TestNode *liveNode = (TestNode *)fb;
        memset((uint8_t *)liveNode + sizeof(ObjectHeader), 0,
               sizeof(TestNode) - sizeof(ObjectHeader));
#ifdef USES_SEPARATE_LOCKWORD
        __atomic_store_n(&liveNode->header.lockWord, 0U, __ATOMIC_RELAXED);
#endif
        uint64_t nid = 495000ULL + (uint64_t)drainedCnt;
        HelixObject_StoreHeaderRelaxed((Object *)liveNode, nodeHdr);
        liveNode->magic = 0xCAFEBABE12345678ULL ^ nid;
        liveNode->id = nid;
        for (int p = 0; p < 4; p++) {
            liveNode->payload[p] = nid * 31ULL + (uint64_t)p;
        }
        HelixSlot_Store(&liveNode->next, false, (uintptr_t)chainHead,
                        memory_order_relaxed);
        atomic_thread_fence(memory_order_release);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, fb));
        size_t nodeAligned49 =
            Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
        atomic_store_explicit(&fr->top, fb + nodeAligned49,
                              memory_order_release);
        uintptr_t prevDirty49 =
            atomic_load_explicit(&fr->dirtyLimit, memory_order_relaxed);
        while (fb + nodeAligned49 > prevDirty49 &&
               !atomic_compare_exchange_weak_explicit(
                   &fr->dirtyLimit, &prevDirty49, fb + nodeAligned49,
                   memory_order_release, memory_order_relaxed)) {
        }
        chainHead = liveNode;
        drainedCnt++;
    }
    assert(drainedCnt >= 16U);
    helixStoreRef(&r2FullKeepRoot, chainHead);
    chainHead = NULL;
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == 0U);
    assert(!HelixHeap_HasContiguousFreeRun(&helixHeap, 1U));
    // Verify `totalFreeHeadroom == 0` safely returns `csetCount == 0` (false)
    // without arming a doomed Young CSet!
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool zeroHeadroomYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(!zeroHeadroomYoung);
    quiesceBgGcEnd();

    // Now run Full STW with `freeRegionCount == 0` and ALL `drainedCnt` sparse
    // regions LIVE: must borrow `emergencyRegionId`, run multi-round iterative
    // compaction packing all `drainedCnt` live nodes into a single Old region,
    // refill `emergencyRegionId`, and preserve every chained node +
    // immortalObj.
    scrubStackFrame();
    bool ranFull = HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(ranFull);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) >= 8U);
    assert(HelixHeap_HasContiguousFreeRun(&helixHeap, 4U));
    assert(atomic_load_explicit(&helixHeap.emergencyRegionId,
                                memory_order_acquire) != UINT32_MAX);
    // Walk and verify every single node in the compacted live chain!
    TestNode *walk = (TestNode *)helixLoadRef(&r2FullKeepRoot);
    for (uint32_t k = drainedCnt; k > 0U; k--) {
        assert(walk != NULL);
        verifyNode(walk, 495000ULL + (uint64_t)(k - 1U));
        walk = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&walk->next);
    }
    verifyNode(walk, 494001ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldTargetRoot), 491001ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldPinChildRoot), 491002ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldRawChildRoot), 491004ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldMidFwdRoot), 491003ULL);
    assert((TestNode *)helixLoadRef(&r2ImmortalRoot) == immortalObj);
    verifyNode(immortalObj, 490001ULL);

    // 5. Compact <= 32 MiB active-pool 1-stripe guard
    // (`HelixActivePool_NoteContention`).
    HelixActiveRegionPool compactPool;
    HelixActivePool_Init(&compactPool);
    for (int k = 0; k < 32; k++) {
        HelixActivePool_NoteContention(&helixHeap, &compactPool, 4U);
    }
    // Test heap max is 32 MB (`commBytes <= 32 MiB`) -> remains single-striped!
    assert(atomic_load_explicit(&compactPool.stripeCount,
                                memory_order_acquire) == 1U);

    // 6. Clean up Test 49 roots cleanly.
    atomic_store_explicit(&r2OldTargetRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldPinChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldRawChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldMidFwdRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2FullKeepRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2ImmortalRoot, 0U, memory_order_release);
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (immortal pinned OLD + barrier, Bug A dying-CSet SATB "
           "bridge, Bug B transitive pinned-Young, Path A/B raw-ptr fwd, "
           "Full-STW free=0 live-chain borrow & multi-round compaction, "
           "totalFreeHeadroom==0 guard, <=32M 1-stripe OK)\n");
}

// =============================================================================
// Test 50: Zeroed BlobArray Non-Pinning, Non-Vacuous Raw-Ptr Conservative Pin,
//          Rescue Bitmap Materialization, Low-Survival Reserve & Skip
//          Escalation
// =============================================================================
static _Atomic(uintptr_t) test50OldBlobRoot = 0;

static NOINLINE uintptr_t
test50CreateYoungNodeAndPinnedBlob(uintptr_t xorMask, ArrayHeader **outBlob) {
    TestNode *target = allocNode(500101ULL);
    uintptr_t origAddr = (uintptr_t)target;
    ArrayHeader *blob =
        (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
    ((uintptr_t *)(blob + 1))[0] = origAddr;
    *outBlob = blob;
    return origAddr ^ xorMask;
}

static NOINLINE void test50AllocZeroedBlobsAndEden(int count) {
    for (int i = 0; i < count; i++) {
        (void)allocNode(500200ULL + (uint64_t)i);
        // Zero-initialized BlobArray (no back-pointer into Eden): must NOT pin
        // Eden regions during Young GC.
        (void)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
        (void)scalanative_GC_alloc_array(byteArrayRtti, 2048, 1);
    }
}

NOINLINE void
test_zeroed_blob_rescue_materialize_reserve_and_skip_escalation(void) {
    printf("[Test 50] Zeroed BlobArray Non-Pinning, Rescue Materialize, "
           "Low-Surv Reserve & Skip Escalation...\n");
    scalanative_GC_add_roots(&test50OldBlobRoot, &test50OldBlobRoot + 1);
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 1. Non-vacuous zeroed-BlobArray non-pinning: quiesce background GC during
    //    the allocation burst so all ~21 Young regions (~5.3 MB at 256 KB
    //    region size) accumulate in Eden, then run a single synchronous Young
    //    GC. If zeroed BlobArrays wrongly pinned Eden, ~20+ Eden regions would
    //    be tenured to Old; verify Old grows by <= 1 region (for the pinned
    //    BlobArray pool itself) and Young regions are actually reclaimed.
    quiesceBgGcBegin();
    uint32_t baseOldR =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    test50AllocZeroedBlobsAndEden(2048);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t youngBeforeZeroed =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    assert(youngBeforeZeroed >= 10U);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    bool ranZeroedYgc = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ranZeroedYgc);
    quiesceBgGcBegin();
    uint32_t youngAfterZeroed =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    uint32_t oldAfterZeroed =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    quiesceBgGcEnd();
    assert(youngAfterZeroed < youngBeforeZeroed);
    assert(oldAfterZeroed <= baseOldR + 1U);

    // 2. Non-vacuous conservative-pin soundness: store original Young address
    //    XOR-masked in an off-stack heap buffer so conservative stack scanning
    //    cannot pin `target`'s region; ONLY `pinBlob` (in Old specialObjects)
    //    pins it. Also allocate unpinned dead Eden so Young GC must execute
    //    (csetCount >= 1). Verify (a) Young GC actually ran, (b) target's
    //    region was NOT reclaimed and target header was NOT forwarded, and (c)
    //    after allocating 1 MB of post-GC Eden churn to overwrite any freed
    //    regions, `target` is still intact at the exact original address!
    quiesceBgGcBegin();
    const uintptr_t xorMask = (uintptr_t)0xA5A55A5AF0F00F0FULL;
    uintptr_t *maskedBox = (uintptr_t *)calloc(1, sizeof(uintptr_t));
    assert(maskedBox != NULL);
    ArrayHeader *pinBlob = NULL;
    maskedBox[0] = test50CreateYoungNodeAndPinnedBlob(xorMask, &pinBlob);
    helixStoreRef(&test50OldBlobRoot, pinBlob);
    pinBlob = NULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    // Unpinned Eden churn ensures Young GC has evacuable CSet regions.
    test50AllocZeroedBlobsAndEden(128);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    bool ranPinYgc = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ranPinYgc);

    ArrayHeader *survBlob = (ArrayHeader *)helixLoadRef(&test50OldBlobRoot);
    assert(survBlob != NULL);
    uintptr_t expectedAddr = maskedBox[0] ^ xorMask;
    uintptr_t storedAddr = ((uintptr_t *)(survBlob + 1))[0];
    assert(storedAddr == expectedAddr);
    uint32_t targetRIdx = HelixHeap_RegionIndex(&helixHeap, storedAddr);
    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[targetRIdx].state, memory_order_acquire);
    assert(!HelixRegion_IsInactiveState(targetSt));
    uintptr_t targetHdr = *(uintptr_t *)storedAddr;
    assert((targetHdr & 3U) != 3U);
    // Overwrite any reclaimed regions with fresh Young churn before verifying.
    test50AllocZeroedBlobsAndEden(512);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    verifyNode((TestNode *)storedAddr, 500101ULL);
    // Clearing wrapper->obj = NULL releases the conservative back-pointer so
    // subsequent Young GCs can reclaim the Young region.
    ((uintptr_t *)(survBlob + 1))[0] = 0U;
    free(maskedBox);
    atomic_store_explicit(&test50OldBlobRoot, 0U, memory_order_release);

    // 3. Rescue bitmap materialization (`rescuePinnedCSetSlotVisitor`) with
    //    negative control: pin region A (holding pointer into unmaterialized
    //    Young CSet region B) alongside unreferenced unmaterialized Young CSet
    //    region C; verify region B is materialized to HELIX_BM_FULL and pinned
    //    while unreferenced region C stays unmaterialized and unpinned.
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *regCObj = allocNode(500300ULL);
    uint32_t regCId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regCObj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *regBObj = allocNode(500301ULL);
    uint32_t regBId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regBObj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *regAObj = allocNode(500302ULL);
    uint32_t regAId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regAObj);
    assert(regAId != regBId && regAId != regCId && regBId != regCId);
    helixStoreRef((HelixAtomicRef_t *)&regAObj->next, regBObj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    assert(atomic_load_explicit(&helixHeap.regions[regBId].bitmapState,
                                memory_order_acquire) != HELIX_BM_FULL);
    assert(atomic_load_explicit(&helixHeap.regions[regCId].bitmapState,
                                memory_order_acquire) != HELIX_BM_FULL);

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regAId],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regBId],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regCId],
                          HELIX_CSET_YOUNG, memory_order_release);
    HelixRegion_SetCyclePinMask(&helixHeap.regions[regAId],
                                HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regBId],
                                  HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regCId],
                                  HELIX_CYCLE_PIN_YOUNG);
    uint32_t rescueIds[3] = {regAId, regBId, regCId};
    helix_rescuePinnedCSetRegionsSTW(&helixHeap, HELIX_CSET_YOUNG, rescueIds,
                                     3U);
    assert(atomic_load_explicit(&helixHeap.regions[regBId].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[regBId],
                                         HELIX_CYCLE_PIN_YOUNG));
    assert(atomic_load_explicit(&helixHeap.regions[regCId].bitmapState,
                                memory_order_acquire) != HELIX_BM_FULL);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[regCId],
                                          HELIX_CYCLE_PIN_YOUNG));
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regAId],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regBId],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regCId],
                          HELIX_CSET_NONE, memory_order_release);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regAId],
                                  HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regBId],
                                  HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regCId],
                                  HELIX_CYCLE_PIN_YOUNG);

    // 4. `consecutiveYoungSkips` spin-storm suppression AND recovery/escalation
    //    boundaries:
    //    (a) skips==0 with all Young pinned & tight headroom -> probes once.
    //    (b) skips==1 with all Young pinned & tight headroom -> suppresses.
    //    (c) skips==1 once an unpinned Young region appears (youngR > pinned)
    //        -> immediately re-triggers Young GC without waiting for Old GC.
    //    (d) `HelixCollector_CheckTriggers` escalates to Old GC at most once
    //        per `oldGcCount` epoch when skips > 0 & committed >= 3/4 max, and
    //        re-arms once `oldGcCount` advances.
    uint32_t resAtMax =
        HelixHeap_MinFreeReserveForCommitted(&helixHeap, helixHeap.maxRegions);
    atomic_store_explicit(&helixHeap.lastYoungPinnedRegions, 4U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, 0U,
                          memory_order_release);
    bool firstProbe = helix_shouldTriggerYoungGC(
        &helixHeap, helixHeap.maxRegions, 4U, resAtMax + 1U);
    assert(firstProbe);
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, 1U,
                          memory_order_release);
    bool suppressedSpin = helix_shouldTriggerYoungGC(
        &helixHeap, helixHeap.maxRegions, 4U, resAtMax + 1U);
    assert(!suppressedSpin);
    // Once a new unpinned Young region is allocated (`evacuableYoungR == 1`),
    // Young GC triggers immediately even while `consecutiveYoungSkips > 0`.
    bool unpinnedResume = helix_shouldTriggerYoungGC(
        &helixHeap, helixHeap.maxRegions, 5U, resAtMax + 1U);
    assert(unpinnedResume);

    // Verify once-per-epoch Old GC escalation via
    // `HelixCollector_CheckTriggers` while `gcCycleLock` is held by
    // `quiesceBgGcBegin()` (preventing real Old GC execution during the probe).
    uint32_t savedComm = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t savedFree =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    uint32_t savedYoung =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    uint32_t savedOld =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    uint64_t curOldEpoch =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    atomic_store_explicit(&helixHeap.committedRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.freeRegionCount, resAtMax + 1U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngRegionCount, 4U,
                          memory_order_release);
    // Keep oldR == 1 (well below normal Old trigger) so only skip-escalation
    // can fire.
    atomic_store_explicit(&helixHeap.oldRegionCount, 1U, memory_order_release);
    atomic_store_explicit(&helixHeap.lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.lastOldGcCountOnYoungSkip,
                                memory_order_acquire) == curOldEpoch);
    // Second trigger check in the same `oldGcCount` epoch must NOT re-escalate.
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.bgRequestOld,
                                memory_order_acquire) == false);
    assert(atomic_load_explicit(&helixHeap.lastOldGcCountOnYoungSkip,
                                memory_order_acquire) == curOldEpoch);
    // Advancing `oldGcCount` re-arms escalation for the next Old epoch.
    atomic_store_explicit(&helixHeap.oldGcCount, curOldEpoch + 1ULL,
                          memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.lastOldGcCountOnYoungSkip,
                                memory_order_acquire) == curOldEpoch + 1ULL);
    // Restore heap counters cleanly before unquiescing.
    atomic_store_explicit(&helixHeap.oldGcCount, curOldEpoch,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.committedRegions, savedComm,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.freeRegionCount, savedFree,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngRegionCount, savedYoung,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldRegionCount, savedOld,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, 0U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.lastYoungPinnedRegions, 0U,
                          memory_order_release);
    quiesceBgGcEnd();

    scalanative_GC_remove_roots(&test50OldBlobRoot, &test50OldBlobRoot + 1);
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (zeroed BlobArray non-pinning, XOR-masked raw-ptr pin "
           "soundness, rescue bitmap materialization + neg-control, skip spin "
           "suppression & once-per-epoch escalation OK)\n");
}

// =============================================================================
// Test 51: SATB dying-CSet bridge & OldMark stale interior slot safety +
// Humongous reserve / activeYoungToSpaceReserve protection.
// =============================================================================
static _Atomic(uintptr_t) test51OldSiblingRoot = 0;
static _Atomic(uintptr_t) test51OldPayloadRoot = 0;
static _Atomic(uintptr_t) test51OldHolderRoot = 0;
static _Atomic(uintptr_t) test51OldSibling2Root = 0;
static _Atomic(uintptr_t) test51OldSatbTargetRoot = 0;

static NOINLINE void setupTest51StaleSlots(
    uintptr_t *outDyingAXor, uintptr_t *outSatbFakeFwdXor,
    uintptr_t *outCSetPayFakeAddrXor, uintptr_t *outOldPayFakeAddrXor,
    uintptr_t *outOldSiblingXor, uintptr_t *outOldSibling2Xor,
    uintptr_t *outOldSatbTargetXor, uintptr_t *outSurvPayFakeAddrXor,
    uint32_t *outDyingR, uint32_t *outCSetPayR) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestNode *oldSibling = (TestNode *)helixLoadRef(&test51OldSiblingRoot);
    ArrayHeader *oldPayArr = (ArrayHeader *)helixLoadRef(&test51OldPayloadRoot);
    TestNode *oldHolder = (TestNode *)helixLoadRef(&test51OldHolderRoot);
    TestNode *oldSibling2 = (TestNode *)helixLoadRef(&test51OldSibling2Root);
    TestNode *oldSatbTarget =
        (TestNode *)helixLoadRef(&test51OldSatbTargetRoot);

    // Poison aligned payload slot in pre-TAMS Old ByteArray with an unmapped
    // non-pointer word matching the observed macOS arm64 crash address.
    uintptr_t oldPayBase = (uintptr_t)(oldPayArr + 1);
    uintptr_t oldPayFakeAddr = Helix_AlignUp(oldPayBase + 16U, 8U);
    *(uintptr_t *)oldPayFakeAddr = (uintptr_t)0x0354dcfc03540001ULL;

    // Allocate a Young ByteArray in a fresh Young region `rPay` and poison
    // aligned interior words with BOTH an unmapped compact header and a fake
    // `0b11` forwarding pointer (`0xdeadbeef00000003ULL`).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *csetPayArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 128, 1);
    assert(csetPayArr != NULL);
    uint32_t csetPayR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)csetPayArr);
    assert(atomic_load_explicit(&helixHeap.regions[csetPayR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    uintptr_t csetPayBase = (uintptr_t)(csetPayArr + 1);
    uintptr_t csetPayFakeAddr = Helix_AlignUp(csetPayBase + 16U, 8U);
    uintptr_t csetPayFakeFwdAddr = csetPayFakeAddr + 8U;
    *(uintptr_t *)csetPayFakeAddr = (uintptr_t)0xfc00000001000000ULL;
    *(uintptr_t *)csetPayFakeFwdAddr = (uintptr_t)0xdeadbeefdead0003ULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Allocate a second Young ByteArray in a separate region that we mark
    // YOUNG_SURVIVOR to test `oldMarkProcessRef` pre-ResolveForwarded safety.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *survPayArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 128, 1);
    assert(survPayArr != NULL);
    uintptr_t survPayBase = (uintptr_t)(survPayArr + 1);
    uintptr_t survPayFakeFwdAddr = Helix_AlignUp(survPayBase + 24U, 8U);
    *(uintptr_t *)survPayFakeFwdAddr = (uintptr_t)0xbad00000bad00003ULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t survR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)survPayArr);
    assert(survR != csetPayR);
    HelixRegionState prevSurvSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[survR].state, memory_order_acquire);
    assert(prevSurvSt == HELIX_REGION_YOUNG ||
           prevSurvSt == HELIX_REGION_YOUNG_SURVIVOR);
    if (prevSurvSt == HELIX_REGION_YOUNG) {
        // YOUNG and YOUNG_SURVIVOR both contribute to `youngRegionCount`
        // (HelixHeap_AccountRegionStateChange), so no heap counter changes.
        atomic_store_explicit(&helixHeap.regions[survR].state,
                              HELIX_REGION_YOUNG_SURVIVOR,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.regions[survR].age, 1U,
                              memory_order_relaxed);
    }
    // Pin `survPayArr`'s region permanently for this test step so Young GC
    // keeps it as pre-TAMS YOUNG_SURVIVOR for `helix_workerOldMark`.
    HelixRegion_AddPermanentPin(&helixHeap.regions[survR]);

    // Wire `oldHolder` -> stale fake-0b11 interior pointer in YOUNG_SURVIVOR
    // AND real live `oldSibling2` via raw atomic stores (no write barrier) so
    // `oldSibling2` can ONLY be marked by `oldMarkProcessRef` scanning
    // `oldHolder`.
    HelixSlot_Store(&oldHolder->next, false, survPayFakeFwdAddr,
                    memory_order_release);
    HelixSlot_Store(&oldHolder->aux, false, (uintptr_t)oldSibling2,
                    memory_order_release);

    // Allocate dying pre-TAMS bridge chain `dyingA -> dyingB` in a third Young
    // region `rDie`, holding stale interior slots into BOTH `csetPayArr`
    // (CSet path) and `oldPayArr` (non-CSet Old path), plus real `oldSibling`.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dyingA = allocNode(510001ULL);
    TestNode *dyingB = allocNode(510002ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t dyingR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dyingA);
    uint32_t dyingBR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dyingB);
    assert(dyingR == dyingBR);
    assert(dyingR != csetPayR && dyingR != survR);
    assert(atomic_load_explicit(&helixHeap.regions[dyingR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    HelixSlot_Store(&dyingA->next, false, csetPayFakeAddr,
                    memory_order_release);
    HelixSlot_Store(&dyingA->aux, false, (uintptr_t)dyingB,
                    memory_order_release);
    HelixSlot_Store(&dyingB->next, false, oldPayFakeAddr, memory_order_release);
    HelixSlot_Store(&dyingB->aux, false, (uintptr_t)oldSibling,
                    memory_order_release);

    *outDyingAXor = (uintptr_t)dyingA ^ mask;
    *outSatbFakeFwdXor = csetPayFakeFwdAddr ^ mask;
    *outCSetPayFakeAddrXor = csetPayFakeAddr ^ mask;
    *outOldPayFakeAddrXor = oldPayFakeAddr ^ mask;
    *outOldSiblingXor = (uintptr_t)oldSibling ^ mask;
    *outOldSibling2Xor = (uintptr_t)oldSibling2 ^ mask;
    *outOldSatbTargetXor = (uintptr_t)oldSatbTarget ^ mask;
    *outSurvPayFakeAddrXor = survPayFakeFwdAddr ^ mask;
    *outDyingR = dyingR;
    *outCSetPayR = csetPayR;
}

static NOINLINE void pushTest51QueuesXor(uintptr_t dyingAXor,
                                         uintptr_t satbFakeFwdXor,
                                         uintptr_t oldSatbTargetXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    void *dyingItem = (void *)(dyingAXor ^ mask);
    void *satbItems[2] = {(void *)(satbFakeFwdXor ^ mask),
                          (void *)(oldSatbTargetXor ^ mask)};
    HelixWorkQueue_PushItems(&helixHeap.oldMarkYoungQueue, &dyingItem, 1U);
    HelixWorkQueue_PushItems(&helixHeap.satbQueue, satbItems, 2U);
}

NOINLINE void
test_satb_stale_slot_safety_and_humongous_reserve_protection(void) {
    printf("[Test 51] SATB dying-CSet stale interior slot safety, OldMark "
           "fake-0b11 guard & Humongous reserve protection...\n");
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    bool addedR1 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldSiblingRoot,
                                            &test51OldSiblingRoot + 1);
    bool addedR2 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldPayloadRoot,
                                            &test51OldPayloadRoot + 1);
    bool addedR3 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldHolderRoot,
                                            &test51OldHolderRoot + 1);
    bool addedR4 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldSibling2Root,
                                            &test51OldSibling2Root + 1);
    bool addedR5 = HelixHeap_AddCustomRoots(
        &helixHeap, &test51OldSatbTargetRoot, &test51OldSatbTargetRoot + 1);
    assert(addedR1 && addedR2 && addedR3 && addedR4 && addedR5);
    (void)addedR1;
    (void)addedR2;
    (void)addedR3;
    (void)addedR4;
    (void)addedR5;

    // Promote Old test objects cleanly via Full STW so they reside in OLD.
    {
        TestNode *oldSibling = allocNode(510100ULL);
        ArrayHeader *oldPayArr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 128, 1);
        TestNode *oldHolder = allocNode(510101ULL);
        TestNode *oldSibling2 = allocNode(510102ULL);
        TestNode *oldSatbTarget = allocNode(510103ULL);
        assert(oldSibling != NULL && oldPayArr != NULL && oldHolder != NULL &&
               oldSibling2 != NULL && oldSatbTarget != NULL);
        helixStoreRef(&test51OldSiblingRoot, oldSibling);
        helixStoreRef(&test51OldPayloadRoot, oldPayArr);
        helixStoreRef(&test51OldHolderRoot, oldHolder);
        helixStoreRef(&test51OldSibling2Root, oldSibling2);
        helixStoreRef(&test51OldSatbTargetRoot, oldSatbTarget);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

    uint64_t preSetupYoungGcCount =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    uintptr_t dyingAXor = 0U, satbFakeFwdXor = 0U, csetPayFakeXor = 0U,
              oldPayFakeXor = 0U, oldSiblingXor = 0U, oldSibling2Xor = 0U,
              oldSatbTargetXor = 0U, survPayFakeXor = 0U;
    uint32_t dyingR = UINT32_MAX, csetPayR = UINT32_MAX;
    setupTest51StaleSlots(&dyingAXor, &satbFakeFwdXor, &csetPayFakeXor,
                          &oldPayFakeXor, &oldSiblingXor, &oldSibling2Xor,
                          &oldSatbTargetXor, &survPayFakeXor, &dyingR,
                          &csetPayR);

    // 1. Co-running Young GC with active Old Phase 1 Mark:
    //    `oldMarkYoungQueue` carries dying pre-TAMS `dyingA -> dyingB` holding
    //    stale interior payload pointers (both CSet and Old) plus real
    //    `oldSibling`, and `satbQueue` carries BOTH a fake-`0b11` interior CSet
    //    pointer and a positive-control live Old object `oldSatbTarget`. Must
    //    complete with ZERO SIGSEGV while preserving `oldSibling` and
    //    `oldSatbTarget` in `liveBitmap` and rejecting all poisoned interiors.
    quiesceBgGcBegin();
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == preSetupYoungGcCount);
    assert(atomic_load_explicit(&helixHeap.regions[dyingR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.regions[csetPayR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    bool savedYoungGcBlocked =
        atomic_load_explicit(&helixHeap.youngGcBlocked, memory_order_acquire);
    uint32_t savedActiveYoungReserve = atomic_load_explicit(
        &helixHeap.activeYoungToSpaceReserve, memory_order_acquire);
    bool savedBgReqYoung =
        atomic_load_explicit(&helixHeap.bgRequestYoung, memory_order_acquire);
    bool savedBgReqOld =
        atomic_load_explicit(&helixHeap.bgRequestOld, memory_order_acquire);
    HelixHeap_EnsureOldMetadata(&helixHeap);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldLiveBitmapValid, false,
                          memory_order_release);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    size_t commGran = HelixHeap_CommittedGranules(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0U, commGran);
    HelixBitmap_ClearAlignedRange(&helixHeap.scannedBitmap, 0U, commGran);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t i = 0U; i < commNow; i++) {
        uintptr_t t = atomic_load_explicit(&helixHeap.regions[i].top,
                                           memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[i].tams, t,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
        memory_order_release);

    pushTest51QueuesXor(dyingAXor, satbFakeFwdXor, oldSatbTargetXor);
    void *holderItem = (void *)helixLoadRef(&test51OldHolderRoot);
    HelixWorkQueue_PushItems(&helixHeap.oldMarkQueue, &holderItem, 1U);
    atomic_store_explicit(&test51OldSiblingRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSibling2Root, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSatbTargetRoot, 0U, memory_order_release);
    scrubStackFrame();

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranCoYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, savedYoungGcBlocked,
                          memory_order_seq_cst);
    assert(ranCoYoung);
    (void)ranCoYoung;

    // Confirm BOTH `dyingR` (bridge source) and `csetPayR` (poisoned CSet
    // target) were genuinely reclaimed so neither dying-CSet check is vacuous.
    HelixRegionState postDyingSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[dyingR].state, memory_order_acquire);
    HelixRegionState postCSetPaySt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[csetPayR].state, memory_order_acquire);
    assert(postDyingSt == HELIX_REGION_FREE ||
           postDyingSt == HELIX_REGION_RECLAIMING);
    assert(postCSetPaySt == HELIX_REGION_FREE ||
           postCSetPaySt == HELIX_REGION_RECLAIMING);
    (void)postDyingSt;
    (void)postCSetPaySt;

    // 2. Drain OldMark (including `oldHolder` pointing at stale fake-`0b11`
    //    interior address in pre-TAMS YOUNG_SURVIVOR + real `oldSibling2`, and
    //    remaining `satbQueue` carrying `oldSatbTarget`).
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                        /*includeSoftReferents=*/true,
                        /*allowObjectTracer=*/false,
                        /*pinConservative=*/false,
                        /*isConcurrent=*/false,
                        /*isParallel=*/false);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));

    uintptr_t oldSiblingAddr = oldSiblingXor ^ mask;
    uintptr_t oldSibling2Addr = oldSibling2Xor ^ mask;
    uintptr_t oldSatbTargetAddr = oldSatbTargetXor ^ mask;
    uintptr_t csetPayFakeAddr = csetPayFakeXor ^ mask;
    uintptr_t oldPayFakeAddr = oldPayFakeXor ^ mask;
    uintptr_t survPayFakeAddr = survPayFakeXor ^ mask;
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldSiblingAddr)));
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldSibling2Addr)));
    assert(HelixBitmap_Test(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, oldSatbTargetAddr)));
    assert(
        !HelixBitmap_Test(&helixHeap.liveBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, csetPayFakeAddr)));
    assert(
        !HelixBitmap_Test(&helixHeap.liveBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, oldPayFakeAddr)));
    assert(
        !HelixBitmap_Test(&helixHeap.liveBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, survPayFakeAddr)));

    // Restore roots & clear temporary permanent pin + Old Mark flags.
    // `HelixRegion_AddPermanentPin` (HelixRegion.h:111) is solely an atomic
    // increment of `r->permanentPinCount` with no auxiliary heap counter.
    uint32_t survR = HelixHeap_RegionIndex(&helixHeap, survPayFakeAddr);
    assert(atomic_load_explicit(&helixHeap.regions[survR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    uint32_t prevSurvPin = atomic_fetch_sub_explicit(
        &helixHeap.regions[survR].permanentPinCount, 1U, memory_order_acq_rel);
    assert(prevSurvPin == 1U);
    (void)prevSurvPin;
    {
        TestNode *oldHolder = (TestNode *)helixLoadRef(&test51OldHolderRoot);
        atomic_store_explicit((HelixAtomicRef_t *)&oldHolder->next, 0U,
                              memory_order_release);
        atomic_store_explicit((HelixAtomicRef_t *)&oldHolder->aux, 0U,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);

    // 3. Humongous reserve & `activeYoungToSpaceReserve` protection:
    //    `HelixHeap_EffectiveMutatorMinFree` returns
    //    `max(MinFreeReserveRegions, activeYoungToSpaceReserve)`. Explicitly
    //    zero `activeYoungToSpaceReserve` for the baseline hold-down so
    //    `freeRegionCount` drains cleanly to `reserveR`, then free one
    //    guaranteed contiguous pair (`freeRegionCount == reserveR + 2`) and
    //    verify span=3 / elevated To-Space reserve refusals plus exact span=2
    //    success leaving `reserveR` intact.
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    if (HelixHeap_CommittedRegions(&helixHeap) < helixHeap.maxRegions) {
        bool grewAll = HelixHeap_TryGrow(
            &helixHeap,
            helixHeap.maxRegions - HelixHeap_CommittedRegions(&helixHeap));
        assert(grewAll);
        (void)grewAll;
    }
    assert(HelixHeap_CommittedRegions(&helixHeap) == helixHeap.maxRegions);
    assert(helixHeap.maxRegions <= 256U);
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(&helixHeap);
    assert(reserveR >= 4U);
    uint32_t heldIds[256];
    uint32_t heldCount = 0U;
    while (atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) > reserveR &&
           heldCount < helixHeap.maxRegions) {
        HelixRegion *hr =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, false);
        assert(hr != NULL);
        heldIds[heldCount++] = hr->id;
    }
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR);

    // Free a guaranteed contiguous pair from `heldIds` so `span == 2` is
    // deterministically testable without fragmentation fallbacks.
    uint32_t pairIdxA = UINT32_MAX;
    uint32_t pairIdxB = UINT32_MAX;
    for (uint32_t i = 0U; i < heldCount && pairIdxA == UINT32_MAX; i++) {
        for (uint32_t j = 0U; j < heldCount; j++) {
            if (heldIds[j] == heldIds[i] + 1U) {
                pairIdxA = i;
                pairIdxB = j;
                break;
            }
        }
    }
    assert(pairIdxA != UINT32_MAX && pairIdxB != UINT32_MAX);
    uint32_t adjA = heldIds[pairIdxA];
    uint32_t adjB = heldIds[pairIdxB];
    uint32_t hiIdx = pairIdxA > pairIdxB ? pairIdxA : pairIdxB;
    uint32_t loIdx = pairIdxA < pairIdxB ? pairIdxA : pairIdxB;
    heldIds[hiIdx] = heldIds[--heldCount];
    heldIds[loIdx] = heldIds[--heldCount];
    HelixHeap_FreeRegion(&helixHeap, adjA);
    HelixHeap_FreeRegion(&helixHeap, adjB);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR + 2U);

    // Requesting span=3 would reduce free below reserveR -> MUST fail!
    bool hasRun3 = HelixHeap_HasContiguousFreeRunEx(&helixHeap, 3U, false);
    HelixRegion *refused3 =
        HelixHeap_AllocHumongousRegionsEx(&helixHeap, 3U, false);
    assert(!hasRun3);
    assert(refused3 == NULL);
    (void)hasRun3;
    (void)refused3;
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR + 2U);

    // Elevating `activeYoungToSpaceReserve` above freeCount -> even span=1
    // MUST refuse so Humongous never steals in-flight Young To-Space!
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, reserveR + 4U,
                          memory_order_release);
    bool hasRun1 = HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false);
    HelixRegion *refused1 =
        HelixHeap_AllocHumongousRegionsEx(&helixHeap, 1U, false);
    assert(!hasRun1);
    assert(refused1 == NULL);
    (void)hasRun1;
    (void)refused1;
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 0U,
                          memory_order_release);

    // Requesting span=2 leaves exactly `reserveR` free -> MUST succeed!
    bool hasRun2 = HelixHeap_HasContiguousFreeRunEx(&helixHeap, 2U, false);
    assert(hasRun2);
    (void)hasRun2;
    HelixRegion *humOk =
        HelixHeap_AllocHumongousRegionsEx(&helixHeap, 2U, false);
    assert(humOk != NULL);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR);
    HelixHeap_FreeHumongous(&helixHeap, humOk->id);
    for (uint32_t k = 0U; k < heldCount; k++) {
        HelixHeap_FreeRegion(&helixHeap, heldIds[k]);
    }

    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve,
                          savedActiveYoungReserve, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, savedBgReqYoung,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, savedBgReqOld,
                          memory_order_release);
    atomic_store_explicit(&test51OldSiblingRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldPayloadRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSibling2Root, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSatbTargetRoot, 0U, memory_order_release);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldSiblingRoot,
                                &test51OldSiblingRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldPayloadRoot,
                                &test51OldPayloadRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldHolderRoot,
                                &test51OldHolderRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldSibling2Root,
                                &test51OldSibling2Root + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldSatbTargetRoot,
                                &test51OldSatbTargetRoot + 1);
    quiesceBgGcEnd();

    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (SATB dying-CSet stale interior slots rejected, OldMark "
           "fake-0b11 guard verified, live siblings preserved & Humongous "
           "reserve/To-Space protection verified)\n");
}

// =============================================================================
// Test 52: Init-Old-Mark VT Unpark SATB Snapshot, O(1) Final-Mark Dormant VT
//          Zero-Byte markedIn Stamp, and #5834 Signal-Reentrant Admit
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test52OldGcDriverArgs {
    atomic_bool done;
    bool result;
} Test52OldGcDriverArgs;

static void *test52OldGcDriverThread(void *raw) {
    Test52OldGcDriverArgs *args = (Test52OldGcDriverArgs *)raw;
    // Register as an auxiliary mutator that immediately drives a concurrent
    // Old GC so the main mutator can observe `oldMarkingActive == true` and
    // unpark a suspended virtual thread mid-Phase 1.
    word_t *stackBottom = NULL;
    assert(HelixMutatorThread_Init(&stackBottom));
    args->result = HelixCollector_CollectOld(&helixHeap, true);
    HelixMutatorThread_Delete(currentMutatorThread);
    atomic_store_explicit(&args->done, true, memory_order_release);
    return NULL;
}
#endif

static NOINLINE void test52_setupSuspendedVtsAndOldTargets(
    _Atomic(uintptr_t) *vtUnparkRoot, _Atomic(uintptr_t) *vtDormantRoot,
    _Atomic(uintptr_t) *fillerChainRoot, MockCapturedStack *unparkStack,
    MockCapturedStack *dormantStack, uintptr_t *outDeadCtrlMasked) {
    // Allocate a pre-TAMS Old target (`soleOldTarget`, id = 520100) reachable
    // SOLELY via `unparkStack`, plus an unreachable sibling `deadCtrl` in Old
    // so we prove marking is non-vacuous.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *soleOldTarget = allocNode(520100ULL);
    TestNode *dormantOldTarget = allocNode(520200ULL);
    TestNode *deadCtrl = allocNode(520999ULL);
    assert(soleOldTarget != NULL && dormantOldTarget != NULL &&
           deadCtrl != NULL);

    unparkStack->words[3] = (uintptr_t)soleOldTarget;
    dormantStack->words[5] = (uintptr_t)dormantOldTarget;

    MockSuspendedStacks *vtUnpark =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    MockSuspendedStacks *vtDormant =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(vtUnpark != NULL && vtDormant != NULL);
    vtUnpark->capturedStackBuf = (void *)unparkStack;
    vtDormant->capturedStackBuf = (void *)dormantStack;
    scalanative_GC_trace_owned(vtUnpark, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    scalanative_GC_trace_owned(vtDormant, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(vtUnparkRoot, vtUnpark);
    helixStoreRef(vtDormantRoot, vtDormant);

    // Build a 12,000-node chain in Old so concurrent Phase 1 marking stays
    // active long enough for the main mutator to unpark `vtUnpark` mid-Phase 1.
    TestNode *head = NULL;
    for (int i = 0; i < 12000; i++) {
        TestNode *n = allocNode(521000ULL + (uint64_t)i);
        assert(n != NULL);
        if (head != NULL) {
            helixStoreRef((HelixAtomicRef_t *)&n->next, head);
        }
        head = n;
    }
    helixStoreRef(fillerChainRoot, head);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Promote targets + VTs + filler chain to Old while keeping `deadCtrl`
    // temporarily pinned on a local stack volatile, then drop `deadCtrl`
    // before Old Mark starts.
    volatile TestNode *keepDeadUntilOld = deadCtrl;
    for (int c = 0; c < HELIX_PROMOTION_AGE + 3; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    TestNode *promotedSole = (TestNode *)unparkStack->words[3];
    TestNode *promotedDead =
        (TestNode *)HelixObject_ResolveForwarded((Object *)keepDeadUntilOld);
    keepDeadUntilOld = NULL;
    uint32_t soleR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promotedSole);
    assert(atomic_load(&helixHeap.regions[soleR].state) == HELIX_REGION_OLD);
    uint32_t deadR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promotedDead);
    assert(atomic_load(&helixHeap.regions[deadR].state) == HELIX_REGION_OLD);
    if (outDeadCtrlMasked != NULL) {
        *outDeadCtrlMasked = (uintptr_t)promotedDead ^ (uintptr_t)0x5A5A5A5AULL;
    }
}

NOINLINE void
test_vt_unpark_old_satb_snapshot_and_signal_reentrant_admit(void) {
    printf("[Test 52] Init-Old-Mark VT Unpark SATB Snapshot, O(1) Final-Mark "
           "Dormant VT Stamp & #5834 Signal-Reentrant Admit...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    _Atomic(uintptr_t) vtUnparkRoot = 0;
    _Atomic(uintptr_t) vtDormantRoot = 0;
    _Atomic(uintptr_t) fillerChainRoot = 0;
    _Atomic(uintptr_t) postTamsEscapeRoot = 0;
    scalanative_GC_add_roots(&vtUnparkRoot, &vtUnparkRoot + 1);
    scalanative_GC_add_roots(&vtDormantRoot, &vtDormantRoot + 1);
    scalanative_GC_add_roots(&fillerChainRoot, &fillerChainRoot + 1);
    scalanative_GC_add_roots(&postTamsEscapeRoot, &postTamsEscapeRoot + 1);

    MockCapturedStack *unparkStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *dormantStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(unparkStack != NULL && dormantStack != NULL);
    unparkStack->capturedIn = scalanative_GC_completed_mark_cycle();
    dormantStack->capturedIn = scalanative_GC_completed_mark_cycle();

    uintptr_t deadCtrlMasked = 0;
    test52_setupSuspendedVtsAndOldTargets(&vtUnparkRoot, &vtDormantRoot,
                                          &fillerChainRoot, unparkStack,
                                          dormantStack, &deadCtrlMasked);
    scrubStackFrame();

    // 1. Trigger Old GC and unpark `vtUnpark` during Phase 1 concurrent mark
    //    (clearing `fields[0] = NULL` with NO SATB barrier, matching
    //    `delimcc_oneshot.c`, and publishing `soleOldTarget` into a brand-new
    //    post-TAMS holder whose old slot is NULL -> SATB sees NULL).
    //    On any retry (`!unparkedMidPhase1`), `vtUnparkRoot` and
    //    `unparkStack->words[3]` remain intact and armed — no re-arm needed.
    bool unparkedMidPhase1 = false;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    for (int attempt = 0; attempt < 5 && !unparkedMidPhase1; attempt++) {
        bool needRearmAfterCycle = false;
        Test52OldGcDriverArgs drvArgs;
        atomic_init(&drvArgs.done, false);
        drvArgs.result = false;
        pthread_t drvThread;
        assert(pthread_create(&drvThread, NULL, test52OldGcDriverThread,
                              &drvArgs) == 0);
        while (!atomic_load_explicit(&drvArgs.done, memory_order_acquire)) {
            if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                     memory_order_acquire)) {
                // Allocate the fresh post-TAMS holder BEFORE clearing
                // `vtUnpark` so no allocation safepoint sits between popping
                // `soleRaw` off the suspended stack and publishing it into the
                // post-TAMS holder (SATB sees old slot == NULL).
                TestNode *postTamsHolder = allocNode(520555ULL);
                assert(postTamsHolder != NULL);
                if (!atomic_load_explicit(&helixHeap.oldMarkingActive,
                                          memory_order_acquire)) {
                    break;
                }
                MockSuspendedStacks *vtU =
                    (MockSuspendedStacks *)helixLoadRef(&vtUnparkRoot);
                uintptr_t soleRaw = atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&unparkStack->words[3],
                    memory_order_acquire);
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&unparkStack->words[3], 0U,
                    memory_order_release);
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&vtU->capturedStackBuf, 0U,
                    memory_order_release);
                atomic_store_explicit(&vtUnparkRoot, 0U, memory_order_release);
                helixStoreRef((HelixAtomicRef_t *)&postTamsHolder->next,
                              (Object *)soleRaw);
                helixStoreRef(&postTamsEscapeRoot, postTamsHolder);
                HelixMutatorThread_RetireBuffers(currentMutatorThread);
                // Re-check `oldMarkingActive` AFTER the zero-barrier unpark
                // and post-TAMS publication to prove Phase 1 was still active
                // throughout (non-vacuous mid-Phase 1 witness).
                if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                         memory_order_acquire)) {
                    unparkedMidPhase1 = true;
                } else {
                    needRearmAfterCycle = true;
                }
                break;
            }
            scalanative_GC_yield();
            thread_yield();
        }
        while (!atomic_load_explicit(&drvArgs.done, memory_order_acquire)) {
            scalanative_GC_yield();
            thread_yield();
        }
        assert(pthread_join(drvThread, NULL) == 0);
        assert(drvArgs.result);
        if (needRearmAfterCycle) {
            // Phase 1 ended mid-unpark: now that the Old cycle is fully idle,
            // resolve `postTamsEscapeRoot->next` and re-arm `vtUnpark` cleanly
            // before the next attempt.
            TestNode *h = (TestNode *)helixLoadRef(&postTamsEscapeRoot);
            assert(h != NULL);
            TestNode *rearmSole =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&h->next);
            atomic_store_explicit((_Atomic(uintptr_t) *)&unparkStack->words[3],
                                  (uintptr_t)rearmSole, memory_order_release);
            MockSuspendedStacks *vtNew =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            assert(vtNew != NULL);
            vtNew->capturedStackBuf = (void *)unparkStack;
            scalanative_GC_trace_owned(vtNew, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            helixStoreRef(&vtUnparkRoot, vtNew);
            atomic_store_explicit(&postTamsEscapeRoot, 0U,
                                  memory_order_release);
            for (int c = 0; c < HELIX_PROMOTION_AGE + 2; c++) {
                HelixCollector_CollectYoung(&helixHeap, true);
            }
            scrubStackFrame();
        }
    }
    assert(unparkedMidPhase1);
#else
    assert(HelixCollector_CollectOld(&helixHeap, true));
    (void)unparkedMidPhase1;
#endif

    // Verify immediately after CollectOld (before any subsequent Young GC):
    //  (a) `deadCtrl` was NOT falsely kept alive (`liveBitmap == 0` if its Old
    //      region still exists, or its Old region was reclaimed).
    //  (b) `dormantStack` was O(1) zero-byte skipped in Final-Mark STW
    //      (`lastOldFinalMarkVtSkipped >= 1`) AND STILL had `markedIn` stamped
    //      to `scalanative_GC_completed_mark_cycle()`!
    //  (c) `soleOldTarget` survived Phase 1 + Old Evacuation intact despite
    //      `vtUnpark` being unparked mid-Phase 1 with zero SATB barrier!
    {
        uintptr_t deadAddr = deadCtrlMasked ^ (uintptr_t)0x5A5A5A5AULL;
        if (HelixHeap_ContainsAddr(&helixHeap, deadAddr)) {
            uint32_t dr = HelixHeap_RegionIndex(&helixHeap, deadAddr);
            HelixRegionState dst = (HelixRegionState)atomic_load_explicit(
                &helixHeap.regions[dr].state, memory_order_acquire);
            if (dst == HELIX_REGION_OLD) {
                assert(!HelixBitmap_Test(
                    &helixHeap.liveBitmap,
                    HelixHeap_GranuleIndex(&helixHeap, deadAddr)));
            }
        }
        deadAddr = 0U;
    }
    uint64_t completedCycle = scalanative_GC_completed_mark_cycle();
    assert(atomic_load(&dormantStack->markedIn) == completedCycle);
    uint64_t fmSkipped = atomic_load_explicit(
        &helixHeap.lastOldFinalMarkVtSkipped, memory_order_acquire);
    assert(fmSkipped >= 1ULL);
    verifyNode((TestNode *)dormantStack->words[5], 520200ULL);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    TestNode *holder = (TestNode *)helixLoadRef(&postTamsEscapeRoot);
    assert(holder != NULL);
    verifyNode(holder, 520555ULL);
    TestNode *escapedSole =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    assert(escapedSole != NULL);
    verifyNode(escapedSole, 520100ULL);
    // Run a second Young GC (after dropping stack pins & allocating an
    // unpinned Young dummy so csetCount > 0) to ensure the escaped target
    // stays valid across subsequent cycles.
    holder = NULL;
    escapedSole = NULL;
    test44_allocFreshUnpinnedYoungDummy(520556ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    holder = (TestNode *)helixLoadRef(&postTamsEscapeRoot);
    assert(holder != NULL);
    escapedSole = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    assert(escapedSole != NULL);
    verifyNode(escapedSole, 520100ULL);
#else
    verifyNode((TestNode *)unparkStack->words[3], 520100ULL);
#endif

    // 2. #5834 Signal-reentrant `HelixMutatorThread_Admit` verification:
    //    (a) Fast-path Admit transitions Unmanaged -> Managed with stackTop==0;
    //    (b) If a signal handler already committed `stackTop == 0` while
    //        `state == Unmanaged`, Admit falls back cleanly to LockWrite and
    //        leaves `state == Managed, stackTop == 0`.
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    assert(HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                memory_order_acquire) == 0);
    // Simulate a signal handler having cleared stackTop to 0 while state is
    // Unmanaged (e.g. interrupted admission): Admit must cleanly recover via
    // LockWrite without clobbering or deadlocking.
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    atomic_store_explicit(&currentMutatorThread->stackTop, 0,
                          memory_order_release);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                memory_order_acquire) == 0);

    // Clean up Test 52 roots & mock stacks.
    {
        MockSuspendedStacks *vtD =
            (MockSuspendedStacks *)helixLoadRef(&vtDormantRoot);
        if (vtD != NULL) {
            atomic_store_explicit((_Atomic(uintptr_t) *)&vtD->capturedStackBuf,
                                  0U, memory_order_release);
        }
        MockSuspendedStacks *vtU =
            (MockSuspendedStacks *)helixLoadRef(&vtUnparkRoot);
        if (vtU != NULL) {
            atomic_store_explicit((_Atomic(uintptr_t) *)&vtU->capturedStackBuf,
                                  0U, memory_order_release);
        }
    }
    atomic_store_explicit(&vtUnparkRoot, 0U, memory_order_release);
    atomic_store_explicit(&vtDormantRoot, 0U, memory_order_release);
    atomic_store_explicit(&fillerChainRoot, 0U, memory_order_release);
    atomic_store_explicit(&postTamsEscapeRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&vtUnparkRoot, &vtUnparkRoot + 1);
    scalanative_GC_remove_roots(&vtDormantRoot, &vtDormantRoot + 1);
    scalanative_GC_remove_roots(&fillerChainRoot, &fillerChainRoot + 1);
    scalanative_GC_remove_roots(&postTamsEscapeRoot, &postTamsEscapeRoot + 1);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    free(unparkStack);
    free(dormantStack);
    printf("  PASS (Init-Old-Mark VT unpark SATB survived, Final-Mark O(1) "
           "dormant VT skipped=%llu with markedIn=%llu, #5834 Admit ok)\n",
           (unsigned long long)fmSkipped, (unsigned long long)completedCycle);
}

// =============================================================================
// Test 53: 32-bit Compressed Object References End-to-End Verification
// =============================================================================
typedef struct TestMixedWideNode {
    ObjectHeader header;
    HelixRef_t compressedRef; // 32-bit compressed ref (or 64-bit in wide mode)
    uint32_t padOrTag;
    void *wideRef; // ALWAYS 64-bit wide (HELIX_REF_OFFSET_WIDE_BIT)
    uint64_t id;
} TestMixedWideNode;

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && (UINTPTR_MAX == UINT64_MAX)
typedef struct Test53OffheapWorkerArgs {
    void **ptrs;
    uint32_t *encs;
    size_t count;
    int tid;
} Test53OffheapWorkerArgs;

static void *test53OffheapWorker(void *raw) {
    Test53OffheapWorkerArgs *a = (Test53OffheapWorkerArgs *)raw;
    for (int round = 0; round < 3; round++) {
        for (size_t i = 0; i < a->count; i++) {
            size_t idx = (i + (size_t)a->tid * 7U) % a->count;
            uint32_t enc = scalanative_GC_helix_compress_offheap(a->ptrs[idx]);
            assert(enc >= HELIX_COMPRESSED_OFFHEAP_TAG);
            void *dec = scalanative_GC_helix_decompress_offheap(enc);
            assert(dec == a->ptrs[idx]);
            if (round == 0 && a->tid == 0) {
                a->encs[idx] = enc;
            }
        }
    }
    return NULL;
}
#endif

NOINLINE void test_compressed_references_end_to_end(void) {
    printf(
        "[Test 53] 32-bit Compressed Object References (heap/static/offheap, "
        "wide-bit, SIMD 4x mark, atomic_*_ref, 32-bit custom roots)...\n");

    // 1. Barrier state ABI & SIMD 4-lane compressed heap-tag filter.
    assert(sizeof(HelixBarrierState) <= 64U);
    assert(offsetof(HelixBarrierState, heapBase) == sizeof(uintptr_t));
#if UINTPTR_MAX == UINT64_MAX
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    // The low bits of the address, whatever it refers to.
    assert(scalanative_GC_helix_heap_decode_base == 0U);
    assert(scalanative_GC_helix_static_decode_base == 0U);
    assert(helixHeap.heapBase >= HELIX_COMPRESSED_HEAP_MIN_ADDR);
    assert(helixHeap.heapBase + helixHeap.heapMaxBytes <=
           (uintptr_t)HELIX_COMPRESSED_HEAP_END_ENC << HELIX_COMPRESSED_SHIFT);
    assert(helixHeap.staticSize != 0U);
    assert(helixHeap.staticBase + helixHeap.staticSize <=
           HELIX_COMPRESSED_HEAP_MIN_ADDR);
    assert(HelixCompressed_Encode(helixHeap.staticBase) ==
           (uint32_t)(helixHeap.staticBase >> HELIX_COMPRESSED_SHIFT));
#else
    assert(scalanative_GC_helix_heap_decode_base ==
           helixHeap.heapBase - ((uintptr_t)HELIX_COMPRESSED_HEAP_MIN_ENC
                                 << HELIX_COMPRESSED_SHIFT));
#endif
    {
        uint32_t testVals[4] = {0U, HELIX_COMPRESSED_HEAP_MIN_ENC,
                                HELIX_COMPRESSED_HEAP_END_ENC - 1U,
                                HELIX_COMPRESSED_HEAP_END_ENC};
        uint32_t mask = HelixSimd_InHeapMask4Compressed(testVals);
        assert(mask == 0x6U); // lanes 1 and 2 are in-heap; 0 (null) and 3 (past
                              // it) are not
        uint32_t guardBand[4] = {1U, 0x00006000U,
                                 HELIX_COMPRESSED_HEAP_MIN_ENC - 1U,
                                 HELIX_COMPRESSED_OFFHEAP_TAG};
        assert(HelixSimd_InHeapMask4Compressed(guardBand) == 0U);
        assert(!HelixCompressed_IsHeapEnc(0U));
        assert(!HelixCompressed_IsHeapEnc(1U));
        assert(!HelixCompressed_IsHeapEnc(HELIX_COMPRESSED_HEAP_MIN_ENC - 1U));
        assert(HelixCompressed_IsHeapEnc(HELIX_COMPRESSED_HEAP_MIN_ENC));
        uint32_t allOff[4] = {0U, HELIX_COMPRESSED_HEAP_END_ENC,
                              HELIX_COMPRESSED_OFFHEAP_TAG, 0xFFFFFFFFU};
        assert(HelixSimd_InHeapMask4Compressed(allOff) == 0U);
    }

#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    // Heap memory is found in reach of the references also where the lowest
    // part of the range is taken, as it is by the heap of this process.
    {
        const HelixBackingStore *os = HelixBackingStore_DefaultOS();
        const size_t bytes = (size_t)96U << 20U;
        const size_t align = (size_t)1U << 25U;
        void *handles[3];
        size_t sizes[3];
        uintptr_t starts[3];
        for (int i = 0; i < 3; i++) {
            void *mem = os->reserve(os->ctx, bytes, align, HELIX_BACKING_HEAP,
                                    false, "test", &handles[i], &sizes[i]);
            assert(mem != NULL);
            starts[i] = (uintptr_t)mem;
            assert((starts[i] & (align - 1U)) == 0U);
            assert(starts[i] >= HELIX_COMPRESSED_HEAP_MIN_ADDR);
            assert(starts[i] + bytes <= (uintptr_t)HELIX_COMPRESSED_HEAP_END_ENC
                                            << HELIX_COMPRESSED_SHIFT);
            assert(starts[i] >= helixHeap.heapBase + helixHeap.heapMaxBytes ||
                   starts[i] + bytes <= helixHeap.heapBase);
            for (int j = 0; j < i; j++) {
                assert(starts[i] >= starts[j] + bytes ||
                       starts[i] + bytes <= starts[j]);
            }
            *(volatile char *)mem = 1;
            ((volatile char *)mem)[bytes - 1U] = 1;
        }
        // More than the references reach is refused, not placed elsewhere.
        void *handle = NULL;
        size_t size = 0U;
        assert(os->reserve(os->ctx, (size_t)1U << 37U, align,
                           HELIX_BACKING_HEAP, false, "test", &handle,
                           &size) == NULL);
        // A size that is chosen for the user is lowered to what is free.
        const size_t reach = (size_t)HELIX_COMPRESSED_MAX_HEAP_BYTES;
        assert(HelixBackingStore_FitHeap(os, bytes, align) == bytes);
        const size_t fit = HelixBackingStore_FitHeap(os, reach, align);
        assert(fit < reach && fit > reach / 2U);
        void *big = os->reserve(os->ctx, fit, align, HELIX_BACKING_HEAP, false,
                                "test", &handle, &size);
        assert(big != NULL);
        os->unmap(os->ctx, big, fit, handle, size);
        for (int i = 0; i < 3; i++) {
            os->unmap(os->ctx, (void *)starts[i], bytes, handles[i], sizes[i]);
        }
    }
#endif

    // 2. Encode/decode exact round-trip for NULL, heap, static (when present),
    //    and concurrent multi-threaded off-heap 2-level radix fallback table.
    assert(HelixCompressed_Encode(0U) == 0U);
    assert(HelixCompressed_Decode(0U) == 0U);

    TestNode *heapProbe = allocNode(530001ULL);
    uint32_t heapEnc = HelixCompressed_Encode((uintptr_t)heapProbe);
    assert(HelixCompressed_IsHeapEnc(heapEnc));
    assert(HelixCompressed_DecodeHeap(heapEnc) == (uintptr_t)heapProbe);
    assert(HelixCompressed_Decode(heapEnc) == (uintptr_t)heapProbe);

    if (helixHeap.staticSize >= HELIX_ALLOC_ALIGNMENT) {
        uintptr_t staticAddr = helixHeap.staticBase;
        uint32_t staticEnc = HelixCompressed_Encode(staticAddr);
        assert(helixTestIsStaticEnc(staticEnc));
        assert(HelixCompressed_Decode(staticEnc) == staticAddr);
    }
#else
    assert(sizeof(HelixRef_t) == 4U);
#endif

#if UINTPTR_MAX == UINT64_MAX
    // runtimeClassPool must sit inside the compressed static span so runtime-
    // allocated array classes encode/decode as static refs (not heap, not
    // off-heap radix table).
    {
        void *poolPtr = scalanative_runtime_class_pool();
        assert(poolPtr != NULL);
        uintptr_t poolStart = (uintptr_t)poolPtr;
        uintptr_t poolEnd = poolStart + scalanative_runtime_class_pool_size();
        assert(poolStart >= helixHeap.staticBase);
        assert(poolEnd <= helixHeap.staticBase + helixHeap.staticSize);

        uint32_t offheapCountBefore =
            atomic_load_explicit(&helixHeap.offheapRefCount,
                                 memory_order_acquire);
        uintptr_t probes[2] = {poolStart, poolEnd - HELIX_ALLOC_ALIGNMENT};
        for (int p = 0; p < 2; p++) {
            uint32_t enc = HelixCompressed_Encode(probes[p]);
            assert(!HelixCompressed_IsHeapEnc(enc));
            assert(helixTestIsStaticEnc(enc));
            assert(HelixCompressed_Decode(enc) == probes[p]);
        }
        assert(atomic_load_explicit(&helixHeap.offheapRefCount,
                                    memory_order_acquire) ==
               offheapCountBefore);
    }
#endif

    // Concurrent off-heap interning + deduplication + lock-free decode.
    const size_t nOffheap = 64;
    void *offheapPtrs[64];
    for (size_t i = 0; i < nOffheap; i++) {
        offheapPtrs[i] = malloc(32);
        assert(offheapPtrs[i] != NULL);
    }
#if UINTPTR_MAX == UINT64_MAX
    uint32_t offheapEncs[64];
    for (size_t i = 0; i < nOffheap; i++) {
        offheapEncs[i] = 0U;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        pthread_t th[4];
        Test53OffheapWorkerArgs args[4];
        for (int t = 0; t < 4; t++) {
            args[t].ptrs = offheapPtrs;
            args[t].encs = offheapEncs;
            args[t].count = nOffheap;
            args[t].tid = t;
            assert(pthread_create(&th[t], NULL, test53OffheapWorker,
                                  &args[t]) == 0);
        }
        for (int t = 0; t < 4; t++) {
            pthread_join(th[t], NULL);
        }
    }
#else
    for (size_t i = 0; i < nOffheap; i++) {
        offheapEncs[i] = scalanative_GC_helix_compress_offheap(offheapPtrs[i]);
    }
#endif
    for (size_t i = 0; i < nOffheap; i++) {
        uint32_t again = scalanative_GC_helix_compress_offheap(offheapPtrs[i]);
        assert(again == offheapEncs[i]);
        assert(HelixCompressed_Decode(again) == (uintptr_t)offheapPtrs[i]);
    }
#endif

    // 3. Mixed object carrying BOTH a compressed 32-bit ref field AND a wide
    //    64-bit ref field marked with HELIX_REF_OFFSET_WIDE_BIT (models
    //    java.lang.String.value alongside compressed heap classes).
    static int32_t mixedOffsets[4];
    mixedOffsets[0] = (int32_t)offsetof(TestMixedWideNode, compressedRef);
    mixedOffsets[1] = (int32_t)offsetof(TestMixedWideNode, wideRef) |
                      HELIX_REF_OFFSET_WIDE_BIT;
    mixedOffsets[2] = LAST_FIELD_OFFSET;
    mixedOffsets[3] = LAST_FIELD_OFFSET;
#ifdef USES_COMPACT_CLASS_REF
    Rtti *mixedRtti = (Rtti *)(__scalanative_class_base + 5120);
#else
    static Rtti rMixed;
    Rtti *mixedRtti = &rMixed;
#endif
    memset(mixedRtti, 0, sizeof(Rtti));
    mixedRtti->size = (int32_t)sizeof(TestMixedWideNode);
    mixedRtti->refFieldOffsets = mixedOffsets;

    static _Atomic(uintptr_t) t53MixedRoot = 0;
    static _Atomic(uintptr_t) t53ArrRoot = 0;
    scalanative_GC_add_roots(&t53MixedRoot, &t53MixedRoot + 1);
    scalanative_GC_add_roots(&t53ArrRoot, &t53ArrRoot + 1);

    {
        TestMixedWideNode *m = (TestMixedWideNode *)scalanative_GC_alloc_small(
            mixedRtti, sizeof(TestMixedWideNode));
        TestNode *cChild = allocNode(530101ULL);
        TestNode *wChild = allocNode(530102ULL);
        m->id = 530100ULL;
        helixRawStoreField(&m->compressedRef, cChild);
        atomic_store_explicit((_Atomic(uintptr_t) *)&m->wideRef,
                              (uintptr_t)wChild, memory_order_release);
        helixStoreRef(&t53MixedRoot, m);

        // 4. Compressed 4-byte ObjectArray (512 elements: heap nodes, NULLs,
        //    and off-heap pointers) across Young -> Old -> Full GC!
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 512, sizeof(HelixRef_t));
        assert(arr->stride == (int32_t)sizeof(HelixRef_t));
        HelixAtomicRef_t *aSlots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0; i < 512; i++) {
            if ((i & 3U) == 0U) {
                helixStoreRef(&aSlots[i], allocNode(531000ULL + i));
            } else if ((i & 3U) == 1U) {
                helixStoreRef(&aSlots[i], NULL);
            } else if ((i & 3U) == 2U) {
                helixStoreRef(&aSlots[i], offheapPtrs[i % nOffheap]);
            } else {
                helixStoreRef(&aSlots[i], allocNode(532000ULL + i));
            }
        }
        helixStoreRef(&t53ArrRoot, arr);
    }
    scrubStackFrame();

    // Run Young -> Old -> Full STW GC and verify EVERY ref survived intact!
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    {
        TestMixedWideNode *m = (TestMixedWideNode *)helixLoadRef(&t53MixedRoot);
        assert(m != NULL && m->id == 530100ULL);
        TestNode *cChild = (TestNode *)helixLoadRef(&m->compressedRef);
        TestNode *wChild =
            (TestNode *)helixLoadRef((_Atomic(uintptr_t) *)&m->wideRef);
        verifyNode(cChild, 530101ULL);
        verifyNode(wChild, 530102ULL);

        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&t53ArrRoot);
        HelixAtomicRef_t *aSlots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0; i < 512; i++) {
            void *elem = helixLoadRef(&aSlots[i]);
            if ((i & 3U) == 0U) {
                verifyNode((TestNode *)elem, 531000ULL + i);
            } else if ((i & 3U) == 1U) {
                assert(elem == NULL);
            } else if ((i & 3U) == 2U) {
                assert(elem == offheapPtrs[i % nOffheap]);
            } else {
                verifyNode((TestNode *)elem, 532000ULL + i);
            }
        }

        // 5. Managed-reference atomic entrypoints
        //    (`load/store/exchange/cas_ref`) under idle AND live CSet
        //    evacuation (verifying stale From-Space CAS self-heal and wide
        //    `*expectedPtr` witness write-back on failed CAS).
        TestNode *v1 = allocNode(533001ULL);
        TestNode *v2 = allocNode(533002ULL);
        scalanative_GC_helix_atomic_store_ref(&aSlots[1], v1,
                                              (int)memory_order_release);
        assert(scalanative_GC_helix_atomic_load_ref(
                   &aSlots[1], (int)memory_order_acquire) == v1);
        void *prev = scalanative_GC_helix_atomic_exchange_ref(
            &aSlots[1], v2, (int)memory_order_acq_rel);
        assert(prev == v1);
        void *wrongExp = (void *)v1;
        bool failCas = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[1], &wrongExp, (void *)v1, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(!failCas && wrongExp == (void *)v2);
        bool okCas = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[1], &wrongExp, (void *)v1, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(okCas && scalanative_GC_helix_atomic_load_ref(
                            &aSlots[1], (int)memory_order_acquire) == v1);

        // 5b. Live CSet evacuation window for `atomic_load_ref` &
        //     `atomic_cas_ref`: stale From-Space compressed ref in `aSlots[2]`
        //     and `aSlots[3]` must forward, self-heal, write back the wide
        //     To-Space witness on mismatch, and succeed without spurious fail
        //     when `expected` matches the forwarded To-Space address.
        quiesceBgGcBegin();
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *vStale = allocNode(533003ULL);
        uintptr_t origStaleHeader = atomic_load_explicit(
            (_Atomic(uintptr_t) *)&vStale->header, memory_order_relaxed);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *vDesired = allocNode(533004ULL);
        uint32_t staleR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)vStale);
        uint32_t desR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)vDesired);
        uint32_t arrR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr);
        assert(staleR != desR && staleR != arrR);
        helixRawStoreField(&aSlots[2], vStale);
        helixRawStoreField(&aSlots[3], vStale);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[staleR],
                              HELIX_CSET_YOUNG, memory_order_release);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

        TestNode *vMoved = (TestNode *)scalanative_GC_helix_atomic_load_ref(
            &aSlots[2], (int)memory_order_acquire);
        assert(vMoved != NULL && vMoved != vStale);
        verifyNode(vMoved, 533003ULL);
        assert((TestNode *)helixRawLoadField(&aSlots[2]) == vMoved);

        // Failed CAS against stale slot `aSlots[3]` with wrong expected (`v1`)
        // must write back the WIDE To-Space `vMoved` pointer into `casExp` and
        // self-heal `aSlots[3]`.
        void *casExp = (void *)v1;
        bool staleFail = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[3], &casExp, (void *)vDesired, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(!staleFail && casExp == (void *)vMoved);
        assert((TestNode *)helixRawLoadField(&aSlots[3]) == vMoved);

        // Re-plant stale `vStale` in `aSlots[3]` and CAS with `casExp =
        // vMoved`: must forward stale witness, self-heal, retry, and succeed!
        helixRawStoreField(&aSlots[3], vStale);
        bool staleOk = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[3], &casExp, (void *)vDesired, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(staleOk &&
               (TestNode *)helixRawLoadField(&aSlots[3]) == vDesired);
        verifyNode((TestNode *)helixRawLoadField(&aSlots[3]), 533004ULL);

        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active, 0,
            memory_order_release);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[staleR],
                              HELIX_CSET_NONE, memory_order_release);
        // Scrub forwarding header on `vStale` so subsequent Full GC sees a
        // clean region.
        helixRawStoreField(&aSlots[2], NULL);
        helixRawStoreField(&aSlots[3], NULL);
#ifdef USES_SEPARATE_LOCKWORD
        __atomic_store_n(&vStale->header.lockWord, 0U, __ATOMIC_RELAXED);
#endif
        atomic_store_explicit((_Atomic(uintptr_t) *)&vStale->header,
                              origStaleHeader, memory_order_release);
        quiesceBgGcEnd();
    }

    // 6. Custom GC roots (`GC.addRoots`) containing 32-bit compressed heap
    //    references AND mixed wide/compressed pairs (including a compressed ref
    //    adjacent to a scalar equal to `heapBase >> 32` so the 64-bit word scan
    //    and 32-bit half-word scan must BOTH run — regression for custom-root
    //    aliasing).
    {
        uint64_t *customWords = (uint64_t *)calloc(8, sizeof(uint64_t));
        assert(customWords != NULL);
        HelixRef_t *customBuf = (HelixRef_t *)customWords;
        scalanative_GC_add_roots(customWords, customWords + 8);
        {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
            TestNode *nA = allocNode(534001ULL);
            TestNode *nB = allocNode(534002ULL);
            TestNode *nC = allocNode(534003ULL);
            TestNode *nW = allocNode(534004ULL);
            helixRawStoreField(&customBuf[0], nA);
            helixRawStoreField(&customBuf[1], nB);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
            // Pair compressed `nC` in low32 with `heapBase >> 32` in high32
            // of the same 64-bit word, plus a true wide 64-bit pointer `nW` in
            // `customWords[2]`.
            uint32_t encC = HelixCompressed_Encode((uintptr_t)nC);
            uint32_t hiBase = (uint32_t)(helixHeap.heapBase >> 32);
            customWords[1] = ((uint64_t)hiBase << 32) | (uint64_t)encC;
            customWords[2] = (uint64_t)(uintptr_t)nW;
#else
            helixRawStoreField(&customBuf[2], nC);
            helixRawStoreField(&customBuf[3], nW);
#endif
        }
        scrubStackFrame();
        // Young GC + Old GC must scan BOTH 64-bit wide words and 32-bit
        // compressed halves inside customWords and keep nA/nB/nC/nW alive!
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        verifyNode((TestNode *)helixRawLoadField(&customBuf[0]), 534001ULL);
        verifyNode((TestNode *)helixRawLoadField(&customBuf[1]), 534002ULL);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
        verifyNode((TestNode *)HelixCompressed_Decode(
                       (uint32_t)(customWords[1] & 0xFFFFFFFFULL)),
                   534003ULL);
        verifyNode((TestNode *)(uintptr_t)customWords[2], 534004ULL);
#else
        verifyNode((TestNode *)helixRawLoadField(&customBuf[2]), 534003ULL);
        verifyNode((TestNode *)helixRawLoadField(&customBuf[3]), 534004ULL);
#endif
        scalanative_GC_remove_roots(customWords, customWords + 8);
        free(customWords);
    }

#if !defined(_WIN32) && (UINTPTR_MAX == UINT64_MAX)
    // 7. Post-fork off-heap table recovery: AfterForkChild drops parent hash
    //    pointers async-signal-safely; child retains lock-free decode of
    //    pre-fork encodings and lazily rebuilds dedup hash table on first
    //    post-fork `compress_offheap`.
    {
        quiesceBgGcBegin();
        quiesceBgGcEnd();
        fflush(stdout);
        pid_t pid = fork();
        assert(pid >= 0);
        if (pid == 0) {
            HelixCompressedRefs_AfterForkChild(&helixHeap);
            assert(helixHeap.offheapHashKeys == NULL);
            assert(helixHeap.offheapHashVals == NULL);
            assert(helixHeap.offheapHashCap == 0U);
            // Pre-fork encodings decode cleanly BEFORE lazy hash rebuild.
            for (size_t i = 0; i < 4; i++) {
                assert(scalanative_GC_helix_decompress_offheap(
                           offheapEncs[i]) == offheapPtrs[i]);
            }
            // First post-fork compress triggers lazy radix->hash rebuild and
            // preserves deduplication for existing pointers.
            for (size_t i = 0; i < 4; i++) {
                uint32_t reEnc =
                    scalanative_GC_helix_compress_offheap(offheapPtrs[i]);
                assert(reEnc == offheapEncs[i]);
            }
            assert(helixHeap.offheapHashCap > 0U);
            // Interning a brand-new post-fork pointer allocates a fresh slot.
            void *childPtr = malloc(32);
            assert(childPtr != NULL);
            uint32_t childEnc = scalanative_GC_helix_compress_offheap(childPtr);
            assert(childEnc >= HELIX_COMPRESSED_OFFHEAP_TAG);
            assert(childEnc != offheapEncs[0]);
            assert(scalanative_GC_helix_decompress_offheap(childEnc) ==
                   childPtr);
            assert(scalanative_GC_helix_compress_offheap(childPtr) == childEnc);
            free(childPtr);
            _exit(0);
        }
        int status = 0;
        assert(waitpid(pid, &status, 0) == pid);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    }
#endif

    atomic_store_explicit(&t53MixedRoot, 0U, memory_order_release);
    atomic_store_explicit(&t53ArrRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t53MixedRoot, &t53MixedRoot + 1);
    scalanative_GC_remove_roots(&t53ArrRoot, &t53ArrRoot + 1);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    for (size_t i = 0; i < nOffheap; i++) {
        free(offheapPtrs[i]);
    }
    printf("  PASS (HelixRef_t=%zuB, heap/static/offheap encode/decode, "
           "WIDE_BIT mixed obj, SIMD 4x mark, atomic_*_ref, 32-bit custom "
           "roots)\n",
           sizeof(HelixRef_t));
}

// =============================================================================
// Test 54: Wave 1 — Chez OLD_LEAF, PIN_BITMAP_DIRTY, NUMA ForkJoin P2C,
// Chase-Lev Chunk Deque, Huge Object[] Strip-Mining & Cold-Tail oldLvbBuf
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test54FjArgs {
    HelixFjPool *pool;
    int workerId;
    atomic_int *ready;
    atomic_bool *go;
    _Atomic(uint32_t) *unitCounts;
    uint32_t totalUnits;
    uint32_t claimedByMe;
} Test54FjArgs;

static void *test54FjWorker(void *raw) {
    Test54FjArgs *a = (Test54FjArgs *)raw;
    uint8_t dom = HelixFj_RegisterWorkerDomain(a->pool, a->workerId);
    atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
    while (!atomic_load_explicit(a->go, memory_order_acquire)) {
        Helix_CpuPause();
    }
    uint32_t mine = 0U;
    for (;;) {
        uint32_t u = 0U;
        if (HelixFj_ClaimOwn(a->pool, a->workerId, &u)) {
            assert(u < a->totalUnits);
            atomic_fetch_add_explicit(&a->unitCounts[u], 1U,
                                      memory_order_relaxed);
            mine++;
            // Slight pause on slot 0 so sibling thieves deterministically
            // bisect its range in parallel.
            if (a->workerId == HELIX_WORKER_ID_COORDINATOR && (mine & 3U) == 0U)
                Helix_CpuPause();
            continue;
        }
        if (HelixFj_TryStealHalfNuma(a->pool, a->workerId, dom)) {
            continue;
        }
        break;
    }
    HelixFj_Clear(a->pool, a->workerId);
    a->claimedByMe = mine;
    return NULL;
}

typedef struct Test54ClArgs {
    HelixChunkDequePool *pool;
    HelixWorkQueue *shared;
    int workerId;
    uint32_t baseTag;
    uint32_t pushCount;
    atomic_int *ready;
    atomic_bool *go;
    atomic_int *working;
    _Atomic(uint32_t) *seen;
    uint32_t totalItems;
    uint32_t poppedByMe;
} Test54ClArgs;

static void *test54ClWorker(void *raw) {
    Test54ClArgs *a = (Test54ClArgs *)raw;
    HelixLocalStack st;
    HelixLocalStack_Init(&st, a->shared);
    HelixLocalStack_AttachDeque(&st, a->pool, a->workerId);
    atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
    while (!atomic_load_explicit(a->go, memory_order_acquire)) {
        Helix_CpuPause();
    }
    // Seed this worker's Chase-Lev deque with chunks (exercising Push overflow
    // and ShareHalf) while concurrently popping & stealing from siblings.
    uint32_t pushed = 0U;
    uint32_t popped = 0U;
    while (pushed < a->pushCount) {
        uintptr_t tag = (uintptr_t)(a->baseTag + pushed + 1U);
        HelixLocalStack_Push(&st, (void *)tag);
        pushed++;
        if ((pushed & 15U) == 0U) {
            HelixLocalStack_ShareHalf(&st);
            void *it = HelixLocalStack_Pop(&st);
            if (it != NULL) {
                uint32_t idx = (uint32_t)((uintptr_t)it - 1U);
                assert(idx < a->totalItems);
                atomic_fetch_add_explicit(&a->seen[idx], 1U,
                                          memory_order_relaxed);
                popped++;
            }
        }
    }
    for (;;) {
        void *it = HelixLocalStack_Pop(&st);
        if (it != NULL) {
            uint32_t idx = (uint32_t)((uintptr_t)it - 1U);
            assert(idx < a->totalItems);
            atomic_fetch_add_explicit(&a->seen[idx], 1U, memory_order_relaxed);
            popped++;
            continue;
        }
        HelixLocalStack_Flush(&st);
        if (HelixWorkQueue_ChunkCount(a->shared) > 0U ||
            HelixChunkDequePool_HasWork(a->pool)) {
            continue;
        }
        atomic_fetch_sub_explicit(a->working, 1, memory_order_acq_rel);
        bool resumed = false;
        for (;;) {
            if (HelixWorkQueue_ChunkCount(a->shared) > 0U ||
                HelixChunkDequePool_HasWork(a->pool)) {
                atomic_fetch_add_explicit(a->working, 1, memory_order_acq_rel);
                resumed = true;
                break;
            }
            if (atomic_load_explicit(a->working, memory_order_acquire) == 0) {
                if (HelixWorkQueue_ChunkCount(a->shared) == 0U &&
                    !HelixChunkDequePool_HasWork(a->pool)) {
                    break;
                }
                atomic_fetch_add_explicit(a->working, 1, memory_order_acq_rel);
                resumed = true;
                break;
            }
            Helix_CpuPause();
        }
        if (!resumed) {
            break;
        }
    }
    HelixLocalStack_Flush(&st);
    a->poppedByMe = popped;
    return NULL;
}
#endif

static NOINLINE void
test54_allocHolderArrays(_Atomic(uintptr_t) *leafHolderRoot,
                         _Atomic(uintptr_t) *nodeHolderRoot, size_t count) {
    ArrayHeader *leafArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    ArrayHeader *nodeArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    assert(leafArr != NULL && nodeArr != NULL);
    helixStoreRef(leafHolderRoot, leafArr);
    helixStoreRef(nodeHolderRoot, nodeArr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
test54_allocMixedLeafAndNodes(_Atomic(uintptr_t) *leafHolderRoot,
                              _Atomic(uintptr_t) *nodeHolderRoot,
                              size_t count) {
    for (size_t i = 0; i < count; i++) {
        ArrayHeader *ba = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 512U, sizeof(uint8_t));
        assert(ba != NULL);
        uint8_t *bytes = (uint8_t *)(ba + 1);
        bytes[0] = (uint8_t)(i & 0xFFU);
        bytes[511] = (uint8_t)((i * 7U) & 0xFFU);
        ArrayHeader *lh = (ArrayHeader *)helixLoadRef(leafHolderRoot);
        HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(lh + 1);
        helixStoreRef(&lSlots[i], ba);

        TestNode *nd = allocNode(540000ULL + i);
        ArrayHeader *nh = (ArrayHeader *)helixLoadRef(nodeHolderRoot);
        HelixAtomicRef_t *nSlots = (HelixAtomicRef_t *)(nh + 1);
        helixStoreRef(&nSlots[i], nd);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test54_allocHugeSliceArray(_Atomic(uintptr_t) *hugeRoot,
                                                size_t len, size_t stride) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, len, sizeof(HelixRef_t));
    assert(arr != NULL);
    helixStoreRef(hugeRoot, arr);
    for (size_t i = 0; i < len; i += stride) {
        TestNode *nd = allocNode(545000ULL + i);
        ArrayHeader *cur = (ArrayHeader *)helixLoadRef(hugeRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(cur + 1);
        helixStoreRef(&slots[i], nd);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void
test_wave1_old_leaf_pin_dirty_forkjoin_chase_lev_and_array_slices(void) {
    printf("[Test 54] Wave 1: OLD_LEAF, PIN_BITMAP_DIRTY, NUMA ForkJoin P2C, "
           "Chase-Lev Deque, Array Slices & oldLvbBuf...\n");

    // 1. Hot TLS cache-line invariant & cold-tail oldLvbBuf[32] batch flush.
    assert(sizeof(HelixRegion) == 64U);
    assert(offsetof(MutatorThread, allocatedBytes) < 64U);
    assert(offsetof(MutatorThread, oldLvbBuf) >= 64U);
    {
        MutatorThread *self = currentMutatorThread;
        assert(self != NULL && self->oldLvbBuf.count == 0U);
        self->oldLvbBuf.items[self->oldLvbBuf.count++] =
            (void *)(uintptr_t)0x1110U;
        self->oldLvbBuf.items[self->oldLvbBuf.count++] =
            (void *)(uintptr_t)0x2220U;
        HelixBarrier_FlushMutatorOldLvb(&helixHeap, self);
        assert(self->oldLvbBuf.count == 0U);
        assert(HelixWorkQueue_ChunkCount(&helixHeap.oldLvbCopyQueue) >= 1U);
        HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    }

    // 2. Chez OLD_LEAF segregation, scannableRegionBitmap exclusion,
    //    PIN_BITMAP_DIRTY tracking, and HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    static _Atomic(uintptr_t) leafHolder = 0;
    static _Atomic(uintptr_t) nodeHolder = 0;
    static _Atomic(uintptr_t) hugeArrRoot = 0;
    scalanative_GC_add_roots(&leafHolder, &leafHolder + 1);
    scalanative_GC_add_roots(&nodeHolder, &nodeHolder + 1);
    scalanative_GC_add_roots(&hugeArrRoot, &hugeArrRoot + 1);

    const size_t mixCount = 2048U;
    // Allocate and promote the two holder arrays into Old first so custom
    // roots never pin the Young regions holding the mixed leaf/node payload.
    test54_allocHolderArrays(&leafHolder, &nodeHolder, mixCount);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    test54_allocMixedLeafAndNodes(&leafHolder, &nodeHolder, mixCount);
    quiesceBgGcEnd();
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Verify promoted byte[] leaves from evacuated Young regions segregate into
    // OLD_LEAF regions (`LEAF == 1`, `scannableRegionBitmap == 0`), while ALL
    // promoted TestNodes reside in scannable non-leaf OLD regions (`LEAF == 0`,
    // `scannableRegionBitmap == 1`) — even if 1 Young region was stack-pinned
    // and tenured in-place.
    uint32_t leafRegionsSeen = 0U;
    uint32_t nonLeafOldRegionsSeen = 0U;
    {
        ArrayHeader *lh = (ArrayHeader *)helixLoadRef(&leafHolder);
        HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(lh + 1);
        for (size_t i = 0; i < mixCount; i++) {
            Object *ba = helixLoadRef(&lSlots[i]);
            assert(ba != NULL);
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ba);
            HelixRegion *r = &helixHeap.regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_acquire);
            assert(st == HELIX_REGION_OLD);
            if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
                leafRegionsSeen++;
                uint64_t bmWord = atomic_load_explicit(
                    &helixHeap.scannableRegionBitmap[rIdx >> 6],
                    memory_order_acquire);
                assert((bmWord & (1ULL << (rIdx & 63U))) == 0ULL);
            }
        }
        ArrayHeader *nh = (ArrayHeader *)helixLoadRef(&nodeHolder);
        HelixAtomicRef_t *nSlots = (HelixAtomicRef_t *)(nh + 1);
        for (size_t i = 0; i < mixCount; i++) {
            TestNode *nd = (TestNode *)helixLoadRef(&nSlots[i]);
            verifyNode(nd, 540000ULL + i);
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nd);
            HelixRegion *r = &helixHeap.regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_acquire);
            assert(st == HELIX_REGION_OLD);
            assert(!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF));
            uint64_t bmWord = atomic_load_explicit(
                &helixHeap.scannableRegionBitmap[rIdx >> 6],
                memory_order_acquire);
            assert((bmWord & (1ULL << (rIdx & 63U))) != 0ULL);
            nonLeafOldRegionsSeen++;
        }
    }
    assert(leafRegionsSeen >= mixCount / 2U);
    assert(nonLeafOldRegionsSeen == mixCount);

    // Verify PIN_BITMAP_DIRTY flag is set on scalanative_GC_helix_pin and
    // stays 0 on unpinned regions.
    {
        ArrayHeader *nh = (ArrayHeader *)helixLoadRef(&nodeHolder);
        HelixAtomicRef_t *nSlots = (HelixAtomicRef_t *)(nh + 1);
        TestNode *pinTarget = (TestNode *)helixLoadRef(&nSlots[0]);
        uint32_t pinR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinTarget);
        scalanative_GC_helix_pin(pinTarget);
        assert(HelixRegion_HasFlag(&helixHeap.regions[pinR],
                                   HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    }

    // 3. Huge Object[] (> HELIX_ARRAY_SLICE_THRESHOLD = 4096) exercises BOTH
    //    `youngEvacArraySliceQueue` (during Young GC) and
    //    `oldMarkArraySliceQueue` (during Old GC after promotion).
    const size_t hugeLen = 12288U;
    const size_t hugeStride = 128U;
    test54_allocHugeSliceArray(&hugeArrRoot, hugeLen, hugeStride);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));

    // Verify all byte[] leaves, TestNodes, and huge Object[] entries survived
    // Old GC + HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES intact and LEAF_HIT cleared.
    {
        ArrayHeader *lh = (ArrayHeader *)helixLoadRef(&leafHolder);
        HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(lh + 1);
        for (size_t i = 0; i < mixCount; i++) {
            ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&lSlots[i]);
            assert(ba != NULL && ba->length == 512);
            const uint8_t *bytes = (const uint8_t *)(ba + 1);
            assert(bytes[0] == (uint8_t)(i & 0xFFU));
            assert(bytes[511] == (uint8_t)((i * 7U) & 0xFFU));
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ba);
            assert(!HelixRegion_HasFlag(&helixHeap.regions[rIdx],
                                        HELIX_REGION_FLAG_LEAF_HIT));
        }
        ArrayHeader *curHuge = (ArrayHeader *)helixLoadRef(&hugeArrRoot);
        assert(curHuge != NULL && curHuge->length == (int32_t)hugeLen);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(curHuge + 1);
        for (size_t i = 0; i < hugeLen; i += hugeStride) {
            TestNode *nd = (TestNode *)helixLoadRef(&hSlots[i]);
            verifyNode(nd, 545000ULL + i);
        }
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 4. Multi-threaded NUMA ForkJoin P2C exact-once partitioning stress.
    uint32_t fjWorkersWithWork = 0U;
    {
        const uint32_t totalUnits = 4096U;
        HelixFjPool pool;
        HelixFjPool_Init(&pool);
        HelixFj_Publish(&pool, HELIX_WORKER_ID_COORDINATOR, 0U, totalUnits);
        _Atomic(uint32_t) *counts =
            (_Atomic(uint32_t) *)calloc(totalUnits, sizeof(_Atomic(uint32_t)));
        assert(counts != NULL);
        atomic_int ready = 0;
        atomic_bool go = false;
        Test54FjArgs args[4];
        pthread_t ths[3];
        int wids[4] = {HELIX_WORKER_ID_COORDINATOR, 0, 1, 2};
        for (int i = 0; i < 4; i++) {
            args[i].pool = &pool;
            args[i].workerId = wids[i];
            args[i].ready = &ready;
            args[i].go = &go;
            args[i].unitCounts = counts;
            args[i].totalUnits = totalUnits;
            args[i].claimedByMe = 0U;
        }
        for (int i = 1; i < 4; i++) {
            assert(pthread_create(&ths[i - 1], NULL, test54FjWorker,
                                  &args[i]) == 0);
        }
        while (atomic_load_explicit(&ready, memory_order_acquire) < 3) {
            thread_yield();
        }
        atomic_store_explicit(&go, true, memory_order_release);
        test54FjWorker(&args[0]);
        for (int i = 1; i < 4; i++) {
            assert(pthread_join(ths[i - 1], NULL) == 0);
        }
        uint32_t sumClaimed = 0U;
        for (int i = 0; i < 4; i++) {
            sumClaimed += args[i].claimedByMe;
            if (args[i].claimedByMe > 0U)
                fjWorkersWithWork++;
        }
        assert(sumClaimed == totalUnits);
        for (uint32_t u = 0; u < totalUnits; u++) {
            assert(atomic_load_explicit(&counts[u], memory_order_relaxed) ==
                   1U);
        }
        assert(atomic_load_explicit(&pool.activeMask, memory_order_acquire) ==
               0ULL);
        free(counts);
    }

    // 5. Multi-threaded NUMA-aware Chase-Lev chunk deque exact-once stress.
    uint32_t clTotalPopped = 0U;
    {
        const uint32_t perWorker = 1000U;
        const uint32_t totalItems = 4U * perWorker;
        HelixChunkDequePool *clPool = HelixChunkDequePool_Create();
        HelixWorkQueue shared;
        HelixWorkQueue_Init(&shared);
        _Atomic(uint32_t) *seen =
            (_Atomic(uint32_t) *)calloc(totalItems, sizeof(_Atomic(uint32_t)));
        assert(seen != NULL);
        atomic_int ready = 0;
        atomic_bool go = false;
        atomic_int working = 4;
        Test54ClArgs args[4];
        pthread_t ths[3];
        int wids[4] = {HELIX_WORKER_ID_COORDINATOR, 0, 1, 2};
        for (int i = 0; i < 4; i++) {
            args[i].pool = clPool;
            args[i].shared = &shared;
            args[i].workerId = wids[i];
            args[i].baseTag = (uint32_t)i * perWorker;
            args[i].pushCount = perWorker;
            args[i].ready = &ready;
            args[i].go = &go;
            args[i].working = &working;
            args[i].seen = seen;
            args[i].totalItems = totalItems;
            args[i].poppedByMe = 0U;
        }
        for (int i = 1; i < 4; i++) {
            assert(pthread_create(&ths[i - 1], NULL, test54ClWorker,
                                  &args[i]) == 0);
        }
        while (atomic_load_explicit(&ready, memory_order_acquire) < 3) {
            thread_yield();
        }
        atomic_store_explicit(&go, true, memory_order_release);
        test54ClWorker(&args[0]);
        for (int i = 1; i < 4; i++) {
            assert(pthread_join(ths[i - 1], NULL) == 0);
        }
        for (int i = 0; i < 4; i++) {
            clTotalPopped += args[i].poppedByMe;
        }
        assert(clTotalPopped == totalItems);
        for (uint32_t k = 0; k < totalItems; k++) {
            assert(atomic_load_explicit(&seen[k], memory_order_relaxed) == 1U);
        }
        assert(!HelixChunkDequePool_HasWork(clPool));
        assert(HelixWorkQueue_IsEmpty(&shared));
        HelixChunkDequePool_ResetAll(clPool, &shared);
        HelixWorkQueue_Clear(&shared);
        HelixWorkQueue_Destroy(&shared);
        HelixChunkDequePool_Destroy(clPool);
        free(seen);
    }
#endif

    atomic_store_explicit(&leafHolder, 0U, memory_order_release);
    atomic_store_explicit(&nodeHolder, 0U, memory_order_release);
    atomic_store_explicit(&hugeArrRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&hugeArrRoot, &hugeArrRoot + 1);
    scalanative_GC_remove_roots(&nodeHolder, &nodeHolder + 1);
    scalanative_GC_remove_roots(&leafHolder, &leafHolder + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (OLD_LEAF=%u nonLeaf=%u hugeArr=%zu"
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
           " fjActive=%u clPopped=%u"
#endif
           ")\n",
           leafRegionsSeen, nonLeafOldRegionsSeen, hugeLen
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
           ,
           fjWorkersWithWork, clTotalPopped
#endif
    );
}

// =============================================================================
// Roots of so many threads that a worker takes several at a time
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#define MANY_THREADS 130

// A weak reference to the object on the stack of each thread
static _Atomic(uintptr_t) manyThreadsWeak[MANY_THREADS];

typedef struct ManyThreadsArg {
    uint64_t id;
    _Atomic(uintptr_t) *weak;
    atomic_int *ready;
    atomic_int *round;
    atomic_int *checked;
} ManyThreadsArg;

NOINLINE static ThreadRoutineReturnType manyThreadsWorker(void *raw) {
    const ManyThreadsArg *const arg = (const ManyThreadsArg *)raw;
    TestNode *volatile head = allocNode(arg->id);
    helixStoreRef(&head->next, allocNode(arg->id + 1U));
    TestWeakRef *const weak = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    helixRawStoreField(&weak->referent, head);
    helixStoreRef(arg->weak, weak);
    atomic_fetch_add_explicit(arg->ready, 1, memory_order_release);
    int seen = 0;
    while (seen >= 0) {
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        int round;
        while ((round = atomic_load_explicit(arg->round,
                                             memory_order_acquire)) == seen) {
            usleep(500);
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
        seen = round;
        verifyNode(head, arg->id);
        verifyNode((const TestNode *)helixLoadRef(&head->next), arg->id + 1U);
        atomic_fetch_add_explicit(arg->checked, 1, memory_order_release);
    }
    return (ThreadRoutineReturnType)0;
}
#endif

NOINLINE void test_roots_of_many_threads(void) {
    printf("[Test] Roots of many threads...\n");
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    static pthread_t threads[MANY_THREADS];
    static ManyThreadsArg args[MANY_THREADS];
    atomic_int ready = 0;
    atomic_int round = 0;
    atomic_int checked = 0;
    scalanative_GC_add_roots(manyThreadsWeak, manyThreadsWeak + MANY_THREADS);
    for (int i = 0; i < MANY_THREADS; i++) {
        args[i] =
            (ManyThreadsArg){940000ULL + 2ULL * (uint64_t)i,
                             &manyThreadsWeak[i], &ready, &round, &checked};
        assert(scalanative_GC_pthread_create(&threads[i], NULL,
                                             manyThreadsWorker, &args[i]) == 0);
    }
    while (atomic_load_explicit(&ready, memory_order_acquire) < MANY_THREADS) {
        scalanative_GC_yield();
        usleep(500);
    }
    for (int gc = 1; gc <= 5; gc++) {
        if (gc <= 3) {
            HelixCollector_CollectYoung(&helixHeap, true);
        } else {
            HelixCollector_CollectFullSTW(&helixHeap, true, false);
        }
        for (int i = 0; i < MANY_THREADS; i++) {
            TestWeakRef *const weak =
                (TestWeakRef *)helixLoadRef(&manyThreadsWeak[i]);
            assert(helixLoadRef(&weak->referent) != NULL);
        }
        // Takes the place of what was freed
        for (uint64_t i = 0; i < 20000U; i++) {
            (void)allocNode(i);
        }
        atomic_store_explicit(&checked, 0, memory_order_relaxed);
        atomic_store_explicit(&round, gc == 5 ? -1 : gc, memory_order_release);
        while (atomic_load_explicit(&checked, memory_order_acquire) <
               MANY_THREADS) {
            scalanative_GC_yield();
            usleep(500);
        }
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < MANY_THREADS; i++) {
        pthread_join(threads[i], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    for (int i = 0; i < MANY_THREADS; i++) {
        helixStoreRef(&manyThreadsWeak[i], NULL);
    }
    scalanative_GC_remove_roots(manyThreadsWeak,
                                manyThreadsWeak + MANY_THREADS);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
#endif
    printf("  PASS\n");
}

// Helix GC C tests: core data structures, young/old GC, headers, OOM (Tests
// 1-16).
#include "helix_test_common.h"
#include "gc/helix/HelixAllocProfile.h"

// =============================================================================
// Test 1: HelixBitmap operations & boundary search
// =============================================================================
NOINLINE void test_bitmap(void) {
    printf("[Test 1] HelixBitmap...\n");
    const size_t bits = 4096;
    void *mem = calloc(1, HelixBitmap_RequiredBytes(bits));
    HelixBitmap bm;
    HelixBitmap_Init(&bm, mem, bits);

    assert(HelixBitmap_SetAtomic(&bm, 0) == true);
    assert(HelixBitmap_SetAtomic(&bm, 0) == false);
    assert(HelixBitmap_SetAtomic(&bm, 63) == true);
    assert(HelixBitmap_SetAtomic(&bm, 64) == true);
    assert(HelixBitmap_SetAtomic(&bm, 2000) == true);
    assert(HelixBitmap_SetAtomic(&bm, 4095) == true);

    size_t out = 0;
    assert(HelixBitmap_FindPrevSet(&bm, 0, 62, &out) && out == 0);
    assert(HelixBitmap_FindPrevSet(&bm, 0, 63, &out) && out == 63);
    assert(HelixBitmap_FindPrevSet(&bm, 0, 1999, &out) && out == 64);
    assert(HelixBitmap_FindPrevSet(&bm, 65, 1999, &out) == false);
    assert(HelixBitmap_FindPrevSet(&bm, 0, 4095, &out) && out == 4095);

    assert(HelixBitmap_FindNextSet(&bm, 1, 4096, &out) && out == 63);
    assert(HelixBitmap_FindNextSet(&bm, 64, 4096, &out) && out == 64);
    assert(HelixBitmap_FindNextSet(&bm, 65, 2001, &out) && out == 2000);
    assert(HelixBitmap_FindNextSet(&bm, 2001, 4095, &out) == false);
    assert(HelixBitmap_FindNextSet(&bm, 2001, 4096, &out) && out == 4095);

    HelixBitmap_ClearAlignedRange(&bm, 64, 128);
    assert(HelixBitmap_Test(&bm, 63) == true);
    assert(HelixBitmap_Test(&bm, 64) == false);
    assert(HelixBitmap_Test(&bm, 2000) == true);

    free(mem);
    printf("  PASS\n");
}

// =============================================================================
// Test 2: Global CRDT deduplication & overflow (-1) (Paper Section 3.3)
// =============================================================================
NOINLINE void test_crdt(void) {
    printf("[Test 2] HelixCRDT...\n");
    const size_t cards = 1024;
    void *mem = calloc(1, HelixCRDT_RequiredBytes(cards));
    HelixCRDT crdt;
    HelixCRDT_Init(&crdt, mem, cards);

    assert(HelixCRDT_Load(&crdt, 10) == 0);

    // Record target region 0 (encoded as 1)
    HelixCRDT_Record(&crdt, 10, 0);
    uint32_t e = HelixCRDT_Load(&crdt, 10);
    assert((e & 0xFFFFU) == 1 && (e >> 16) == 0);

    // Duplicate record of region 0 must stay in lane 0
    HelixCRDT_Record(&crdt, 10, 0);
    e = HelixCRDT_Load(&crdt, 10);
    assert((e & 0xFFFFU) == 1 && (e >> 16) == 0);

    // Second distinct region 42 (encoded as 43)
    HelixCRDT_Record(&crdt, 10, 42);
    e = HelixCRDT_Load(&crdt, 10);
    assert((e & 0xFFFFU) == 1 && (e >> 16) == 43);

    // Duplicate of either lane stays non-overflow
    HelixCRDT_Record(&crdt, 10, 42);
    HelixCRDT_Record(&crdt, 10, 0);
    assert(HelixCRDT_Load(&crdt, 10) != HELIX_CRDT_OVERFLOW);

    // Third distinct region 99 -> transitions to HELIX_CRDT_OVERFLOW (-1)
    HelixCRDT_Record(&crdt, 10, 99);
    assert(HelixCRDT_Load(&crdt, 10) == HELIX_CRDT_OVERFLOW);

    // Additional records stay overflow
    HelixCRDT_Record(&crdt, 10, 5);
    assert(HelixCRDT_Load(&crdt, 10) == HELIX_CRDT_OVERFLOW);

    HelixCRDT_ClearCardRange(&crdt, 10, 11);
    assert(HelixCRDT_Load(&crdt, 10) == 0);

    free(mem);
    printf("  PASS\n");
}

// =============================================================================
// Test 3: Algorithm 1 & 2 Hand-over-Hand Grouping (Paper Section 3.2 & 4.2)
// =============================================================================
NOINLINE void test_grouping(void) {
    printf(
        "[Test 3] Simulation-based Hand-over-Hand Grouping (Alg 1 & 2)...\n");
    const size_t regionSize = 256 * 1024;
    const uint32_t count = 40;
    const size_t regionsBytes =
        ((count * sizeof(HelixRegion)) + 63U) & ~(size_t)63U;
    HelixRegion *regions = (HelixRegion *)aligned_alloc(64, regionsBytes);
    assert(regions != NULL);
    memset(regions, 0, regionsBytes);

    for (uint32_t i = 0; i < count; i++) {
        regions[i].id = i;
        regions[i].groupId = -1;
        if (i < 30) {
            atomic_init(&regions[i].state, HELIX_REGION_OLD);
            // Varying live bytes:
            // i = 0: 0 bytes (empty, skipped)
            // i = 1: pinned (skipped)
            // i = 2..4: >= 85% live (filtered out)
            // i = 5..29: 25 eligible regions with 10%..70% live bytes
            if (i == 0) {
                atomic_init(&regions[i].liveBytes, 0);
            } else if (i == 1) {
                atomic_init(&regions[i].liveBytes, 16 * 1024);
                atomic_init(&regions[i].permanentPinCount, 1);
            } else if (i <= 4) {
                atomic_init(&regions[i].liveBytes, (size_t)(regionSize * 0.90));
            } else {
                // Reverse order to ensure qsort orders ascending by liveBytes.
                size_t pct = 10 + ((29 - i) * 2); // 10% .. 58%
                atomic_init(&regions[i].liveBytes, (regionSize * pct) / 100);
            }
        } else {
            atomic_init(&regions[i].state, HELIX_REGION_FREE);
        }
    }

    HelixGroupingInput input = {
        .regions = regions,
        .regionCount = count,
        .regionSize = regionSize,
        .freeRegionCount = 10,
        .promotionRateBytesPerSec = 0.0,
        .estimatedGcTimeSec = 0.0,
        .liveThreshold = 0.85,
        .youngRatio = 0.85, // 10 * 256KB * 0.15 = 384KB free_bytes
        .maxGroups = 16};

    size_t est = HelixGrouping_EstimateFreeSpace(&input);
    assert(est == (size_t)(10.0 * regionSize * 0.15));

    HelixGroupPlan plan;
    HelixGroupPlan_Init(&plan);
    HelixGrouping_ConstructGroups(&input, &plan);

    // Must exclude empty (0), pinned (1), and >=85% (2,3,4).
    assert(regions[0].groupId == -1);
    assert(regions[1].groupId == -1);
    assert(regions[2].groupId == -1);
    assert(regions[3].groupId == -1);
    assert(regions[4].groupId == -1);

    assert(plan.groupCount >= 2);
    assert(plan.groupCount <= HELIX_MAX_GROUPS);
    assert(plan.totalSelectedRegions == 25);

    // First group must contain lightest regions, sorted ascending.
    assert(plan.groups[0].count >= 2);
    assert(plan.groups[0].totalLiveBytes <= est);
    uint32_t g0Size = plan.groups[0].count;
    for (uint32_t g = 1; g + 1 < plan.groupCount; g++) {
        assert(plan.groups[g].count == g0Size);
    }
    // Verify region 29 (lightest = 10%) is first in group 0!
    assert(plan.groups[0].regionIds[0] == 29);
    assert(regions[29].groupId == 0);

    uint32_t builtGroups = plan.groupCount;
    HelixGroupPlan_Destroy(&plan);
    free(regions);

    // Layer-5 Pacing regression: verify helix_updateOldTriggerAfterMajorGC
    // caps hysteresisFloor at or below `committed - reserveR - 2` (strictly
    // below `committed - reserveR`) on large fixed-cap heaps (e.g. 16 GB /
    // 8 MB regions -> reserveR = 128) so proactive Old GC stays reachable
    // before mutators stall on the reserve.
    {
        size_t heapAlign = _Alignof(HelixHeap);
        size_t heapBytes =
            ((sizeof(HelixHeap) + heapAlign - 1U) / heapAlign) * heapAlign;
        HelixHeap *mock = (HelixHeap *)aligned_alloc(heapAlign, heapBytes);
        assert(mock != NULL);
        memset(mock, 0, sizeof(HelixHeap));
        mock->regionShift = 23U; // 8 MB
        mock->regionSize = (size_t)1U << 23U;
        mock->maxRegions = 2048U; // 16 GB fixed-cap
        mock->oldTriggerRatio = HELIX_DEFAULT_OLD_TRIGGER_RATIO;
        mock->youngTriggerRatio = HELIX_DEFAULT_YOUNG_TRIGGER_RATIO;
        mock->minYoungRatio = HELIX_DEFAULT_MIN_YOUNG_RATIO;
        mock->maxYoungRatio = HELIX_DEFAULT_MAX_YOUNG_RATIO;
        mock->tlabMinRefillSize = 16U * 1024U;
        atomic_init(&mock->committedRegions, 2048U);
        atomic_init(&mock->oldRegionCount, 1890U);
        atomic_init(&mock->humongousRegionCount, 0U);
        atomic_init(&mock->oldGcCount, 1ULL);
        atomic_init(&mock->youngGcCount, 0ULL);
        atomic_init(&mock->estimatedOldGcNs, 10000000ULL);
        atomic_init(&mock->promotionRateBps, 0ULL);
        atomic_init(&mock->oldTriggerMinRegions, 0U);
        atomic_init(&mock->recycledGapBytes, 0U);
        atomic_init(&mock->recycledGapMisses, 0U);
        helix_updateOldTriggerAfterMajorGC(mock, false);
        uint32_t reserveR = HelixHeap_MinFreeReserveRegions(mock);
        assert(reserveR == 128U);
        uint32_t floorR = atomic_load_explicit(&mock->oldTriggerMinRegions,
                                               memory_order_acquire);
        assert(floorR == 2048U - reserveR - 2U);
        assert(floorR < 2048U - reserveR);
        // Layer-5 Hypothesis regression: when Old/Humongous occupy 1574/2048
        // regions before Young GC #1 (availR = 474), Young #1 must trigger at
        // 25% of availR (~119 regions, leaving 355 free) rather than waiting
        // for 25% of committed (512) and exhausting To-Space.
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 100U, 374U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 120U, 354U));

        // Growing-heap warm-up pacing & pinned-Young anti-thrash regression:
        // On a 32 MB -> 16 GB growing heap (minKeep=32, committed=32), low-
        // survival ramp-up (<4*minKeep) paces at committed/2 (16) rather than
        // shrinking into 8-region YGCs + premature Old GCs, and 12 pinned Young
        // regions retained from the prior cycle suppress csetCount=0/1 triggers
        // until fresh evacuable Young regions accumulate.
        mock->minHeapSize = (size_t)32U << 20;
        mock->regionSize = (size_t)1U << 20;
        mock->regionShift = 20U;
        mock->maxRegions = 16384U;
        atomic_store(&mock->committedRegions, 32U);
        atomic_store(&mock->youngGcCount, 2ULL);
        atomic_store(&mock->youngSurvivalPermille, 200ULL);
        atomic_store(&mock->lastYoungPinnedRegions, 0U);
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 12U, 10U));
        assert(helix_shouldTriggerYoungGC(mock, 32U, 16U, 6U));
        atomic_store(&mock->lastYoungPinnedRegions, 12U);
        // Emergency-floor branch (free <= reserveR + 2 = 4):
        // With growth headroom, evacuable==0 suppresses futile csetCount=0
        // spin while evacuable>0 triggers immediately.
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 12U, 4U));
        assert(helix_shouldTriggerYoungGC(mock, 32U, 13U, 4U));
        // Warm-up nursery branch (well above emergency floor, free=10 > 4):
        // committed=48 -> warmTarget=24, pinned=12 -> requires youngR >= 36.
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 13U, 7U));
        assert(!helix_shouldTriggerYoungGC(mock, 48U, 35U, 10U));
        assert(helix_shouldTriggerYoungGC(mock, 48U, 36U, 10U));
        // Past growth headroom (committed >= 3/4 maxRegions) with evacuable==0:
        // triggers outside Old GC (so pinned Young can unpin/tenure in-place),
        // suppresses csetCount=0 spin while Old GC is active.
        mock->maxRegions = 32U;
        atomic_store(&mock->oldGcActive, false);
        assert(helix_shouldTriggerYoungGC(mock, 32U, 12U, 4U));
        atomic_store(&mock->oldGcActive, true);
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 12U, 4U));
        atomic_store(&mock->oldGcActive, false);

        // Configurable minYoungRatio / maxYoungRatio bounds:
        // Probe exact min-1/min and max-1/max boundaries with low 1% survival
        // (so the adaptive survival curve does not trigger early) on fixed-cap
        // 2048-region heap (availR=1000).
        mock->maxRegions = 2048U;
        mock->minYoungRatio = 0.10;
        mock->maxYoungRatio = 0.35;
        atomic_store(&mock->committedRegions, 2048U);
        atomic_store(&mock->youngGcCount, 4ULL);
        atomic_store(&mock->youngSurvivalPermille, 10ULL);
        atomic_store(&mock->youngSurvivalPeakPermille, 10ULL);
        atomic_store(&mock->lastYoungPinnedRegions, 0U);
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 99U, 901U));
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 349U, 651U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 350U, 650U));
        // Custom [0.45, 0.70]: min-1=449 suppressed even when high-survival
        // curve (449+120=569 >= 551) wants to fire; min=450 fires; max-1=699
        // suppressed at low survival; max=700 fires exact cap.
        mock->minYoungRatio = 0.45;
        mock->maxYoungRatio = 0.70;
        atomic_store(&mock->youngSurvivalPermille, 900ULL);
        atomic_store(&mock->youngSurvivalPeakPermille, 900ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 449U, 551U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 450U, 550U));
        atomic_store(&mock->youngSurvivalPermille, 10ULL);
        atomic_store(&mock->youngSurvivalPeakPermille, 10ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 699U, 301U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 700U, 300U));
        // Exercise youngGcCount == 0 & warm-up growth-headroom branches with
        // custom maxYoungRatio = 0.35 (committed=100 < 3/4*2048, minKeep=64).
        mock->minHeapSize = 64ULL << mock->regionShift;
        mock->minYoungRatio = 0.10;
        mock->maxYoungRatio = 0.35;
        atomic_store(&mock->committedRegions, 100U);
        atomic_store(&mock->youngGcCount, 0ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 100U, 34U, 66U));
        assert(helix_shouldTriggerYoungGC(mock, 100U, 35U, 65U));
        atomic_store(&mock->youngGcCount, 2ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 100U, 34U, 66U));
        assert(helix_shouldTriggerYoungGC(mock, 100U, 35U, 65U));

        // Smooth multi-core default normalGcThreads scaling (0..128 +
        // odd/edge):
        assert(HelixHeap_ComputeDefaultNormalThreads(0) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(1) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(2) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(3) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(4) == 2);
        assert(HelixHeap_ComputeDefaultNormalThreads(5) == 2);
        assert(HelixHeap_ComputeDefaultNormalThreads(7) == 3);
        assert(HelixHeap_ComputeDefaultNormalThreads(8) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(9) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(10) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(16) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(17) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(24) == 6);
        assert(HelixHeap_ComputeDefaultNormalThreads(32) == 8);
        assert(HelixHeap_ComputeDefaultNormalThreads(63) == 15);
        assert(HelixHeap_ComputeDefaultNormalThreads(64) == 16);
        assert(HelixHeap_ComputeDefaultNormalThreads(128) == 16);
        int prevThreads = 1;
        for (int n = 0; n <= 256; n++) {
            int t = HelixHeap_ComputeDefaultNormalThreads(n);
            assert(t >= 1 && t <= 16);
            assert(t >= prevThreads);
            if (n >= 2) {
                assert(t < n);
            }
            prevThreads = t;
        }

        free(mock);
        printf("  PASS (groups=%u, g0Size=%u, totalSelected=%u, 16GB fixed-cap "
               "oldTriggerFloor=%u < %u, Young#1 availR + warm-up/pin pacing "
               "verified)\n",
               builtGroups, g0Size, 25U, floorR, 2048U - reserveR);
    }
}

// =============================================================================
// Test 4: Single-Phase Young GC, Promotion, Pinning, Old-to-Young Card Table
// =============================================================================
NOINLINE void test_young_gc_and_pinning(void) {
    printf("[Test 4] Single-Phase Young GC, Promotion & Pinning...\n");

    // Allocate an old-anchor array and promote it into Old via young
    // collections. Keep it in a custom root outside the stack so we control
    // pinning cleanly.
    static _Atomic(uintptr_t) globalRootSlot = 0;
    scalanative_GC_add_roots(&globalRootSlot, &globalRootSlot + 1);

    // Allocate a pinned object and verify its address never changes across GCs.
    TestNode *pinnedObj = allocNode(99999);
    scalanative_GC_helix_pin(pinnedObj);
    uintptr_t pinnedOrigAddr = (uintptr_t)pinnedObj;
    helixStoreRef(&globalRootSlot, pinnedObj);

    // Allocate a chain of unpinned young nodes in fresh regions (not on
    // stack!).
    {
        // Fill multiple young regions with garbage + a live chain hanging off
        // pinnedObj->next
        TestNode *prev = pinnedObj;
        for (uint64_t i = 1; i <= 40; i++) {
            TestNode *child = allocNode(i);
            helixStoreRef((HelixAtomicRef_t *)&prev->next, child);
            prev = child;
            // Allocate ~100KB of garbage between nodes so nodes span multiple
            // young regions.
            for (int g = 0; g < 600; g++) {
                volatile TestNode *trash =
                    allocNode(1000000 + i * 1000 + (uint64_t)g);
                (void)trash;
            }
        }
        prev = NULL;
    }

    // Clear pinnedObj local variable so stack doesn't pin extra regions; keep
    // via globalRootSlot.
    pinnedObj = NULL;

    uint32_t freeBefore = atomic_load(&helixHeap.freeRegionCount);
    // Run Young GC #1 (age 0 -> 1 survivor)
    bool ran1 = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ran1);
    uint32_t freeAfter1 = atomic_load(&helixHeap.freeRegionCount);
    assert(freeAfter1 > freeBefore); // Garbage young regions reclaimed!

    // Run Young GC #2 (age 1 -> age 2 -> promoted to Old!)
    HelixCollector_CollectYoung(&helixHeap, true);

    // Verify pinned object kept exact address and whole 40-node chain survived
    // intact!
    TestNode *root = (TestNode *)helixLoadRef(&globalRootSlot);
    assert((uintptr_t)root == pinnedOrigAddr);
    verifyNode(root, 99999);

    TestNode *cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&root->next);
    uint32_t promotedToOldCount = 0;
    for (uint64_t i = 1; i <= 40; i++) {
        verifyNode(cur, i);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cur);
        if (atomic_load(&helixHeap.regions[rIdx].state) == HELIX_REGION_OLD) {
            promotedToOldCount++;
        }
        cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&cur->next);
    }
    assert(cur == NULL);
    assert(promotedToOldCount > 0);

    // Clean up custom root for subsequent tests.
    atomic_store(&globalRootSlot, 0);
    scalanative_GC_remove_roots(&globalRootSlot, &globalRootSlot + 1);
    printf("  PASS (freeRegions %u -> %u, promotedToOld=%u/40)\n", freeBefore,
           freeAfter1, promotedToOldCount);
}

// =============================================================================
// Test 5: Group-wise Concurrent Old GC + CRDT + Multi-Round Immediate
// Reclamation
// =============================================================================
static NOINLINE void snapshotMaskedAddrs(_Atomic(uintptr_t) *oldGraphRoot,
                                         uintptr_t *origAddrs, int numBuckets,
                                         uintptr_t addrMask) {
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(oldGraphRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (int b = 0; b < numBuckets; b++) {
        origAddrs[b] = (uintptr_t)helixLoadRef(&slots[b]) ^ addrMask;
    }
}

static NOINLINE void
populateOldFragmentedGraph(_Atomic(uintptr_t) *tempTrashRoot, int numBuckets,
                           int trashTotal) {
    // Store live + doomed nodes strictly interleaved in a single array so
    // Young GC #1 and #2 promote each live node alongside its doomed neighbors
    // (~1% live density across ~8 Old regions regardless of worker scheduling).
    ArrayHeader *trashArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, numBuckets + trashTotal, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(trashArr);
    helixStoreRef(tempTrashRoot, trashArr);
    HelixAtomicRef_t *trashSlots = (HelixAtomicRef_t *)(trashArr + 1);

    // Move to fresh unpinned Young regions so every live+doomed node promotes
    // to Old!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    int trashPerBucket = trashTotal / numBuckets;
    int stride = 1 + trashPerBucket;
    int trashIdx = 0;
    for (int b = 0; b < numBuckets; b++) {
        TestNode *live = allocNode(5000 + (uint64_t)b);
        helixStoreRef(&trashSlots[b * stride], live);
        for (int k = 0; k < trashPerBucket && trashIdx < trashTotal; k++) {
            TestNode *doomed = allocNode(80000 + (uint64_t)trashIdx);
            helixStoreRef(&trashSlots[b * stride + 1 + k], doomed);
            trashIdx++;
        }
    }

    // Wire cross-region links across buckets.
    for (int b = 0; b < numBuckets; b++) {
        TestNode *n = (TestNode *)helixLoadRef(&trashSlots[b * stride]);
        TestNode *target1 = (TestNode *)helixLoadRef(
            &trashSlots[((b + 7) % numBuckets) * stride]);
        TestNode *target2 = (TestNode *)helixLoadRef(
            &trashSlots[((b + 23) % numBuckets) * stride]);
        helixStoreRef((HelixAtomicRef_t *)&n->next, target1);
        helixStoreRef((HelixAtomicRef_t *)&n->aux, target2);
    }
}

static NOINLINE void extractLiveBucketsRoot(_Atomic(uintptr_t) *oldGraphRoot,
                                            _Atomic(uintptr_t) *tempTrashRoot,
                                            int numBuckets, int trashTotal) {
    ArrayHeader *bucketsArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, numBuckets, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(bucketsArr);
    helixStoreRef(oldGraphRoot, bucketsArr);
    HelixAtomicRef_t *bucketSlots = (HelixAtomicRef_t *)(bucketsArr + 1);

    ArrayHeader *trashArr = (ArrayHeader *)helixLoadRef(tempTrashRoot);
    HelixAtomicRef_t *trashSlots = (HelixAtomicRef_t *)(trashArr + 1);
    int stride = 1 + (trashTotal / numBuckets);
    for (int b = 0; b < numBuckets; b++) {
        TestNode *live = (TestNode *)helixLoadRef(&trashSlots[b * stride]);
        helixStoreRef(&bucketSlots[b], live);
    }
    // Clear trashArr slots so conservative stack/ASan pointers to trashArr
    // cannot keep the 24,000 doomed Old nodes live during Old GC.
    for (int i = 0; i < numBuckets + trashTotal; i++) {
        atomic_store_explicit(&trashSlots[i], 0, memory_order_relaxed);
    }
}

NOINLINE void test_old_group_gc_and_crdt(void) {
    printf("[Test 5] Group-wise Concurrent Old GC + CRDT + Hand-over-Hand "
           "Reclamation...\n");

    static _Atomic(uintptr_t) oldGraphRoot = 0;
    static _Atomic(uintptr_t) tempTrashRoot = 0;
    scalanative_GC_add_roots(&oldGraphRoot, &oldGraphRoot + 1);
    scalanative_GC_add_roots(&tempTrashRoot, &tempTrashRoot + 1);

    const int numBuckets = 240;
    const int trashTotal =
        24000; // ~2MB of mixed live + doomed spanning ~8 Old regions
    populateOldFragmentedGraph(&tempTrashRoot, numBuckets, trashTotal);

    // Promote interleaved live + doomed objects into Old generation (2 young
    // collections).
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Extract the 240 live Old nodes into bucketsArr (including >2 targets per
    // card to trigger CRDT overflow -1 path!) before dropping doomed trash.
    extractLiveBucketsRoot(&oldGraphRoot, &tempTrashRoot, numBuckets,
                           trashTotal);

    // Record pre-OldGC addresses XOR-masked so conservative stack scanning does
    // not pin the Old regions we want to evacuate!
    const uintptr_t addrMask = (uintptr_t)0xAAAAAAAAAAAAAAAAULL;
    uintptr_t origAddrs[240];
    snapshotMaskedAddrs(&oldGraphRoot, origAddrs, numBuckets, addrMask);
    scrubStackFrame();

    // Drop the doomed Old objects -> Old regions are now heavily fragmented
    // (~1% live)!
    atomic_store(&tempTrashRoot, 0);
    scalanative_GC_remove_roots(&tempTrashRoot, &tempTrashRoot + 1);

    // Force smaller free estimation ratio temporarily to ensure multi-group
    // split (>=2 groups).
    double savedYoungRatio = helixHeap.youngRatio;
    helixHeap.youngRatio = 0.96;

    uint32_t oldRegionsBefore = atomic_load(&helixHeap.oldRegionCount);
    uint64_t oldGcBefore = atomic_load(&helixHeap.oldGcCount);
    assert(oldRegionsBefore >= 4);

    // Run Group-wise Concurrent Old GC!
    bool oldRan = HelixCollector_CollectOld(&helixHeap, true);
    helixHeap.youngRatio = savedYoungRatio;
    assert(oldRan);
    assert(atomic_load(&helixHeap.oldGcCount) == oldGcBefore + 1);
    assert(helixHeap.groupPlan.groupCount >= 1);

    uint32_t oldRegionsAfter = atomic_load(&helixHeap.oldRegionCount);
    assert(oldRegionsAfter < oldRegionsBefore);

    // Verify all 240 buckets and all cross-region next/aux references survived
    // intact AND verify objects actually moved during Old group evacuation!
    uint32_t movedCount = 0;
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&oldGraphRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (int b = 0; b < numBuckets; b++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[b]);
        verifyNode(n, 5000 + (uint64_t)b);
        if (((uintptr_t)n ^ addrMask) != origAddrs[b])
            movedCount++;
        TestNode *t1 = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
        TestNode *t2 = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->aux);
        verifyNode(t1, 5000 + (uint64_t)((b + 7) % numBuckets));
        verifyNode(t2, 5000 + (uint64_t)((b + 23) % numBuckets));
    }
    assert(movedCount > 0);

    atomic_store(&oldGraphRoot, 0);
    scalanative_GC_remove_roots(&oldGraphRoot, &oldGraphRoot + 1);
    printf("  PASS (oldRegions %u -> %u, groups=%u, movedOldObjs=%u/%d)\n",
           oldRegionsBefore, oldRegionsAfter, helixHeap.groupPlan.groupCount,
           movedCount, numBuckets);
}

// =============================================================================
// Test 6: LVB Self-Healing, Stale-CSet Atomic CAS, Overlapping arraycopyRefs
// =============================================================================
NOINLINE void test_barriers_cas_and_arraycopy(void) {
    printf("[Test 6] LVB Self-Healing, Stale-CSet Atomic CAS & "
           "arraycopyRefs...\n");

    // Allocate an unpinned node in a fresh Young region, arm its region in
    // CSet, and test LVB + Atomic CAS + arraycopyRefs directly.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *orig = allocNode(777);
    TestNode *replacement = allocNode(888);
    // Put replacement in another region so it isn't in CSet.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *desired = allocNode(999);
    (void)replacement;

    uint32_t origRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)orig);
    uint32_t desiredRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)desired);
    assert(origRegion != desiredRegion);

    // Put orig's region in Young CSet to simulate concurrent evacuation window.
    helixHeap.csetTable[origRegion] = HELIX_CSET_YOUNG;
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          1, memory_order_release);

    // 1. LVB self-healing on a heap slot
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, sizeof(HelixRef_t));
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
    helixRawStoreField(&hSlots[0], orig);
    helixRawStoreField(&hSlots[1], orig);

    // Load hSlots[0] through LVB -> evacuates `orig` and self-heals hSlots[0]!
    TestNode *moved = (TestNode *)helixLoadRef(&hSlots[0]);
    assert(moved != orig);
    verifyNode(moved, 777);
    assert((TestNode *)helixRawLoadField(&hSlots[0]) == moved); // Self-healed!

    // 2. Atomic CAS against hSlots[1] which STILL holds stale `orig` while
    // expected holds To-Space `moved`! Must NOT spuriously fail!
    void *expected = (void *)moved;
    bool casOk = scalanative_GC_helix_atomic_cas_ref(
        (void *)&hSlots[1], &expected, (void *)desired, -1, -1, false);
    assert(casOk == true);
    assert((TestNode *)helixRawLoadField(&hSlots[1]) == desired);

    // 3. Overlapping arraycopyRefs (forward & backward) with stale CSet refs
    helixRawStoreField(&hSlots[2], orig);
    helixRawStoreField(&hSlots[3], desired);
    helixRawStoreField(&hSlots[4], orig);
    // Overlapping copy right: [2..4] -> [3..5]
    scalanative_GC_helix_arraycopy_refs((void *)&hSlots[3], (void *)&hSlots[2],
                                        3);
    assert((TestNode *)helixRawLoadField(&hSlots[3]) == moved);
    assert((TestNode *)helixRawLoadField(&hSlots[4]) == desired);
    assert((TestNode *)helixRawLoadField(&hSlots[5]) == moved);
    // Overlapping copy left: [3..5] -> [2..4]
    scalanative_GC_helix_arraycopy_refs((void *)&hSlots[2], (void *)&hSlots[3],
                                        3);
    assert((TestNode *)helixRawLoadField(&hSlots[2]) == moved);
    assert((TestNode *)helixRawLoadField(&hSlots[3]) == desired);
    assert((TestNode *)helixRawLoadField(&hSlots[4]) == moved);

    // 3b. Fused copy_of_refs with evac_active==1 forwards CSet refs cleanly.
    helixRawStoreField(&hSlots[2], orig);
    ArrayHeader *freshArr = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 2, 3, 8);
    assert(freshArr->length == 8);
    assert(freshArr->stride == (int32_t)sizeof(HelixRef_t));
    HelixAtomicRef_t *freshSlots = (HelixAtomicRef_t *)(freshArr + 1);
    assert((TestNode *)helixRawLoadField(&freshSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshSlots[2]) == moved);
    assert(helixRawLoadField(&freshSlots[3]) == NULL);

    // Clean up manual CSet test state (scrub forwarded shells in `origRegion`
    // just like Finish-Young STW so no stale 0b11 shell lingers after
    // `moved`'s Survivor region is reclaimed) & test evac_active==0 fast paths.
    helix_scrubForwardedShellsInPinnedRegionSTW(&helixHeap, origRegion);
    helixHeap.csetTable[origRegion] = HELIX_CSET_NONE;
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          0, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);

    // 4. evac_active==0 fast paths (arraycopy_refs, copy_of_refs small/0-len/
    // large/TLAB-miss slow path, and O(1) clone_barrier)
    assert(scalanative_GC_helix_load_barrier_fast(moved, (void *)&hSlots[2]) ==
           moved);
    scalanative_GC_helix_arraycopy_refs((void *)&hSlots[4], (void *)&hSlots[2],
                                        3);
    assert((TestNode *)helixRawLoadField(&hSlots[4]) == moved);
    assert((TestNode *)helixRawLoadField(&hSlots[5]) == desired);
    assert((TestNode *)helixRawLoadField(&hSlots[6]) == moved);
    ArrayHeader *freshFast = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 4, 3, 8);
    assert(freshFast->length == 8);
    HelixAtomicRef_t *freshFastSlots = (HelixAtomicRef_t *)(freshFast + 1);
    assert((TestNode *)helixRawLoadField(&freshFastSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshFastSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshFastSlots[2]) == moved);
    assert(helixRawLoadField(&freshFastSlots[7]) == NULL);
    // 0-length & copyLen==0 edge case
    ArrayHeader *freshEmpty = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 0, 0, 0);
    assert(freshEmpty->length == 0);
    // Large array slow path (> 1024 elements -> HelixHeap_CopyOfRefsSlow)
    ArrayHeader *freshLarge = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 4, 3, 2048);
    assert(freshLarge->length == 2048);
    HelixAtomicRef_t *freshLargeSlots = (HelixAtomicRef_t *)(freshLarge + 1);
    assert((TestNode *)helixRawLoadField(&freshLargeSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshLargeSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshLargeSlots[2]) == moved);
    assert(helixRawLoadField(&freshLargeSlots[2047]) == NULL);
    // Force TLAB exhaustion into HelixHeap_CopyOfRefsSlow for small array
    MutatorThread *selfMt = currentMutatorThread;
    selfMt->tlab.cursor = selfMt->tlab.limit;
    ArrayHeader *freshSlow = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 4, 3, 6);
    assert(freshSlow->length == 6);
    HelixAtomicRef_t *freshSlowSlots = (HelixAtomicRef_t *)(freshSlow + 1);
    assert((TestNode *)helixRawLoadField(&freshSlowSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshSlowSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshSlowSlots[2]) == moved);
    scalanative_GC_helix_clone_barrier((void *)holder, (void *)holder,
                                       sizeof(ArrayHeader) +
                                           8 * sizeof(HelixRef_t));
    printf("  PASS\n");
}

// =============================================================================
// Test 7: Humongous Objects & WeakReferences / WeakSlots
// =============================================================================
static NOINLINE uint32_t allocTemporaryHumongous(size_t humLen,
                                                 uint32_t humBefore) {
    ArrayHeader *hum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1);
    assert(hum != NULL);
    assert(atomic_load(&helixHeap.humongousRegionCount) >= humBefore + 2);
    uint32_t startId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hum);
    assert(atomic_load(&helixHeap.regions[startId].state) ==
           HELIX_REGION_HUMONGOUS_START);
    return startId;
}

static NOINLINE void setupWeakRefTargets(_Atomic(uintptr_t) *wrHolder,
                                         _Atomic(uintptr_t) *strongHolder,
                                         void **weakSlots) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wrDead = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestWeakRef *wrAlive = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    scalanative_GC_helix_pin(wrDead);
    scalanative_GC_helix_pin(wrAlive);

    ArrayHeader *wrPair = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 2, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(wrPair);
    HelixAtomicRef_t *pairSlots = (HelixAtomicRef_t *)(wrPair + 1);
    helixStoreRef(&pairSlots[0], wrDead);
    helixStoreRef(&pairSlots[1], wrAlive);
    helixStoreRef(wrHolder, wrPair);

    // Allocate targets in a fresh unpinned young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *deadTarget = allocNode(1111);
    TestNode *aliveTarget = allocNode(2222);
    helixRawStoreField(&wrDead->referent, deadTarget);
    helixRawStoreField(&wrAlive->referent, aliveTarget);
    weakSlots[0] = (void *)deadTarget;
    weakSlots[1] = (void *)aliveTarget;
    helixStoreRef(strongHolder, aliveTarget);
}

NOINLINE void test_humongous_and_weak_refs(void) {
    printf("[Test 7] Humongous Objects & WeakReferences / WeakSlots...\n");

    // Humongous allocation (> regionSize / 2 -> spans multiple regions)
    size_t humLen = helixHeap.regionSize * 2;
    uint32_t humBefore = atomic_load(&helixHeap.humongousRegionCount);
    uint32_t humStartId = allocTemporaryHumongous(humLen, humBefore);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, true);
    assert(atomic_load(&helixHeap.regions[humStartId].state) ==
           HELIX_REGION_FREE);
    assert(atomic_load(&helixHeap.humongousRegionCount) <= humBefore);

    // WeakReference + WeakSlots test
    scalanative_GC_set_weak_references_collected_callback(testWeakCallback);
    atomic_store(&weakCallbackCount, 0);

    static _Atomic(uintptr_t) wrHolder = 0;
    static _Atomic(uintptr_t) strongHolder = 0;
    scalanative_GC_add_roots(&wrHolder, &wrHolder + 1);
    scalanative_GC_add_roots(&strongHolder, &strongHolder + 1);

    void **weakSlots = (void **)calloc(2, sizeof(void *));
    assert(scalanative_GC_weak_slots_register(weakSlots, 2));

    setupWeakRefTargets(&wrHolder, &strongHolder, weakSlots);
    scrubStackFrame();

    HelixCollector_CollectFullSTW(&helixHeap, true, true);

    ArrayHeader *p = (ArrayHeader *)helixLoadRef(&wrHolder);
    HelixAtomicRef_t *ps = (HelixAtomicRef_t *)(p + 1);
    TestWeakRef *wd = (TestWeakRef *)helixLoadRef(&ps[0]);
    TestWeakRef *wa = (TestWeakRef *)helixLoadRef(&ps[1]);
    TestNode *aliveCheck = (TestNode *)helixLoadRef(&strongHolder);
    verifyNode(aliveCheck, 2222);

    // Dead target cleared in both WeakRef and WeakSlot; alive target kept &
    // updated!
    assert(helixRawLoadField(&wd->referent) == NULL);
    assert(weakSlots[0] == NULL);
    assert(helixRawLoadField(&wa->referent) == aliveCheck);
    assert(weakSlots[1] == (void *)aliveCheck);
    assert(atomic_load(&weakCallbackCount) > 0);

    scalanative_GC_weak_slots_unregister(weakSlots);
    free(weakSlots);
    atomic_store(&wrHolder, 0);
    atomic_store(&strongHolder, 0);
    scalanative_GC_remove_roots(&wrHolder, &wrHolder + 1);
    scalanative_GC_remove_roots(&strongHolder, &strongHolder + 1);
    scalanative_GC_set_weak_references_collected_callback(NULL);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);
    printf("  PASS\n");
}

// =============================================================================
// Test 8: Multi-Threaded Long-Running Online Soak Test (Co-running + Chasing)
// =============================================================================
#define SOAK_THREADS 4
#define SOAK_SLOTS_PER_THREAD 128
#define SOAK_ITERS 8000

static _Atomic(uintptr_t) soakGlobalTable[SOAK_THREADS * SOAK_SLOTS_PER_THREAD];
static atomic_uint_fast64_t soakOpsDone = 0;

static void *soakMutatorWorker(void *arg) {
    int tid = (int)(intptr_t)arg;
    uint64_t baseId = (uint64_t)(tid + 1) * 1000000ULL;
    size_t baseSlot = (size_t)tid * SOAK_SLOTS_PER_THREAD;

    for (uint64_t iter = 0; iter < SOAK_ITERS; iter++) {
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
        extern void **scalanative_GC_yieldpoint_trap;
        (void)*(void *volatile *)scalanative_GC_yieldpoint_trap;
#else
        scalanative_GC_yield();
#endif

        // Allocate short-lived garbage + periodic live nodes stored in shared
        // table
        TestNode *n = allocNode(baseId + iter);
        TestNode *child = allocNode(baseId + iter + 500000ULL);
        helixStoreRef((HelixAtomicRef_t *)&n->next, child);

        size_t slot = baseSlot + (size_t)(iter % SOAK_SLOTS_PER_THREAD);
        helixStoreRef(&soakGlobalTable[slot], n);

        // Cross-thread read via LVB + verify integrity!
        size_t peerSlot =
            ((size_t)((tid + 1) % SOAK_THREADS) * SOAK_SLOTS_PER_THREAD) +
            (size_t)(iter % SOAK_SLOTS_PER_THREAD);
        TestNode *peer = (TestNode *)helixLoadRef(&soakGlobalTable[peerSlot]);
        if (peer != NULL) {
            uint64_t pid = peer->id;
            verifyNode(peer, pid);
            TestNode *pChild =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&peer->next);
            if (pChild != NULL) {
                verifyNode(pChild, pid + 500000ULL);
            }
        }

        // Exercise Atomic CAS with LVB
        if ((iter & 31) == 0) {
            TestNode *cur = (TestNode *)helixLoadRef(&soakGlobalTable[slot]);
            if (cur != NULL) {
                TestNode *fresh = allocNode(baseId + iter);
                helixStoreRef((HelixAtomicRef_t *)&fresh->next, child);
                intptr_t exp = (intptr_t)(uintptr_t)cur;
                scalanative_GC_helix_atomic_cas_intptr(
                    (void *)&soakGlobalTable[slot], &exp,
                    (intptr_t)(uintptr_t)fresh, -1, -1, false);
            }
        }

        // Occasionally pin an object to test mixed pinned + movable regions
        if ((iter & 511) == 0) {
            scalanative_GC_helix_pin(n);
        }

        atomic_fetch_add_explicit(&soakOpsDone, 1, memory_order_relaxed);
    }
    return NULL;
}

NOINLINE void test_multithreaded_online_soak(void) {
    printf(
        "[Test 8] Multi-Threaded Online Soak Test (%d threads x %d iters)...\n",
        SOAK_THREADS, SOAK_ITERS);
    memset((void *)soakGlobalTable, 0, sizeof(soakGlobalTable));
    scalanative_GC_add_roots(
        (void *)soakGlobalTable,
        (void *)(soakGlobalTable + SOAK_THREADS * SOAK_SLOTS_PER_THREAD));

    uint64_t youngBefore = atomic_load(&helixHeap.youngGcCount);
    uint64_t oldBefore = atomic_load(&helixHeap.oldGcCount);

    pthread_t threads[SOAK_THREADS];
    for (int i = 0; i < SOAK_THREADS; i++) {
        int rc = scalanative_GC_pthread_create(
            &threads[i], NULL, soakMutatorWorker, (void *)(intptr_t)i);
        assert(rc == 0);
    }

    // While mutators run, periodically exercise explicit concurrent collections
    // from main thread to stress co-running & safepoint synchronization.
    for (int round = 0; round < 6; round++) {
        scalanative_GC_yield();
        if (round % 2 == 0) {
            HelixCollector_CollectYoung(&helixHeap, true);
        } else {
            HelixCollector_CollectOld(&helixHeap, true);
        }
    }

    // Switch main thread to Unmanaged while joining worker threads so GC cycles
    // triggered by workers never stall waiting for main!
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < SOAK_THREADS; i++) {
        pthread_join(threads[i], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    // Final verification of every retained object in soakGlobalTable
    size_t verified = 0;
    for (size_t i = 0; i < SOAK_THREADS * SOAK_SLOTS_PER_THREAD; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&soakGlobalTable[i]);
        if (n != NULL) {
            verifyNode(n, n->id);
            TestNode *c =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
            assert(c != NULL);
            verifyNode(c, n->id + 500000ULL);
            verified++;
        }
    }
    assert(verified == SOAK_THREADS * SOAK_SLOTS_PER_THREAD);

    memset((void *)soakGlobalTable, 0, sizeof(soakGlobalTable));
    scalanative_GC_remove_roots(
        (void *)soakGlobalTable,
        (void *)(soakGlobalTable + SOAK_THREADS * SOAK_SLOTS_PER_THREAD));

    // Final Full GC should reclaim almost all soak memory cleanly (including
    // dead pinned objects!).
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, true);
    uint32_t freeAfterSoak = atomic_load(&helixHeap.freeRegionCount);
    uint32_t committedAfterSoak = HelixHeap_CommittedRegions(&helixHeap);
    assert(freeAfterSoak >= committedAfterSoak - 4);
    uint64_t youngAfter = atomic_load(&helixHeap.youngGcCount);
    uint64_t oldAfter = atomic_load(&helixHeap.oldGcCount);
    printf("  PASS (ops=%llu, verified=%zu, youngGCs=%llu, oldGCs=%llu, "
           "freeRegions=%u/%u)\n",
           (unsigned long long)atomic_load(&soakOpsDone), verified,
           (unsigned long long)(youngAfter - youngBefore),
           (unsigned long long)(oldAfter - oldBefore), freeAfterSoak,
           committedAfterSoak);
}

// =============================================================================
// Test 9: Virtual Thread Support (SuspendedStacks ObjectTracer + TLS slots)
// =============================================================================
static int32_t suspendedStacksRefOffsets[] = {
    LAST_FIELD_OFFSET, (int32_t)offsetof(Object, fields), LAST_FIELD_OFFSET};

static NOINLINE uintptr_t setupSuspendedVTOwner(_Atomic(uintptr_t) *vtOwnerRoot,
                                                MockCapturedStack *captured) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *vtLocalObj = allocNode(314159);
    uintptr_t vtLocalOrigAddr = (uintptr_t)vtLocalObj;
    captured->words[3] =
        vtLocalOrigAddr; // conservative stack slot on suspended VT stack
    vtLocalObj = NULL;

    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    // Verify SuspendedStacks does NOT permanently pin its Young region.
    uint32_t ownerRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner);
    assert(atomic_load(&helixHeap.regions[ownerRegion].permanentPinCount) == 0);
    owner->capturedStackBuf = (void *)captured;
    void **anchor = scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                               mockVThreadStackTracer);
    assert(anchor == NULL); // Helix traces owner directly (no anchor needed)
    helixStoreRef(vtOwnerRoot, owner);
    return vtLocalOrigAddr;
}

NOINLINE void test_virtual_thread_support(void) {
    printf("[Test 9] Virtual Thread SuspendedStacks ObjectTracer & TLS "
           "Slots...\n");
#ifdef USES_COMPACT_CLASS_REF
    suspendedStacksRtti = (Rtti *)(__scalanative_class_base + 2048);
#else
    static Rtti rSusp;
    suspendedStacksRtti = &rSusp;
#endif
    memset(suspendedStacksRtti, 0, sizeof(Rtti));
    suspendedStacksRtti->rt.flags =
        RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
    suspendedStacksRtti->size = (int32_t)sizeof(MockSuspendedStacks);
    suspendedStacksRtti->refFieldOffsets = suspendedStacksRefOffsets;

    // 1. Test mounted VirtualThread in TLS slot (unpinned permanently, kept
    // alive & cycle-pinned)
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *mountedVT = allocNode(424242);
    uint32_t mountedRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)mountedVT);
    assert(atomic_load(&helixHeap.regions[mountedRegion].permanentPinCount) ==
           0);
    mockCurrentThread = (void *)mountedVT;
    mountedVT = NULL;

    // 2. Test suspended VirtualThread stack holding reference to a heap object
    static _Atomic(uintptr_t) vtOwnerRoot = 0;
    scalanative_GC_add_roots(&vtOwnerRoot, &vtOwnerRoot + 1);

    MockCapturedStack *captured =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    captured->capturedIn = scalanative_GC_completed_mark_cycle();
    atomic_store(&captured->markedIn, 0);

    uintptr_t vtLocalOrigAddr = setupSuspendedVTOwner(&vtOwnerRoot, captured);
    scrubStackFrame();

    // Run both Young GC and Old GC:
    // - mountedVT in TLS must survive intact without permanent pinning
    // - vtLocalObj on suspended VT stack must survive AND stay at exact address
    // (cycle-pinned)
    // - captured->markedIn must equal scalanative_GC_completed_mark_cycle()
    // (never falsely reaped!)
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    assert(mockCurrentThread != NULL);
    verifyNode((TestNode *)mockCurrentThread, 424242);
    verifyNode((TestNode *)captured->words[3], 314159);
    assert(captured->words[3] == vtLocalOrigAddr);
    uint_fast64_t completed = scalanative_GC_completed_mark_cycle();
    assert(completed > 0);
    assert(atomic_load(&captured->markedIn) == completed);

    // Unmount virtual thread & drop owner -> next Old GC does NOT mark it!
    // Use release-store rather than seq_cst `atomic_store`: GCC x86_64 lowers
    // seq_cst store-zero to `xchgq vtOwnerRoot, %rbx`, which loads the old
    // `owner` pointer into callee-saved `%rbx` across `CollectOld`.
    mockCurrentThread = NULL;
    atomic_store_explicit(&vtOwnerRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&vtOwnerRoot, &vtOwnerRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    uint_fast64_t completed2 = scalanative_GC_completed_mark_cycle();
    assert(completed2 > completed);
    assert(atomic_load(&captured->markedIn) != completed2);

    free(captured);
    printf("  PASS (markCycle=%llu -> %llu, live VT kept & dead VT reapable)\n",
           (unsigned long long)completed, (unsigned long long)completed2);
}

// =============================================================================
// Test 10: Compact Object Headers (8B ObjectHeader, adjacent 8B granules,
//          LockWord tags 00/01/05/02 vs Forwarding tag 03)
// =============================================================================
static int32_t emptyObjRefOffsets[] = {LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};

static NOINLINE void allocAdjacentCompactObjects(ArrayHeader *holder, int count,
                                                 uintptr_t *xorBefore) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(holder + 1);
    for (int i = 0; i < count; i++) {
        if (i == 3 || i == 65) {
            // Put locked/pinned objects [0..2] in their own region so [3..127]
            // pack back-to-back in two more regions, of which one
            // can evacuate even when a stale stack word pins the other.
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        Object *o = (Object *)scalanative_GC_alloc_small(emptyObjRtti,
                                                         sizeof(ObjectHeader));
        xorBefore[i] = ((uintptr_t)o) ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        helixStoreRef(&elems[i], o);
    }
}

#if defined(SCALANATIVE_COMPACT_OBJECT_HEADER)
static NOINLINE void verifySpacingAndPinLocks(_Atomic(uintptr_t) *holderRoot,
                                              const uintptr_t *xorBefore,
                                              int count,
                                              const uint32_t lockStates[3],
                                              uintptr_t pinnedAddrsXor[3]) {
    // Verify consecutive 8-byte empty Objects pack back-to-back at granule
    // spacing (8 bytes, or 16 with a compressed shift of 4) without colliding
    // in allocBitmap / liveBitmap / pinBitmap. Keeping raw `prev`/`cur`/`lo` in
    // a NOINLINE frame prevents -O0 debug stack slots from conservatively
    // pinning the unpinned region.
    size_t backToBack = 0;
    for (int i = 1; i < count; i++) {
        uintptr_t prev = xorBefore[i - 1] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        uintptr_t cur = xorBefore[i] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        if (cur == prev + HELIX_ALLOC_ALIGNMENT) {
            backToBack++;
        }
    }
    assert(backToBack > 100);

    // Pin & stamp lockWord states (Lightweight=1, Contended=5, Inflated=2) on
    // three objects and verify forwarding detection never confuses them with
    // 0x3 and GC preserves their exact lockWords and classRefs in place.
    ArrayHeader *hArr = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(hArr + 1);
    for (int k = 0; k < 3; k++) {
        Object *lo = (Object *)helixLoadRef(&elems[k]);
        scalanative_GC_helix_pin(lo);
        pinnedAddrsXor[k] = (uintptr_t)lo ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        __atomic_store_n(&lo->header.lockWord, lockStates[k], __ATOMIC_RELEASE);
        uintptr_t hw = HelixObject_LoadHeaderAcquire(lo);
        assert(!HelixObject_IsForwardedWord(hw));
        assert(HelixObject_SafeRtti(lo) == emptyObjRtti);
    }
}
#endif

NOINLINE void test_compact_object_headers(void) {
    printf("[Test 10] Compact Object Headers (sizeof(ObjectHeader)=%zu)...\n",
           sizeof(ObjectHeader));
#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
    assert(sizeof(ObjectHeader) == 8);
#endif
#ifdef USES_COMPACT_CLASS_REF
    emptyObjRtti = (Rtti *)(__scalanative_class_base + 2560);
#else
    static Rtti rEmpty;
    emptyObjRtti = &rEmpty;
#endif
    memset(emptyObjRtti, 0, sizeof(Rtti));
    emptyObjRtti->size = (int32_t)sizeof(ObjectHeader);
    emptyObjRtti->refFieldOffsets = emptyObjRefOffsets;

    static _Atomic(uintptr_t) holderRoot = 0;
    scalanative_GC_add_roots(&holderRoot, &holderRoot + 1);

    const int count = 128;
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    helixStoreRef(&holderRoot, holder);
    holder = NULL;

    uintptr_t xorBefore[128];
    allocAdjacentCompactObjects((ArrayHeader *)atomic_load(&holderRoot), count,
                                xorBefore);

#if defined(SCALANATIVE_COMPACT_OBJECT_HEADER)
    uint32_t lockStates[3] = {1U, 5U, 2U};
    uintptr_t pinnedAddrsXor[3];
    verifySpacingAndPinLocks(&holderRoot, xorBefore, count, lockStates,
                             pinnedAddrsXor);
#endif

    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    ArrayHeader *afterHolder = (ArrayHeader *)helixLoadRef(&holderRoot);
    HelixAtomicRef_t *afterElems = (HelixAtomicRef_t *)(afterHolder + 1);
    int movedCount = 0;
    for (int i = 0; i < count; i++) {
        Object *o = (Object *)helixLoadRef(&afterElems[i]);
        assert(o != NULL);
        assert(HelixObject_SafeRtti(o) == emptyObjRtti);
        uintptr_t orig = xorBefore[i] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        if ((uintptr_t)o != orig) {
            movedCount++;
        }
    }
#if defined(SCALANATIVE_COMPACT_OBJECT_HEADER)
    for (int k = 0; k < 3; k++) {
        Object *lo = (Object *)helixLoadRef(&afterElems[k]);
        assert((uintptr_t)lo ==
               (pinnedAddrsXor[k] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL));
        assert(Object_LockWord(lo) == lockStates[k]);
        assert(Object_Rtti(lo) == emptyObjRtti);
        __atomic_store_n(&lo->header.lockWord, 0U, __ATOMIC_RELEASE);
    }
#endif
    assert(movedCount > 0);

    atomic_store(&holderRoot, 0);
    scalanative_GC_remove_roots(&holderRoot, &holderRoot + 1);
    printf("  PASS (hdr=%zuB, moved=%d/%d, lockWords & classRefs intact)\n",
           sizeof(ObjectHeader), movedCount, count);
}

// =============================================================================
// Test 11: Compact Strings (PR #5772) Support
//  - Polymorphic String/StringBuilder `value` (ByteArray stride=1 <-> CharArray
//  stride=2)
//  - Static off-heap Latin1 ByteArray literal references
//  - Unaligned 1-byte unsafeElemRawPtr interior pointers into both Young/Old
//    ByteArray and multi-region HUMONGOUS_CONT ByteArray across Young/Old/Full
//    GC
// =============================================================================
typedef struct MockCompactString {
    ObjectHeader header;
    ArrayHeader *value; // ByteArray (coder=0) or CharArray (coder=1)
    int32_t offset;
    int32_t count;
    int32_t cachedHashCode;
    int8_t coder;
} MockCompactString;

static int32_t compactStrRefOffsets[] = {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    (int32_t)offsetof(MockCompactString, value) | HELIX_REF_OFFSET_WIDE_BIT,
#else
    (int32_t)offsetof(MockCompactString, value),
#endif
    LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
static Rtti *compactStrRtti = NULL;

// Static off-heap Latin1 ByteArray literal (simulating GlobalSections.Strings)
typedef struct StaticLatin1Literal {
    ArrayHeader header;
    uint8_t bytes[16];
} StaticLatin1Literal;
static StaticLatin1Literal staticLatin1Arr;

static NOINLINE void setupCompactStringsRoots(
    _Atomic(uintptr_t) *latin1StrRoot, _Atomic(uintptr_t) *widenedBuilderRoot,
    _Atomic(uintptr_t) *staticStrRoot, uintptr_t *outSmallInteriorPtr,
    uintptr_t *outHumongousInteriorPtr) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // 1. Heap Latin1 Compact String (ByteArray stride=1, odd length 37)
    ArrayHeader *bArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 37, 1);
    uint8_t *bData = (uint8_t *)(bArr + 1);
    for (int i = 0; i < 37; i++)
        bData[i] = (uint8_t)('A' + (i % 26));
    MockCompactString *sLatin1 =
        (MockCompactString *)scalanative_GC_alloc_small(
            compactStrRtti, sizeof(MockCompactString));
    helixStoreRef((_Atomic(uintptr_t) *)&sLatin1->value, bArr);
    sLatin1->offset = 3;
    sLatin1->count = 29;
    sLatin1->coder = 0; // LATIN1
    helixStoreRef(latin1StrRoot, sLatin1);

    // 2. Compact StringBuilder initially holding ByteArray, then widened to
    // CharArray
    ArrayHeader *initBytes =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 16, 1);
    ((uint8_t *)(initBytes + 1))[0] = 'H';
    ((uint8_t *)(initBytes + 1))[1] = 'i';
    MockCompactString *builder =
        (MockCompactString *)scalanative_GC_alloc_small(
            compactStrRtti, sizeof(MockCompactString));
    helixStoreRef((_Atomic(uintptr_t) *)&builder->value, initBytes);
    builder->count = 2;
    builder->coder = 0;
    helixStoreRef(widenedBuilderRoot, builder);

    // 3. Static off-heap Latin1 literal String
    memset(&staticLatin1Arr, 0, sizeof(staticLatin1Arr));
    Object_SetRtti((Object *)&staticLatin1Arr, byteArrayRtti);
    staticLatin1Arr.header.length = 11;
    staticLatin1Arr.header.stride = 1;
    memcpy(staticLatin1Arr.bytes, "helix-latin1", 11);
    MockCompactString *sStatic =
        (MockCompactString *)scalanative_GC_alloc_small(
            compactStrRtti, sizeof(MockCompactString));
    helixStoreRef((_Atomic(uintptr_t) *)&sStatic->value,
                  &staticLatin1Arr.header);
    sStatic->count = 11;
    sStatic->coder = 0;
    helixStoreRef(staticStrRoot, sStatic);

    // 4. Unaligned 1-byte interior pointer (unsafeElemRawPtr at odd offset +7)
    //    with NO base pointer kept anywhere!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *onlyViaInterior =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 64, 1);
    uint8_t *iBytes = (uint8_t *)(onlyViaInterior + 1);
    for (int i = 0; i < 64; i++)
        iBytes[i] = (uint8_t)(0xA0 + i);
    *outSmallInteriorPtr = (uintptr_t)(iBytes + 7); // unaligned: & 7 != 0

    // 5. Multi-region Humongous Latin1 ByteArray (600KB > 2 x 256KB regions)
    //    referenced ONLY via an unaligned interior pointer inside
    //    HUMONGOUS_CONT!
    ArrayHeader *humBytes =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 600 * 1024, 1);
    uint8_t *hData = (uint8_t *)(humBytes + 1);
    hData[300003] = 0x5CU;
    hData[300004] = 0xE9U;                                  // Latin1 'é'
    *outHumongousInteriorPtr = (uintptr_t)(hData + 300003); // inside region+1!
}

static NOINLINE void verifyCompactStringsLive(_Atomic(uintptr_t) *csRoots,
                                              uintptr_t expectedSmallXor,
                                              uintptr_t expectedHumXor) {
    // Verify Latin1 heap String (evacuated cleanly with exact 1-byte stride)
    MockCompactString *s1 = (MockCompactString *)helixLoadRef(&csRoots[0]);
    ArrayHeader *s1Arr =
        (ArrayHeader *)helixLoadRef((_Atomic(uintptr_t) *)&s1->value);
    assert(s1->coder == 0 && s1->offset == 3 && s1->count == 29);
    assert(s1Arr->length == 37 && s1Arr->stride == 1);
    for (int i = 0; i < 37; i++) {
        assert(((uint8_t *)(s1Arr + 1))[i] == (uint8_t)('A' + (i % 26)));
    }

    // Verify widened UTF16 StringBuilder
    MockCompactString *s2 = (MockCompactString *)helixLoadRef(&csRoots[1]);
    ArrayHeader *s2Arr =
        (ArrayHeader *)helixLoadRef((_Atomic(uintptr_t) *)&s2->value);
    assert(s2->coder == 1 && s2->count == 3);
    assert(s2Arr->length == 16 && s2Arr->stride == 2);
    assert(((uint16_t *)(s2Arr + 1))[0] == 'H');
    assert(((uint16_t *)(s2Arr + 1))[1] == 'i');
    assert(((uint16_t *)(s2Arr + 1))[2] == 0x4E2DU);

    // Verify static off-heap Latin1 literal String untouched
    MockCompactString *s3 = (MockCompactString *)helixLoadRef(&csRoots[2]);
    ArrayHeader *s3Arr =
        (ArrayHeader *)helixLoadRef((_Atomic(uintptr_t) *)&s3->value);
    assert(s3Arr == &staticLatin1Arr.header);
    assert(memcmp(s3Arr + 1, "helix-latin1", 11) == 0);

    // Verify unaligned 1-byte interior pointers kept both small and Humongous
    // ByteArrays pinned & intact across Young + Old + Full STW GC!
    uint8_t *pSmall = (uint8_t *)atomic_load(&csRoots[3]);
    assert(((uintptr_t)pSmall ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL) ==
           expectedSmallXor);
    assert(pSmall[0] == (uint8_t)(0xA0 + 7));
    assert(pSmall[10] == (uint8_t)(0xA0 + 17));

    uint8_t *pHum = (uint8_t *)atomic_load(&csRoots[4]);
    assert(((uintptr_t)pHum ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL) ==
           expectedHumXor);
    assert(pHum[0] == 0x5CU && pHum[1] == 0xE9U);
}

static NOINLINE void setupCompactStringsAndMask(_Atomic(uintptr_t) *csRoots,
                                                uintptr_t *outSmallXor,
                                                uintptr_t *outHumXor) {
    uintptr_t smallInterior = 0;
    uintptr_t humInterior = 0;
    setupCompactStringsRoots(&csRoots[0], &csRoots[1], &csRoots[2],
                             &smallInterior, &humInterior);
    assert((smallInterior & 7ULL) != 0);
    assert((humInterior & 7ULL) != 0);
    atomic_store(&csRoots[3], smallInterior);
    atomic_store(&csRoots[4], humInterior);
    *outSmallXor = smallInterior ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    *outHumXor = humInterior ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
}

NOINLINE void test_compact_strings_support(void) {
    printf("[Test 11] Compact Strings (PR #5772: Latin1 ByteArray / UTF16 "
           "CharArray / unsafeElemRawPtr)...\n");
#ifdef USES_COMPACT_CLASS_REF
    charArrayRtti = (Rtti *)(__scalanative_class_base + 3072);
    compactStrRtti = (Rtti *)(__scalanative_class_base + 3584);
#else
    static Rtti rCharArr, rCompactStr;
    charArrayRtti = &rCharArr;
    compactStrRtti = &rCompactStr;
#endif
    memset(charArrayRtti, 0, sizeof(Rtti));
    charArrayRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_NONE;
    charArrayRtti->size = (int32_t)sizeof(ArrayHeader);

    memset(compactStrRtti, 0, sizeof(Rtti));
    compactStrRtti->size = (int32_t)sizeof(MockCompactString);
    compactStrRtti->refFieldOffsets = compactStrRefOffsets;

    static _Atomic(uintptr_t) csRoots[5] = {0};
    scalanative_GC_add_roots(&csRoots[0], &csRoots[5]);

    uintptr_t smallXor = 0;
    uintptr_t humXor = 0;
    setupCompactStringsAndMask(csRoots, &smallXor, &humXor);
    scrubStackFrame();

    // Promote & exercise Young GC, then widen builder from ByteArray ->
    // CharArray
    HelixCollector_CollectYoung(&helixHeap, true);
    MockCompactString *b = (MockCompactString *)helixLoadRef(&csRoots[1]);
    ArrayHeader *wideChars =
        (ArrayHeader *)scalanative_GC_alloc_array(charArrayRtti, 16, 2);
    uint16_t *cData = (uint16_t *)(wideChars + 1);
    cData[0] = 'H';
    cData[1] = 'i';
    cData[2] = 0x4E2DU; // '中' (> 0xFF triggers Latin1 -> UTF16 widening)
    helixStoreRef((_Atomic(uintptr_t) *)&b->value, wideChars);
    b->count = 3;
    b->coder = 1; // UTF16
    b = NULL;
    wideChars = NULL;

    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    verifyCompactStringsLive(csRoots, smallXor, humXor);

    // Drop Humongous interior pointer -> next Old GC reclaims the 600KB
    // ByteArray!
    uint32_t humBeforeDrop = atomic_load(&helixHeap.humongousRegionCount);
    assert(humBeforeDrop >= 3);
    memset((void *)csRoots, 0, sizeof(csRoots));
    scalanative_GC_remove_roots(&csRoots[0], &csRoots[5]);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load(&helixHeap.humongousRegionCount) < humBeforeDrop);

    printf("  PASS (Latin1 1B stride, UTF16 widening, static literal & "
           "unaligned interior ptrs verified)\n");
}

// =============================================================================
// Test 12: PR #5082 Signal Classification & Background WeakRef Callback Safety
// =============================================================================
static NOINLINE void setupAsyncWeakRef(_Atomic(uintptr_t) *wrRoot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    scalanative_GC_helix_pin(wr);
    helixStoreRef(wrRoot, wr);

    // Dead young referent in a separate unpinned young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *ephemeral = allocNode(424242);
    helixRawStoreField(&wr->referent, ephemeral);
}

NOINLINE void test_pr5082_signals_and_async_weakref_callback(void) {
    printf("[Test 12] PR #5082 Signal Classification & Async WeakRef Callback "
           "Safety...\n");

#ifndef _WIN32
    // 1. Hardware permission faults must be accepted; SEGV_MAPERR & software
    // signals (SI_USER / SI_QUEUE) must NEVER be misclassified as safepoints.
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SEGV_ACCERR) ==
           true);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SEGV_MAPERR) ==
           false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SI_USER) ==
           false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SI_QUEUE) ==
           false);
#ifdef __APPLE__
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_ADRERR) ==
           true);
#if defined(__aarch64__)
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_ADRALN) ==
           true);
#else
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_ADRALN) ==
           false);
#endif
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_OBJERR) ==
           false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, 0) == false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, SI_USER) == false);
#endif
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGINT, SEGV_ACCERR) ==
           false);
#endif

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS)
    // End-to-end hardware trap test: a mutator polling ONLY the trap page
    // `*(void *volatile *)scalanative_GC_yieldpoint_trap` must fault via
    // SEGV_ACCERR / BUS_ADRERR, pass HelixSynchronizer_IsAccessPermissionFault,
    // enter Synchronizer_yield via SafepointPollTrampoline, and resume cleanly.
    {
        extern void **scalanative_GC_yieldpoint_trap;
        assert(scalanative_GC_yieldpoint_trap != NULL);
        // Perform one disarm-mode poll directly on current mutator first.
        (void)*(void *volatile *)scalanative_GC_yieldpoint_trap;
    }
#endif

    // 2. Non-mutator background GC (`callerIsMutator = false`) must clear dead
    // WeakReferences and arm `weakRefsCollectedPending`, WITHOUT invoking the
    // managed callback inline on the non-mutator thread; the next mutator
    // allocation must deliver the callback cleanly on the mutator thread.
    scalanative_GC_set_weak_references_collected_callback(testWeakCallback);
    atomic_store(&weakCallbackCount, 0);
    atomic_store(&helixHeap.weakRefsCollectedPending, false);

    static _Atomic(uintptr_t) asyncWrRoot = 0;
    scalanative_GC_add_roots(&asyncWrRoot, &asyncWrRoot + 1);
    setupAsyncWeakRef(&asyncWrRoot);
    scrubStackFrame();

    // Simulate background coordinator thread (`callerIsMutator = false`):
    // temporarily switch self to Unmanaged at safepoint so
    // `AcquireBlocking(false)` sees 0 active mutators and runs Young GC as a
    // pure non-mutator caller.
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    bool ran =
        HelixCollector_CollectYoung(&helixHeap, /*callerIsMutator=*/false);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(ran);

    TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&asyncWrRoot);
    assert(helixRawLoadField(&wr->referent) == NULL);
    // Callback MUST NOT have run on `callerIsMutator=false`!
    assert(atomic_load(&weakCallbackCount) == 0);
    assert(atomic_load(&helixHeap.weakRefsCollectedPending) == true);

    // Next mutator allocation delivers the deferred callback on the mutator!
    TestNode *trigger = allocNode(909090);
    assert(trigger != NULL);
    assert(atomic_load(&weakCallbackCount) == 1);
    assert(atomic_load(&helixHeap.weakRefsCollectedPending) == false);

    atomic_store(&asyncWrRoot, 0);
    scalanative_GC_remove_roots(&asyncWrRoot, &asyncWrRoot + 1);
    scalanative_GC_set_weak_references_collected_callback(NULL);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);
    printf("  PASS (SEGV_ACCERR/BUS_ACCERR strict filter & mutator-only "
           "WeakRef callback verified)\n");
}

// =============================================================================
// Test 13: PR #5766 Lock-Free Mutator Admission Under Concurrent GC Storms
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#define ADMIT_STRESS_THREADS 4
#define ADMIT_STRESS_ITERS 8000
static atomic_uint_fast64_t admitTransitionsDone = 0;

static void *admitStressWorker(void *arg) {
    int tid = (int)(intptr_t)arg;
    for (int i = 0; i < ADMIT_STRESS_ITERS; i++) {
        // Hold a live object on the C stack across @blocking Unmanaged ->
        // lock-free Admit(Managed) transitions while concurrent Young & Old GCs
        // repeatedly stop the world.
        volatile TestNode *liveOnStack =
            allocNode(880000ULL + (uint64_t)tid * 10000ULL + (uint64_t)i);

        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        // Simulate short non-managed @blocking I/O work and verify any stray
        // scalanative_GC_yield() while Unmanaged is a race-free no-op.
        atomic_signal_fence(memory_order_seq_cst);
        scalanative_GC_yield();
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

        verifyNode((TestNode *)liveOnStack,
                   880000ULL + (uint64_t)tid * 10000ULL + (uint64_t)i);
        atomic_fetch_add_explicit(&admitTransitionsDone, 1,
                                  memory_order_relaxed);
    }
    return NULL;
}

NOINLINE void test_pr5766_lockfree_mutator_admit(void) {
    printf("[Test 13] PR #5766 Lock-Free Mutator Admission (%d threads x %d "
           "@blocking transitions)...\n",
           ADMIT_STRESS_THREADS, ADMIT_STRESS_ITERS);
    atomic_store(&admitTransitionsDone, 0);

    // 1. Deterministic edge-case checks for PR #5766 / #5834 tag &
    //    signal-reentrancy (quiesce bg GC first so stopThreads == false is
    //    guaranteed while verifying lock-free paths under LockWrite):
    quiesceBgGcBegin();
    assert(!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_acquire));
    HelixMutatorThreads_LockWrite();
    // (a) Tagged stackTop in Unmanaged state must NOT count as at-safepoint,
    //     and GetStackTop must strip bit 0.
    volatile word_t dummyStackSlot = 0;
    intptr_t alignedSp = (intptr_t)&dummyStackSlot;
    assert((alignedSp & HELIX_MUTATOR_ADMITTING_TAG) == 0);
    atomic_store(&currentMutatorThread->stackTop,
                 alignedSp | HELIX_MUTATOR_ADMITTING_TAG);
    atomic_store(&currentMutatorThread->state, GC_MutatorThreadState_Unmanaged);
    assert(!HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    assert(HelixMutatorThread_GetStackTop(currentMutatorThread, false) ==
           (word_t **)alignedSp);

    // (b) Lock-free fast path with a valid untagged stackTop (`stopThreads ==
    //     false`) must transition Unmanaged -> Managed WITHOUT touching
    //     mutatorThreadsLock (proven because we currently hold LockWrite).
    atomic_store(&currentMutatorThread->stackTop, alignedSp);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load(&currentMutatorThread->state) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load(&currentMutatorThread->stackTop) == 0);

    // (c) Signal-admitted state (`state == Managed && stackTop == 0`) must
    //     return immediately without touching mutatorThreadsLock.
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load(&currentMutatorThread->state) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load(&currentMutatorThread->stackTop) == 0);
    HelixMutatorThreads_UnlockWrite();

    // (d) Interrupted `state == Unmanaged && stackTop == 0` fallback publishes
    //     a valid safepoint snapshot before taking LockWrite (no AB-BA
    //     deadlock with any STW coordinator holding LockRead).
    atomic_store(&currentMutatorThread->state, GC_MutatorThreadState_Unmanaged);
    atomic_store(&currentMutatorThread->stackTop, 0);
    assert(!HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load(&currentMutatorThread->state) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load(&currentMutatorThread->stackTop) == 0);

    // (e) `scalanative_GC_yield()` called while `Unmanaged` with both
    //     `HELIX_SP_ACTION_STOP` and `stopThreads` raised must enter
    //     `helixYieldSlow` and be a strict no-op (preserving `state ==
    //     Unmanaged` and `stackTop` without entering `Synchronizer_yield`).
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    intptr_t savedUnmanagedTop = atomic_load_explicit(
        &currentMutatorThread->stackTop, memory_order_acquire);
    assert(savedUnmanagedTop != 0);
    HelixSynchronizer_SetActionBit(HELIX_SP_ACTION_STOP);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, true,
                          memory_order_release);
    scalanative_GC_yield();
    atomic_store_explicit(&HelixSynchronizer_stopThreads, false,
                          memory_order_release);
    HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_STOP);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Unmanaged);
    assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                memory_order_acquire) == savedUnmanagedTop);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                memory_order_acquire) == 0);
    quiesceBgGcEnd();

    pthread_t workers[ADMIT_STRESS_THREADS];
    for (int i = 0; i < ADMIT_STRESS_THREADS; i++) {
        int rc = scalanative_GC_pthread_create(
            &workers[i], NULL, admitStressWorker, (void *)(intptr_t)i);
        assert(rc == 0);
    }

    // Concurrently force repeated Young & Old STW+concurrent collections while
    // workers execute 32,000 lock-free Unmanaged -> Managed admissions.
    uint64_t target = (uint64_t)ADMIT_STRESS_THREADS * ADMIT_STRESS_ITERS;
    uint32_t forcedCycles = 0;
    while (atomic_load_explicit(&admitTransitionsDone, memory_order_relaxed) <
           target) {
        if ((forcedCycles & 3U) == 3U) {
            HelixCollector_CollectOld(&helixHeap, true);
        } else {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        forcedCycles++;
    }

    for (int i = 0; i < ADMIT_STRESS_THREADS; i++) {
        pthread_join(workers[i], NULL);
    }
    assert(atomic_load(&admitTransitionsDone) == target);
    printf("  PASS (transitions=%llu, concurrentForcedGCs=%u, 0 Managed leaks "
           "during STW)\n",
           (unsigned long long)target, forcedCycles);
}
#endif

// =============================================================================
// Test 14: PR #5792 Cache-Line Alignment, Lazy Startup, WorkStack Split & OOM
// =============================================================================
static uintptr_t oomOtherSlice = 0;

// What another thread's refill does: claim the memory behind the slice that
// this thread allocates from.
static void claimSliceBehindOwnBuffer(void) {
    HelixRegion *r = &helixHeap.regions[currentMutatorThread->tlab.regionId];
    oomOtherSlice = atomic_fetch_add(&r->top, HELIX_ALLOC_BITMAP_WORD_BYTES);
    // Match real TLAB refill (`HelixHeap_RefillTlab`): zero any stale bytes
    // from prior region lifecycles before publishing the `allocBitmap` anchor
    // so `materializeYoungRegionBitmapLocked` sees `h == 0` instead of stale
    // payload bytes.
    memset((void *)oomOtherSlice, 0, HELIX_ALLOC_BITMAP_WORD_BYTES);
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, oomOtherSlice));
}

NOINLINE void test_pr5792_alignment_workstack_and_recoverable_oom(void) {
    printf("[Test 14] PR #5792 Cache-Line Isolation, Lazy Init, Half-Chunk "
           "WorkStack & Recoverable OOM...\n");
    assert(startupLazyInvariantsVerified);
    // By Test 14, both Young GC and Old Group GC have run and lazily mapped
    // their metadata tables:
    assert(atomic_load(&helixHeap.youngMetadataReady));
    assert(atomic_load(&helixHeap.oldMetadataReady));
    assert(helixHeap.cardSnapshot != NULL);
    assert(helixHeap.liveBitmap.words != NULL);
    assert(helixHeap.crdt.entries != NULL);

    // 1. Verify HelixLocalStack 128-item half-chunk overflow splitting &
    //    emptyCache reuse preserve 100% of items without loss or duplication:
    HelixWorkQueue q;
    HelixWorkQueue_Init(&q);
    HelixLocalStack ls;
    HelixLocalStack_Init(&ls, &q);
    enum { N_ITEMS = 1000 };
    uint8_t seen[N_ITEMS];
    memset(seen, 0, sizeof(seen));
    for (uintptr_t i = 1; i <= N_ITEMS; i++) {
        HelixLocalStack_Push(&ls, (void *)i);
    }
    // Half-chunk splitting must have exposed multiple 128-item chunks to `q`
    // while keeping local items in `ls.cur`:
    assert(HelixWorkQueue_ChunkCount(&q) >= 6);
    assert(ls.cur != NULL && ls.cur->count > 0);

    size_t popped = 0;
    void *it;
    while ((it = HelixLocalStack_Pop(&ls)) != NULL) {
        uintptr_t v = (uintptr_t)it;
        assert(v >= 1 && v <= N_ITEMS);
        assert(seen[v - 1] == 0);
        seen[v - 1] = 1;
        popped++;
    }
    assert(popped == N_ITEMS);
    HelixLocalStack_Flush(&ls);
    assert(ls.cur == NULL && ls.emptyCache == NULL);
    assert(HelixWorkQueue_IsEmpty(&q));
    HelixWorkQueue_Destroy(&q);

    // 1b. Single-item pushes must share the open chunk instead of allocating
    //     one 256-entry chunk per item:
    HelixWorkQueue q1;
    HelixWorkQueue_Init(&q1);
    enum { N_SINGLE = 600 };
    for (uintptr_t i = 1; i <= N_SINGLE; i++) {
        void *item = (void *)i;
        HelixWorkQueue_PushItems(&q1, &item, 1);
    }
    assert(HelixWorkQueue_ChunkCount(&q1) <= 3);
    size_t singlePopped = 0;
    uintptr_t singleSum = 0;
    HelixWorkChunk *singleChunk;
    while ((singleChunk = HelixWorkQueue_PopChunk(&q1)) != NULL) {
        for (size_t i = 0; i < singleChunk->count; i++) {
            singleSum += (uintptr_t)singleChunk->items[i];
        }
        singlePopped += singleChunk->count;
        HelixWorkQueue_RecycleChunk(&q1, singleChunk);
    }
    assert(singlePopped == N_SINGLE);
    assert(singleSum == (uintptr_t)N_SINGLE * (N_SINGLE + 1) / 2);
    assert(HelixWorkQueue_IsEmpty(&q1));
    // Partial open chunk must be visible to IsEmpty/Clear and recycled cleanly.
    void *oneItem = (void *)1;
    HelixWorkQueue_PushItems(&q1, &oneItem, 1);
    assert(!HelixWorkQueue_IsEmpty(&q1));
    HelixWorkQueue_Clear(&q1);
    assert(HelixWorkQueue_IsEmpty(&q1));
    HelixWorkQueue_Destroy(&q1);

    // 2. Verify recoverable OutOfMemoryError on oversized allocation, emergency
    //    reserve refill on next collection, array size_t overflow, and fallback
    //    sharing when reserve is already claimed:
    jmp_buf env;
    oomCatchBuf = &env;

    // (a) Oversized large allocation (> 32 MB maxHeap) allocates fresh OOM in
    //     emergency reserve instead of aborting process:
    oomCaughtError = NULL;
    oomCaughtWasFallback = true;
    if (setjmp(env) == 0) {
        (void)scalanative_GC_alloc_large(nodeRtti, 128ULL * 1024ULL * 1024ULL);
        assert(!"oversized scalanative_GC_alloc_large should have thrown OOM");
    }
    void *firstOom = oomCaughtError;
    assert(firstOom != NULL);
    assert(!oomCaughtWasFallback);
    assert(HelixHeap_ContainsPtr(&helixHeap, firstOom));

    // (b) 64-bit array size overflow (`SIZE_MAX` elements) triggers collection
    //     which refills the emergency reserve and throws a distinct fresh OOM:
    oomCaughtError = NULL;
    oomCaughtWasFallback = true;
    if (setjmp(env) == 0) {
        (void)scalanative_GC_alloc_array(objArrayRtti, SIZE_MAX / 2, 8);
        assert(!"overflowing scalanative_GC_alloc_array should have thrown");
    }
    void *secondOom = oomCaughtError;
    assert(secondOom != NULL);
    assert(!oomCaughtWasFallback);
    assert(secondOom != firstOom);
    assert(HelixHeap_ContainsPtr(&helixHeap, secondOom));

    // (c) Direct HelixHeap_ThrowOutOfMemory while reserve is still claimed (no
    //     intervening GC refill) falls back to preallocated fallback sentinel:
    assert(atomic_load(&helixHeap.emergencyClaimed));
    oomCaughtError = NULL;
    oomCaughtWasFallback = false;
    if (setjmp(env) == 0) {
        HelixHeap_ThrowOutOfMemory(&helixHeap);
        assert(!"HelixHeap_ThrowOutOfMemory should not return");
    }
    assert(oomCaughtWasFallback);
    assert(oomCaughtError == (void *)&mockFallbackOomSentinel);

    oomCatchBuf = NULL;

    // Subsequent normal collection refills the emergency reserve cleanly:
    scalanative_GC_collect();
    assert(atomic_load(&helixHeap.emergencyRegionId) != UINT32_MAX);
    assert(!atomic_load(&helixHeap.emergencyClaimed));
    TestNode *afterOom = allocNode(990001ULL);
    verifyNode(afterOom, 990001ULL);

    // (d) Another thread allocates from the same region while the error is
    //     created. Giving back the unused end of the slice must not take the
    //     memory of that thread back with it:
    oomCatchBuf = &env;
    oomCaughtError = NULL;
    oomCaughtWasFallback = true;
    oomOtherSlice = 0;
    oomWhileCreatingError = claimSliceBehindOwnBuffer;
    if (setjmp(env) == 0) {
        HelixHeap_ThrowOutOfMemory(&helixHeap);
        assert(!"HelixHeap_ThrowOutOfMemory should not return");
    }
    oomWhileCreatingError = NULL;
    oomCatchBuf = NULL;
    assert(!oomCaughtWasFallback);
    assert(oomOtherSlice != 0);
    uint32_t sharedId = HelixHeap_RegionIndex(&helixHeap, oomOtherSlice);
    assert(sharedId ==
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oomCaughtError));
    assert(atomic_load(&helixHeap.regions[sharedId].top) ==
           oomOtherSlice + HELIX_ALLOC_BITMAP_WORD_BYTES);
    scalanative_GC_collect();

    printf("  PASS (align=%dB, 0-GC lazy init, half-chunk split %d/%d, "
           "recoverable OOM + reserve refill + fallback)\n",
           HELIX_CACHE_LINE_SIZE, (int)popped, N_ITEMS);
}

// =============================================================================
// Test 15: Out-of-STW Lazy Slice Zeroing (dirtyLimit), Physical Decay &
//          In-Place Tenuring of Pinned Young Regions
// =============================================================================
static NOINLINE uint32_t setupPinnedYoungWithChild(_Atomic(uintptr_t) *rootSlot,
                                                   uintptr_t *outChildOrigXor) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pinnedParent = allocNode(151501ULL);
    scalanative_GC_helix_pin(pinnedParent);
    uint32_t parentRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedParent);
    assert(atomic_load(&helixHeap.regions[parentRegion].state) ==
           HELIX_REGION_YOUNG);
    assert(atomic_load(&helixHeap.regions[parentRegion].permanentPinCount) ==
           1);

    // Put child in a separate unpinned Young region so Young GC evacuates
    // child while tenuring pinnedParent's region in-place to HELIX_REGION_OLD.
    // Mask child's raw address on the caller's stack so conservative stack
    // scanning does not cycle-pin childRegion.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *child = allocNode(151502ULL);
    uint32_t childRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
    assert(childRegion != parentRegion);
    *outChildOrigXor = (uintptr_t)child ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->next, child);
    helixStoreRef(rootSlot, pinnedParent);
    return parentRegion;
}

static NOINLINE void verifyPinnedTenuredAndChild(_Atomic(uintptr_t) *rootSlot,
                                                 uint32_t parentRegion,
                                                 uintptr_t childOrigXor) {
    assert(atomic_load(&helixHeap.regions[parentRegion].state) ==
           HELIX_REGION_OLD);
    TestNode *parentAfter = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(parentAfter, 151501ULL);
    TestNode *childAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentAfter->next);
    verifyNode(childAfter, 151502ULL);
    assert((uintptr_t)childAfter !=
           (childOrigXor ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL));
}

NOINLINE void test_lazy_slice_zeroing_and_pinned_young_tenuring(void) {
    printf("[Test 15] Lazy Slice Zeroing (dirtyLimit), Physical Decay & "
           "In-Place Pinned Young Tenuring...\n");
    dirtyAndDiscardLifecycles();
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);

    static _Atomic(uintptr_t) pinnedRoot = 0;
    scalanative_GC_add_roots(&pinnedRoot, &pinnedRoot + 1);
    uintptr_t childOrigXor = 0;
    uint32_t parentRegion =
        setupPinnedYoungWithChild(&pinnedRoot, &childOrigXor);
    scrubStackFrame();

    HelixCollector_CollectYoung(&helixHeap, true);

    // Pinned Young region must promote in-place to HELIX_REGION_OLD so it never
    // causes csetCount=0 Young GC thrashing, while its unpinned Young child was
    // evacuated and updated via parallel card scanning.
    verifyPinnedTenuredAndChild(&pinnedRoot, parentRegion, childOrigXor);

    // Drop pinnedRoot -> Old GC must clear permanentPinCount and reclaim it.
    atomic_store(&pinnedRoot, 0);
    scalanative_GC_remove_roots(&pinnedRoot, &pinnedRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load(&helixHeap.regions[parentRegion].permanentPinCount) ==
           0);

    printf(
        "  PASS (multi-lifecycle zeroing + decay + in-place pinned Young->Old "
        "tenuring verified)\n");
}

// =============================================================================
// Test 16: Intra-Group Cycle-Pinned Old Region Peer Reference Updating
// =============================================================================
// Reproduces the exact Phase 3/4 edge case where R_src and R_dst are placed in
// the SAME Old Group g during Phase 2, then R_src is skipped out of CSET_OLD
// at Init-Group-g due to conservative root pinning while R_dst is evacuated
// and reclaimed. groupRSets[g] MUST include intra-group cross-region cards so
// Phase 4.3 updates R_src -> R_dst pointers before R_dst is freed.
static NOINLINE void captureOldPairRegions(_Atomic(uintptr_t) *rootSlot,
                                           uint32_t *outSrcRegion,
                                           uint32_t *outDstRegion,
                                           uintptr_t *outChildOrigXor) {
    TestNode *p = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(p, 161601ULL);
    TestNode *c = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&p->next);
    verifyNode(c, 161602ULL);
    *outSrcRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p);
    *outDstRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c);
    *outChildOrigXor = (uintptr_t)c ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    // Clear parent's card so Phase 4.3 relies strictly on CRDT -> groupRSets[g]
    // (NOT oldDeltaCards) to discover parent -> child.
    size_t pCard = HelixHeap_CardIndex(&helixHeap, (uintptr_t)p);
    helixHeap.cardTable[pCard] = 0;
}

static NOINLINE void verifyIntraGroupUpdated(_Atomic(uintptr_t) *rootSlot,
                                             uint32_t srcRegion,
                                             uint32_t dstRegion,
                                             uintptr_t childOrigXor) {
    TestNode *p = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(p, 161601ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p) == srcRegion);
    TestNode *c = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&p->next);
    verifyNode(c, 161602ULL);
    uintptr_t origChild = childOrigXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    assert((uintptr_t)c != origChild);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c) != dstRegion);
}

static NOINLINE void allocAndAttachChild(_Atomic(uintptr_t) *rootSlot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pCur = (TestNode *)helixLoadRef(rootSlot);
    TestNode *c0 = allocNode(161602ULL);
    helixStoreRef((HelixAtomicRef_t *)&pCur->next, c0);
}

NOINLINE void test_intragroup_pinned_old_region_updates_peer_refs(void) {
    printf("[Test 16] Intra-Group Pinned Old Region Peer Reference "
           "Updating...\n");
    static _Atomic(uintptr_t) intraGroupRoot = 0;
    scalanative_GC_add_roots(&intraGroupRoot, &intraGroupRoot + 1);

    // Promote parent and child into two distinct unpinned Old regions.
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        TestNode *p0 = allocNode(161601ULL);
        helixStoreRef(&intraGroupRoot, p0);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    // p0 is cycle-pinned during Young GCs by intraGroupRoot, so in-place
    // tenuring promotes p0's region to OLD after HELIX_PROMOTION_AGE cycles.
    // Now allocate child in a fresh Young region (in a NOINLINE frame so child
    // is never left on our stack), store into parent, and promote child into a
    // SECOND distinct Old region via 2 Young GCs.
    allocAndAttachChild(&intraGroupRoot);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    uint32_t srcRegion = 0, dstRegion = 0;
    uintptr_t childOrigXor = 0;
    captureOldPairRegions(&intraGroupRoot, &srcRegion, &dstRegion,
                          &childOrigXor);
    assert(atomic_load(&helixHeap.regions[srcRegion].state) ==
           HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[dstRegion].state) ==
           HELIX_REGION_OLD);
    assert(srcRegion != dstRegion);
    assert(atomic_load(&helixHeap.regions[srcRegion].permanentPinCount) == 0);
    assert(atomic_load(&helixHeap.regions[dstRegion].permanentPinCount) == 0);
    scrubStackFrame();

    // CollectOld places both low-occupancy unpinned Old regions into Group 0.
    // Init-Group-0 cycle-pins srcRegion (via intraGroupRoot) while arming
    // dstRegion in CSET_OLD. Phase 4.3 must update parent->next to dstRegion's
    // To-Space copy via groupRSets[0] before Finish-Group-0 reclaims dstRegion.
    HelixCollector_CollectOld(&helixHeap, true);
    // Verify dstRegion was reclaimed immediately after CollectOld (before
    // dirtyAndDiscardLifecycles recycles the free list and may re-promote it).
    assert(atomic_load(&helixHeap.regions[dstRegion].state) ==
           HELIX_REGION_FREE);

    // Overwrite freed regions with fresh allocations to catch any dangling ref.
    dirtyAndDiscardLifecycles();
    verifyIntraGroupUpdated(&intraGroupRoot, srcRegion, dstRegion,
                            childOrigXor);

    atomic_store(&intraGroupRoot, 0);
    scalanative_GC_remove_roots(&intraGroupRoot, &intraGroupRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    printf("  PASS (intra-group pinned R%u -> evacuated R%u reference updated "
           "cleanly)\n",
           srcRegion, dstRegion);
}

// =============================================================================
// Test: Size-Specialized Small Allocations (8..80B), Stride-Specialized Arrays,
//       Sentinel TLAB Unattached Fallback, and Prefix-Zeroing copy_of_prim
// =============================================================================
NOINLINE void test_size_specialized_alloc_and_copy_of_prim(void) {
    printf(
        "[Test 126] Size-Specialized Small Allocations (8..80B), Stride Arrays "
        "& copy_of_prim...\n");
    static int32_t leafOffsets[] = {LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
    static const size_t kSizes[10] = {8U,  16U, 24U, 32U, 40U,
                                      48U, 56U, 64U, 72U, 80U};
    typedef void *(*SmallAllocFn)(void *);
    static const SmallAllocFn kFns[10] = {
        scalanative_GC_helix_alloc_small_8,
        scalanative_GC_helix_alloc_small_16,
        scalanative_GC_helix_alloc_small_24,
        scalanative_GC_helix_alloc_small_32,
        scalanative_GC_helix_alloc_small_40,
        scalanative_GC_helix_alloc_small_48,
        scalanative_GC_helix_alloc_small_56,
        scalanative_GC_helix_alloc_small_64,
        scalanative_GC_helix_alloc_small_72,
        scalanative_GC_helix_alloc_small_80,
    };

#ifdef USES_COMPACT_CLASS_REF
    extern char __scalanative_class_base[];
    Rtti *szRttis[10];
    for (size_t i = 0U; i < 10U; i++) {
        szRttis[i] = (Rtti *)(__scalanative_class_base + 12800U + i * 512U);
        memset(szRttis[i], 0, sizeof(Rtti));
    }
#else
    static Rtti szRttiStorage[10];
    Rtti *szRttis[10];
    for (size_t i = 0U; i < 10U; i++) {
        szRttis[i] = &szRttiStorage[i];
        memset(szRttis[i], 0, sizeof(Rtti));
    }
#endif
    for (size_t i = 0U; i < 10U; i++) {
        Object_SetRtti((Object *)szRttis[i], nodeRtti);
        size_t sz =
            kSizes[i] < sizeof(ObjectHeader) ? sizeof(ObjectHeader) : kSizes[i];
        szRttis[i]->size = (int32_t)sz;
        szRttis[i]->refFieldOffsets = leafOffsets;
    }

    static HelixAtomicRef_t roots[16];
    memset(roots, 0, sizeof(roots));
    scalanative_GC_add_roots(&roots[0], &roots[16]);

    // 1. Cold-TLAB slow-path refill + warm-TLAB bump across all 10 sizes
    //    (including `small_8` under 16B `USES_SEPARATE_LOCKWORD` headers).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    size_t startIdx = 0U;
    for (size_t round = 0U; round < 3U; round++) {
        for (size_t i = startIdx; i < 10U; i++) {
            uint8_t *obj = (uint8_t *)kFns[i](szRttis[i]);
            assert(obj != NULL);
            assert(Object_Rtti((const Object *)obj) == szRttis[i]);
#ifdef USES_LOCKWORD
            assert(Object_LockWord((const Object *)obj) == 0U);
#endif
            for (size_t b = sizeof(ObjectHeader); b < kSizes[i]; b++) {
                assert(obj[b] == 0U);
                obj[b] = (uint8_t)(0xA0U + i + (b & 7U));
            }
            helixStoreRef(&roots[i], obj);
        }
    }

    // 2. Stride-specialized array allocators (1, 2, 4, 8) + pinned BlobArray.
    ArrayHeader *a1 =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 37U);
    ArrayHeader *a2 =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_2(charArrayRtti, 19U);
    ArrayHeader *a4 =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_4(byteArrayRtti, 23U);
    ArrayHeader *a8 =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_8(byteArrayRtti, 17U);
    ArrayHeader *blob = (ArrayHeader *)scalanative_GC_helix_alloc_blob_array(
        blobArrayRtti, 64U);
    assert(a1->length == 37 && a1->stride == 1 &&
           Object_Rtti((Object *)a1) == byteArrayRtti);
    assert(a2->length == 19 && a2->stride == 2 &&
           Object_Rtti((Object *)a2) == charArrayRtti);
    assert(a4->length == 23 && a4->stride == 4 &&
           Object_Rtti((Object *)a4) == byteArrayRtti);
    assert(a8->length == 17 && a8->stride == 8 &&
           Object_Rtti((Object *)a8) == byteArrayRtti);
    assert(blob->length == 64 && blob->stride == 1 &&
           Object_Rtti((Object *)blob) == blobArrayRtti);
    uint32_t blobReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)blob);
    assert(atomic_load(&helixHeap.regions[blobReg].permanentPinCount) > 0U);
    blob->stride = -64; // valid BlobArray scannableLimit encoding
    helixStoreRef(&roots[10], a1);
    helixStoreRef(&roots[11], a2);
    helixStoreRef(&roots[12], a4);
    helixStoreRef(&roots[13], a8);
    helixStoreRef(&roots[14], blob);

    // Survive Young + Old GC cycles and verify payloads + headers remain exact.
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    for (size_t i = startIdx; i < 10U; i++) {
        const uint8_t *obj = (const uint8_t *)helixLoadRef(&roots[i]);
        assert(obj != NULL && Object_Rtti((const Object *)obj) == szRttis[i]);
        for (size_t b = sizeof(ObjectHeader); b < kSizes[i]; b++) {
            assert(obj[b] == (uint8_t)(0xA0U + i + (b & 7U)));
        }
    }

    // 3. Dirty young regions first, then exercise
    // `scalanative_GC_helix_copy_of_prim`
    //    across:
    //    (a) small TLAB fast path (< 2 KiB) with zero-extended tail,
    //    (b) medium direct-Young prefix-skip path (>= 2 KiB .. 32 KiB) ensuring
    //        copied prefix matches AND expanded tail is strictly zeroed even on
    //        recycled dirty regions,
    //    (c) simulated concurrent Old evacuation (`evacActive == 1`) with a
    //        forwarded source array.
    dirtyAndDiscardLifecycles();
    ArrayHeader *srcSmall =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 120U);
    uint8_t *srcSmallBytes = (uint8_t *)(srcSmall + 1);
    for (size_t k = 0U; k < 120U; k++) {
        srcSmallBytes[k] = (uint8_t)((k * 7U + 3U) & 0xFFU);
    }
    ArrayHeader *dstSmall = (ArrayHeader *)scalanative_GC_helix_copy_of_prim(
        byteArrayRtti, srcSmall, 10U, 90U, 160U, 1U);
    assert(dstSmall->length == 160 && dstSmall->stride == 1);
    const uint8_t *dstSmallBytes = (const uint8_t *)(dstSmall + 1);
    for (size_t k = 0U; k < 90U; k++) {
        assert(dstSmallBytes[k] == (uint8_t)(((k + 10U) * 7U + 3U) & 0xFFU));
    }
    for (size_t k = 90U; k < 160U; k++) {
        assert(dstSmallBytes[k] == 0U);
    }

    // Poison recycled Young regions with `0xFF` (whose low 3 bits `0x7` equal
    // `HELIX_LOCKWORD_EVAC_SYNC`, unlike `0xCD` whose `0x5` matches a valid
    // contended lightweight lock state) so any skipped `ObjectHeader.lockWord`
    // clear under `USES_SEPARATE_LOCKWORD` is deterministically caught.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int p = 0; p < 15; p++) {
        ArrayHeader *poison = (ArrayHeader *)scalanative_GC_helix_alloc_array_1(
            byteArrayRtti, 8000U);
        memset(poison + 1, 0xFF, 8000U);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    // Medium direct-Young copy (12 KiB -> 20 KiB) over 0xFF-dirty recycled
    // memory:
    ArrayHeader *srcMed = (ArrayHeader *)scalanative_GC_helix_alloc_array_4(
        byteArrayRtti, 3072U); // 12 KiB payload
    uint32_t *srcMedWords = (uint32_t *)(srcMed + 1);
    for (size_t k = 0U; k < 3072U; k++) {
        srcMedWords[k] = (uint32_t)(0x5A000000U ^ (k * 131U));
    }
    helixStoreRef(&roots[15], srcMed);
    ArrayHeader *dstMed = (ArrayHeader *)scalanative_GC_helix_copy_of_prim(
        byteArrayRtti, helixLoadRef(&roots[15]), 128U, 2800U, 5120U, 4U);
    assert(dstMed->length == 5120 && dstMed->stride == 4);
#ifdef USES_LOCKWORD
    assert(Object_LockWord((const Object *)dstSmall) == 0U);
    assert(Object_LockWord((const Object *)dstMed) == 0U);
#endif
    const uint32_t *dstMedWords = (const uint32_t *)(dstMed + 1);
    for (size_t k = 0U; k < 2800U; k++) {
        assert(dstMedWords[k] == (uint32_t)(0x5A000000U ^ ((k + 128U) * 131U)));
    }
    for (size_t k = 2800U; k < 5120U; k++) {
        assert(dstMedWords[k] == 0U);
    }
    helixStoreRef(&roots[15], dstMed);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    dstMed = (ArrayHeader *)helixLoadRef(&roots[15]);
#ifdef USES_LOCKWORD
    assert(Object_LockWord((const Object *)dstMed) == 0U);
#endif
    dstMedWords = (const uint32_t *)(dstMed + 1);
    assert(dstMedWords[0] == (uint32_t)(0x5A000000U ^ (128U * 131U)));
    assert(dstMedWords[2799] ==
           (uint32_t)(0x5A000000U ^ ((2799U + 128U) * 131U)));
    assert(dstMedWords[2800] == 0U && dstMedWords[5119] == 0U);

    // 4. Sentinel TLAB fallback when `currentMutatorThread == NULL`:
    //    temporarily clear `HelixMutator_SetCurrent(NULL)` and verify
    //    `helixEmptyTlabSentinel` cleanly falls through to slow path without
    //    dereferencing NULL, then restore `self`.
    MutatorThread *savedSelf = currentMutatorThread;
    assert(savedSelf != NULL);
    HelixMutator_SetCurrent(NULL);
    assert(helixCurrentTlab == &helixEmptyTlabSentinel);
    if (sizeof(ObjectHeader) <= 24U) {
        uint8_t *unattachedObj =
            (uint8_t *)scalanative_GC_helix_alloc_small_24(szRttis[2]);
        assert(unattachedObj != NULL);
        assert(Object_Rtti((const Object *)unattachedObj) == szRttis[2]);
    }
    size_t unattachedArrBytes = Helix_AlignUp(
        sizeof(ArrayHeader) + 4U * sizeof(int32_t), HELIX_ALLOC_ALIGNMENT);
    ArrayHeader *unattachedArr =
        (ArrayHeader *)scalanative_GC_helix_alloc_small_array(
            byteArrayRtti, unattachedArrBytes, 4, 4);
    assert(unattachedArr != NULL && unattachedArr->length == 4 &&
           unattachedArr->stride == 4 &&
           Object_Rtti((const Object *)unattachedArr) == byteArrayRtti);
    // Non-TLAB unattached path must publish `allocBitmap` AFTER length &
    // stride.
    assert(HelixBitmap_Test(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)unattachedArr)));
    HelixMutator_SetCurrent(savedSelf);
    assert(helixCurrentTlab == &savedSelf->tlab);

    // Warm-TLAB + cold-TLAB + GC survival for
    // `scalanative_GC_helix_alloc_small_array`.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int round = 0; round < 3; round++) {
        size_t smallPrimSz =
            Helix_AlignUp(sizeof(ArrayHeader) + 4U * 4U, HELIX_ALLOC_ALIGNMENT);
        ArrayHeader *smArr =
            (ArrayHeader *)scalanative_GC_helix_alloc_small_array(
                byteArrayRtti, smallPrimSz, 4, 4);
        assert(smArr != NULL && smArr->length == 4 && smArr->stride == 4 &&
               Object_Rtti((const Object *)smArr) == byteArrayRtti);
#ifdef USES_LOCKWORD
        assert(Object_LockWord((const Object *)smArr) == 0U);
#endif
        int32_t *smPayload = (int32_t *)(smArr + 1);
        for (int j = 0; j < 4; j++) {
            assert(smPayload[j] == 0);
            smPayload[j] = 0x12340000 + round * 16 + j;
        }
        helixStoreRef(&roots[15], smArr);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    const ArrayHeader *survivedSm =
        (const ArrayHeader *)helixLoadRef(&roots[15]);
    assert(survivedSm != NULL && survivedSm->length == 4 &&
           survivedSm->stride == 4);
    const int32_t *survivedPayload = (const int32_t *)(survivedSm + 1);
    for (int j = 0; j < 4; j++) {
        assert(survivedPayload[j] == 0x12340020 + j);
    }

    // 5. rawPtrLab thread-local cache-line isolated fast path:
    //    cold refill -> warm bump -> exact/racy metrics parity -> nocache &
    //    alloc-sampler dynamic retirement -> Young + Old GC survival.
    {
        MutatorThread *me = currentMutatorThread;
        assert(me != NULL);
        HelixMutatorThread_RetireBuffers(me);
        assert(me->rawPtrLab.cursor == 0U && me->rawPtrLab.limit == 0U);
        const size_t rawSz =
            Helix_AlignUp((size_t)rawPtrHolderRtti->size < HELIX_ALLOC_ALIGNMENT
                              ? HELIX_ALLOC_ALIGNMENT
                              : (size_t)rawPtrHolderRtti->size,
                          HELIX_ALLOC_ALIGNMENT);
        const bool savedNocache = HelixVerify_IsNocache(&helixHeap);
        HelixVerify_SetNocache(&helixHeap, false);

        uint64_t exactBefore = HelixMutatorThread_AllocatedBytesExact(me);
        uintptr_t *firstBox =
            (uintptr_t *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, rawSz);
        assert(firstBox != NULL &&
               Object_Rtti((const Object *)firstBox) == rawPtrHolderRtti);
        firstBox[1] = (uintptr_t)0xCAFEBABE12340000ULL;
        assert(HelixBitmap_Test(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)firstBox)));
        assert(me->rawPtrLab.cursor > me->rawPtrLab.spanStart);
        assert(me->rawPtrLab.regionId != UINT32_MAX);
        // Active slice must fit within a single 64B allocBitmap cache line (4
        // KiB).
        assert((me->rawPtrLab.limit - me->rawPtrLab.spanStart) <=
               HELIX_RAW_PTR_LAB_REFILL_BYTES);

        // Warm bump inside the same rawPtrLab slice (zero CAS, zero lock).
        uint32_t activeRawReg = me->rawPtrLab.regionId;
        uintptr_t prevCur = me->rawPtrLab.cursor;
        uintptr_t *secondBox =
            (uintptr_t *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, rawSz);
        assert((uintptr_t)secondBox == prevCur);
        assert(me->rawPtrLab.regionId == activeRawReg);
        secondBox[1] = (uintptr_t)0xCAFEBABE12340001ULL;
        assert(HelixBitmap_Test(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)secondBox)));

        uint64_t exactMid = HelixMutatorThread_AllocatedBytesExact(me);
        uint64_t racyMid = HelixMutatorThread_AllocatedBytesRacy(me);
        assert(exactMid == exactBefore + 2ULL * (uint64_t)rawSz);
        assert(racyMid == exactMid);

        // Dynamic nocache toggle must immediately retire active rawPtrLab
        // without losing or double-counting allocated bytes.
        HelixVerify_SetNocache(&helixHeap, true);
        assert(me->rawPtrLab.cursor == 0U && me->rawPtrLab.limit == 0U);
        assert(HelixMutatorThread_AllocatedBytesExact(me) == exactMid);
        uintptr_t *nocacheBox =
            (uintptr_t *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, rawSz);
        assert(nocacheBox != NULL && me->rawPtrLab.cursor == 0U);
        nocacheBox[1] = (uintptr_t)0xCAFEBABE12340002ULL;
        HelixVerify_SetNocache(&helixHeap, savedNocache);

#if UINTPTR_MAX == UINT64_MAX // where the allocation profile exists
        // Dynamic allocation profiling enable/disable must also retire
        // rawPtrLab.
        if (!savedNocache) {
            (void)scalanative_GC_helix_alloc_raw_ptr_box(rawPtrHolderRtti,
                                                         rawSz);
            assert(me->rawPtrLab.cursor != 0U);
            const size_t savedRate = HelixAllocProfile_GetSampleRate();
            bool rateSet = HelixAllocProfile_SetSampleRate(524288U);
#if (UINTPTR_MAX == UINT64_MAX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
            assert(rateSet);
#endif
            if (rateSet) {
                assert(me->rawPtrLab.cursor == 0U && me->rawPtrLab.limit == 0U);
                (void)HelixAllocProfile_SetSampleRate(savedRate);
            }
        }
#endif

        // Survive Young + Old GC cycles when escaped into roots.
        helixStoreRef(&roots[0], firstBox);
        helixStoreRef(&roots[1], secondBox);
        helixStoreRef(&roots[2], nocacheBox);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        const uintptr_t *surv0 = (const uintptr_t *)helixLoadRef(&roots[0]);
        const uintptr_t *surv1 = (const uintptr_t *)helixLoadRef(&roots[1]);
        const uintptr_t *surv2 = (const uintptr_t *)helixLoadRef(&roots[2]);
        assert(surv0 != NULL && surv0[1] == (uintptr_t)0xCAFEBABE12340000ULL);
        assert(surv1 != NULL && surv1[1] == (uintptr_t)0xCAFEBABE12340001ULL);
        assert(surv2 != NULL && surv2[1] == (uintptr_t)0xCAFEBABE12340002ULL);
    }

    memset(roots, 0, sizeof(roots));
    scalanative_GC_remove_roots(&roots[0], &roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (size-specialized 8..80B, stride arrays, sentinel TLAB & "
           "copy_of_prim OK)\n");
}

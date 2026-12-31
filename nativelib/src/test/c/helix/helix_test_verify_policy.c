// Helix GC C tests: Wave 2A/2B verifier, policy, memory control, super-regions,
// Wave 3.1 (Tests 55-65).
#include "helix_test_common.h"
#include "nativeMemory.h"
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include <dirent.h>
#include <fcntl.h>
#include <sys/stat.h>
#endif

// =============================================================================
// Test 55: Wave 2A — Copy-Pool Stripe Caps, Zero-evacAbort Young/Old Budgets &
// Reserves, HELIX_MAX_GROUPS=32 + 256 MiB Group Cap, HAS_FORWARDED O(1) Scrub
// Skip + Parallel STW Scrub/Rescue, Deep > 32 KiB Root Chunking, and Assist
// =============================================================================
// PITFALL: Keep synthetic region pointer setup (subtest 5b) and WeakRef dead
// referent allocation (subtest 8b) in dedicated `NOINLINE` child frames so
// `-O1`/TSan register spills (e.g. `wBase + 64U`) never linger inside
// `test_wave2a`'s caller frame where `scrubStackFrame()` cannot reach them and
// conservatively pin a later object allocated into the same recycled region.
static NOINLINE void testWave2aVerifyWeakRefDomainAndPinForwarding(void) {
    HelixWorkQueue wqTest;
    HelixWorkQueue_Init(&wqTest);
    HelixLocalStack sA, sB;
    HelixLocalStack_Init(&sA, &wqTest);
    HelixLocalStack_Init(&sB, &wqTest);
    HelixLocalStack_Push(&sA, (void *)(uintptr_t)0x1000U);
    HelixLocalStack_Flush(&sA);
    HelixLocalStack_Push(&sB, (void *)(uintptr_t)0x2000U);
    HelixLocalStack_Flush(&sB);
    assert(HelixWorkQueue_ChunkCount(&wqTest) == 2U);
    assert(!HelixWorkQueue_CountAtLeast(&wqTest, 64U));
    HelixWorkQueue_Clear(&wqTest);
    for (size_t wi = 0U; wi < 64U; wi++) {
        HelixLocalStack_Push(&sA, (void *)((uintptr_t)0x10000U + wi * 8U));
    }
    HelixLocalStack_Flush(&sA);
    assert(HelixWorkQueue_ChunkCount(&wqTest) == 1U);
    assert(HelixWorkQueue_CountAtLeast(&wqTest, 64U));
    HelixWorkQueue_Clear(&wqTest);
    HelixWorkQueue_Destroy(&wqTest);

    HelixRegion *wReg =
        HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
    HelixRegion *toReg =
        HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
    assert(wReg != NULL && toReg != NULL);
    uintptr_t wBase =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, wReg->id);
    uintptr_t toBase =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, toReg->id);
    TestNode *dyingObj = (TestNode *)wBase;
    TestNode *csetObj = (TestNode *)(wBase + 64U);
    TestNode *toCopy = (TestNode *)toBase;
    memset(dyingObj, 0, sizeof(TestNode));
    memset(csetObj, 0, sizeof(TestNode));
    memset(toCopy, 0, sizeof(TestNode));
    Object_SetRtti((Object *)dyingObj, nodeRtti);
    Object_SetRtti((Object *)csetObj, nodeRtti);
    Object_SetRtti((Object *)toCopy, nodeRtti);
    atomic_store(&wReg->top, wBase + 128U);
    atomic_store(&wReg->bitmapState, HELIX_BM_FULL);
    atomic_store(&toReg->top, toBase + 64U);
    atomic_store(&toReg->bitmapState, HELIX_BM_FULL);
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, wBase));
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, wBase + 64U));
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, toBase));

    // Domain-pin check: synthetic `HELIX_CYCLE_PIN_OLD_GROUP` bit on a
    // `HELIX_CSET_YOUNG` region must NOT trick `weak_ref_get` /
    // `weak_ref_refers_to` into resurrecting an unforwarded dying Young
    // referent during `HELIX_WEAK_PROC_YOUNG`.
    helixHeap.csetTable[wReg->id] = HELIX_CSET_YOUNG;
    HelixRegion_SetCyclePinMask(wReg, HELIX_CYCLE_PIN_OLD_GROUP);
    HelixAtomicRef_t refSlot1 = (HelixRef_t)0;
    HelixAtomicRef_t refSlot2 = (HelixRef_t)0;
    HelixSlot_Store(&refSlot1, false, (uintptr_t)dyingObj,
                    memory_order_release);
    HelixSlot_Store(&refSlot2, false, (uintptr_t)dyingObj,
                    memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        HELIX_WEAK_PROC_YOUNG, memory_order_seq_cst);
    assert(!scalanative_GC_helix_weak_ref_refers_to(&refSlot1, dyingObj));
    assert(scalanative_GC_helix_weak_ref_refers_to(&refSlot1, NULL));
    assert(scalanative_GC_helix_weak_ref_get(&refSlot2) == NULL);
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        (uint8_t)~HELIX_WEAK_PROC_YOUNG, memory_order_seq_cst);
    HelixRegion_SetCyclePinned(wReg, false);

    // CSet forwarding pin propagation check on `scalanative_GC_helix_pin`.
    uintptr_t expectedHdr = HelixObject_LoadHeaderAcquire((Object *)csetObj);
    assert(HelixObject_TryInstallForwarding((Object *)csetObj, &expectedHdr,
                                            (Object *)toCopy));
    scalanative_GC_helix_pin(csetObj);
    assert(HelixRegion_HasFlag(toReg, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    assert(HelixBitmap_Test(&helixHeap.pinBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, toBase)));
    assert(atomic_load_explicit(&toReg->permanentPinCount,
                                memory_order_acquire) >= 1U);

    helixHeap.csetTable[wReg->id] = HELIX_CSET_NONE;
    HelixHeap_FreeRegion(&helixHeap, wReg->id);
    HelixHeap_FreeRegion(&helixHeap, toReg->id);
}

static NOINLINE void
testWave2aAllocExplicitWeakRef(_Atomic(uintptr_t) *explicitWrRoot) {
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestNode *deadTarget = allocNode(558801ULL);
    helixRawStoreField(&wr->referent, deadTarget);
    deadTarget = NULL;
    helixStoreRef(explicitWrRoot, wr);
}

NOINLINE void
test_wave2a_sub1ms_stw_assist_copy_pool_and_deep_stack_chunking(void) {
    printf("[Test 55] Wave 2A Sub-1ms STW / Assist / Copy-Pool Caps / Deep "
           "Root Chunking...\n");

    // 1. Copy-pool stripe ceiling vs mutator activeYoungPool:
    //    GC copy pools stay at 1 stripe < 512 MiB, 2 at 512 MiB..2 GiB,
    //    4 at 4 GiB, and 8 at 16 GiB (eliminating 16M-256M copy-pool fission).
    {
        HelixActiveRegionPool copyPool;
        HelixActivePool_InitCopy(&copyPool);
        assert(copyPool.poolClass == HELIX_POOL_CLASS_GC_COPY);
        assert(helixHeap.activeYoungPool.poolClass ==
               HELIX_POOL_CLASS_MUTATOR_YOUNG);
        assert(helixHeap.activeOldCopyPool.poolClass ==
               HELIX_POOL_CLASS_GC_COPY);
        assert(helixHeap.activeOldLeafCopyPool.poolClass ==
               HELIX_POOL_CLASS_GC_COPY);
        assert(helixHeap.activeSurvivorCopyPool.poolClass ==
               HELIX_POOL_CLASS_GC_COPY);

        HelixHeap *sized = helixTestAllocZeroedHeap();
        sized->regionShift = 18U;                    // 256 KB
        atomic_init(&sized->committedRegions, 512U); // 128 MiB -> 1 stripe
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 1U);

        atomic_store_explicit(&sized->committedRegions, 2048U,
                              memory_order_release); // 512 MiB -> 2 stripes
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 2U);

        sized->regionShift = 22U; // 4 MiB
        atomic_store_explicit(&sized->committedRegions, 1024U,
                              memory_order_release); // 4 GiB -> 4 stripes
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 4U);

        atomic_store_explicit(&sized->committedRegions, 4096U,
                              memory_order_release); // 16 GiB -> 8 stripes
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 8U);
        free(sized);
    }

    // 2. Phase-transition-safe Young CSet sizing & To-Space reserve +
    //    predictive Old trigger + EffectiveMutatorMinFree Old-Group reserve:
    {
        HelixHeap *sim = helixTestAllocZeroedHeap();
        sim->regionShift = 18U; // 256 KB
        sim->regionSize = 1U << 18;
        sim->maxRegions = 256U; // 64 MiB fixed-cap
        sim->maxPromotionAge = HELIX_MAX_PROMOTION_AGE;
        sim->normalGcThreads = 4;
        sim->oldTriggerRatio = HELIX_DEFAULT_OLD_TRIGGER_RATIO;
        atomic_init(&sim->committedRegions, 256U);
        atomic_init(&sim->youngGcCount, 5ULL);
        atomic_init(&sim->youngSurvivalPermille, 120ULL);     // 12% EWMA
        atomic_init(&sim->youngSurvivalPeakPermille, 150ULL); // 15% peak
        atomic_init(&sim->youngAllocRateBps, 1200000000ULL);  // 1.2 GB/s
        atomic_init(&sim->promotionRateBps, 0ULL);
        atomic_init(&sim->estimatedOldGcNs, 20000000ULL); // 20 ms

        uint32_t maxCSet = 0U;
        double estSurv = 0.0;
        uint32_t toSpaceCap = 0U;
        uint32_t reserveR = HelixHeap_MinFreeReserveForCommitted(sim, 256U);
        HelixAssist_ComputeYoungCSetBudget(sim, 256U, 100U, 0U, reserveR,
                                           &maxCSet, &estSurv, &toSpaceCap);
        // Must apply 0.50 phase-transition safety floor + worker PLAB slack on
        // fixed-cap <= 2048 regions even when historical EWMA was 12%.
        assert(estSurv >= 0.499);
        assert(toSpaceCap > reserveR && toSpaceCap < 100U);
        uint32_t yRes = HelixAssist_ComputeYoungToSpaceReserve(
            sim, 256U, 100U, 0U, reserveR, 110U, estSurv, toSpaceCap);
        // Reserve protects against 55% survival jump + PLAB slack while leaving
        // concurrent mutator headroom (`yRes <= toSpaceCap < 100`).
        assert(yRes > reserveR && yRes <= toSpaceCap && yRes < 100U);

        // Low-survival steady server (`ewmaSurv = 12%`, `promoRate = 0`) must
        // NOT falsely slash Old trigger; elevated-survival burst (`>= 20%`)
        // MUST predictively lower Old trigger ahead of promotion pressure.
        uint32_t baseTrig = (uint32_t)(256.0 * sim->oldTriggerRatio);
        uint32_t steadyTrig =
            HelixAssist_ComputeOldTriggerRegions(sim, 256U, 1ULL);
        assert(steadyTrig == baseTrig);
        atomic_store_explicit(&sim->youngSurvivalPermille, 250ULL,
                              memory_order_relaxed);
        uint32_t predTrig =
            HelixAssist_ComputeOldTriggerRegions(sim, 256U, 1ULL);
        assert(predTrig < baseTrig && predTrig >= 1U);
        atomic_store_explicit(&sim->youngSurvivalPermille, 120ULL,
                              memory_order_relaxed);

        // Also verify compact <= 32 MiB single-age steady low-survival floor
        // (`0.20` when peak < 0.25 & ewma < 0.15; `0.35` when peak < 0.35).
        sim->maxPromotionAge = HELIX_PROMOTION_AGE;
        HelixAssist_ComputeYoungCSetBudget(sim, 256U, 100U, 0U, reserveR,
                                           &maxCSet, &estSurv, &toSpaceCap);
        assert(estSurv >= 0.199 && estSurv <= 0.201);
        atomic_store_explicit(&sim->youngSurvivalPeakPermille, 280ULL,
                              memory_order_relaxed);
        HelixAssist_ComputeYoungCSetBudget(sim, 256U, 100U, 0U, reserveR,
                                           &maxCSet, &estSurv, &toSpaceCap);
        assert(estSurv >= 0.349 && estSurv <= 0.351);

        // EffectiveMutatorMinFree combines Young + Old-Group reserves.
        atomic_store_explicit(&sim->activeYoungToSpaceReserve, 12U,
                              memory_order_release);
        atomic_store_explicit(&sim->activeOldGroupToSpaceReserve, 10U,
                              memory_order_release);
        assert(HelixHeap_EffectiveMutatorMinFree(sim) == 22U);
        free(sim);
    }

    // 3. HELIX_MAX_GROUPS == 32 & 256 MiB per-group live-byte cap on >= 2 GiB:
    {
        _Static_assert(HELIX_MAX_GROUPS == 32,
                       "Wave 2A requires HELIX_MAX_GROUPS == 32");
        const uint32_t nRegs = 256U;
        const size_t regSz = (size_t)16U << 20; // 16 MiB x 256 = 4 GiB
        HelixRegion *regs = (HelixRegion *)helixTestAlignedCalloc(
            _Alignof(HelixRegion), (size_t)nRegs * sizeof(HelixRegion));
        for (uint32_t i = 0; i < nRegs; i++) {
            regs[i].id = i;
            atomic_init(&regs[i].state, HELIX_REGION_OLD);
            atomic_init(&regs[i].tams, (uintptr_t)(i + 1U) * regSz);
            atomic_init(&regs[i].top, (uintptr_t)(i + 1U) * regSz);
            atomic_init(&regs[i].liveBytes, (size_t)8U << 20); // 50% live = 8M
            atomic_init(&regs[i].permanentPinCount, 0U);
            atomic_init(&regs[i].cyclePinned, 0U);
            atomic_init(&regs[i].groupId, -1);
        }
        HelixGroupPlan plan;
        HelixGroupPlan_Init(&plan);
        HelixGroupingInput in = {
            .regions = regs,
            .regionCount = nRegs,
            .regionSize = regSz,
            .freeRegionCount = 128U, // 2 GiB free
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.01,
            .liveThreshold = 0.85,
            .youngRatio = 0.25,
            .maxGroups = HELIX_MAX_GROUPS,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
        };
        HelixGrouping_ConstructGroups(&in, &plan);
        assert(plan.groupCount >= 8U && plan.groupCount <= HELIX_MAX_GROUPS);
        assert(plan.totalSelectedRegions == nRegs);
        for (uint32_t g = 0U; g < plan.groupCount; g++) {
            assert(plan.groups[g].totalLiveBytes <=
                   HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        }
        HelixGroupPlan_Destroy(&plan);
        free(regs);

        // Adversarial bimodal distribution (400 x 64 KiB sparse + 8,600 x
        // 1.6 MiB denser regions on a >= 2 GiB heap): verify EVERY group
        // including Group 31 strictly obeys the 256 MiB per-group cap (zero
        // multi-GiB final-group blowout) and unified HOH maximizes compaction
        // across all 32 groups (no fixed-groupSize under-selection).
        const uint32_t bmCount = 9000U;
        const size_t bmRegSz = (size_t)2U << 20;
        HelixRegion *bmRegs = (HelixRegion *)helixTestAlignedCalloc(
            _Alignof(HelixRegion), (size_t)bmCount * sizeof(HelixRegion));
        for (uint32_t i = 0U; i < bmCount; i++) {
            bmRegs[i].id = i;
            atomic_init(&bmRegs[i].state, HELIX_REGION_OLD);
            atomic_init(&bmRegs[i].tams, (uintptr_t)(i + 1U) * bmRegSz);
            atomic_init(&bmRegs[i].top, (uintptr_t)(i + 1U) * bmRegSz);
            size_t live =
                (i < 400U) ? ((size_t)64U << 10) : ((size_t)1638U << 10);
            atomic_init(&bmRegs[i].liveBytes, live);
            atomic_init(&bmRegs[i].permanentPinCount, 0U);
            atomic_init(&bmRegs[i].cyclePinned, 0U);
            atomic_init(&bmRegs[i].groupId, -1);
        }
        HelixGroupPlan bmPlan;
        HelixGroupPlan_Init(&bmPlan);
        HelixGroupingInput bmIn = {
            .regions = bmRegs,
            .regionCount = bmCount,
            .regionSize = bmRegSz,
            .freeRegionCount = 512U, // 1 GiB free
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.01,
            .liveThreshold = 0.85,
            .youngRatio = 0.25,
            .maxGroups = HELIX_MAX_GROUPS,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
        };
        HelixGrouping_ConstructGroups(&bmIn, &bmPlan);
        assert(bmPlan.groupCount == HELIX_MAX_GROUPS);
        // Group 0 packs 400 sparse + ~144 dense (~544), Groups 1..31 each pack
        // ~160 dense => >= 5,400 regions compacted while EVERY group <= 256M.
        assert(bmPlan.totalSelectedRegions >= 5400U);
        for (uint32_t g = 0U; g < bmPlan.groupCount; g++) {
            assert(bmPlan.groups[g].totalLiveBytes <=
                   HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        }
        HelixGroupPlan_Destroy(&bmPlan);
        free(bmRegs);
    }

    // 3b. Finish-Group-g weakSlot & specialObject pruning on unpinned
    //     HELIX_CSET_OLD regions (preserving pinned & forwarded entries while
    //     clearing/pruning dead unforwarded entries before region reclaim):
    {
        HelixRegion *unpinnedR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        HelixRegion *pinnedR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        assert(unpinnedR != NULL && pinnedR != NULL);
        uintptr_t uBase = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, unpinnedR->id);
        uintptr_t pBase = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, pinnedR->id);
        Object *uObj = (Object *)uBase;
        Object *pObj = (Object *)pBase;
        Object_SetRtti(uObj, nodeRtti);
        Object_SetRtti(pObj, nodeRtti);
        atomic_store_explicit(&unpinnedR->top, uBase + sizeof(TestNode),
                              memory_order_release);
        atomic_store_explicit(&pinnedR->top, pBase + sizeof(TestNode),
                              memory_order_release);
        HelixRegion_ClearCyclePinMask(unpinnedR, HELIX_CYCLE_PIN_YOUNG |
                                                     HELIX_CYCLE_PIN_OLD_GROUP);
        HelixRegion_SetCyclePinMask(pinnedR, HELIX_CYCLE_PIN_OLD_GROUP);
        helixHeap.csetTable[unpinnedR->id] = HELIX_CSET_OLD;
        helixHeap.csetTable[pinnedR->id] = HELIX_CSET_OLD;

        void *weakArr[2] = {(void *)uObj, (void *)pObj};
        assert(HelixHeap_RegisterWeakSlots(&helixHeap, weakArr, 2U));
        HelixHeap_RegisterSpecialObject(&helixHeap, uObj);
        HelixHeap_RegisterSpecialObject(&helixHeap, pObj);

        helix_updateWeakRefsAfterGroupEvacSTW(&helixHeap,
                                              HELIX_CYCLE_PIN_OLD_GROUP);
        helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_OLD, true,
                                              HELIX_CYCLE_PIN_OLD_GROUP);
        assert(weakArr[0] == NULL);
        assert(weakArr[1] == (void *)pObj);

        // Verify uObj was pruned from specialObjects while pObj remained.
        bool sawU = false, sawP = false;
        helix_mutex_lock(&helixHeap.specialObjectsLock);
        for (size_t si = 0U; si < helixHeap.specialObjectCount; si++) {
            if (helixHeap.specialObjects[si].obj == uObj)
                sawU = true;
            if (helixHeap.specialObjects[si].obj == pObj)
                sawP = true;
        }
        // Remove synthetic pObj entry before freeing synthetic regions.
        size_t wIdx = 0U;
        for (size_t si = 0U; si < helixHeap.specialObjectCount; si++) {
            if (helixHeap.specialObjects[si].obj != pObj) {
                helixHeap.specialObjects[wIdx++] = helixHeap.specialObjects[si];
            }
        }
        helixHeap.specialObjectCount = wIdx;
        helix_mutex_unlock(&helixHeap.specialObjectsLock);
        assert(!sawU && sawP);

        HelixHeap_UnregisterWeakSlots(&helixHeap, weakArr);
        helixHeap.csetTable[unpinnedR->id] = HELIX_CSET_NONE;
        helixHeap.csetTable[pinnedR->id] = HELIX_CSET_NONE;
        HelixRegion_ClearCyclePinMask(pinnedR, HELIX_CYCLE_PIN_OLD_GROUP);
        HelixHeap_FreeRegion(&helixHeap, unpinnedR->id);
        HelixHeap_FreeRegion(&helixHeap, pinnedR->id);
    }

    // 4. Deep > 32 KiB custom root range chunking inside STW parallel root
    //    scanning: register a 128 KiB custom root buffer holding a live Young
    //    node at byte offset 96 KiB (strictly in chunk #3) and verify Init-
    //    Young STW pins & preserves it across Young + Old GC!
    {
        const size_t bigRootBytes = 128U * 1024U;
        void **bigRoot =
            (void **)calloc(bigRootBytes / sizeof(void *), sizeof(void *));
        assert(bigRoot != NULL);
        assert(HelixHeap_AddCustomRoots(
            &helixHeap, (void *)bigRoot,
            (void *)((uint8_t *)bigRoot + bigRootBytes)));
        TestNode *deepObj = allocNode(550001ULL);
        size_t tailSlot = (96U * 1024U) / sizeof(void *);
        bigRoot[tailSlot] = (void *)deepObj;
        deepObj = NULL;
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        TestNode *survived = (TestNode *)bigRoot[tailSlot];
        verifyNode(survived, 550001ULL);
        assert(HelixCollector_CollectOld(&helixHeap, true));
        survived = (TestNode *)bigRoot[tailSlot];
        verifyNode(survived, 550001ULL);
        HelixHeap_RemoveCustomRoots(
            &helixHeap, (void *)bigRoot,
            (void *)((uint8_t *)bigRoot + bigRootBytes));
        free(bigRoot);
    }

    // 5. HELIX_REGION_FLAG_HAS_FORWARDED O(1) scrub skip, allocation-free
    //    transitive `helix_rescuePinnedCSetRegionsSTW`, and Assist gate
    //    positive-control live SATB draining + Dekker quiesce:
    {
        quiesceBgGcBegin();
        HelixAssist_OpenYoung(&helixHeap);
        HelixAssist_CloseYoung(&helixHeap);
        HelixAssist_OpenOldMark(&helixHeap);
        HelixAssist_CloseOldMark(&helixHeap);
        HelixAssist_OpenOldEvac(&helixHeap);
        HelixAssist_CloseOldEvac(&helixHeap);
        assert(!HelixAssist_TryHelpActiveGC(&helixHeap));

        // Positive control: open OldMark assist with a real pre-TAMS object
        // queued in `satbQueue` and verify `HelixAssist_TryHelpActiveGC` drains
        // it, sets `liveBitmap`, and advances `assistSliceCount`.
        HelixRegion *markR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        assert(markR != NULL);
        uintptr_t markBase = HelixRegion_Base(helixHeap.heapBase,
                                              helixHeap.regionShift, markR->id);
        TestNode *markObj = (TestNode *)markBase;
        memset(markObj, 0, sizeof(TestNode));
        Object_SetRtti((Object *)markObj, nodeRtti);
        markObj->magic = 0x550099ULL;
        markObj->id = 550099ULL;
        atomic_store(&markR->top, markBase + sizeof(TestNode));
        atomic_store(&markR->tams, markBase + sizeof(TestNode));
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, markBase));
        HelixHeap_EnsureOldMetadata(&helixHeap);
        HelixBitmap_ClearAlignedRange(
            &helixHeap.liveBitmap, HelixHeap_GranuleIndex(&helixHeap, markBase),
            HelixHeap_GranuleIndex(&helixHeap,
                                   markBase + helixHeap.regionSize));
        uint64_t slicesBefore = atomic_load(&helixHeap.assistSliceCount);
        HelixLocalStack satbPush;
        HelixLocalStack_Init(&satbPush, &helixHeap.satbQueue);
        HelixLocalStack_Push(&satbPush, (void *)markObj);
        HelixLocalStack_Flush(&satbPush);
        HelixAssist_OpenOldMark(&helixHeap);
        // Allow the assist whatever the load of the host is: with unresolved
        // thread counts there is always one slot, and earlier assists may have
        // used up the budget of this time window.
        bool resolved = atomic_exchange_explicit(
            &helixHeap.threadCountsResolved, false, memory_order_acq_rel);
        atomic_store_explicit(&helixHeap.assistWindowState, 0ULL,
                              memory_order_relaxed);
        bool helped = HelixAssist_TryHelpActiveGC(&helixHeap);
        atomic_store_explicit(&helixHeap.threadCountsResolved, resolved,
                              memory_order_release);
        HelixAssist_CloseOldMark(&helixHeap);
        assert(helped);
        assert(atomic_load(&helixHeap.assistSliceCount) > slicesBefore);
        assert(HelixBitmap_Test(&helixHeap.liveBitmap,
                                HelixHeap_GranuleIndex(&helixHeap, markBase)));
        HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
        HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
        HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
        HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
        HelixHeap_FreeRegion(&helixHeap, markR->id);

        // Allocation-free transitive pinning rescue: pinned CSet Region A holds
        // an object referencing an unforwarded object in CSet Region B ->
        // `helix_rescuePinnedCSetRegionsSTW` must transitively cycle-pin Region
        // B and clear `HELIX_REGION_FLAG_RESCUE_SCANNED` on both regions.
        HelixRegion *regA =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        HelixRegion *regB =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        assert(regA != NULL && regB != NULL);
        uintptr_t baseA = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, regA->id);
        uintptr_t baseB = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, regB->id);
        TestNode *objA = (TestNode *)baseA;
        TestNode *objB = (TestNode *)baseB;
        memset(objA, 0, sizeof(TestNode));
        memset(objB, 0, sizeof(TestNode));
        Object_SetRtti((Object *)objA, nodeRtti);
        Object_SetRtti((Object *)objB, nodeRtti);
        objA->magic = 0x550101ULL;
        objB->magic = 0x550102ULL;
        objA->id = 550101ULL;
        objB->id = 550102ULL;
        HelixSlot_Store(&objA->next, false, (uintptr_t)objB,
                        memory_order_relaxed);
        atomic_store(&regA->top, baseA + sizeof(TestNode));
        atomic_store(&regB->top, baseB + sizeof(TestNode));
        atomic_store(&regA->bitmapState, HELIX_BM_FULL);
        atomic_store(&regB->bitmapState, HELIX_BM_FULL);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, baseA));
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, baseB));
        helixHeap.csetTable[regA->id] = HELIX_CSET_YOUNG;
        helixHeap.csetTable[regB->id] = HELIX_CSET_YOUNG;
        HelixRegion_SetCyclePinMask(regA, HELIX_CYCLE_PIN_YOUNG);
        HelixRegion_ClearCyclePinMask(regB, HELIX_CYCLE_PIN_YOUNG);
        uint32_t pairIds[2] = {regA->id, regB->id};
        helix_rescuePinnedCSetRegionsSTW(&helixHeap, HELIX_CSET_YOUNG, pairIds,
                                         2U);
        assert(HelixRegion_IsPinnedForDomain(regB, HELIX_CYCLE_PIN_YOUNG));
        assert(!HelixRegion_HasFlag(regA, HELIX_REGION_FLAG_RESCUE_SCANNED));
        assert(!HelixRegion_HasFlag(regB, HELIX_REGION_FLAG_RESCUE_SCANNED));
        helixHeap.csetTable[regA->id] = HELIX_CSET_NONE;
        helixHeap.csetTable[regB->id] = HELIX_CSET_NONE;
        HelixRegion_SetCyclePinned(regA, false);
        HelixRegion_SetCyclePinned(regB, false);
        HelixHeap_FreeRegion(&helixHeap, regA->id);
        HelixHeap_FreeRegion(&helixHeap, regB->id);

        // Verify scrub on an unforwarded Young region transitions it to
        // SURVIVOR in O(1) without touching HAS_FORWARDED.
        HelixRegion *tmpR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        assert(tmpR != NULL);
        assert(!HelixRegion_HasFlag(tmpR, HELIX_REGION_FLAG_HAS_FORWARDED));
        uint32_t scrubId = tmpR->id;
        helix_scrubPinnedCSetRegionsSTW(&helixHeap, &scrubId, 1U);
        assert(atomic_load(&tmpR->state) == HELIX_REGION_YOUNG_SURVIVOR);
        assert(atomic_load(&tmpR->age) == 1U);
        HelixHeap_FreeRegion(&helixHeap, scrubId);

        // Regression checks for:
        //   (a) Item-count WeakRef concurrent gate (`CountAtLeast(..., 64U)`):
        //       2 chunks of 1 item each (`ChunkCount == 2`, total = 2 < 64)
        //       stay below the 64-item concurrent threshold, while 1 chunk of
        //       64 items (`ChunkCount == 1`, total = 64) meets it.
        //   (b) Young WeakRef barrier domain-pin isolation
        //   (`HELIX_CYCLE_PIN_YOUNG`
        //       vs orthogonal `HELIX_CYCLE_PIN_OLD_GROUP`).
        //   (c) `scalanative_GC_helix_pin` on an active-CSet object preserves
        //       the From-Space pin and propagates the permanent pin to To-Space
        //       when forwarded.
        testWave2aVerifyWeakRefDomainAndPinForwarding();
        scrubStackFrame();
        quiesceBgGcEnd();
    }

    // 6. Per-age Young Survivor PLAB set (`HelixYoungPlabSet`) zero ping-pong:
    //    alternating age-1 and age-2 copy allocations must keep independent
    //    PLABs active instead of discarding a 4 KiB PLAB on every age switch
    //    (which previously amplified 32B objects by 128x into To-Space OOM).
    {
        HelixYoungPlabSet plabs;
        for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
            plabs.byAge[a].cursor = 0;
            plabs.byAge[a].limit = 0;
            plabs.byAge[a].spanStart = 0;
            plabs.byAge[a].regionId = UINT32_MAX;
            plabs.byAge[a].nextPlabSize = 0;
        }
        HelixRegion *age1R = NULL;
        HelixRegion *age2R = NULL;
        for (int k = 0; k < 256; k++) {
            void *p1 = HelixHeap_AllocCopyEx(&helixHeap, &plabs.byAge[1],
                                             HELIX_REGION_YOUNG_SURVIVOR, 1U,
                                             32U, true, false);
            void *p2 = HelixHeap_AllocCopyEx(&helixHeap, &plabs.byAge[2],
                                             HELIX_REGION_YOUNG_SURVIVOR, 2U,
                                             32U, true, false);
            assert(p1 != NULL && p2 != NULL);
            if (age1R == NULL) {
                age1R = &helixHeap.regions[plabs.byAge[1].regionId];
                age2R = &helixHeap.regions[plabs.byAge[2].regionId];
            }
        }
        assert(age1R != NULL && age2R != NULL && age1R->id != age2R->id);
        for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
            HelixHeap_RetirePlab(&helixHeap, &plabs.byAge[a]);
        }
        size_t u1 = HelixRegion_UsedBytes(age1R, helixHeap.heapBase,
                                          helixHeap.regionShift);
        size_t u2 = HelixRegion_UsedBytes(age2R, helixHeap.heapBase,
                                          helixHeap.regionShift);
        // 256 x 32B = 8 KiB each; with per-age PLABs both stay <= 16 KiB
        // (legacy single PLAB blew up to 256 x 4 KiB = 1,024 KiB!).
        assert(u1 <= 16384U && u2 <= 16384U);
        HelixHeap_FreeRegion(&helixHeap, age1R->id);
        HelixHeap_FreeRegion(&helixHeap, age2R->id);
    }

    // 8. O(1) VT specialBuf local resumed-owner compaction, generational
    //    specialOldPrefix partition (across Old Final-Mark pruning + Young
    //    evacuation), and concurrent coalesced explicit GC with full WeakRef
    //    clearing.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        size_t baseSpecCount = helixHeap.specialObjectCount;

        // 8a. 200 short-lived VT suspend/resume cycles must compact locally in
        //     `currentMutatorThread->specialBuf` without inflating
        //     `helixHeap.specialObjectCount`; only non-array/non-interface
        //     classes explicitly flagged `RTTI_FLAG_HAS_OBJECT_TRACER |
        //     RTTI_FLAG_SINGLE_HANDLE_TRACER` with size >= header + ptr MUST be
        //     accepted, rejecting generic `RTTI_FLAG_HAS_OBJECT_TRACER` (even
        //     with empty section 2), undersized, array, and interface RTTIs.
        {
            static int32_t emptyTracerOffsets[] = {LAST_FIELD_OFFSET,
                                                   LAST_FIELD_OFFSET};
            Rtti genericTracerRtti;
            memset(&genericTracerRtti, 0, sizeof(genericTracerRtti));
            genericTracerRtti.rt.flags = RTTI_FLAG_HAS_OBJECT_TRACER;
            genericTracerRtti.size =
                (int32_t)(offsetof(Object, fields) + sizeof(void *));
            genericTracerRtti.refFieldOffsets = emptyTracerOffsets;
            assert(!HelixObject_IsCacheableTracerOwner(&genericTracerRtti));

            Rtti tinySingleHandleRtti = genericTracerRtti;
            tinySingleHandleRtti.rt.flags =
                RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
            tinySingleHandleRtti.size = (int32_t)sizeof(ObjectHeader);
            assert(!HelixObject_IsCacheableTracerOwner(&tinySingleHandleRtti));

            Rtti realSuspendedRtti = genericTracerRtti;
            realSuspendedRtti.rt.flags =
                RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
            assert(HelixObject_IsCacheableTracerOwner(&realSuspendedRtti));

            Rtti arrayBitCollisionRtti = realSuspendedRtti;
            arrayBitCollisionRtti.rt.flags |= RTTI_FLAG_IS_ARRAY;
            assert(!HelixObject_IsCacheableTracerOwner(&arrayBitCollisionRtti));

            Rtti ifaceBitCollisionRtti = realSuspendedRtti;
            ifaceBitCollisionRtti.rt.flags |= RTTI_FLAG_IS_INTERFACE;
            assert(!HelixObject_IsCacheableTracerOwner(&ifaceBitCollisionRtti));

            assert(HelixObject_IsCacheableTracerOwner(suspendedStacksRtti));
        }
        static MockCapturedStack transientStack;
        memset(&transientStack, 0, sizeof(transientStack));
        transientStack.capturedIn = scalanative_GC_completed_mark_cycle();
        for (int i = 0; i < 200; i++) {
            MockSuspendedStacks *vt =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            vt->capturedStackBuf = (void *)&transientStack;
            scalanative_GC_trace_owned(vt, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            // Simulate immediate resume before next park.
            atomic_store_explicit((_Atomic(uintptr_t) *)&vt->capturedStackBuf,
                                  0U, memory_order_release);
        }
        assert(helixHeap.specialObjectCount == baseSpecCount);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        assert(helixHeap.specialObjectCount == baseSpecCount);
        quiesceBgGcEnd();

        // 8b. Concurrent coalesced scalanative_GC_collect() must complete a
        //     full Old GC (clearing dead WeakReferences and advancing
        //     `scalanative_GC_completed_mark_cycle()` + `oldGcCount`) with
        //     ZERO Full STW GCs!
        static _Atomic(uintptr_t) explicitWrRoot = 0;
        scalanative_GC_add_roots(&explicitWrRoot, &explicitWrRoot + 1);
        testWave2aAllocExplicitWeakRef(&explicitWrRoot);
        scrubStackFrame();
        uint64_t fullBefore =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        uint64_t oldBefore =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint_fast64_t markBefore = scalanative_GC_completed_mark_cycle();
        scalanative_GC_collect();
        uint64_t fullAfter =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        uint64_t oldAfter =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint_fast64_t markAfter = scalanative_GC_completed_mark_cycle();
        assert(markAfter > markBefore);
        assert(oldAfter > oldBefore);
        assert(fullAfter == fullBefore);
        assert(!atomic_load_explicit(&helixHeap.oldGcActive,
                                     memory_order_acquire));
        {
            TestWeakRef *wrCheck = (TestWeakRef *)helixLoadRef(&explicitWrRoot);
            assert(wrCheck != NULL);
            assert(helixRawLoadField(&wrCheck->referent) == NULL);
        }
        helixStoreRef(&explicitWrRoot, NULL);
        scalanative_GC_remove_roots(&explicitWrRoot, &explicitWrRoot + 1);

        // 8c. Regression for Old Final-Mark pruning shifting Young
        //     specialObjects into stale `specialOldPrefix`:
        //     Promote 8 Old VTs (4 kept, 4 later dropped), then register 4 live
        //     Young VTs; run Old GC (pruning the 4 dead Old VTs) and verify
        //     `specialOldPrefix` strictly covers ONLY non-Young regions, then
        //     run Young GC and verify all 4 live Young VTs evacuate cleanly
        //     with zero stale/freed specialObjects pointers.
        static MockCapturedStack oldStacks[8];
        static MockCapturedStack youngStacks[4];
        static _Atomic(uintptr_t) vtKeepRoots[8];
        memset(oldStacks, 0, sizeof(oldStacks));
        memset(youngStacks, 0, sizeof(youngStacks));
        memset((void *)vtKeepRoots, 0, sizeof(vtKeepRoots));
        scalanative_GC_add_roots(vtKeepRoots, vtKeepRoots + 8);
        for (int i = 0; i < 8; i++) {
            MockSuspendedStacks *vt =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            vt->capturedStackBuf = (void *)&oldStacks[i];
            scalanative_GC_trace_owned(vt, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            if (i < 4) {
                helixStoreRef(&vtKeepRoots[i], vt);
            }
        }
        // Promote all 4 rooted Old VTs into Old space (and let the other 4
        // die or promote then drop before Old GC).
        scrubStackFrame();
        for (int g = 0; g < 6; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        // Drop 2 of the promoted Old VTs so Old Final-Mark MUST prune Old
        // entries and compact the array!
        for (int i = 2; i < 4; i++) {
            MockSuspendedStacks *oldVt =
                (MockSuspendedStacks *)helixLoadRef(&vtKeepRoots[i]);
            if (oldVt != NULL) {
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&oldVt->capturedStackBuf, 0U,
                    memory_order_release);
            }
            helixStoreRef(&vtKeepRoots[i], NULL);
        }
        // Now allocate 4 brand-new live Young VTs in a fresh unpinned region.
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        for (int i = 0; i < 4; i++) {
            MockSuspendedStacks *yvt =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            yvt->capturedStackBuf = (void *)&youngStacks[i];
            scalanative_GC_trace_owned(yvt, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            helixStoreRef(&vtKeepRoots[4 + i], yvt);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        assert(HelixCollector_CollectOld(&helixHeap, true));
        // Every entry inside [0..specialOldPrefix) MUST be strictly non-Young!
        assert(helixHeap.specialOldPrefix <= helixHeap.specialObjectCount);
        for (size_t idx = 0U; idx < helixHeap.specialOldPrefix; idx++) {
            Object *spObj = helixHeap.specialObjects[idx].obj;
            assert(spObj != NULL && HelixHeap_ContainsPtr(&helixHeap, spObj));
            uint32_t spR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)spObj);
            HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
                &helixHeap.regions[spR].state, memory_order_acquire);
            assert(spSt != HELIX_REGION_YOUNG &&
                   spSt != HELIX_REGION_YOUNG_SURVIVOR);
        }
        // Trigger Young GC so the 4 Young VTs evacuate; verify zero dangling
        // or forwarded pointers remain in `helixHeap.specialObjects`.
        HelixCollector_CollectYoung(&helixHeap, true);
        for (size_t idx = 0U; idx < helixHeap.specialObjectCount; idx++) {
            Object *spObj = helixHeap.specialObjects[idx].obj;
            assert(spObj != NULL && HelixHeap_ContainsPtr(&helixHeap, spObj));
            uint32_t spR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)spObj);
            HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
                &helixHeap.regions[spR].state, memory_order_acquire);
            assert(!HelixRegion_IsInactiveState(spSt));
            assert(!HelixObject_IsForwardedWord(
                HelixObject_LoadHeaderAcquire(spObj)));
        }
        // Clean up test VTs.
        for (int i = 0; i < 8; i++) {
            MockSuspendedStacks *vt =
                (MockSuspendedStacks *)helixLoadRef(&vtKeepRoots[i]);
            if (vt != NULL) {
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&vt->capturedStackBuf, 0U,
                    memory_order_release);
            }
            helixStoreRef(&vtKeepRoots[i], NULL);
        }
        scalanative_GC_remove_roots(vtKeepRoots, vtKeepRoots + 8);
    }

    printf("[Test 55] PASS (copy-pool caps, zero-evacAbort budgets, 32 groups "
           "+ 256MiB cap, >32KiB STW root chunking, HAS_FORWARDED scrub, "
           "assist, per-age PLAB, O(1) VT specialBuf & concurrent explicit "
           "GC)\n");
}

// =============================================================================
// Test 56: Wave 2B.0 Zero-Drift HelixPolicy Engine, GC_HELIX_VERIFY=1,
//          FIFO Region Quarantine Ring (0xDD + PROT_NONE), Stress-Evac &
//          HELIX_RACE_POINT Micro-Chaos Jitter
// =============================================================================
NOINLINE void
test_wave2b0_verify_quarantine_stress_evac_race_jitter_and_policy(void) {
    printf("[Test 56] Wave 2B.0 HelixPolicy Pure Engine, GC_HELIX_VERIFY, "
           "Quarantine Ring (0xDD/PROT_NONE) & Race Jitter...\n");

    // 1. Pure `HelixPolicy_*` unit boundary checks (zero-drift single source of
    //    truth shared with runtime, `check-helix-pacing.py` ctypes, and CBMC).
    {
        assert(HelixPolicy_MinFreeReserveForCommitted(1024U, 2048U) == 2U);
        assert(HelixPolicy_MinFreeReserveForCommitted(2048U, 2048U) == 128U);
        assert(HelixPolicy_MinFreeReserveForCommitted(16U, 16U) == 2U);

#if UINTPTR_MAX == UINT64_MAX
        assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20,
                                             (size_t)16U << 20, 0U) == 17U);
        assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20,
                                             (size_t)32U << 20, 0U) == 18U);
        uint32_t shift1T = HelixPolicy_ChooseRegionShift(
            (size_t)64U << 30, (size_t)1024U << 30, 0U);
        assert(shift1T >= HELIX_MIN_REGION_SHIFT &&
               shift1T <= HELIX_MAX_REGION_SHIFT);
        assert((((size_t)1024U << 30) >> shift1T) <= HELIX_CRDT_MAX_REGIONS);
#else
        assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20,
                                             (size_t)16U << 20, 0U) == 16U);
        assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20,
                                             (size_t)32U << 20, 0U) == 18U);
        uint32_t shift1G = HelixPolicy_ChooseRegionShift((size_t)64U << 20,
                                                         (size_t)1U << 30, 0U);
        assert(shift1G >= HELIX_MIN_REGION_SHIFT &&
               shift1G <= HELIX_MAX_REGION_SHIFT);
        assert((((size_t)1U << 30) >> shift1G) <= HELIX_CRDT_MAX_REGIONS);
#endif

        assert(HelixPolicy_HasUsableRecycledGapHeadroom(65536U, 16384U, 3U));
        assert(!HelixPolicy_HasUsableRecycledGapHeadroom(65536U, 16384U, 4U));
        assert(!HelixPolicy_HasUsableRecycledGapHeadroom(8192U, 16384U, 0U));

        assert(HelixPolicy_ComputeOldHysteresisFloor(2048U, 2048U, 1890U,
                                                     1300U) == 1918U);
        assert(HelixPolicy_ComputeOldHysteresisFloor(2048U, 2048U, 1000U,
                                                     1300U) == 0U);

        // Overflow-free exact 75% cohort-retention snap at extreme byte counts.
        HelixTenuringInput tIn;
        memset(&tIn, 0, sizeof(tIn));
        tIn.committedEnd = 2048U;
        tIn.regionSize = (size_t)8U << 20;
        tIn.nonOldRegions = 512U;
        tIn.maxPromotionAge = HELIX_MAX_PROMOTION_AGE;
        tIn.curThreshold = 2U;
#if UINTPTR_MAX == UINT64_MAX
        tIn.csetSurvInputBytes = (size_t)1ULL << 62;
        tIn.promotedBytes = (size_t)3ULL << 60; // exact 75.0%
        tIn.youngSurvivalPermille = 50U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 2U);
        tIn.promotedBytes = ((size_t)3ULL << 60) - 1U; // strictly < 75%
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 3U);
#else
        tIn.csetSurvInputBytes = (size_t)1U << 30;
        tIn.promotedBytes = (size_t)3U << 28; // exact 75.0%
        tIn.youngSurvivalPermille = 50U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 2U);
        tIn.promotedBytes = ((size_t)3U << 28) - 1U; // strictly < 75%
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 3U);
#endif
        // Filling the heap: promote on the first copy once survival and the
        // aged cohort are both high, and keep to it until survival drops.
        {
            HelixTenuringInput f = tIn;
            f.csetSurvInputBytes = (size_t)64U << 20;
            f.promotedBytes = (size_t)64U << 20;
            f.youngSurvivalPermille = HELIX_FILL_ENTER_SURVIVAL_PM;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 1U);
            f.youngSurvivalPermille = HELIX_FILL_ENTER_SURVIVAL_PM - 1U;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 2U);
            f.curThreshold = 1U;
            f.csetSurvInputBytes = 0U;
            f.promotedBytes = 0U;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 1U);
            f.youngSurvivalPermille = HELIX_FILL_STAY_SURVIVAL_PM - 1U;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 2U);
            // No cohort seen yet, a cohort that died, or a compact heap.
            f.curThreshold = 2U;
            f.youngSurvivalPermille = 1000U;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 2U);
            f.csetSurvInputBytes = (size_t)64U << 20;
            f.promotedBytes = (size_t)32U << 20;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 2U);
            f.promotedBytes = (size_t)64U << 20;
            f.committedEnd = 63U;
            assert(HelixPolicy_ComputeNextTenuringThreshold(&f) == 2U);
        }
        // Clamp-ordering edge cases: curThreshold==0 must still respect minAge,
        // and maxPromotionAge==0 clamps to HELIX_MIN_PROMOTION_AGE.
        tIn.curThreshold = 0U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 2U);
        tIn.maxPromotionAge = 0U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) ==
               (uint8_t)HELIX_MIN_PROMOTION_AGE);

        // Stress-evac & recycled-gap suppression contract.
        HelixYoungTriggerInput yIn;
        memset(&yIn, 0, sizeof(yIn));
        yIn.committed = 128U;
        yIn.maxRegions = 128U;
        yIn.minRegions = 32U;
        yIn.regionShift = 18U;
        yIn.regionSize = (size_t)256U << 10;
        yIn.heapMaxBytes = (size_t)32U << 20;
        yIn.youngR = 2U;
        yIn.freeR = 120U;
        yIn.youngGcCount = 5ULL;
        yIn.youngTriggerRatio = 0.25;
        yIn.minYoungRatio = 0.25;
        yIn.maxYoungRatio = 0.50;
        yIn.stressEvacEnabled = 1U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&yIn));
        yIn.hasUsableRecycledGaps = 1U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&yIn));
        yIn.hasUsableRecycledGaps = 0U;
        yIn.youngR = 1U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&yIn));

        // Flat grouping wrapper directly calling production HelixGrouping.c:
        // verify strict <= 256 MiB per-group cap on bimodal 9,000-region heap.
        const uint32_t nOld = 9000U;
        const uint32_t totalComm = 9512U;
        uint32_t *gIds = (uint32_t *)malloc(nOld * sizeof(uint32_t));
        size_t *gLive = (size_t *)malloc(nOld * sizeof(size_t));
        uint8_t *gPin = (uint8_t *)calloc(nOld, sizeof(uint8_t));
        uint32_t *outIds = (uint32_t *)malloc(nOld * sizeof(uint32_t));
        uint32_t outOff[HELIX_MAX_GROUPS + 1];
        assert(gIds != NULL && gLive != NULL && gPin != NULL && outIds != NULL);
        for (uint32_t i = 0U; i < nOld; i++) {
            gIds[i] = i + 1U;
            gLive[i] = (i < 400U) ? ((size_t)64U << 10) : ((size_t)1638U << 10);
        }
        size_t estFree = 0U;
        uint32_t totSel = 0U;
        uint32_t gCnt = HelixPolicy_ConstructGroupsFlat(
            totalComm, (size_t)2U << 20, 512U, 0.0, 0.05, 0.85, 0.85,
            HELIX_MAX_GROUPS, gIds, gLive, gPin, nOld, outOff,
            HELIX_MAX_GROUPS + 1U, outIds, nOld, &estFree, &totSel);
        assert(gCnt == HELIX_MAX_GROUPS);
        assert(totSel >= 5400U);
        for (uint32_t g = 0U; g < gCnt; g++) {
            size_t sumLive = 0U;
            for (uint32_t p = outOff[g]; p < outOff[g + 1U]; p++) {
                uint32_t rid = outIds[p];
                assert(rid >= 1U && rid <= nOld);
                sumLive += gLive[rid - 1U];
            }
            assert(sumLive <= HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        }
        // Truncated `outIdsCap` must keep CSR offsets strictly <= `outIdsCap`,
        // and undersized `outOffsetsCap` must fail closed (return 0).
        uint32_t smallIds[8];
        uint32_t smallOff[HELIX_MAX_GROUPS + 1];
        uint32_t gTrunc = HelixPolicy_ConstructGroupsFlat(
            totalComm, (size_t)2U << 20, 512U, 0.0, 0.05, 0.85, 0.85,
            HELIX_MAX_GROUPS, gIds, gLive, gPin, nOld, smallOff,
            HELIX_MAX_GROUPS + 1U, smallIds, 8U, &estFree, &totSel);
        assert(gTrunc == HELIX_MAX_GROUPS);
        assert(smallOff[gTrunc] == 8U);
        assert(HelixPolicy_ConstructGroupsFlat(
                   totalComm, (size_t)2U << 20, 512U, 0.0, 0.05, 0.85, 0.85,
                   HELIX_MAX_GROUPS, gIds, gLive, gPin, nOld, smallOff, 4U,
                   smallIds, 8U, &estFree, &totSel) == 0U);
        free(gIds);
        free(gLive);
        free(gPin);
        free(outIds);
    }

    // 2. Runtime `GC_HELIX_VERIFY=1` + FIFO Quarantine (`0xDD` + `PROT_NONE`) +
    //    `GC_HELIX_STRESS_EVAC=1` + `HELIX_RACE_POINT` micro-chaos jitter.
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    uint32_t savedQCap =
        atomic_load_explicit(&helixHeap.quarantineCap, memory_order_acquire);
    bool savedQProt = atomic_load_explicit(&helixHeap.quarantineProtNone,
                                           memory_order_acquire);
    bool savedStress = atomic_load_explicit(&helixHeap.stressEvacEnabled,
                                            memory_order_acquire);
    bool savedRace = atomic_load_explicit(&helixHeap.raceJitterEnabled,
                                          memory_order_acquire);

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    HelixVerify_SetEnabled(&helixHeap, true);
    HelixVerify_SetQuarantine(&helixHeap, 4U, true);
    HelixVerify_SetStressEvac(&helixHeap, true);
    HelixVerify_SetRaceJitter(&helixHeap, true);

    uint64_t v0 =
        atomic_load_explicit(&helixHeap.verifyPasses, memory_order_acquire);
    uint64_t q0 = atomic_load_explicit(&helixHeap.quarantinePoisonedCount,
                                       memory_order_acquire);
    uint64_t r0 =
        atomic_load_explicit(&helixHeap.racePointsHit, memory_order_acquire);
    uint64_t yg0 =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);

    // 2a. Deterministically hit `HELIX_RACE_POINT` inside
    //     `helixLoadBarrierEvacSlow` (>= 8 times so both fast increment and
    //     micro-yield path are exercised cleanly).
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 12, sizeof(HelixRef_t));
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        TestNode *srcNodes[10];
        uint32_t srcRegion = UINT32_MAX;
        for (int i = 0; i < 10; i++) {
            srcNodes[i] = allocNode(560000ULL + (uint64_t)i);
            assert(srcNodes[i] != NULL);
            if (i == 0) {
                srcRegion =
                    HelixHeap_RegionIndex(&helixHeap, (uintptr_t)srcNodes[i]);
            }
            assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)srcNodes[i]) ==
                   srcRegion);
            helixRawStoreField(&hSlots[i], srcNodes[i]);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        helixHeap.csetTable[srcRegion] = HELIX_CSET_YOUNG;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
        for (int i = 0; i < 10; i++) {
            TestNode *moved = (TestNode *)helixLoadRef(&hSlots[i]);
            assert(moved != NULL && moved != srcNodes[i]);
            verifyNode(moved, 560000ULL + (uint64_t)i);
        }
        // Scrub forwarded 0b11 shells in `srcRegion` just like Finish-Young STW
        // before disarming CSet so subsequent cycles never encounter stale
        // forwarding pointers into reclaimed/quarantined To-Space regions.
        helix_scrubForwardedShellsInPinnedRegionSTW(&helixHeap, srcRegion);
        helixHeap.csetTable[srcRegion] = HELIX_CSET_NONE;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_NONE, memory_order_release);
        HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    }
    quiesceBgGcEnd();

    // 2b. Exercise Young GC, Old Group GC (including OLD_LEAF primitive arrays
    //     + WeakReference + garbage regions entering FIFO quarantine), and
    //     Full STW GC under `GC_HELIX_VERIFY=1` + `GC_HELIX_QUARANTINE=4`.
    static _Atomic(uintptr_t) v56Root = 0;
    static _Atomic(uintptr_t) v56WeakRoot = 0;
    scalanative_GC_add_roots(&v56Root, &v56Root + 1);
    scalanative_GC_add_roots(&v56WeakRoot, &v56WeakRoot + 1);
    {
        const size_t nKeep = 128U;
        ArrayHeader *rootArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nKeep, sizeof(HelixRef_t));
        helixStoreRef(&v56Root, rootArr);
        for (size_t i = 0U; i < nKeep; i++) {
            TestNode *n = allocNode(561000ULL + i);
            ArrayHeader *leaf = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 256U, 1U);
            ((uint8_t *)(leaf + 1))[0] = (uint8_t)(i & 0xFFU);
            helixStoreRef((HelixAtomicRef_t *)&n->next, leaf);
            ArrayHeader *ra = (ArrayHeader *)helixLoadRef(&v56Root);
            helixStoreRef(&((HelixAtomicRef_t *)(ra + 1))[i], n);
        }
        // Allocate several regions of unreachable Young garbage so Young GC
        // reclaims regions directly into the 0xDD/PROT_NONE quarantine ring.
        for (int g = 0; g < 600; g++) {
            (void)scalanative_GC_alloc_array(byteArrayRtti, 2048U, 1U);
        }
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        TestNode *ephem = allocNode(569999ULL);
        helixRawStoreField(&wr->referent, ephem);
        ephem = NULL;
        helixStoreRef(&v56WeakRoot, wr);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire) >
           yg0);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(HelixCollector_CollectFullSTW(&helixHeap, true, false));

    // Verify all rooted nodes & OLD_LEAF arrays survived intact.
    {
        ArrayHeader *ra = (ArrayHeader *)helixLoadRef(&v56Root);
        assert(ra != NULL && ra->length == 128U);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(ra + 1);
        for (size_t i = 0U; i < 128U; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
            verifyNode(n, 561000ULL + i);
            ArrayHeader *leaf =
                (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&n->next);
            assert(leaf != NULL && leaf->length == 256U);
            assert(((uint8_t *)(leaf + 1))[0] == (uint8_t)(i & 0xFFU));
        }
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&v56WeakRoot);
        assert(wr != NULL);
        assert(helixRawLoadField(&wr->referent) == NULL);
    }

    uint64_t v1 =
        atomic_load_explicit(&helixHeap.verifyPasses, memory_order_acquire);
    uint64_t q1 = atomic_load_explicit(&helixHeap.quarantinePoisonedCount,
                                       memory_order_acquire);
    uint64_t r1 =
        atomic_load_explicit(&helixHeap.racePointsHit, memory_order_acquire);
    assert(v1 > v0);
    assert(q1 > q0);
    assert(r1 >= r0 + 10ULL);

    // Flush quarantine and verify all quarantined regions cleanly return to
    // writable FREE state with zero leaked PROT_NONE mappings.
    (void)HelixVerify_FlushQuarantine(&helixHeap);
    mutex_lock(&helixHeap.regionLock);
    assert(helixHeap.quarantineCount == 0U);
    assert(helixHeap.quarantineProtMask == 0U);
    mutex_unlock(&helixHeap.regionLock);

    // Clean up roots & restore prior verify/quarantine/chaos settings.
    helixStoreRef(&v56Root, NULL);
    helixStoreRef(&v56WeakRoot, NULL);
    scalanative_GC_remove_roots(&v56Root, &v56Root + 1);
    scalanative_GC_remove_roots(&v56WeakRoot, &v56WeakRoot + 1);
    HelixVerify_SetRaceJitter(&helixHeap, savedRace);
    HelixVerify_SetStressEvac(&helixHeap, savedStress);
    HelixVerify_SetQuarantine(&helixHeap, savedQCap, savedQProt);
    HelixVerify_SetEnabled(&helixHeap, savedVerify);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("[Test 56] PASS (verifyPasses=+%llu, quarantinePoisoned=+%llu, "
           "racePointsHit=+%llu, HelixPolicy unit & bimodal 32-group cap OK)\n",
           (unsigned long long)(v1 - v0), (unsigned long long)(q1 - q0),
           (unsigned long long)(r1 - r0));
}

// =============================================================================
// Test 57: Wave 2B.1 HelixMemoryControl (Cgroup v1/v2, Soft-Max Closed-Loop,
//          Logarithmic Burst, 2.56x->1.5x Old Headroom, Lazy Pre-Touch,
//          Evac-Time Max-Young Cap, and GC_HELIX_MODE=none Epsilon Bypass)
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
// What the end of a concurrent Old cycle looks like to a caller that waits.
static _Atomic(uint32_t) g_explicitBgWeakCbHits = 0U;
static void explicitBgWeakCallbackStub(void) {
    atomic_fetch_add_explicit(&g_explicitBgWeakCbHits, 1U,
                              memory_order_acq_rel);
}

static void *endRunningOldCycleThread(void *arg) {
    bool finishSecondBgCycle = (arg != NULL);
    usleep(20000);
    GCHooks_markStarted();
    GCHooks_markCompleted();
    atomic_fetch_add_explicit(&helixHeap.oldGcCount, 1ULL,
                              memory_order_acq_rel);
    if (!finishSecondBgCycle) {
        atomic_store_explicit(&helixHeap.oldGcActive, false,
                              memory_order_release);
        HelixHeap_NotifyGcProgress(&helixHeap);
        return NULL;
    }
    // Simulate background coordinator immediately starting and finishing the
    // post-call Old cycle (which clears a weak reference) while holding
    // `explicitGcActive`.
    HelixHeap_NotifyGcProgress(&helixHeap);
    usleep(15000);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, true,
                          memory_order_release);
    GCHooks_markStarted();
    GCHooks_markCompleted();
    atomic_fetch_add_explicit(&helixHeap.oldGcCount, 1ULL,
                              memory_order_acq_rel);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    atomic_store_explicit(&helixHeap.explicitGcActive, false,
                          memory_order_release);
    HelixHeap_NotifyGcProgress(&helixHeap);
    return NULL;
}
#endif

NOINLINE void
test_wave2b1_memory_control_cgroup_softmax_pretouch_and_epsilon(void) {
    printf("[Test 57] Wave 2B.1 HelixMemoryControl (cgroup, soft-max, "
           "pre-touch, epsilon)...\n");

    // 1. Pure cgroup v1/v2 memory & CPU quota parsers.
    {
        uint64_t memVal = 0ULL;
        assert(
            !HelixMemoryControl_ParseCgroupMemoryValue("max\n", 4U, &memVal));
        assert(!HelixMemoryControl_ParseCgroupMemoryValue(
            "9223372036854771712\n", 20U, &memVal)); // v1 PAGE_COUNTER_MAX
        assert(!HelixMemoryControl_ParseCgroupMemoryValue(
            "9223372036854775807\n", 20U, &memVal)); // LONG_MAX
        assert(!HelixMemoryControl_ParseCgroupMemoryValue(
            "99999999999999999999\n", 21U, &memVal)); // uint64 overflow
        assert(!HelixMemoryControl_ParseCgroupMemoryValue("0\n", 2U, &memVal));
        assert(!HelixMemoryControl_ParseCgroupMemoryValue("123abc\n", 7U,
                                                          &memVal));
        assert(HelixMemoryControl_ParseCgroupMemoryValue("2147483648\n", 11U,
                                                         &memVal));
        assert(memVal == ((uint64_t)2ULL << 30));

        // Cgroup v2 memory.stat inactive_file extraction.
        const char *statSample =
            "anon 104857600\nfile 524288000\ninactive_file 419430400\n";
        uint64_t inactFile = 0ULL;
        assert(HelixMemoryControl_ParseCgroupV2InactiveFile(
            statSample, strlen(statSample), &inactFile));
        assert(inactFile == 419430400ULL);
        assert(!HelixMemoryControl_ParseCgroupV2InactiveFile("anon 1024\n", 10U,
                                                             &inactFile));

        double cores = 0.0;
        assert(!HelixMemoryControl_ParseCgroupV2CpuMax("max 100000\n", 11U,
                                                       &cores));
        assert(!HelixMemoryControl_ParseCgroupV2CpuMax("100000\n", 7U, &cores));
        assert(
            !HelixMemoryControl_ParseCgroupV2CpuMax("0 100000\n", 9U, &cores));
        assert(
            !HelixMemoryControl_ParseCgroupV2CpuMax("100000 0\n", 9U, &cores));
        assert(HelixMemoryControl_ParseCgroupV2CpuMax("50000 100000\n", 13U,
                                                      &cores));
        assert(cores > 0.49 && cores < 0.51);
        assert(HelixMemoryControl_ParseCgroupV2CpuMax("250000 100000\n", 14U,
                                                      &cores));
        assert(cores > 2.49 && cores < 2.51);

        assert(!HelixMemoryControl_ParseCgroupV1CpuQuota("-1\n", 3U, "100000\n",
                                                         7U, &cores));
        assert(!HelixMemoryControl_ParseCgroupV1CpuQuota(
            "- 1\n", 4U, "100000\n", 7U, &cores));
        assert(!HelixMemoryControl_ParseCgroupV1CpuQuota(
            "+ 150000\n", 9U, "100000\n", 7U, &cores));
        assert(HelixMemoryControl_ParseCgroupV1CpuQuota(
            "150000\n", 7U, "100000\n", 7U, &cores));
        assert(cores > 1.49 && cores < 1.51);

        // Container heap reserve: max(15%, 256 MiB) for >= 1 GiB; 25% for < 1
        // GiB; never exceeds cgroup limit even on tiny containers; passthrough
        // when unlimited or >= host RAM.
#if UINTPTR_MAX == UINT64_MAX
        const size_t hostRef = (size_t)((uint64_t)16ULL << 30);
        const size_t c4G = (size_t)((uint64_t)4ULL << 30);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(hostRef, 0ULL,
                                                            false) == hostRef);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)1ULL << 30, true) ==
               (size_t)((uint64_t)768ULL << 20));
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)4ULL << 30, true) ==
               (c4G - (size_t)(((uint64_t)c4G * 15ULL) / 100ULL)));
#else
        const size_t hostRef = (size_t)((uint64_t)1536ULL << 20);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(hostRef, 0ULL,
                                                            false) == hostRef);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)1ULL << 30, true) ==
               (size_t)((uint64_t)768ULL << 20));
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)4ULL << 30, true) == hostRef);
#endif
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)256ULL << 20, true) ==
               (size_t)((uint64_t)192ULL << 20));
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)4ULL << 20, true) <=
               (size_t)((uint64_t)4ULL << 20));

        // Thread clamping to min(affinity, max(1, ceil(quota/period))).
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(16, 0.5, true) == 1);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(16, 1.2, true) == 2);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(16, 2.0, true) == 2);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(2, 8.0, true) == 2);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(8, 0.0, false) == 8);
    }

    // 2. Pure softMaxRegions closed-loop transitions, logarithmic startup
    //    burst, Good-Neighbor backoff, 2.56x -> 1.5x Old headroom convergence,
    //    and GC_HELIX_MAX_YOUNG_SIZE / evac-time nursery cap.
    {
        // Startup burst: 32M -> 64M -> 128M -> 192M/256M at 512 KB regions.
        HelixSoftMaxInput sIn = {
            .committed = 64U,
            .curSoftMax = 64U,
            .minRegions = 64U,
            .softMaxCeiling = 4096U,
            .maxRegions = 4096U,
            .usedRegions = 40U,
            .peakUsedRegions = 40U,
            .gcIntensityPermille = 120U,
            .targetIntensityPermille = 50U,
            .youngSurvivalPermille = 300U,
            .youngAllocRateBps = (uint64_t)1200ULL << 20,
            .regionSize = (size_t)512U << 10,
            .freeHostMemPermille = 600U,
            .isOldGc = 0U,
            .isIdleTick = 0U,
        };
        uint32_t sm1 = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(sm1 == 128U); // 32M -> 64M
        sIn.committed = 128U;
        sIn.curSoftMax = 128U;
        sIn.peakUsedRegions = 64U;
        uint32_t sm2 = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(sm2 == 256U); // 64M -> 128M
        sIn.committed = 256U;
        sIn.curSoftMax = 256U;
        sIn.peakUsedRegions = 128U;
        uint32_t sm3 = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(sm3 == 384U); // 128M -> 192M

        // Low-utilization (< 25% committed used) must NOT bloat softMaxRegions.
        sIn.usedRegions = 2U;
        sIn.peakUsedRegions = 2U;
        assert(HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn) == 256U);
        sIn.usedRegions = 40U;
        sIn.peakUsedRegions = 128U;

        // Explicit softMaxCeiling clamps strictly.
        sIn.softMaxCeiling = 200U;
        sIn.committed = 180U;
        sIn.curSoftMax = 180U;
        assert(HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn) == 200U);

        // Good-Neighbor (< 12% free host RAM) backs off -12.5% (well above
        // utilization gate).
        sIn.softMaxCeiling = 4096U;
        sIn.committed = 512U;
        sIn.curSoftMax = 512U;
        sIn.usedRegions = 100U;
        sIn.peakUsedRegions = 256U;
        sIn.freeHostMemPermille = 80U;
        uint32_t gn = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(gn == 448U);

        // Idle tick decays -10%.
        sIn.freeHostMemPermille = 700U;
        sIn.isIdleTick = 1U;
        uint32_t idle = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(idle == 461U);

        // Grow step: distinguish normal vs softMax gap vs Epsilon mode.
        HelixGrowInput gIn = {
            .curCommitted = 64U,
            .softMaxRegions = 96U,
            .softMaxCeiling = 2048U,
            .maxRegions = 2048U,
            .regionSize = (size_t)512U << 10,
            .youngGcCount = 5ULL,
            .youngAllocRateBps = (uint64_t)100ULL << 20,
            .freeHostMemPermille = 700U,
            .epsilonMode = 0U,
        };
        assert(HelixMemoryControl_ComputeGrowRegions(&gIn) == 32U); // toSoft
        gIn.curCommitted = 512U;
        gIn.softMaxRegions = 512U;
        assert(HelixMemoryControl_ComputeGrowRegions(&gIn) == 128U); // +25%
        gIn.epsilonMode = 1U;
        assert(HelixMemoryControl_ComputeGrowRegions(&gIn) == 512U); // 2x eps

        // Smooth 2.56x -> 1.50x Old headroom convergence on >= 16 GiB live.
        // 1 GiB live (512 x 2 MiB): ~2.56x + 4 -> ~1316 regions.
        uint32_t smallHead = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
            512U, (size_t)2U << 20, 0.65, 0U, 65536U);
        assert(smallHead >= 1300U && smallHead <= 1330U);
        // 10 GiB midpoint (1280 x 8 MiB): strictly between 1.50x and 2.56x.
        uint32_t midHead = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
            1280U, (size_t)8U << 20, 0.65, 0U, 65536U);
        assert(midHead > 1280U * 18U / 10U && midHead < 1280U * 23U / 10U);
        // 20 GiB live (2560 x 8 MiB): 1.50x + 4 = 3844 regions.
        uint32_t bigHead = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
            2560U, (size_t)8U << 20, 0.65, 0U, 65536U);
        assert(bigHead >= 3840U && bigHead <= 3848U);

        // GC_HELIX_MAX_YOUNG_SIZE strict override vs evac-time tightening.
#if UINTPTR_MAX == UINT64_MAX
        const size_t youngMaxRef = (size_t)8U << 30;
        const uint32_t softRef = 2048U;
#else
        const size_t youngMaxRef = (size_t)2U << 30;
        const uint32_t softRef = 512U;
#endif
        uint32_t expYoung = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
            youngMaxRef, (size_t)4U << 20, 22U, (size_t)128U << 20, 1000000ULL,
            100U, softRef);
        assert(expYoung == 32U); // 128 MiB / 4 MiB
        uint32_t normYoung = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
            youngMaxRef, (size_t)4U << 20, 22U, 0U, 50000000ULL, 300U, softRef);
        uint32_t tightYoung =
            HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
                youngMaxRef, (size_t)4U << 20, 22U, 0U, 600000000ULL, 300U,
                softRef);
#if UINTPTR_MAX == UINT64_MAX
        assert(tightYoung >= 8U && tightYoung < normYoung && normYoung <= 512U);
#else
        assert(tightYoung >= 8U && tightYoung == normYoung &&
               normYoung <= 512U);
#endif
    }

    // 3. Live runtime integration: ThreadCpuTimeNs, QueryFreeHostMemPermille,
    //    Lazy Background Pre-Touch + decay/shrink RSS release, softMax
    //    overshoot non-thrashing, and GC_HELIX_MODE=none Epsilon bypass.
    {
        uint64_t cpuA = HelixMemoryControl_ThreadCpuTimeNs();
        volatile uint64_t sink = 0ULL;
        for (uint32_t k = 0U; k < 200000U; k++) {
            sink += (uint64_t)k * 3ULL;
        }
        (void)sink;
        uint64_t cpuB = HelixMemoryControl_ThreadCpuTimeNs();
        assert(cpuB > cpuA);

        uint32_t hostPm =
            HelixMemoryControl_QueryFreeHostMemPermille(&helixHeap);
        // 0 is a valid answer on a host that is almost out of memory.
        assert(hostPm <= 1000U);

        // Compact + shrink tail first so TryGrow(8U) has guaranteed headroom.
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        quiesceBgGcBegin();
        bool savedPretouch =
            HelixMemoryControl_IsPretouchEnabled(&helixHeap.memCtrl);
        HelixMemoryControl_SetPretouchEnabled(&helixHeap, true);
        uint32_t commBefore = HelixHeap_CommittedRegions(&helixHeap);
        assert(commBefore + 8U <= helixHeap.maxRegions);
        assert(HelixHeap_TryGrow(&helixHeap, 8U));
        // Make the first 2 newly grown FREE regions cleanly zeroed + CLEAN so
        // PretouchStep deterministically pre-touches them even when earlier
        // tests already raised highWaterCommitted.
        mutex_lock(&helixHeap.regionLock);
        uint32_t commNow57 = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t cleanSeed = 0U;
        for (uint32_t id = commBefore; id < commNow57 && cleanSeed < 2U; id++) {
            HelixRegion *r = &helixHeap.regions[id];
            if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
                HELIX_REGION_FREE) {
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, id);
                memset((void *)base, 0, helixHeap.regionSize);
                atomic_store_explicit(&r->dirtyLimit, base,
                                      memory_order_release);
                r->decayState = HELIX_REGION_DECAY_CLEAN;
                HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                uint32_t w = id >> 6;
                uint64_t bm = 1ULL << (id & 63U);
                bool wasMuzzy = (helixHeap.freeMuzzyBitmap[w] & bm) != 0ULL;
                bool wasClean = ((helixHeap.freeColdBitmap[w] &
                                  ~helixHeap.freeMuzzyBitmap[w]) &
                                 bm) != 0ULL;
                helixHeap.freeHotBitmap[w] &= ~bm;
                helixHeap.freeMuzzyBitmap[w] &= ~bm;
                helixHeap.freeColdBitmap[w] |= bm;
                if (wasMuzzy) {
                    atomic_fetch_sub_explicit(&helixHeap.freeMuzzyRegionCount,
                                              1U, memory_order_release);
                }
                if (!wasClean) {
                    atomic_fetch_add_explicit(&helixHeap.freeCleanRegionCount,
                                              1U, memory_order_release);
                }
                cleanSeed++;
            }
        }
        atomic_store_explicit(
            &helixHeap.memCtrl.pretouchPendingRange,
            HelixMemoryControl_PackPretouchRange(commBefore, commNow57),
            memory_order_release);
        mutex_unlock(&helixHeap.regionLock);
        uint32_t freeBefore = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                   memory_order_acquire);
        // Temporarily set freeHostMemPermille high so test is deterministic
        // even on low-free-RAM CI hosts; invalidated immediately after.
        uint64_t nowNs = Time_current_nanos();
        atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 800U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.memCtrl.lastHostMemProbeNs, nowNs,
                              memory_order_release);
        uint64_t ptBefore = atomic_load_explicit(
            &helixHeap.memCtrl.pretouchedRegions, memory_order_acquire);
        bool savedBlocked = atomic_load_explicit(&helixHeap.youngGcBlocked,
                                                 memory_order_acquire);
        // Verify safety gate: PretouchStep must return 0 while youngGcBlocked.
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_release);
        assert(HelixMemoryControl_PretouchStep(&helixHeap, 2U) == 0U);
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_release);
        // Pre-touch is skipped while the host is oversubscribed. The idle
        // coordinator may refresh that signal at any time, so clear it again
        // when a step was skipped.
        uint32_t touchedNow = 0U;
        for (int attempt = 0; attempt < 100 && touchedNow == 0U; attempt++) {
            atomic_store_explicit(&helixHeap.memCtrl.cfsThrottlePermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.oversubPenaltyPermille, 0U,
                                  memory_order_relaxed);
            touchedNow = HelixMemoryControl_PretouchStep(&helixHeap, 2U);
        }
        atomic_store_explicit(&helixHeap.youngGcBlocked, savedBlocked,
                              memory_order_release);
        uint64_t ptAfter = atomic_load_explicit(
            &helixHeap.memCtrl.pretouchedRegions, memory_order_acquire);
        assert(touchedNow == cleanSeed && cleanSeed == 2U);
        assert(ptAfter == ptBefore + touchedNow);
        assert(HelixRegion_HasFlag(&helixHeap.regions[commBefore],
                                   HELIX_REGION_FLAG_PRETOUCHED));
        uint32_t freeAfter = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                  memory_order_acquire);
        assert(freeAfter == freeBefore);

        // Verify ClearRegionMetadata preserves HELIX_REGION_FLAG_PRETOUCHED on
        // partial-use (dirty = base + 4096 + PRETOUCHED) regions so
        // TryShrinkTail releases the full pre-touched span and clears the flag.
        uintptr_t basePartial = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, commBefore + 1U);
        atomic_store_explicit(&helixHeap.regions[commBefore + 1U].dirtyLimit,
                              basePartial + (uintptr_t)4096U,
                              memory_order_release);
        HelixHeap_ClearRegionMetadata(&helixHeap, commBefore + 1U, true);
        assert(HelixRegion_HasFlag(&helixHeap.regions[commBefore + 1U],
                                   HELIX_REGION_FLAG_PRETOUCHED));
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[commBefore],
                                    HELIX_REGION_FLAG_PRETOUCHED));
        assert(!HelixRegion_HasFlag(&helixHeap.regions[commBefore + 1U],
                                    HELIX_REGION_FLAG_PRETOUCHED));

        // Non-tail pre-touched CLEAN region in freeColdBitmap must be decayed
        // and have PRETOUCHED cleared by DecayFreeRegionsMode(&helixHeap,true).
        uint32_t nonTailId = UINT32_MAX;
        mutex_lock(&helixHeap.regionLock);
        uint32_t commPostShrink = HelixHeap_CommittedRegions(&helixHeap);
        for (uint32_t id = 0U; id < commPostShrink; id++) {
            HelixRegion *r = &helixHeap.regions[id];
            if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
                HELIX_REGION_FREE) {
                uintptr_t b = HelixRegion_Base(helixHeap.heapBase,
                                               helixHeap.regionShift, id);
                memset((void *)b, 0, helixHeap.regionSize);
                atomic_store_explicit(&r->dirtyLimit, b, memory_order_release);
                r->decayState = HELIX_REGION_DECAY_CLEAN;
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                uint32_t w = id >> 6;
                uint64_t bm = 1ULL << (id & 63U);
                bool wasMuzzy = (helixHeap.freeMuzzyBitmap[w] & bm) != 0ULL;
                bool wasClean = ((helixHeap.freeColdBitmap[w] &
                                  ~helixHeap.freeMuzzyBitmap[w]) &
                                 bm) != 0ULL;
                helixHeap.freeHotBitmap[w] &= ~bm;
                helixHeap.freeMuzzyBitmap[w] &= ~bm;
                helixHeap.freeColdBitmap[w] |= bm;
                if (wasMuzzy) {
                    atomic_fetch_sub_explicit(&helixHeap.freeMuzzyRegionCount,
                                              1U, memory_order_release);
                }
                if (!wasClean) {
                    atomic_fetch_add_explicit(&helixHeap.freeCleanRegionCount,
                                              1U, memory_order_release);
                }
                nonTailId = id;
                break;
            }
        }
        atomic_store_explicit(&helixHeap.memCtrl.pretouchPendingRange,
                              HelixMemoryControl_PackPretouchRange(
                                  commPostShrink, commPostShrink),
                              memory_order_release);
        mutex_unlock(&helixHeap.regionLock);
        assert(nonTailId != UINT32_MAX);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[nonTailId],
                                    HELIX_REGION_FLAG_PRETOUCHED));

        // Verify explicit softMaxCeiling overshoot watermark prevents infinite
        // back-to-back zero-reclaim Old GC loops when 0 < oldR < baseDyn
        // (where oldTriggerMinRegions == 0) and committed > softMaxCeiling.
        assert(HelixHeap_TryGrow(&helixHeap, 8U));
        uint32_t commOver = HelixHeap_CommittedRegions(&helixHeap);
        HelixMemoryControl_SetSoftMaxBytes(
            &helixHeap, (size_t)(commOver - 8U) << helixHeap.regionShift);
        uint32_t oldBeforeSoft =
            atomic_load_explicit(&helixHeap.oldRegionCount,
                                 memory_order_relaxed) +
            atomic_load_explicit(&helixHeap.humongousRegionCount,
                                 memory_order_relaxed);
        // Simulate Old GC completion with survivingOldR == oldBeforeSoft <
        // baseDyn while committed remains > softMaxCeiling.
        helix_updateOldTriggerAfterMajorGC(&helixHeap, true);
        uint32_t retryMin = atomic_load_explicit(
            &helixHeap.memCtrl.softMaxOldRetryMinRegions, memory_order_acquire);
        assert(retryMin > oldBeforeSoft);
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_release);
        HelixCollector_CheckTriggers(&helixHeap);
        assert(!atomic_load_explicit(&helixHeap.bgRequestOld,
                                     memory_order_acquire));
        HelixMemoryControl_SetSoftMaxBytes(&helixHeap, 0U);
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        atomic_store_explicit(&helixHeap.memCtrl.lastHostMemProbeNs, 0ULL,
                              memory_order_release);

        // Runtime GC_HELIX_MODE=none Epsilon bypass: allocations &
        // CollectExplicit must perform ZERO Young/Old/Full collections.
        uint64_t y0 =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t o0 =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint64_t f0 =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        HelixMemoryControl_SetEpsilonMode(&helixHeap, true);
        quiesceBgGcEnd();

        for (int i = 0; i < 64; i++) {
            ArrayHeader *a = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 4096U, 1U);
            assert(a != NULL);
            ((uint8_t *)(a + 1))[0] = (uint8_t)i;
        }
        HelixCollector_CheckTriggers(&helixHeap);
        HelixCollector_CollectExplicit(&helixHeap);
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == y0);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == o0);
        assert(atomic_load_explicit(&helixHeap.fullGcCount,
                                    memory_order_acquire) == f0);

        // Restore normal mode and run a clean Young + Full GC verifying zero
        // corruption and strictly positive gcCpuTimeNs delta accounting.
        HelixMemoryControl_SetEpsilonMode(&helixHeap, false);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        // An explicit collection that finds a cycle already running waits for
        // one that begins after the call: the running one keeps what became
        // garbage since it began to mark.
        {
            uint64_t o1 = atomic_load_explicit(&helixHeap.oldGcCount,
                                               memory_order_acquire);
            uint64_t f1 = atomic_load_explicit(&helixHeap.fullGcCount,
                                               memory_order_acquire);
            atomic_store_explicit(&helixHeap.oldGcActive, true,
                                  memory_order_release);
            pthread_t endTid;
            assert(pthread_create(&endTid, NULL, endRunningOldCycleThread,
                                  NULL) == 0);
            HelixCollector_CollectExplicit(&helixHeap);
            assert(pthread_join(endTid, NULL) == 0);
            assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                        memory_order_acquire) >= o1 + 2ULL ||
                   atomic_load_explicit(&helixHeap.fullGcCount,
                                        memory_order_acquire) > f1);

            // Also verify that when CollectExplicit waits on a background Old
            // cycle (`explicitGcActive` held by background worker) that arms
            // `weakRefsCollectedPending`, the returning mutator delivers
            // `weakRefCallback` before CollectExplicit returns.
            WeakReferencesCollectedCallback prevCb = atomic_load_explicit(
                &helixHeap.weakRefCallback, memory_order_acquire);
            bool prevInit = currentThreadInfo.isInitialized;
            currentThreadInfo.isInitialized = true;
            atomic_store_explicit(&g_explicitBgWeakCbHits, 0U,
                                  memory_order_release);
            atomic_store_explicit(&helixHeap.weakRefCallback,
                                  explicitBgWeakCallbackStub,
                                  memory_order_release);
            atomic_store_explicit(&helixHeap.oldGcActive, true,
                                  memory_order_release);
            atomic_store_explicit(&helixHeap.explicitGcActive, true,
                                  memory_order_release);
            pthread_t bgTid;
            assert(pthread_create(&bgTid, NULL, endRunningOldCycleThread,
                                  (void *)1) == 0);
            HelixCollector_CollectExplicit(&helixHeap);
            assert(pthread_join(bgTid, NULL) == 0);
            assert(atomic_load_explicit(&g_explicitBgWeakCbHits,
                                        memory_order_acquire) >= 1U);
            assert(!atomic_load_explicit(&helixHeap.weakRefsCollectedPending,
                                         memory_order_acquire));
            atomic_store_explicit(&helixHeap.weakRefCallback, prevCb,
                                  memory_order_release);
            currentThreadInfo.isInitialized = prevInit;
        }
#endif
        HelixMemoryControl_SetPretouchEnabled(&helixHeap, savedPretouch);
        uint64_t gcCpuBefore = atomic_load_explicit(
            &helixHeap.memCtrl.gcCpuTimeNs, memory_order_acquire);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        uint64_t gcCpuAfter = atomic_load_explicit(
            &helixHeap.memCtrl.gcCpuTimeNs, memory_order_acquire);
        assert(gcCpuAfter > gcCpuBefore);
    }

    printf("[Test 57] PASS (cgroup v1/v2, softMax closed-loop, 2.56x->1.5x, "
           "pre-touch, GC_HELIX_MODE=none Epsilon OK)\n");
}

// =============================================================================
// Test 58: Wave 2B.2 — Lock-Free HelixSpanRing (SPMC + Delayed Spill 64->16 +
// spanWorkMask), 12.5% Span Density Gate + 16-Slot Compressed FilterNil ->
// ptrBuf[64], Zero-Extra-RAM Shadow Checkmark Verifier & Opt-In RTTI Histogram
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test58StealCtx {
    HelixSpanRingPool *pool;
    int workerId;
    uint32_t totalSpans;
    _Atomic(int) *seen;
    atomic_bool *producerDone;
} Test58StealCtx;

static void *test58StealerWorker(void *arg) {
    Test58StealCtx *ctx = (Test58StealCtx *)arg;
    HelixSpanLocal local;
    HelixSpanLocal_InitAttached(&local, ctx->pool, ctx->workerId);
    for (;;) {
        uint32_t s = 0U;
        if (HelixSpanLocal_Pop(&local, &s)) {
            assert(s < ctx->totalSpans);
            atomic_fetch_add_explicit(&ctx->seen[s], 1, memory_order_relaxed);
            continue;
        }
        if (atomic_load_explicit(ctx->producerDone, memory_order_acquire) &&
            !HelixSpanRingPool_HasWork(ctx->pool)) {
            break;
        }
        Helix_CpuPause();
    }
    HelixSpanLocal_Flush(&local);
    return NULL;
}
#endif

#define W2B2_PTR_MASK ((uintptr_t)0x5A5A5A5A5A5A5A5AULL)

static NOINLINE uintptr_t w2b2AllocPromotedIntoTls(uint64_t val) {
    TestNode *n = allocNode(val);
    mockCurrentThread = (void *)n;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return (uintptr_t)n ^ W2B2_PTR_MASK;
}

static NOINLINE uintptr_t w2b2ReadTlsMasked(void) {
    return (uintptr_t)mockCurrentThread ^ W2B2_PTR_MASK;
}

static NOINLINE uintptr_t w2b2AllocPostTamsAnchorsOnlyVt(
    uintptr_t maskedTarget, MockCapturedStack *heapCap, bool *outAnchorsOnly,
    bool *outPostTams) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    heapCap->words[3] = maskedTarget ^ W2B2_PTR_MASK;
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(owner != NULL);
    owner->capturedStackBuf = (void *)heapCap;
    void **anchor = scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                               mockVThreadStackTracer);
    assert(anchor == NULL);
    uint32_t ownerR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner);
    *outAnchorsOnly =
        (atomic_load_explicit(&helixHeap.regions[ownerR].bitmapState,
                              memory_order_acquire) != HELIX_BM_FULL);
    *outPostTams = ((uintptr_t)owner >=
                    atomic_load_explicit(&helixHeap.regions[ownerR].tams,
                                         memory_order_acquire));
    return (uintptr_t)owner ^ W2B2_PTR_MASK;
}

static NOINLINE void w2b2SetTamsAndToggleLiveBit(uintptr_t maskedObj,
                                                 bool setBit,
                                                 uintptr_t *outSavedTams,
                                                 bool *outHadBit) {
    uintptr_t addr = maskedObj ^ W2B2_PTR_MASK;
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, addr);
    uintptr_t rTop = atomic_load_explicit(&helixHeap.regions[rIdx].top,
                                          memory_order_acquire);
    if (outSavedTams != NULL) {
        *outSavedTams = atomic_load_explicit(&helixHeap.regions[rIdx].tams,
                                             memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[rIdx].tams, rTop,
                              memory_order_release);
    }
    size_t g = HelixHeap_GranuleIndex(&helixHeap, addr);
    if (outHadBit != NULL) {
        *outHadBit = HelixBitmap_Test(&helixHeap.liveBitmap, g);
    }
    if (setBit) {
        (void)HelixBitmap_SetAtomic(&helixHeap.liveBitmap, g);
    } else {
        HelixBitmap_ClearBitAtomic(&helixHeap.liveBitmap, g);
    }
}

static NOINLINE void w2b2RestoreTamsAndLiveBit(uintptr_t maskedObj,
                                               uintptr_t savedTams,
                                               bool hadBit) {
    uintptr_t addr = maskedObj ^ W2B2_PTR_MASK;
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, addr);
    size_t g = HelixHeap_GranuleIndex(&helixHeap, addr);
    if (hadBit) {
        (void)HelixBitmap_SetAtomic(&helixHeap.liveBitmap, g);
    }
    atomic_store_explicit(&helixHeap.regions[rIdx].tams, savedTams,
                          memory_order_release);
}

static NOINLINE void w2b2ClearVtOwner(uintptr_t maskedOwner) {
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)(maskedOwner ^ W2B2_PTR_MASK);
    atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0U,
                          memory_order_release);
}

static NOINLINE bool w2b2RunCheckmarkSTW(uintptr_t *outBadMasked) {
    HelixSynchronizer_AcquireBlocking(true);
    uintptr_t badAddr = 0U;
    bool ok = HelixVerify_CheckmarkFinalMarkSTWEx(&helixHeap, false, &badAddr);
    HelixSynchronizer_Release(true);
    if (outBadMasked != NULL) {
        *outBadMasked = badAddr ^ W2B2_PTR_MASK;
    }
    return ok;
}

static NOINLINE void w2b2RecordInitRootsWithStackPinSTW(uintptr_t maskedObj) {
    volatile uintptr_t stackPin = maskedObj ^ W2B2_PTR_MASK;
    HelixSynchronizer_AcquireBlocking(true);
    HelixVerify_CheckmarkRecordInitRootsSTW(&helixHeap);
    HelixSynchronizer_Release(true);
    stackPin = 0U;
    (void)stackPin;
}

static NOINLINE bool
w2b2RunCheckmarkWithStaleStackWordSTW(uintptr_t maskedObj,
                                      uintptr_t *outBadMasked) {
    volatile uintptr_t staleWord = maskedObj ^ W2B2_PTR_MASK;
    HelixSynchronizer_AcquireBlocking(true);
    uintptr_t badAddr = 0U;
    bool ok = HelixVerify_CheckmarkFinalMarkSTWEx(&helixHeap, false, &badAddr);
    HelixSynchronizer_Release(true);
    staleWord = 0U;
    (void)staleWord;
    if (outBadMasked != NULL) {
        *outBadMasked = badAddr ^ W2B2_PTR_MASK;
    }
    return ok;
}

NOINLINE void test_wave2b2_span_ring_simd_filter_checkmark_and_histogram(void) {
    printf("[Test 58] Testing Wave 2B.2: HelixSpanRing SPMC, 12.5%% density "
           "gate, 16-slot FilterNil, Checkmark verifier & RTTI histogram...\n");

    // 1. HelixSpanRingPool delayed 64->16 spill, lossless >512-span burst
    //    (local 256 + SPMC 128 + overflow), ResetAfterFork, & parallel SPMC
    //    exact-once stealing across 4 threads.
    {
        HelixSpanRingPool *ring = HelixSpanRingPool_Create();
        HelixSpanLocal owner;
        HelixSpanLocal_InitAttached(&owner, ring, HELIX_WORKER_ID_COORDINATOR);
        assert(HelixSpanRingPool_IsEmpty(ring));

        // 63 pushes stay strictly in zero-atomic local ring (spanWorkMask ==
        // 0).
        for (uint32_t s = 0U; s < 63U; s++) {
            HelixSpanLocal_Push(&owner, s);
        }
        assert(atomic_load_explicit(&ring->spanWorkMask,
                                    memory_order_acquire) == 0ULL);
        // 64th push triggers delayed 64->16 spill into own SPMC ring (bit 0).
        HelixSpanLocal_Push(&owner, 63U);
        assert(
            (atomic_load_explicit(&ring->spanWorkMask, memory_order_acquire) &
             1ULL) != 0ULL);
        assert(HelixSpanLocal_Count(&owner) == 48U);

        // Push up to 600 spans (exceeding 256 local + 128 SPMC -> exercises
        // lossless overflow chunks too).
        for (uint32_t s = 64U; s < 600U; s++) {
            HelixSpanLocal_Push(&owner, s);
        }
        HelixSpanLocal_Flush(&owner);

        uint8_t seen[600];
        memset(seen, 0, sizeof(seen));
        uint32_t popped = 0U;
        uint32_t got = 0U;
        while (HelixSpanLocal_Pop(&owner, &got)) {
            assert(got < 600U);
            assert(seen[got] == 0U);
            seen[got] = 1U;
            popped++;
        }
        assert(popped == 600U);
        assert(HelixSpanRingPool_IsEmpty(ring));

        // Verify ResetAfterFork cleanly resets state without freeing chunks.
        // Capture detached chunk lists before the in-process ResetAfterFork
        // call and free them explicitly afterwards: ASan catches any unlawful
        // free() inside ResetAfterFork (async-signal-safety violation) while
        // LSan verifies zero leaked chunks.
        HelixSpanRingPool_PushOne(ring, 42U);
        assert(!HelixSpanRingPool_IsEmpty(ring));
        HelixSpanOverflowChunk *savedHead = ring->overflowHead;
        HelixSpanOverflowChunk *savedFree = ring->overflowFreeList;
        assert(savedHead != NULL);
        HelixSpanRingPool_ResetAfterFork(ring);
        assert(HelixSpanRingPool_IsEmpty(ring));
        assert(ring->overflowHead == NULL && ring->overflowTail == NULL &&
               ring->overflowFreeList == NULL &&
               ring->overflowFreeChunks == 0U);
        while (savedHead != NULL) {
            HelixSpanOverflowChunk *next = savedHead->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, savedHead,
                                sizeof(HelixSpanOverflowChunk));
            savedHead = next;
        }
        while (savedFree != NULL) {
            HelixSpanOverflowChunk *next = savedFree->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, savedFree,
                                sizeof(HelixSpanOverflowChunk));
            savedFree = next;
        }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        enum { N_MT_SPANS = 2048 };
        static _Atomic(int) mtSeen[N_MT_SPANS];
        for (int i = 0; i < N_MT_SPANS; i++) {
            atomic_init(&mtSeen[i], 0);
        }
        atomic_bool prodDone = false;
        pthread_t thieves[3];
        Test58StealCtx tctxs[3];
        for (int t = 0; t < 3; t++) {
            tctxs[t].pool = ring;
            tctxs[t].workerId = t;
            tctxs[t].totalSpans = N_MT_SPANS;
            tctxs[t].seen = mtSeen;
            tctxs[t].producerDone = &prodDone;
            assert(pthread_create(&thieves[t], NULL, test58StealerWorker,
                                  &tctxs[t]) == 0);
        }
        HelixSpanLocal prod;
        HelixSpanLocal_InitAttached(&prod, ring, HELIX_WORKER_ID_COORDINATOR);
        for (uint32_t s = 0U; s < N_MT_SPANS; s++) {
            HelixSpanLocal_Push(&prod, s);
            if ((s & 15U) == 15U) {
                HelixSpanLocal_ShareIfIdle(&prod);
            }
        }
        HelixSpanLocal_Flush(&prod);
        atomic_store_explicit(&prodDone, true, memory_order_release);
        uint32_t ps = 0U;
        while (HelixSpanLocal_Pop(&prod, &ps)) {
            assert(ps < N_MT_SPANS);
            atomic_fetch_add_explicit(&mtSeen[ps], 1, memory_order_relaxed);
        }
        for (int t = 0; t < 3; t++) {
            assert(pthread_join(thieves[t], NULL) == 0);
        }
        for (int i = 0; i < N_MT_SPANS; i++) {
            assert(atomic_load_explicit(&mtSeen[i], memory_order_relaxed) == 1);
        }
        assert(HelixSpanRingPool_IsEmpty(ring));
#endif
        HelixSpanRingPool_Destroy(ring);
    }

    // 2. 256-mask randomized density equivalence check for 16-slot compressed
    //    FilterNil + 12.5% span density gate (`HelixSimd_SpanPopcount16`).
    {
        uint64_t rng = 0x58B22B2ULL;
        const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
        const uint32_t limit = HELIX_COMPRESSED_STATIC_TAG - minEnc;
#if UINTPTR_MAX == UINT64_MAX
        const uintptr_t fakeDecodeBase = 0x100000000ULL;
#else
        const uintptr_t fakeDecodeBase = 0x10000000U;
#endif
        for (uint32_t m = 0U; m < 256U; m++) {
            uint32_t line[16];
            uint32_t expMask = 0U;
            uint32_t density = (m % 8U) * 14U;
            for (uint32_t k = 0U; k < 16U; k++) {
                rng = (rng + 0x9E3779B97F4A7C15ULL);
                uint64_t x = (rng ^ (rng >> 30)) * 0xBF58476D1CE4E5B9ULL;
                if ((x % 100U) < density) {
                    line[k] = minEnc + (uint32_t)((x >> 8) % limit);
                    expMask |= (1U << k);
                } else {
                    uint32_t kind = (uint32_t)((x >> 8) & 3U);
                    line[k] = (kind == 0U)   ? 0U
                              : (kind == 1U) ? (minEnc - 1U)
                              : (kind == 2U) ? HELIX_COMPRESSED_STATIC_TAG
                                             : HELIX_COMPRESSED_OFFHEAP_TAG;
                }
            }
            uint32_t gotMask = HelixSimd_InHeapMask16Compressed(line);
            assert(gotMask == expMask);
            uintptr_t outPtrs[16];
            size_t outSlots[16];
            size_t gotN = HelixSimd_FilterHeapRefs16Compressed(
                line, fakeDecodeBase, HELIX_COMPRESSED_SHIFT, outPtrs, outSlots,
                (size_t)m * 16U);
            assert(gotN == (size_t)__builtin_popcount(expMask));
            size_t checkIdx = 0U;
            for (uint32_t k = 0U; k < 16U; k++) {
                if ((expMask & (1U << k)) != 0U) {
                    assert(outSlots[checkIdx] == (size_t)m * 16U + k);
                    assert(outPtrs[checkIdx] ==
                           fakeDecodeBase +
                               ((uintptr_t)line[k] << HELIX_COMPRESSED_SHIFT));
                    checkIdx++;
                }
            }
        }

        // Exact boundary 31 vs 32 for 12.5% span density gate.
        uint64_t diff31[16] = {0};
        diff31[0] = 0x7FFFFFFFULL; // 31 bits
        assert(HelixSimd_SpanPopcount16(diff31) == 31U);
        assert(!HelixSimd_IsSpanDense16(diff31));
        uint64_t diff32[16] = {0};
        diff32[0] = 0xFFFFFFFFULL; // 32 bits
        assert(HelixSimd_SpanPopcount16(diff32) == 32U);
        assert(HelixSimd_IsSpanDense16(diff32));
        uint64_t diffMax[16];
        for (size_t w = 0U; w < 16U; w++) {
            diffMax[w] = ~0ULL;
        }
        assert(HelixSimd_SpanPopcount16(diffMax) == 1024U);
        assert(HelixSimd_IsSpanDense16(diffMax));
    }

    // 3. End-to-end dense (>= 32 objects/span) + sparse + 16-slot compressed
    //    Object[] + OLD_LEAF + Shadow Checkmark Verifier (Gate B positive +
    //    Gate A non-vacuous negative) + RTTI Histogram.
    static _Atomic(uintptr_t) w2b2ArrRoot = 0;
    static _Atomic(uintptr_t) w2b2LeafRoot = 0;
    scalanative_GC_add_roots(&w2b2ArrRoot, &w2b2ArrRoot + 1);
    scalanative_GC_add_roots(&w2b2LeafRoot, &w2b2LeafRoot + 1);
    {
        // Build a 128-slot Object[] with alternating live nodes & NULLs
        // (exercises 8 full 64B compressed cache lines of FilterNil -> ptrBuf),
        // packing 64 dense TestNodes (>32 objects per 8 KiB span -> dense path)
        // plus a byte[] leaf array (`OLD_LEAF`).
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 128, sizeof(HelixRef_t));
        assert(arr != NULL);
        helixStoreRef(&w2b2ArrRoot, arr);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0U; i < 128U; i++) {
            if ((i & 1U) == 0U) {
                TestNode *n = allocNode(580000ULL + i);
                helixStoreRef(&slots[i], n);
            } else {
                HelixSlot_Store(&slots[i], false, 0U, memory_order_relaxed);
            }
        }
        ArrayHeader *leaf =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 512, 1);
        assert(leaf != NULL);
        ((uint8_t *)(leaf + 1))[0] = 0x58U;
        helixStoreRef(&w2b2LeafRoot, leaf);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();

    // Promote into Old (and OLD_LEAF).
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Gate B (Positive): enable both Shadow Checkmark and RTTI Histogram
    // across a real CollectOld + CollectFullSTW cycle.
    bool savedCheckmark =
        atomic_load_explicit(&helixHeap.checkmarkEnabled, memory_order_relaxed);
    uint32_t savedHist =
        atomic_load_explicit(&helixHeap.histogramTopN, memory_order_relaxed);
    uint64_t cmBefore =
        atomic_load_explicit(&helixHeap.checkmarkPasses, memory_order_relaxed);
    uint64_t histBefore =
        atomic_load_explicit(&helixHeap.histogramPrints, memory_order_relaxed);

    HelixVerify_SetCheckmark(&helixHeap, true);
    HelixVerify_SetHistogramTopN(&helixHeap, 8U);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.checkmarkPasses,
                                memory_order_relaxed) > cmBefore);
    assert(atomic_load_explicit(&helixHeap.histogramPrints,
                                memory_order_relaxed) > histBefore);
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));

    // Verify all 64 live nodes and 64 NULLs survived intact.
    {
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&w2b2ArrRoot);
        assert(arr != NULL && arr->length == 128);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0U; i < 128U; i++) {
            Object *el = (Object *)helixLoadRef(&slots[i]);
            if ((i & 1U) == 0U) {
                assert(el != NULL);
                verifyNode((TestNode *)el, 580000ULL + i);
            } else {
                assert(el == NULL);
            }
        }
        ArrayHeader *leaf = (ArrayHeader *)helixLoadRef(&w2b2LeafRoot);
        assert(leaf != NULL && ((uint8_t *)(leaf + 1))[0] == 0x58U);
    }

    // Gate A (Negative / Non-Vacuous Checkmark Self-Tests):
    // A1: Child `slots[0]` of `w2b2ArrRoot` has `liveBitmap` cleared -> MUST
    //     fail and pinpoint `victim`.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&w2b2ArrRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        uintptr_t maskedVictim =
            (uintptr_t)helixLoadRef(&slots[0]) ^ W2B2_PTR_MASK;
        assert((maskedVictim ^ W2B2_PTR_MASK) != 0U);
        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedVictim, false, &savedTams, &hadBit);
        scrubStackFrame();

        uintptr_t badMasked = 0U;
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedVictim);

        w2b2RestoreTamsAndLiveBit(maskedVictim, savedTams, hadBit);
        quiesceBgGcEnd();
    }

    // A2: Root reachable ONLY from `mockCurrentThread` (TLS slot 0, zero stack
    //     or customRoot pointers, zero liveBitmap self-seeding) -> clearing
    //     `liveBitmap` MUST fail and pinpoint `tlsObj`.
    {
        (void)w2b2AllocPromotedIntoTls(580888ULL);
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uintptr_t maskedTls = w2b2ReadTlsMasked();
        assert((maskedTls ^ W2B2_PTR_MASK) != 0U);
        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedTls, false, &savedTams, &hadBit);
        scrubStackFrame();

        uintptr_t badMasked = 0U;
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedTls);

        w2b2RestoreTamsAndLiveBit(maskedTls, savedTams, hadBit);
        mockCurrentThread = NULL;
        quiesceBgGcEnd();
    }

    // A3: Pre-TAMS Old node reachable ONLY from a post-TAMS `ANCHORS_ONLY`
    //     Young `MockSuspendedStacks` (`ObjectTracer`) whose
    //     `MockCapturedStack` lives off-heap (`calloc`) -> Checkmark MUST walk
    //     the ANCHORS_ONLY post-TAMS Young object, invoke `ObjectTracer`, and
    //     catch the cleared `liveBitmap` bit on `vtTarget`.
    {
        static _Atomic(uintptr_t) w2b2VtTmpRoot = 0;
        scalanative_GC_add_roots(&w2b2VtTmpRoot, &w2b2VtTmpRoot + 1);
        {
            TestNode *t = allocNode(580999ULL);
            helixStoreRef(&w2b2VtTmpRoot, t);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uintptr_t maskedTarget =
            (uintptr_t)helixLoadRef(&w2b2VtTmpRoot) ^ W2B2_PTR_MASK;
        atomic_store(&w2b2VtTmpRoot, 0);
        scalanative_GC_remove_roots(&w2b2VtTmpRoot, &w2b2VtTmpRoot + 1);

        MockCapturedStack *heapCap =
            (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
        assert(heapCap != NULL);
        bool anchorsOnly = false;
        bool postTams = false;
        uintptr_t maskedOwner = w2b2AllocPostTamsAnchorsOnlyVt(
            maskedTarget, heapCap, &anchorsOnly, &postTams);
        assert(anchorsOnly);
        assert(postTams);
        scrubStackFrame();

        // Positive check first (liveBitmap == 1 on target -> passes).
        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedTarget, true, &savedTams, &hadBit);
        scrubStackFrame();
        uintptr_t badMasked = 0U;
        assert(w2b2RunCheckmarkSTW(&badMasked));

        // Negative check (clear liveBitmap on target -> MUST pinpoint target).
        w2b2SetTamsAndToggleLiveBit(maskedTarget, false, NULL, NULL);
        scrubStackFrame();
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedTarget);

        w2b2RestoreTamsAndLiveBit(maskedTarget, savedTams, hadBit);
        w2b2ClearVtOwner(maskedOwner);
        heapCap->words[3] = 0U;
        quiesceBgGcEnd();
        free(heapCap);
    }

    // A4 + B2: True Yuasa-SATB stack-root snapshot vs stale-stack immunity:
    //   - A4: Root present ONLY on a thread stack at Init-Old-Mark t=0
    //         (`HelixVerify_CheckmarkRecordInitRootsSTW`) with cleared
    //         `liveBitmap` -> Checkmark MUST fail and pinpoint `stackObj`.
    //   - B2: Same dead pre-TAMS `stackObj` (NOT in t=0 snapshot, `liveBitmap`
    //         == 0) appearing ONLY as stale stack residue at Final-Mark STW ->
    //         Checkmark MUST pass (zero false positives).
    {
        static _Atomic(uintptr_t) w2b2StackTmpRoot = 0;
        scalanative_GC_add_roots(&w2b2StackTmpRoot, &w2b2StackTmpRoot + 1);
        {
            TestNode *s = allocNode(580777ULL);
            helixStoreRef(&w2b2StackTmpRoot, s);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uintptr_t maskedStack =
            (uintptr_t)helixLoadRef(&w2b2StackTmpRoot) ^ W2B2_PTR_MASK;
        atomic_store(&w2b2StackTmpRoot, 0);
        scalanative_GC_remove_roots(&w2b2StackTmpRoot, &w2b2StackTmpRoot + 1);

        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedStack, false, &savedTams, &hadBit);
        scrubStackFrame();

        // A4: recorded in t=0 stack snapshot -> MUST pinpoint maskedStack.
        w2b2RecordInitRootsWithStackPinSTW(maskedStack);
        scrubStackFrame();
        uintptr_t badMasked = 0U;
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedStack);

        // B2: absent from t=0 snapshot, present only on Final-Mark stack ->
        // MUST pass without false positive.
        badMasked = 0U;
        assert(w2b2RunCheckmarkWithStaleStackWordSTW(maskedStack, &badMasked));

        // A5 + B3: Explicit Zone arena tagging (`scalanative_GC_add_zone_roots`
        // vs `scalanative_GC_add_roots`, replacing the legacy 4096B heuristic):
        //   - A5: A >= 4 KiB exact custom root (`scalanative_GC_add_roots`)
        //         MUST still be scanned at Final-Mark t=1 and catch
        //         `maskedStack` with cleared `liveBitmap`.
        //   - B3: A small (< 4 KiB) explicit Zone arena
        //         (`scalanative_GC_add_zone_roots`) holding `maskedStack` only
        //         at Final-Mark t=1 (absent from t=0 snapshot) MUST be skipped
        //         by `HelixRoots_ScanExactRootsSTW` with zero false positive.
        {
            static uintptr_t
                largeExactRoot[2048]; // 8 KiB (32-bit) / 16 KiB (64-bit)
            memset(largeExactRoot, 0, sizeof(largeExactRoot));
            largeExactRoot[512] = maskedStack ^ W2B2_PTR_MASK;
            scalanative_GC_add_roots(
                largeExactRoot, largeExactRoot + (sizeof(largeExactRoot) /
                                                  sizeof(largeExactRoot[0])));
            badMasked = 0U;
            assert(!w2b2RunCheckmarkSTW(&badMasked));
            assert(badMasked == maskedStack);
            largeExactRoot[512] = 0U;
            scalanative_GC_remove_roots(
                largeExactRoot, largeExactRoot + (sizeof(largeExactRoot) /
                                                  sizeof(largeExactRoot[0])));

            static uintptr_t smallZoneRoot[16]; // 128 B (< 4 KiB)
            memset(smallZoneRoot, 0, sizeof(smallZoneRoot));
            smallZoneRoot[0] = maskedStack ^ W2B2_PTR_MASK;
            scalanative_GC_add_zone_roots(
                smallZoneRoot, smallZoneRoot + (sizeof(smallZoneRoot) /
                                                sizeof(smallZoneRoot[0])));
            badMasked = 0U;
            assert(w2b2RunCheckmarkSTW(&badMasked));
            smallZoneRoot[0] = 0U;
            scalanative_GC_remove_roots(
                smallZoneRoot, smallZoneRoot + (sizeof(smallZoneRoot) /
                                                sizeof(smallZoneRoot[0])));
        }

        w2b2RestoreTamsAndLiveBit(maskedStack, savedTams, hadBit);
        quiesceBgGcEnd();
    }

    HelixVerify_SetCheckmark(&helixHeap, savedCheckmark);
    HelixVerify_SetHistogramTopN(&helixHeap, savedHist);
    atomic_store(&w2b2ArrRoot, 0);
    atomic_store(&w2b2LeafRoot, 0);
    scalanative_GC_remove_roots(&w2b2ArrRoot, &w2b2ArrRoot + 1);
    scalanative_GC_remove_roots(&w2b2LeafRoot, &w2b2LeafRoot + 1);

    printf(
        "[Test 58] PASS (HelixSpanRing SPMC/64->16/mask, 12.5%% density "
        "gate, 16-slot FilterNil, Checkmark Gate A+B & RTTI histogram OK)\n");
}

// =============================================================================
// Test 59: Wave 2B.3 — >=16 GiB Auto-Granularity, Zero-Coupling Contiguous
//          Decay Coalescing, Parallel Pre-Clear Before youngGcBlocked, &
//          macOS VM_MAKE_TAG(247/248) Heap vs Metadata VMA Tagging
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct W2b3MutatorArg {
    atomic_bool *stopFlag;
    atomic_uint_fast64_t *allocs;
    _Atomic(uintptr_t) *rootSlot;
} W2b3MutatorArg;

static void *w2b3ConcurrentMutatorThread(void *raw) {
    W2b3MutatorArg *arg = (W2b3MutatorArg *)raw;
    word_t *stackBottom = NULL;
    assert(HelixMutatorThread_Init(&stackBottom));
    currentThreadInfo.isInitialized = true;
    uint64_t count = 0ULL;
    while (!atomic_load_explicit(arg->stopFlag, memory_order_acquire)) {
        TestNode *n = allocNode(590000ULL + (count & 1023ULL));
        assert(n != NULL);
        if ((count & 31ULL) == 0ULL) {
            helixStoreRef(arg->rootSlot, n);
        }
        count++;
        if (count == 1ULL) {
            atomic_store_explicit(arg->allocs, 1ULL, memory_order_release);
        }
        if ((count & 255ULL) == 0ULL) {
            HelixCollector_CheckTriggers(&helixHeap);
        }
    }
    atomic_store_explicit(arg->allocs, count, memory_order_release);
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

NOINLINE void test_wave2b3_preclear_coalesce_16g_granularity_and_vmtags(void) {
    printf("[Test 59] Wave 2B.3 (>=16G granularity, coalesced decay, "
           "pre-clear before youngGcBlocked, macOS VM_MAKE_TAG)...\n");

    // 59A. >= 16 GiB elastic server auto-granularity floor (<= 8,192 regions &
    //      >= 2 MiB THP alignment when minHeap >= 128 MiB) while preserving
    //      small-initial CLI granularity (`32M..16G -> 512K`).
#if UINTPTR_MAX == UINT64_MAX
    assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20, (size_t)16U << 20,
                                         0U) == 17U);
#else
    assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20, (size_t)16U << 20,
                                         0U) == 16U);
#endif
    assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20, (size_t)32U << 20,
                                         0U) == 18U);
    assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20, (size_t)1U << 30,
                                         0U) == 19U);
#if UINTPTR_MAX == UINT64_MAX
    assert(HelixPolicy_ChooseRegionShift((size_t)32ULL << 20,
                                         (size_t)16ULL << 30,
                                         0U) == 19U); // CLI: 512 KiB (64 init)
    assert(HelixPolicy_ChooseRegionShift((size_t)128ULL << 20,
                                         (size_t)16ULL << 30,
                                         0U) == 21U); // 2 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)128ULL << 20,
                                         (size_t)32ULL << 30,
                                         0U) == 22U); // 4 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)256ULL << 20,
                                         (size_t)64ULL << 30,
                                         0U) == 23U); // 8 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)256ULL << 20,
                                         (size_t)128ULL << 30,
                                         0U) == 24U); // 16 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)16ULL << 30,
                                         (size_t)16ULL << 30,
                                         0U) == 23U); // 8 MiB (2,048 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)128ULL << 20,
                                         (size_t)1ULL << 40,
                                         0U) == 27U); // 128 MiB cap
#endif

    // 59B. Sub-2 MiB Linux THP coalescing policy helper.
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)128U << 20,
                                                       (size_t)512U << 10, 1L));
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)512U << 20,
                                                       (size_t)2U << 20, 1L));
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)512U << 20,
                                                       (size_t)512U << 10, 0L));
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    assert(HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)256U << 20,
                                                      (size_t)256U << 10, 1L));
    assert(HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)1U << 30,
                                                      (size_t)512U << 10, 1L));
#else
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)1U << 30,
                                                       (size_t)512U << 10, 1L));
#endif

    // 59C. Zero-coupling contiguous FREE-region decay & tail-shrink coalescing.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        uint64_t savedBefore = atomic_load_explicit(
            &helixHeap.coalescedDecaySyscallsSaved, memory_order_relaxed);
        // Grow by 8 contiguous regions, fault page 0 of each, free them back
        // as DIRTY, and run aggressive decay / tail shrink to verify adjacent
        // FREE regions coalesce into a single OS madvise/MEM_RESET call.
        uint32_t commBefore = HelixHeap_CommittedRegions(&helixHeap);
        bool grew = HelixHeap_TryGrow(&helixHeap, 8U);
        if (commBefore + 8U <= helixHeap.maxRegions) {
            assert(grew);
        }
        if (grew) {
            uint32_t commAfter = HelixHeap_CommittedRegions(&helixHeap);
            assert(commAfter >= commBefore + 4U);
            uint32_t touchCount = commAfter - commBefore;
            mutex_lock(&helixHeap.regionLock);
            for (uint32_t id = commBefore; id < commAfter; id++) {
                HelixRegion *r = &helixHeap.regions[id];
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, id);
                *(volatile uint64_t *)base = 0x59595959ULL;
                atomic_store_explicit(&r->dirtyLimit,
                                      base + helixHeap.regionSize,
                                      memory_order_release);
                r->decayState = HELIX_REGION_DECAY_DIRTY;
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                uint32_t w = id >> 6;
                uint64_t bm = 1ULL << (id & 63U);
                bool wasMuzzy = (helixHeap.freeMuzzyBitmap[w] & bm) != 0ULL;
                bool wasClean = ((helixHeap.freeColdBitmap[w] &
                                  ~helixHeap.freeMuzzyBitmap[w]) &
                                 bm) != 0ULL;
                helixHeap.freeMuzzyBitmap[w] &= ~bm;
                helixHeap.freeColdBitmap[w] &= ~bm;
                helixHeap.freeHotBitmap[w] |= bm;
                if (wasMuzzy) {
                    atomic_fetch_sub_explicit(&helixHeap.freeMuzzyRegionCount,
                                              1U, memory_order_release);
                }
                if (wasClean) {
                    atomic_fetch_sub_explicit(&helixHeap.freeCleanRegionCount,
                                              1U, memory_order_release);
                }
            }
            mutex_unlock(&helixHeap.regionLock);
            // Release via TryShrinkTail (contiguous range
            // [commBefore..commAfter)) or aggressive decay if minKeep prevented
            // tail shrink.
            uint32_t shrunk = HelixHeap_TryShrinkTail(&helixHeap);
            if (shrunk < 2U) {
                HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
            }
            uint64_t savedAfter = atomic_load_explicit(
                &helixHeap.coalescedDecaySyscallsSaved, memory_order_relaxed);
            assert(savedAfter > savedBefore);
            for (uint32_t id = commBefore; id < commAfter; id++) {
                HelixRegion *r = &helixHeap.regions[id];
                assert(!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PRETOUCHED));
                assert(r->decayState != HELIX_REGION_DECAY_DIRTY);
            }
            (void)touchCount;
        }
        quiesceBgGcEnd();
    }

    // 59D. Parallel Old metadata Pre-Clear BEFORE youngGcBlocked = true:
    //      poison Old-only tables & run Old GC concurrently with mutator
    //      allocations + Young GCs (verifying ClearRegionMetadata skips Old
    //      tables when !oldGcActive, oldLiveBitmapValid Dekker handoff, zero
    //      TSan races, and surviving root integrity).
    {
        static _Atomic(uintptr_t) w2b3OldRoot = 0;
        static _Atomic(uintptr_t) w2b3MutRoot = 0;
        scalanative_GC_add_roots(&w2b3OldRoot, &w2b3OldRoot + 1);
        scalanative_GC_add_roots(&w2b3MutRoot, &w2b3MutRoot + 1);

        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 128U, sizeof(HelixRef_t));
        assert(arr != NULL);
        helixStoreRef(&w2b3OldRoot, arr);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (uint32_t i = 0U; i < 128U; i++) {
            TestNode *n = allocNode(591000ULL + i);
            helixStoreRef(&slots[i], n);
            HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[i],
                                        sizeof(HelixRef_t));
        }
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        // Establish `oldLiveBitmapValid == true` via an initial Old GC, then
        // run concurrent mutator Young-GC pressure while invoking multiple Old
        // GCs so Pre-Clear runs BEFORE `youngGcBlocked = true` and exercises
        // `HELIX_TASK_OLD_PRECLEAR_METADATA` + `oldLiveBitmapValid` handoff.
        HelixCollector_CollectOld(&helixHeap, true);
        assert(atomic_load_explicit(
                   &helixHeap.taskSkewReports[HELIX_TASK_OLD_PRECLEAR_METADATA]
                        .lastWorkTotal,
                   memory_order_acquire) > 0ULL);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        atomic_bool stopMut = false;
        atomic_uint_fast64_t mutAllocs = 0ULL;
        W2b3MutatorArg arg = {&stopMut, &mutAllocs, &w2b3MutRoot};
        pthread_t mutTid;
        assert(pthread_create(&mutTid, NULL, w2b3ConcurrentMutatorThread,
                              &arg) == 0);
        // Ensure the concurrent mutator thread has actually started allocating
        // before driving the 4 rapid Old GC iterations (avoids OS thread-spawn
        // lag under heavy host load finishing all 4 GCs before mutTid runs).
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        while (atomic_load_explicit(&mutAllocs, memory_order_acquire) == 0ULL) {
            Helix_MicroYield();
        }
        HelixMutatorThread_Admit(currentMutatorThread);
        for (int iter = 0; iter < 4; iter++) {
            // Allocate enough Young garbage & kick Young + Old concurrently.
            for (int k = 0; k < 256; k++) {
                (void)allocNode(592000ULL + (uint64_t)k);
            }
            HelixHeap_RequestAsyncGC(&helixHeap, true, false);
            HelixCollector_CollectOld(&helixHeap, true);
        }
        atomic_store_explicit(&stopMut, true, memory_order_release);
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        assert(pthread_join(mutTid, NULL) == 0);
        HelixMutatorThread_Admit(currentMutatorThread);
        assert(atomic_load_explicit(&mutAllocs, memory_order_relaxed) > 0ULL);
#else
        HelixCollector_CollectOld(&helixHeap, true);
#endif

        // Verify all 128 promoted nodes survived intact after Pre-Clear + Old.
        ArrayHeader *arrPost = (ArrayHeader *)helixLoadRef(&w2b3OldRoot);
        assert(arrPost != NULL && arrPost->length == 128U);
        HelixAtomicRef_t *postSlots = (HelixAtomicRef_t *)(arrPost + 1);
        for (uint32_t i = 0U; i < 128U; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&postSlots[i]);
            assert(n != NULL);
            verifyNode(n, 591000ULL + i);
        }
        atomic_store(&w2b3OldRoot, 0);
        atomic_store(&w2b3MutRoot, 0);
        scalanative_GC_remove_roots(&w2b3OldRoot, &w2b3OldRoot + 1);
        scalanative_GC_remove_roots(&w2b3MutRoot, &w2b3MutRoot + 1);
    }

    // 59E. Apple Mach VM 3-tier VM_MAKE_TAG (247=heap incl. Stage-2 CLEAN
    //      MAP_FIXED replacement, 248=resident core/young metadata,
    //      249=lazy Old concurrent mark/evac metadata & groupRSets) check.
#if defined(__APPLE__) && defined(VM_MAKE_TAG)
    {
        // Trigger an Old GC cycle and ensure Young metadata + Group 0 RSet are
        // mapped so resident core metadata (248) and lazy concurrent Old
        // metadata (`liveBitmap`, `groupRSets[0]`, Old card buffers: 249) all
        // exist.
        HelixHeap_EnsureYoungMetadata(&helixHeap);
        (void)HelixCollector_CollectOld(&helixHeap, true);
        (void)HelixHeap_EnsureGroupRSet(&helixHeap, 0U);

        // Force at least one free region through Stage-2 CLEAN (`MAP_FIXED`
        // anonymous replacement) and verify it preserves `HELIX_VM_TAG_HEAP`.
        uintptr_t cleanRegionBase = 0U;
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uint8_t *curCardTable = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&helixHeap.cardTable, memory_order_acquire);
        uint8_t *curCardSnapshot =
            atomic_load_explicit((_Atomic(uint8_t *) *)&helixHeap.cardSnapshot,
                                 memory_order_acquire);
        uint8_t *curOldDeltaCards =
            atomic_load_explicit((_Atomic(uint8_t *) *)&helixHeap.oldDeltaCards,
                                 memory_order_acquire);
        uint8_t *curOldGroupCardSnap = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&helixHeap.oldGroupCardSnapshot,
            memory_order_acquire);
        uint8_t *curOldGroupDrainCards = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&helixHeap.oldGroupDrainCards,
            memory_order_acquire);
        assert(helixHeap.heapBase != 0U);
        assert(helixHeap.regions != NULL);
        assert(helixHeap.csetTable != NULL);
        assert(helixHeap.allocBitmap.words != NULL);
        assert(helixHeap.pinBitmap.words != NULL);
        assert(curCardTable != NULL);
        assert(curCardSnapshot != NULL);
        assert(helixHeap.liveBitmap.words != NULL);
        assert(curOldDeltaCards != NULL);
        assert(curOldGroupCardSnap != NULL);
        assert(curOldGroupDrainCards != NULL);
        assert(helixHeap.groupRSets[0].words != NULL);
        if (helixHeap.backingStore == NULL ||
            (helixHeap.backingStore->supportsVirtualOvercommit &&
             helixHeap.backingStore->supportsPageRelease)) {
            uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
            uint32_t ids[64];
            uint32_t count = 0U;
            while (count < 64U && count < committed) {
                HelixRegion *r = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_OLD, 0U, false);
                if (r == NULL) {
                    break;
                }
                uintptr_t b = HelixRegion_Base(helixHeap.heapBase,
                                               helixHeap.regionShift, r->id);
                memset((void *)b, 0x5A, 16384U);
                atomic_store_explicit(&r->top, b + 16384U,
                                      memory_order_release);
                raiseTestDirtyLimit(r, b + 16384U);
                ids[count++] = r->id;
            }
            assert(count >= 4U);
            mutex_lock(&helixHeap.regionLock);
            HelixFreqSketch_Reset(&helixHeap.decayChurnSketch);
            mutex_unlock(&helixHeap.regionLock);
            for (uint32_t i = 0U; i < count; i++) {
                HelixHeap_FreeRegion(&helixHeap, ids[i]);
            }
            mutex_lock(&helixHeap.regionLock);
            HelixHeap_DrainHotFreeMagLocked(&helixHeap);
            mutex_unlock(&helixHeap.regionLock);
            HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
            for (uint32_t i = 0U; i < count; i++) {
                if (helixHeap.regions[ids[i]].decayState ==
                    HELIX_REGION_DECAY_CLEAN) {
                    cleanRegionBase = HelixRegion_Base(
                        helixHeap.heapBase, helixHeap.regionShift, ids[i]);
                    break;
                }
            }
            assert(cleanRegionBase != 0U);
        }

        const struct {
            const char *name;
            uintptr_t addr;
            unsigned int expectedTag;
        } vmChecks[] = {
            {"heapBase", (uintptr_t)helixHeap.heapBase, HELIX_VM_TAG_HEAP},
            {"cleanRegionBase", cleanRegionBase, HELIX_VM_TAG_HEAP},
            {"regions", (uintptr_t)helixHeap.regions, HELIX_VM_TAG_METADATA},
            {"csetTable", (uintptr_t)helixHeap.csetTable,
             HELIX_VM_TAG_METADATA},
            {"allocBitmap", (uintptr_t)helixHeap.allocBitmap.words,
             HELIX_VM_TAG_METADATA},
            {"pinBitmap", (uintptr_t)helixHeap.pinBitmap.words,
             HELIX_VM_TAG_METADATA},
            {"liveBitmap", (uintptr_t)helixHeap.liveBitmap.words,
             HELIX_VM_TAG_CONC_METADATA},
            {"oldDeltaCards", (uintptr_t)curOldDeltaCards,
             HELIX_VM_TAG_CONC_METADATA},
            {"groupRSet0", (uintptr_t)helixHeap.groupRSets[0].words,
             HELIX_VM_TAG_CONC_METADATA},
        };
        for (size_t i = 0U; i < sizeof(vmChecks) / sizeof(vmChecks[0]); i++) {
            if (vmChecks[i].addr == 0U) {
                continue;
            }
            mach_vm_address_t qAddr = (mach_vm_address_t)vmChecks[i].addr;
            mach_vm_size_t qSz = 0;
            natural_t depth = 1;
            vm_region_submap_info_data_64_t info;
            mach_msg_type_number_t count = VM_REGION_SUBMAP_INFO_COUNT_64;
            kern_return_t kr =
                mach_vm_region_recurse(mach_task_self(), &qAddr, &qSz, &depth,
                                       (vm_region_recurse_info_t)&info, &count);
            assert(kr == KERN_SUCCESS);
            assert(qAddr <= (mach_vm_address_t)vmChecks[i].addr &&
                   (mach_vm_address_t)vmChecks[i].addr < qAddr + qSz);
            if (info.user_tag != vmChecks[i].expectedTag) {
                fprintf(
                    stderr,
                    "FAIL [Test 59E]: %s addr=0x%llx region=[0x%llx,+0x%llx) "
                    "user_tag=%u expected=%u\n",
                    vmChecks[i].name, (unsigned long long)vmChecks[i].addr,
                    (unsigned long long)qAddr, (unsigned long long)qSz,
                    (unsigned)info.user_tag, vmChecks[i].expectedTag);
            }
            assert(info.user_tag == vmChecks[i].expectedTag);
        }

        // The 4 STW-rotatable card-table buffers (`cardTable`, `cardSnapshot`
        // mapped as 248; `oldGroupCardSnapshot`, `oldGroupDrainCards` mapped as
        // 249) are permuted in O(1) during Phase-4 swaps while conserving exact
        // VM-tag accounting (2 x 248 + 2 x 249).
        const uintptr_t cardPool[4] = {
            (uintptr_t)curCardTable,
            (uintptr_t)curCardSnapshot,
            (uintptr_t)curOldGroupCardSnap,
            (uintptr_t)curOldGroupDrainCards,
        };
        uint32_t coreCardTags = 0U;
        uint32_t concCardTags = 0U;
        for (size_t i = 0U; i < 4U; i++) {
            assert(cardPool[i] != 0U);
            for (size_t j = 0U; j < i; j++) {
                assert(cardPool[i] != cardPool[j]);
            }
            mach_vm_address_t qAddr = (mach_vm_address_t)cardPool[i];
            mach_vm_size_t qSz = 0;
            natural_t depth = 1;
            vm_region_submap_info_data_64_t info;
            mach_msg_type_number_t count = VM_REGION_SUBMAP_INFO_COUNT_64;
            kern_return_t kr =
                mach_vm_region_recurse(mach_task_self(), &qAddr, &qSz, &depth,
                                       (vm_region_recurse_info_t)&info, &count);
            assert(kr == KERN_SUCCESS);
            assert(qAddr <= (mach_vm_address_t)cardPool[i] &&
                   (mach_vm_address_t)cardPool[i] < qAddr + qSz);
            if (info.user_tag == HELIX_VM_TAG_METADATA) {
                coreCardTags++;
            } else if (info.user_tag == HELIX_VM_TAG_CONC_METADATA) {
                concCardTags++;
            } else {
                fprintf(stderr,
                        "FAIL [Test 59E]: cardPool[%zu] addr=0x%llx "
                        "unexpected user_tag=%u\n",
                        i, (unsigned long long)cardPool[i],
                        (unsigned)info.user_tag);
                assert(false);
            }
        }
        assert(coreCardTags == 2U && concCardTags == 2U);
        quiesceBgGcEnd();

        // Also verify on a fresh isolated heap (prior to any Phase-4 card swap)
        // that `cardTable` starts mapped with `HELIX_VM_TAG_METADATA` (248).
        HelixHeap *isoTagHeap = helixTestAllocZeroedHeap();
        HelixHeap_Init(isoTagHeap, 2U * 1024U * 1024U, 4U * 1024U * 1024U);
        {
            mach_vm_address_t qAddr = (mach_vm_address_t)isoTagHeap->cardTable;
            mach_vm_size_t qSz = 0;
            natural_t depth = 1;
            vm_region_submap_info_data_64_t info;
            mach_msg_type_number_t count = VM_REGION_SUBMAP_INFO_COUNT_64;
            kern_return_t kr =
                mach_vm_region_recurse(mach_task_self(), &qAddr, &qSz, &depth,
                                       (vm_region_recurse_info_t)&info, &count);
            assert(kr == KERN_SUCCESS);
            assert(qAddr <= (mach_vm_address_t)isoTagHeap->cardTable &&
                   (mach_vm_address_t)isoTagHeap->cardTable < qAddr + qSz);
            assert(info.user_tag == HELIX_VM_TAG_METADATA);
        }
        HelixHeap_Shutdown(isoTagHeap);
        free(isoTagHeap);
    }
#endif

    // 59F. PowerMode resolution (`auto`/`performance`/`eco`) & dynamic
    // Eco <-> Interactive activity-hysteresis governor check.
    {
        assert(HelixHeap_ResolvePowerMode("eco", HELIX_POWER_MODE_AUTO) ==
               HELIX_POWER_MODE_ECO);
        assert(
            HelixHeap_ResolvePowerMode("ECO", HELIX_POWER_MODE_PERFORMANCE) ==
            HELIX_POWER_MODE_ECO);
        assert(
            HelixHeap_ResolvePowerMode("performance", HELIX_POWER_MODE_ECO) ==
            HELIX_POWER_MODE_PERFORMANCE);
        assert(HelixHeap_ResolvePowerMode("perf", HELIX_POWER_MODE_ECO) ==
               HELIX_POWER_MODE_PERFORMANCE);
        // Unrecognized env falls back to compile-time default.
        assert(HelixHeap_ResolvePowerMode("bogus", HELIX_POWER_MODE_ECO) ==
               HELIX_POWER_MODE_ECO);
        assert(HelixHeap_ResolvePowerMode(NULL, HELIX_POWER_MODE_PERFORMANCE) ==
               HELIX_POWER_MODE_PERFORMANCE);
        // Auto never returns AUTO (resolves to ECO on mobile, PERFORMANCE on
        // desktop/server).
        HelixPowerMode autoMode =
            HelixHeap_ResolvePowerMode("auto", HELIX_POWER_MODE_AUTO);
        assert(autoMode == HELIX_POWER_MODE_PERFORMANCE ||
               autoMode == HELIX_POWER_MODE_ECO);

        // Exercise Eco activity-hysteresis governor on a scratch stack struct.
        HelixHeap ecoProbe;
        memset(&ecoProbe, 0, sizeof(ecoProbe));
        ecoProbe.powerMode = HELIX_POWER_MODE_ECO;
        atomic_init(&ecoProbe.ecoInteractiveUntilNs, 0ULL);
        uint64_t t0 = 1000000000ULL;
        // Slow background GC (200 ms interval) stays in ultra-low-power Eco.
        HelixHeap_NoteEcoActivity(&ecoProbe, t0, 200000000ULL, false);
        assert(!HelixHeap_IsEcoInteractiveBoostActive(&ecoProbe, t0));
        // Rapid user-interaction burst (15 ms interval) activates 500 ms boost.
        HelixHeap_NoteEcoActivity(&ecoProbe, t0 + 15000000ULL, 15000000ULL,
                                  false);
        assert(HelixHeap_IsEcoInteractiveBoostActive(&ecoProbe,
                                                     t0 + 100000000ULL));
        // After 500 ms of quiet, automatically drops back to low-power Eco.
        assert(!HelixHeap_IsEcoInteractiveBoostActive(&ecoProbe,
                                                      t0 + 600000000ULL));
    }

    printf("[Test 59] PASS (Wave 2B.3: >=16G granularity, coalesced decay, "
           "parallel Old pre-clear before youngGcBlocked, VM tags & "
           "PowerMode Eco/Interactive governor OK)\n");
}

// =============================================================================
// Test 60: 4x Logical Medium Super-Region (4-Slot Best-Fit + Hot-First
// Aligned Run + OLD_LEAF + Non-Blocking Zeroing) & Wave 2B.3 SIMD
// =============================================================================
static _Atomic(uintptr_t) t60HolderRoot;

static inline HelixAtomicRef_t *t60Slots(void) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &t60HolderRoot, memory_order_acquire);
    assert(holder != NULL);
    return (HelixAtomicRef_t *)(holder + 1);
}

static NOINLINE void t60_allocBimodalMediumAndCheck(size_t *outBytesPacked,
                                                    uint64_t *outSuperOpened) {
    // 1. Allocate mixed bimodal medium `byte[]` (OLD_LEAF: 140 KiB + 400 KiB on
    // 256 KiB regions -> 4x Super-Region = 1,024 KiB). A 1-slot pool strands
    // 224 KiB after 2x400 KiB; our 4-slot best-fit pool packs 400+400+140 =
    // 940 KiB / 1024 KiB (~91.8% density vs ~53% Humongous!).
    uint64_t allocsBefore = atomic_load_explicit(
        &helixHeap.mediumSuperRegionAllocs, memory_order_acquire);
    uint64_t openedBefore = atomic_load_explicit(
        &helixHeap.mediumSuperRegionsOpened, memory_order_acquire);

    size_t totalBytes = 0U;
    // Pattern: 400K, 400K, 400K, 400K, 140K, 140K (opens 2 super-regions total
    // for 2,000 KiB / 2,048 KiB = 97.7% theoretical, ~92%+ with headers!).
    const size_t sizes[6] = {400U * 1024U, 400U * 1024U, 400U * 1024U,
                             400U * 1024U, 140U * 1024U, 140U * 1024U};
    for (int i = 0; i < 6; i++) {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, (int32_t)sizes[i], 1);
        assert(arr != NULL);
        uint8_t *data = (uint8_t *)(arr + 1);
        data[0] = (uint8_t)(0xA0U + i);
        data[sizes[i] - 1U] = (uint8_t)(0x50U + i);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr);
        HelixRegion *r = &helixHeap.regions[rIdx];
        assert(atomic_load_explicit(&r->state, memory_order_acquire) ==
               HELIX_REGION_OLD);
        assert(HelixRegion_IsSuperRegion(r));
        assert(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF));
        uint32_t headId = HelixHeap_SuperHeadId(&helixHeap, rIdx);
        assert(HelixRegion_HasFlag(&helixHeap.regions[headId],
                                   HELIX_REGION_FLAG_SUPER_HEAD));
        // Interior pointer resolution across SUPER_CONT boundaries:
        uintptr_t tailPtr = (uintptr_t)(data + sizes[i] - 16U);
        assert(HelixHeap_FindObjectContaining(&helixHeap, tailPtr) ==
               (Object *)arr);
        helixStoreRef(&t60Slots()[i], arr);
        totalBytes += sizeof(ArrayHeader) + sizes[i];
    }
    uint64_t allocsAfter = atomic_load_explicit(
        &helixHeap.mediumSuperRegionAllocs, memory_order_acquire);
    uint64_t openedAfter = atomic_load_explicit(
        &helixHeap.mediumSuperRegionsOpened, memory_order_acquire);
    assert(allocsAfter >= allocsBefore + 6ULL);
    assert(openedAfter >= openedBefore + 2ULL);
    assert(openedAfter <= openedBefore + 2ULL); // 4-slot best-fit packs in 2!
    *outBytesPacked = totalBytes;
    *outSuperOpened = openedAfter - openedBefore;
}

static NOINLINE void t60_allocRefBearingSuperAndYoungChildren(void) {
    // 2. Allocate a 400 KiB pointer-bearing Object[] spanning across a base
    // region boundary (SUPER_HEAD -> SUPER_CONT), attach fresh Young children
    // at index 0 (in r_0) and index last (in r_1), and verify cross-boundary
    // card scanning keeps BOTH Young children alive across Young GC + Old GC.
    size_t len = (400U * 1024U) / sizeof(HelixRef_t);
    ArrayHeader *objArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)len, sizeof(HelixRef_t));
    assert(objArr != NULL);
    uint32_t rStart = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objArr);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(objArr + 1);
    uint32_t rEnd =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)&slots[len - 1U]);
    assert(rEnd > rStart); // Strictly crosses base-region boundary!
    assert(HelixRegion_IsSuperRegion(&helixHeap.regions[rStart]));
    assert(!HelixRegion_HasFlag(&helixHeap.regions[rStart],
                                HELIX_REGION_FLAG_LEAF));
    assert(HelixHeap_FindObjectContaining(
               &helixHeap, (uintptr_t)&slots[len - 1U]) == (Object *)objArr);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *childHead = allocNode(601001ULL);
    TestNode *childTail = allocNode(601002ULL);
    helixStoreRef(&slots[0], childHead);
    helixStoreRef(&slots[len - 1U], childTail);
    helixStoreRef(&t60Slots()[10], objArr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void t60_allocPinInContSuper(uintptr_t *outP1Orig,
                                             uint32_t *outHeadId) {
    ArrayHeader *p0 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(300U * 1024U), 1);
    ArrayHeader *p1 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(300U * 1024U), 1);
    assert(p0 != NULL && p1 != NULL);
    uint32_t h0 = HelixHeap_SuperHeadId(
        &helixHeap, HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p0));
    uint32_t r1 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p1);
    assert(HelixHeap_SuperHeadId(&helixHeap, r1) == h0);
    assert(r1 > h0); // Strictly inside SUPER_CONT (k >= 1)!
    scalanative_GC_helix_pin(p1);
    uint8_t *d1 = (uint8_t *)(p1 + 1);
    d1[0] = 0x7EU;
    d1[300U * 1024U - 1U] = 0xE7U;
    helixStoreRef(&t60Slots()[12], p1);
    *outP1Orig = (uintptr_t)p1;
    *outHeadId = h0;
}

static NOINLINE void t60c_verifyRefBearingSuper(void) {
    ArrayHeader *objArr = (ArrayHeader *)helixLoadRef(&t60Slots()[10]);
    size_t len = (400U * 1024U) / sizeof(HelixRef_t);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(objArr + 1);
    TestNode *c0 = (TestNode *)helixLoadRef(&slots[0]);
    TestNode *c1 = (TestNode *)helixLoadRef(&slots[len - 1U]);
    verifyNode(c0, 601001ULL);
    verifyNode(c1, 601002ULL);
}

static NOINLINE void t60d_verifyOldEvacSuper(uintptr_t addrMask,
                                             uintptr_t survBeforeMasked,
                                             uint32_t survHeadBefore) {
    ArrayHeader *surv = (ArrayHeader *)helixLoadRef(&t60Slots()[4]);
    assert(surv != NULL);
    uint8_t *data = (uint8_t *)(surv + 1);
    assert(data[0] == (uint8_t)(0xA0U + 4));
    assert(data[140U * 1024U - 1U] == (uint8_t)(0x50U + 4));
    // Original sparse 4x Super-Region was evacuated and reclaimed!
    assert(((uintptr_t)surv ^ addrMask) != survBeforeMasked);
    uint32_t survRegAfter = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)surv);
    uint32_t survHeadAfter = HelixHeap_SuperHeadId(&helixHeap, survRegAfter);
    assert(survHeadAfter + HELIX_MEDIUM_SUPER_SPAN <= survHeadBefore ||
           survHeadBefore + HELIX_MEDIUM_SUPER_SPAN <= survHeadAfter);
    assert(HelixRegion_IsSuperRegion(&helixHeap.regions[survRegAfter]));
    assert(HelixRegion_HasFlag(&helixHeap.regions[survRegAfter],
                               HELIX_REGION_FLAG_LEAF));
    // Cross-boundary Object[] and its Young children survived Old GC
    // intact.
    ArrayHeader *objArrAfter = (ArrayHeader *)helixLoadRef(&t60Slots()[10]);
    assert(objArrAfter != NULL);
    uint32_t objArrHeadAfter = HelixHeap_SuperHeadId(
        &helixHeap, HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objArrAfter));
    {
        size_t objLen = (400U * 1024U) / sizeof(HelixRef_t);
        HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(objArrAfter + 1);
        verifyNode((TestNode *)helixLoadRef(&oSlots[0]), 601001ULL);
        verifyNode((TestNode *)helixLoadRef(&oSlots[objLen - 1U]), 601002ULL);
    }
    for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
        uint32_t rid = survHeadBefore + k;
        if (rid < HelixHeap_CommittedRegions(&helixHeap)) {
            HelixRegion *rk = &helixHeap.regions[rid];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &rk->state, memory_order_acquire);
            // Reclaimed as FREE, reused as a non-super region, or
            // hand-over-hand LAFF-reused (aligned or shifted) by a
            // subsequent Old group for the non-leaf `objArr` super-region
            // (never still the original `OLD_LEAF` super-region).
            assert(st == HELIX_REGION_FREE || !HelixRegion_IsSuperRegion(rk) ||
                   (HelixHeap_SuperHeadId(&helixHeap, rid) == objArrHeadAfter &&
                    !HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_LEAF)));
        }
    }
}

static NOINLINE void t60e_runAndVerifyContSuperPin(void) {
    uintptr_t p1Orig = 0U;
    uint32_t h0 = 0U;
    t60_allocPinInContSuper(&p1Orig, &h0);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert((uintptr_t)helixLoadRef(&t60Slots()[12]) == p1Orig);
    assert(((uint8_t *)((ArrayHeader *)p1Orig + 1))[0] == 0x7EU);
    assert(((uint8_t *)((ArrayHeader *)p1Orig + 1))[300U * 1024U - 1U] ==
           0xE7U);
    assert(HelixRegion_HasFlag(&helixHeap.regions[h0],
                               HELIX_REGION_FLAG_SUPER_HEAD));
    for (uint32_t k = 1U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
        assert(HelixRegion_HasFlag(&helixHeap.regions[h0 + k],
                                   HELIX_REGION_FLAG_SUPER_CONT));
    }
}

static NOINLINE uintptr_t t60_allocSparseForFullCompaction(uintptr_t addrMask) {
    ArrayHeader *f0 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(160U * 1024U), 1);
    ArrayHeader *f1 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(160U * 1024U), 1);
    assert(f0 != NULL && f1 != NULL);
    uint8_t *df = (uint8_t *)(f0 + 1);
    df[0] = 0x3CU;
    df[160U * 1024U - 1U] = 0xC3U;
    helixStoreRef(&t60Slots()[15], f0);
    return (uintptr_t)f0 ^ addrMask;
}

static NOINLINE void t60_snapshotSurvAndDropSiblings(uintptr_t addrMask,
                                                     uintptr_t *outSurvMasked,
                                                     uint32_t *outSurvHead) {
    HelixAtomicRef_t *slots = t60Slots();
    uintptr_t survAddr = (uintptr_t)helixLoadRef(&slots[4]);
    assert(survAddr != 0U);
    *outSurvMasked = survAddr ^ addrMask;
    *outSurvHead = HelixHeap_SuperHeadId(
        &helixHeap, HelixHeap_RegionIndex(&helixHeap, survAddr));
    for (int i = 0; i < 6; i++) {
        if (i != 4) {
            helixStoreRef(&slots[i], NULL);
        }
    }
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct T60gWatchArg {
    MutatorThread *target;
    atomic_bool stop;
    atomic_uint_fast64_t unmanagedSeen;
    atomic_uint_fast64_t samples;
} T60gWatchArg;

static void *t60gWatchThread(void *raw) {
    T60gWatchArg *w = (T60gWatchArg *)raw;
    while (!atomic_load_explicit(&w->stop, memory_order_acquire)) {
        if (atomic_load_explicit(&w->target->state, memory_order_acquire) !=
                GC_MutatorThreadState_Managed ||
            atomic_load_explicit(&w->target->stackTop, memory_order_acquire) !=
                0) {
            atomic_fetch_add_explicit(&w->unmanagedSeen, 1ULL,
                                      memory_order_relaxed);
        }
        atomic_fetch_add_explicit(&w->samples, 1ULL, memory_order_relaxed);
        Helix_CpuPause();
    }
    return NULL;
}
#endif

NOINLINE void test_wave2b3_medium_super_regions_and_new_simd(void) {
    printf("[Test 60] Wave 2B.3 4x Medium Super-Region (jemalloc 4-slot "
           "best-fit / hot-aligned / atomic Old+FullGC) & SIMD...\n");
    scrubStackFrame();
    atomic_store_explicit(&t60HolderRoot, 0U, memory_order_relaxed);
    HelixHeap_AddCustomRoots(&helixHeap, &t60HolderRoot, &t60HolderRoot + 1);

    // Pinned small Object[] holder in `t60HolderRoot` so medium Super-Region
    // buffers stored in `holder[i]` are reached strictly through precise heap
    // pointers (NOT conservatively pinned by `customRoots`!).
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 32, sizeof(HelixRef_t));
        assert(holder != NULL);
        scalanative_GC_helix_pin(holder);
        atomic_store_explicit(&t60HolderRoot, (uintptr_t)holder,
                              memory_order_release);
        // Promote pinned holder into Old so it never blocks Young/Old evac.
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // 60A: Direct parity check for new SIMD kernels (`DeltaDirtyMask64`,
    // `CrdtNonZeroMask16`, `IsZeroWords8`, `FindAlignedRun4In4Words`, and
    // NEON nibble-extract `FindNextDirtyCard` boundary offsets).
    {
        uint8_t snap[64], delta[64];
        memset(snap, 0, sizeof(snap));
        memset(delta, 0, sizeof(delta));
        assert(HelixSimd_DeltaDirtyMask64(snap, delta) == 0ULL);
        // HELIX_CARD_YOUNG_ONLY (2) in snap must NOT set DeltaDirtyMask64 bit!
        memset(snap, HELIX_CARD_YOUNG_ONLY, sizeof(snap));
        assert(HelixSimd_DeltaDirtyMask64(snap, delta) == 0ULL);
        snap[0] = HELIX_CARD_DIRTY;
        snap[15] = HELIX_CARD_DIRTY;
        snap[31] = HELIX_CARD_DIRTY;
        delta[32] = 1U;
        delta[63] = 2U;
        uint64_t expectD = (1ULL << 0) | (1ULL << 15) | (1ULL << 31) |
                           (1ULL << 32) | (1ULL << 63);
        assert(HelixSimd_DeltaDirtyMask64(snap, delta) == expectD);

        _Atomic(uint32_t) crdt[16];
        for (int i = 0; i < 16; i++)
            atomic_init(&crdt[i], 0U);
        assert(HelixSimd_CrdtNonZeroMask16(crdt) == 0U);
        atomic_store_explicit(&crdt[0], 7U, memory_order_relaxed);
        atomic_store_explicit(&crdt[9], 42U, memory_order_relaxed);
        atomic_store_explicit(&crdt[15], 0xFFFFFFFFU, memory_order_relaxed);
        assert(HelixSimd_CrdtNonZeroMask16(crdt) ==
               ((1U << 0) | (1U << 9) | (1U << 15)));

        _Atomic(uint64_t) bm8[8];
        for (int i = 0; i < 8; i++)
            atomic_init(&bm8[i], 0ULL);
        assert(HelixSimd_IsZeroWords8(bm8));
        atomic_store_explicit(&bm8[7], 1ULL << 63, memory_order_relaxed);
        assert(!HelixSimd_IsZeroWords8(bm8));

        uint64_t runW[4] = {0x7777777777777777ULL, 0xEEEEEEEEEEEEEEEEULL,
                            0x0000000F00000000ULL, ~0ULL};
        assert(HelixSimd_FindAlignedRun4In4Words(runW) == 128 + 32);

        const size_t cardPos[] = {0U, 1U, 7U, 8U, 15U, 16U, 31U, 47U, 63U};
        for (size_t p = 0U; p < sizeof(cardPos) / sizeof(cardPos[0]); p++) {
            memset(delta, 0, sizeof(delta));
            delta[cardPos[p]] = 1U;
            assert(HelixSimd_FindNextDirtyCard(delta, 0U, 64U) == cardPos[p]);
        }
    }

    // 60B: Clean heap + bimodal 4-slot best-fit packing (>= 82% density).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    size_t bytesPacked = 0U;
    uint64_t supersOpened = 0ULL;
    t60_allocBimodalMediumAndCheck(&bytesPacked, &supersOpened);
    double density =
        (double)bytesPacked /
        (double)(supersOpened * HELIX_MEDIUM_SUPER_SPAN * helixHeap.regionSize);
    assert(density >= 0.85);

    // 60C: Cross-boundary Object[] with Young children surviving Young GC + Old
    // GC.
    t60_allocRefBearingSuperAndYoungChildren();
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    t60c_verifyRefBearingSuper();

    // 60D: Atomic Old Phase 4 evacuation of sparse 4x Super-Region:
    // Drop 5 of 6 `byte[]` buffers so one 4x Super-Region becomes empty (freed
    // in Final-Mark) and the other becomes ~14% live (evacuated atomically in
    // Phase 4 & split back into 4 FREE base regions).
    const uintptr_t addrMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uintptr_t survBeforeMasked = 0U;
    uint32_t survHeadBefore = 0U;
    t60_snapshotSurvAndDropSiblings(addrMask, &survBeforeMasked,
                                    &survHeadBefore);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    t60d_verifyOldEvacSuper(addrMask, survBeforeMasked, survHeadBefore);

    // 60E: Atomic 4-region pin propagation: pin an object inside a 4x
    // Super-Region (strictly inside SUPER_CONT k >= 1), drop its sibling in
    // the same super-region, run Old GC + Full STW, and verify ALL 4
    // constituent regions stay pinned together intact without splitting!
    t60e_runAndVerifyContSuperPin();

    // 60F: Full STW compaction of an unpinned sparse 4x Super-Region + clean
    // tear-down.
    {
        for (int i = 0; i < 32; i++) {
            helixStoreRef(&t60Slots()[i], NULL);
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);

        uintptr_t f0OrigMasked = t60_allocSparseForFullCompaction(addrMask);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        ArrayHeader *f0Post = (ArrayHeader *)helixLoadRef(&t60Slots()[15]);
        assert(f0Post != NULL);
        assert(((uintptr_t)f0Post ^ addrMask) !=
               f0OrigMasked); // Compacted in Full STW!
        uint8_t *dfPost = (uint8_t *)(f0Post + 1);
        assert(dfPost[0] == 0x3CU && dfPost[160U * 1024U - 1U] == 0xC3U);
    }

    // 60G: Managed mutator LVB slow-path medium evacuation MUST stay
    // strictly in `GC_MutatorThreadState_Managed` even when opening &
    // zeroing a brand-new 4x Medium Super-Region (`HelixHeap_AllocMediumCopy`
    // passes `allowUnmanagedZero = false` so Finish-Group-g STW can never run
    // mid-`evacuateObjectCore` and reclaim `srcRegion` underneath LVB).
    {
        for (int i = 0; i < 32; i++) {
            helixStoreRef(&t60Slots()[i], NULL);
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);

        const size_t medSz = 200U * 1024U;
        ArrayHeader *med = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, (int32_t)medSz, 1);
        assert(med != NULL);
        uint8_t *mdata = (uint8_t *)(med + 1);
        mdata[0] = 0x9AU;
        mdata[medSz - 1U] = 0x65U;
        helixStoreRef(&t60Slots()[20], med);

        uint32_t srcReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)med);
        uint32_t srcHead = HelixHeap_SuperHeadId(&helixHeap, srcReg);
        assert(HelixRegion_HasFlag(&helixHeap.regions[srcHead],
                                   HELIX_REGION_FLAG_SUPER_HEAD));

        quiesceBgGcBegin();
        // Empty the medium leaf pool so the LVB copy is guaranteed to open
        // and zero a brand-new 4x Super-Region via
        // `helix_allocMediumSuperRegionMode`.
        HelixMediumPool_Reset(&helixHeap.activeMediumLeafPool);
        uint64_t openedBefore = atomic_load_explicit(
            &helixHeap.mediumSuperRegionsOpened, memory_order_acquire);

        // Arm the 4-region Super-Region as HELIX_CSET_OLD and enable OLD
        // evac.
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.csetTable[srcHead + k],
                HELIX_CSET_OLD, memory_order_release);
        }
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_OLD, memory_order_release);

        // Drive LVB slow-path copy from a strictly Managed mutator while a
        // concurrent observer thread polls `state` and `stackTop` to verify
        // zero illegal `Unmanaged` transitions occur during fresh 4x
        // Super-Region zeroing.
        assert(atomic_load_explicit(&currentMutatorThread->state,
                                    memory_order_acquire) ==
               GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                    memory_order_acquire) == 0);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        T60gWatchArg watch;
        watch.target = currentMutatorThread;
        atomic_init(&watch.stop, false);
        atomic_init(&watch.unmanagedSeen, 0ULL);
        atomic_init(&watch.samples, 0ULL);
        pthread_t watchTid;
        assert(pthread_create(&watchTid, NULL, t60gWatchThread, &watch) == 0);
        // Wait briefly for observer thread to enter its poll loop.
        while (atomic_load_explicit(&watch.samples, memory_order_relaxed) ==
               0ULL) {
            Helix_CpuPause();
        }
#endif
        void *healed = scalanative_GC_helix_load_barrier(med, &t60Slots()[20]);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        atomic_store_explicit(&watch.stop, true, memory_order_release);
        // Note: `pthread_join` is a quick join on a pure-C observer thread
        // (not a managed mutator) while bg GC is quiesced.
        assert(pthread_join(watchTid, NULL) == 0);
        assert(atomic_load_explicit(&watch.samples, memory_order_acquire) >
               0ULL);
        assert(atomic_load_explicit(&watch.unmanagedSeen,
                                    memory_order_acquire) == 0ULL);
#endif
        assert(atomic_load_explicit(&currentMutatorThread->state,
                                    memory_order_acquire) ==
               GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                    memory_order_acquire) == 0);
        assert(healed != NULL && healed != (void *)med);
        assert(atomic_load_explicit(&helixHeap.mediumSuperRegionsOpened,
                                    memory_order_acquire) > openedBefore);
        ArrayHeader *healedArr = (ArrayHeader *)helixLoadRef(&t60Slots()[20]);
        assert((void *)healedArr == healed);
        uint8_t *hdata = (uint8_t *)(healedArr + 1);
        assert(hdata[0] == 0x9AU && hdata[medSz - 1U] == 0x65U);

        // Disarm CSet & evac flag cleanly before releasing quiesce.
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_NONE, memory_order_release);
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.csetTable[srcHead + k],
                HELIX_CSET_NONE, memory_order_release);
        }
        HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
        quiesceBgGcEnd();

        helixStoreRef(&t60Slots()[20], NULL);
        atomic_store_explicit(&t60HolderRoot, 0U, memory_order_release);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    HelixHeap_RemoveCustomRoots(&helixHeap, &t60HolderRoot, &t60HolderRoot + 1);
    printf("[Test 60] PASS (4x Medium Super-Region: bimodal density=%.1f%%, "
           "cross-boundary card scan, atomic Phase 4 + pin closure + Full STW "
           "compaction + Managed LVB medium copy & 4 new SIMD kernels OK)\n",
           density * 100.0);
}

static NOINLINE uintptr_t test61AllocNameIntoRuntimeClass(Rtti *rtCls,
                                                          uintptr_t mask,
                                                          uint32_t *outRIdx) {
    TestNode *nameObj = (TestNode *)scalanative_GC_alloc_small(
        nodeRtti, Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(nameObj != NULL);
    nameObj->magic = 0x5430CAFEBABEULL;
    nameObj->id = 5430U;
    uintptr_t addr = (uintptr_t)nameObj;
    *outRIdx = HelixHeap_RegionIndex(&helixHeap, addr);
    // Plain store matching `ArrayClasses.create` (`cls.name = name`, wide
    // 64-bit field on `java.lang.Class`); no concurrent mutator accesses
    // `rtCls`.
    rtCls->rt.name = (StringObject *)nameObj;
    return addr ^ mask;
}

static NOINLINE uint32_t test61AllocUnrootedDecoy(Rtti *rtCls) {
    // Allocate a decoy in a fresh Young region without storing any 64-bit
    // reference in static roots. Under compressed references, ALSO plant its
    // 32-bit compressed encoding in `rtCls->rt.flags` (a 32-bit integer field
    // in `runtimeClassPool`): because `HelixRoots_ScanCustomRootRange` scans
    // `runtimeClassPool` via the 64-bit wide path (`inWideStaticRoot`), this
    // 32-bit integer MUST NOT falsely pin the decoy's Young region. Under wide
    // builds, this serves as the unrooted twin negative control proving the
    // NOINLINE + retire + scrub sequence leaves zero stack/register residue.
    TestNode *decoy = (TestNode *)scalanative_GC_alloc_small(
        nodeRtti, Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(decoy != NULL);
    decoy->magic = 0xDEAD5430ULL;
    uintptr_t addr = (uintptr_t)decoy;
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, addr);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    uint32_t enc = HelixCompressed_Encode(addr);
    assert(HelixCompressed_IsHeapEnc(enc));
    rtCls->rt.flags = (int32_t)enc;
#else
    (void)rtCls;
#endif
    return rIdx;
}

static NOINLINE void test61RetireActiveYoungRegion(void) {
    // Retire the current TLAB and allocate enough ephemeral Young garbage to
    // push prior Young regions out of the active TLAB pool into Young CSet.
    assert(currentMutatorThread != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    size_t chunkSz = 32768U;
    for (int i = 0; i < 16; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, chunkSz, 1U);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_pr5430_runtime_class_pool_compressed_refs_and_roots(void) {
    printf("[Test 61] PR #5430 runtimeClassPool compressed-ref static span & "
           "root scanning...\n");
    HelixHeap *heap = &helixHeap;

    void *poolBase = scalanative_runtime_class_pool();
    size_t poolSize = scalanative_runtime_class_pool_size();
    assert(poolBase != NULL && poolSize >= 4096U);
    assert(((uintptr_t)poolBase & 15U) == 0U);

    Rtti *rtCls = (Rtti *)scalanative_alloc_runtime_class(sizeof(Rtti));
    assert(rtCls != NULL);
    assert(((uintptr_t)rtCls & 15U) == 0U);
    assert(scalanative_is_static_object(rtCls));
    memset(rtCls, 0, sizeof(Rtti));

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    // Runtime array classes live in `.bss` (`runtimeClassPool`) and MUST fall
    // inside `[staticBase, staticBase + staticSize)` so inline branchless
    // `decodeHeapOrStatic` / `encodeHeapOrStatic` work without off-heap table
    // fallback or heap-tag corruption (both Shift=3 and Shift=4).
    uintptr_t rtAddr = (uintptr_t)rtCls;
    assert(rtAddr >= heap->staticBase &&
           rtAddr + sizeof(Rtti) <= heap->staticBase + heap->staticSize);
    uint32_t offheapBefore =
        atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire);
    uint32_t enc = HelixCompressed_Encode(rtAddr);
    assert(enc >= HELIX_COMPRESSED_STATIC_TAG &&
           enc < HELIX_COMPRESSED_OFFHEAP_TAG);
    assert(HelixCompressed_Decode(enc) == rtAddr);
    assert(atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire) ==
           offheapBefore);
#endif

    // Register static roots (`__sn_globals` + `runtimeClassPool`).
    scalanative_register_static_roots();

    // Allocate `nameObj` inside a NOINLINE callee and return ONLY its
    // XOR-masked address so ZERO raw pointer to `nameObj` remains on this
    // frame's stack or callee-saved registers across GC.
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uint32_t nameRIdx = UINT32_MAX;
    uintptr_t maskedName =
        test61AllocNameIntoRuntimeClass(rtCls, mask, &nameRIdx);
    assert(nameRIdx < HelixHeap_CommittedRegions(heap));

    // Retire `nameObj`'s Young region into a separate region before allocating
    // the unrooted twin / compressed-ref decoy so `nameObj`'s pinning never
    // overlaps `decoy`.
    test61RetireActiveYoungRegion();

    uint32_t decoyRIdx = test61AllocUnrootedDecoy(rtCls);
    assert(decoyRIdx != nameRIdx);
    test61RetireActiveYoungRegion();

    volatile TestNode *holder = (TestNode *)scalanative_GC_alloc_small(
        nodeRtti, Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(holder != NULL);
    holder->magic = 0x54301234ULL;
    helixRawStoreField((void *)&holder->next, rtCls);

    test61ScrubStack();

    uint64_t youngBefore = heap->youngGcCount;
    HelixCollector_CollectYoung(heap, true);
    assert(heap->youngGcCount > youngBefore);
    HelixCollector_CollectFullSTW(heap, true, true);

    uintptr_t expectedNameAddr = maskedName ^ mask;
    TestNode *survName = (TestNode *)rtCls->rt.name;
    assert((uintptr_t)survName == expectedNameAddr);
    assert(survName->magic == 0x5430CAFEBABEULL && survName->id == 5430U);

    void *loadedRt = helixRawLoadField((void *)&holder->next);
    assert(loadedRt == (void *)rtCls);

    // Negative control (both wide & compressed): unrooted decoy region MUST be
    // reclaimed (`Inactive`), proving zero stack/register residue and (under
    // compressed refs) that `rtCls->rt.flags` did NOT falsely pin `decoyRIdx`.
    HelixRegionState decoySt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[decoyRIdx].state, memory_order_acquire);
    assert(HelixRegion_IsInactiveState(decoySt));

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    // Confirm field-store + both GCs never spilled `rtCls` into the off-heap
    // radix fallback table.
    assert(atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire) ==
           offheapBefore);
    rtCls->rt.flags = 0;
#endif

    // Clear the test pointer before leaving `Test 61` so subsequent tests do
    // not retain `survName`.
    rtCls->rt.name = NULL;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    printf("[Test 61] PASSED (runtimeClassPool static span, compressed "
           "encode/decode, non-vacuous root pinning, and 32-bit wide-root "
           "false-pin immunity verified)\n");
#else
    printf("[Test 61] PASSED (runtimeClassPool static root pinning and "
           "unrooted-twin negative control verified in wide mode)\n");
#endif
}

NOINLINE void test_wave2b4_game_loop_pcore_reservation_and_frame_hint(void) {
    printf("[Test 62] Wave 2B.4 platform strategy table, game-engine P-core "
           "reservation & VSync-slack frameHint...\n");
    HelixHeap *heap = &helixHeap;

    // 1. Validate all 6 per-platform strategies in `HelixPlatformPolicy`:
    //    mobile/embedded default to Eco; desktop/server default to Performance;
    //    every profile enforces 0 ns Eco-idle spin-park and bounded chasing.
    for (unsigned k = 0U; k < (unsigned)HELIX_PLATFORM_COUNT; k++) {
        const HelixPlatformStrategy *st =
            HelixPlatform_StrategyForKind((HelixPlatformKind)k);
        assert(st != NULL);
        assert(st->kind == (HelixPlatformKind)k);
        assert(st->name != NULL && st->name[0] != '\0');
        assert(st->workerSpinParkEcoIdleNs == 0ULL);
        assert(HelixPlatform_WorkerSpinParkNs(st, true, false, 0, 2, 4) ==
               0ULL);
        assert(HelixPlatform_ResolvePowerModeFor(st, "eco", 0) ==
               HELIX_POWER_MODE_ECO);
        assert(HelixPlatform_ResolvePowerModeFor(st, "performance", 0) ==
               HELIX_POWER_MODE_PERFORMANCE);
        assert(HelixPlatform_ResolvePowerModeFor(st, "auto", 0) ==
               st->defaultPowerMode);
    }
    const HelixPlatformStrategy *sAppleMob =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_APPLE_MOBILE);
    const HelixPlatformStrategy *sAndroid =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_ANDROID);
    const HelixPlatformStrategy *sAppleDesk =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_APPLE_DESKTOP);
    const HelixPlatformStrategy *sLinuxSrv =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_LINUX_SERVER);
    const HelixPlatformStrategy *sWindows =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_WINDOWS);
    const HelixPlatformStrategy *sEmbedded =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_EMBEDDED_HANDHELD);
    assert(sAppleMob->defaultPowerMode == HELIX_POWER_MODE_ECO &&
           sAppleMob->useAppleQos && !sAppleMob->pinPerfClusterInPerfMode &&
           sAppleMob->chasingHeteroEClusterPct == 25);
    assert(sAndroid->defaultPowerMode == HELIX_POWER_MODE_ECO &&
           !sAndroid->useAppleQos && sAndroid->pinPerfClusterInPerfMode &&
           sAndroid->chasingHeteroEClusterPct == 25);
    assert(sAppleDesk->defaultPowerMode == HELIX_POWER_MODE_PERFORMANCE &&
           sAppleDesk->useAppleQos && !sAppleDesk->pinPerfClusterInPerfMode &&
           sAppleDesk->chasingHeteroEClusterPct == 50);
    assert(sLinuxSrv->defaultPowerMode == HELIX_POWER_MODE_PERFORMANCE &&
           !sLinuxSrv->useAppleQos && sLinuxSrv->pinPerfClusterInPerfMode);
    assert(sWindows->defaultPowerMode == HELIX_POWER_MODE_PERFORMANCE &&
           !sWindows->useAppleQos);
    assert(sEmbedded->defaultPowerMode == HELIX_POWER_MODE_ECO &&
           sEmbedded->ecoMaxNormalThreads == 1 &&
           sEmbedded->workerSpinParkPerfNs == 0ULL &&
           sEmbedded->stwJoinSpinPerfNs == 0ULL);

    // 2. Render/Audio P-core reservation & chasing budgets across compute
    //    spectrum (1c Playdate -> mobile -> desktop -> 64c server):
    int norm = 0, chase = 0;
    //    - 1c Playdate / MCU -> (1, 1)
    HelixPlatform_ComputeThreadBudget(sEmbedded, 1, 1, true, 0, 0, &norm,
                                      &chase);
    assert(norm == 1 && chase == 1);
    assert(HelixHeap_ComputeNormalThreadsForTopology(1, 1, false) == 1);
    assert(HelixHeap_ComputeNormalThreadsForTopology(1, 1, true) == 1);
    //    - 2P+4E iPhone/iPad -> reserves 1 P-core for 120Hz ProMotion render
    HelixPlatform_ComputeThreadBudget(sAppleMob, 6, 2, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 1 && chase == 3); // 2P + 25% of 4E = 3
    HelixPlatform_ComputeThreadBudget(sAppleMob, 6, 2, true, 0, 0, &norm,
                                      &chase);
    assert(norm == 1 && chase == 2);
    //    - Android 1 Prime + 3 Big + 4 Little (8c, 4 perf) -> 3 Perf / 2 Eco
    HelixPlatform_ComputeThreadBudget(sAndroid, 8, 4, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 3 && chase == 5); // 4 Big + 25% of 4 Little = 5
    HelixPlatform_ComputeThreadBudget(sAndroid, 8, 4, true, 0, 0, &norm,
                                      &chase);
    assert(norm == 2 && chase == 4);
    //    - 4P+6E Apple M1-M4 desktop -> 4 Perf (full P-cores for CLI/server),
    //      dynamically reserves 1 P-core (-> 3) during active game/UI frame
    //      loops; 2 Eco
    HelixPlatform_ComputeThreadBudget(sAppleDesk, 10, 4, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 4 && chase == 7); // 4P + 50% of 6E = 7
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, true, false,
                                                       false) == 3);
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, false, false,
                                                       false) == 4);
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, true, true,
                                                       false) == 4);
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, true, false,
                                                       true) == 4);
    assert(HelixFramePacing_ApplyRenderCoreReservation(1, 1, true, false,
                                                       false) == 1);
    assert(HelixHeap_ComputeNormalThreadsForTopology(10, 4, true) == 2);
    //    - 8P+16E Intel Hybrid desktop -> 6 normal (24/4 <= 8 P-cores), 2 Eco
    HelixPlatform_ComputeThreadBudget(sLinuxSrv, 24, 8, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 6 && chase == 16); // min(8 + 50%*16 = 16, 75%*24 = 18)
    assert(HelixHeap_ComputeNormalThreadsForTopology(24, 8, false) == 6);
    assert(HelixHeap_ComputeNormalThreadsForTopology(24, 8, true) == 2);
    //    - Homogeneous 16c / 64c servers unchanged
    HelixPlatform_ComputeThreadBudget(sLinuxSrv, 16, 16, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 4 && chase == 12);
    HelixPlatform_ComputeThreadBudget(sLinuxSrv, 64, 64, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 16 && chase == 48);

    // 3. Per-platform spin-park, decay warm floor, and tail-shrink targets
    assert(HelixPlatform_WorkerSpinParkNs(sAppleDesk, false, false, 0, 3, 7) ==
           50000ULL);
    assert(HelixPlatform_WorkerSpinParkNs(sAppleMob, false, false, 0, 2, 4) ==
           25000ULL);
    assert(HelixPlatform_WorkerSpinParkNs(sAppleMob, true, true, 0, 2, 4) ==
           25000ULL);
    assert(HelixPlatform_WorkerSpinParkNs(sEmbedded, false, false, 0, 1, 1) ==
           0ULL);
    assert(HelixPlatform_StwJoinSpinNs(sAppleMob, true, false) == 10000ULL);
    assert(HelixPlatform_StwJoinSpinNs(sAppleMob, true, true) == 30000ULL);
    assert(HelixPlatform_StwJoinSpinNs(sEmbedded, false, false) == 0ULL);
    // Performance elastic decay cap preserves committed/2 ceiling when
    // committed > minKeep; Eco maintains compact 1.25x+4 floor.
    assert(HelixPlatform_ComputeDecayWarmFloor(sLinuxSrv, false, false, false,
                                               200U, 16U, 80U) == 100U);
    assert(HelixPlatform_ComputeDecayWarmFloor(sLinuxSrv, false, false, true,
                                               200U, 200U, 80U) == 200U);
    assert(HelixPlatform_ComputeDecayWarmFloor(sAndroid, true, false, false,
                                               200U, 16U, 40U) == 54U);
    assert(HelixPlatform_ComputeTailShrinkTarget(sAndroid, true, 40U, 16U, 0U,
                                                 200U, 500U, 150U) == 64U);
    assert(HelixPlatform_ComputeTailShrinkTarget(sLinuxSrv, false, 40U, 16U, 0U,
                                                 200U, 500U, 150U) == 88U);

    // 4. Frame-loop nursery soft cap & promotion-age cap across 16M..12G
    assert(HelixFramePacing_ComputeMaxYoungRegions(
               (size_t)16U << 20, 128U, (size_t)128U << 10, 17U) == 32U);
    assert(HelixFramePacing_ComputeMaxYoungRegions(
               (size_t)64U << 20, 256U, (size_t)256U << 10, 18U) == 85U);
    assert(HelixFramePacing_ComputeMaxYoungRegions(
               (size_t)1U << 30, 2048U, (size_t)512U << 10, 19U) == 96U);
    assert(HelixFramePacing_CapPromotionAge(8U, true) == 2U);
    assert(HelixFramePacing_CapPromotionAge(1U, true) == 1U);
    assert(HelixFramePacing_CapPromotionAge(8U, false) == 8U);

    // 5. Pure VSync-slack `HelixFramePacing_PlanHintAction` state machine:
    {
        // 5a. Negative / zero budget -> strict no-op
        HelixFrameHintInput negIn = {.rawBudgetUs = (uint64_t)(int64_t)-500LL,
                                     .committed = 128U,
                                     .youngR = 32U,
                                     .frameMaxYoungR = 32U};
        HelixFrameHintPlan negP = HelixFramePacing_PlanHintAction(&negIn);
        assert(!negP.shouldAssist && !negP.shouldRunSyncYoung &&
               !negP.shouldRequestAsyncYoung && !negP.shouldRequestAsyncOld);

        // 5b. Active concurrent GC -> bounded assist slice (clamped <= 2500 us)
        HelixFrameHintInput actIn = {
            .rawBudgetUs = 20000ULL, .youngActive = true, .committed = 128U};
        HelixFrameHintPlan actP = HelixFramePacing_PlanHintAction(&actIn);
        assert(actP.shouldAssist &&
               actP.assistBudgetUs == HELIX_FRAME_HINT_MAX_ASSIST_US &&
               !actP.shouldRunSyncYoung && !actP.shouldRequestAsyncYoung);

        // 5c. Single-core Playdate/MCU: EWMA fits -> sync Young + async Old
        //     when coordinator exists; EWMA exceeds budget & healthy free ->
        //     defers sync Young to avoid dropping current frame.
        HelixFrameHintInput scIn = {
            .rawBudgetUs = 5000ULL,
            .isSingleCore = true,
            .hasBgCoordinator = true,
            .committed = 128U,
            .youngR = 20U,
            .oldAndHumongousR = 80U,
            .freeR = 28U,
            .reserveR = 6U,
            .frameMaxYoungR = 32U,
            .effectiveOldTriggerR = 90U,
            .estimatedYoungGcNs = 2500000ULL,
        };
        HelixFrameHintPlan scP = HelixFramePacing_PlanHintAction(&scIn);
        assert(scP.shouldRunSyncYoung && !scP.shouldRequestAsyncYoung &&
               scP.shouldRequestAsyncOld);

        scIn.estimatedYoungGcNs = 9000000ULL;
        HelixFrameHintPlan scDefer = HelixFramePacing_PlanHintAction(&scIn);
        assert(!scDefer.shouldRunSyncYoung && scDefer.shouldRequestAsyncOld);

        // 5d. Explicit maxYoung cap strictly tightens proactive Young trigger;
        //     recycled-gap headroom suppresses proactive frame-hint GC.
        HelixFrameHintInput expIn = {
            .rawBudgetUs = 4000ULL,
            .hasBgCoordinator = true,
            .committed = 256U,
            .youngR = 10U,
            .freeR = 120U,
            .reserveR = 8U,
            .frameMaxYoungR = 85U,
            .explicitMaxYoungR = 16U, // 45% = 7 <= 10 -> triggers
            .effectiveOldTriggerR = 180U,
        };
        HelixFrameHintPlan expP = HelixFramePacing_PlanHintAction(&expIn);
        assert(expP.shouldRequestAsyncYoung && !expP.shouldRequestAsyncOld);
        expIn.hasUsableRecycledGaps = true;
        HelixFrameHintPlan gapP = HelixFramePacing_PlanHintAction(&expIn);
        assert(!gapP.shouldRequestAsyncYoung && !gapP.shouldRequestAsyncOld);
    }

    // 6. Pure Eco interactive boost + frame-loop activity check on static
    //    scratch storage (never mutating live `helixHeap.powerMode` which is
    //    immutable after `HelixHeap_Init` and read concurrently by workers;
    //    NoteActivity / NoteEcoActivity touch only these initialized fields).
    {
        static HelixHeap scratch;
        memset(&scratch, 0, sizeof(scratch));
        scratch.platform = sAppleMob;
        scratch.powerMode = (uint8_t)HELIX_POWER_MODE_ECO;
        atomic_init(&scratch.ecoInteractiveUntilNs, 0ULL);
        atomic_init(&scratch.frameLoopActiveUntilNs, 0ULL);
        uint64_t tNow = Time_current_nanos();
        assert(!HelixFramePacing_IsActiveNow(&scratch));
        HelixFramePacing_NoteActivity(&scratch, tNow);
        HelixHeap_NoteEcoActivity(&scratch, tNow, 0ULL, true);
        assert(HelixFramePacing_IsActive(&scratch, tNow));
        assert(HelixFramePacing_IsActiveNow(&scratch));
        assert(HelixHeap_IsEcoInteractiveBoostActive(&scratch, tNow));
        assert(!HelixHeap_IsEcoInteractiveBoostActive(
            &scratch, tNow + sAppleMob->ecoInteractiveHysteresisNs + 1ULL));
        assert(!HelixFramePacing_IsActive(
            &scratch, tNow + HELIX_FRAME_LOOP_HYSTERESIS_NS + 1ULL));

        // Tiny-heap (`committed = 10`) nursery cap leaves >= 50% evacuation
        // headroom (`<= 5` regions, not `8`).
        assert(HelixFramePacing_ComputeMaxYoungRegions(
                   (size_t)10U << 18, 10U, (size_t)1U << 18, 18U) == 5U);

        // Eco + active game-loop interactive boost (NOT genuine stall chasing)
        // must still reserve 1 P-core for the render/audio thread on 4P+6E.
        assert(HelixFramePacing_ApplyRenderCoreReservation(4, 4, true, false,
                                                           false) == 3);
        assert(HelixFramePacing_ApplyRenderCoreReservation(4, 4, true, true,
                                                           false) == 4);
    }

    // 7. `scalanative_GC_frame_hint` handles 0, negative (as uint64_t), and
    //    huge budgets cleanly without overflow, activates frame-loop window,
    //    and proactively triggers Young GC during VSync slack.
    //    Start from a quiescent post-GC heap so proactive frame-hint
    //    triggering is 100% deterministic across host/ASan/TSan/Linux runs.
    scalanative_GC_collect();
    for (int w = 0;
         w < 2000 &&
         (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
          atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));
         w++) {
        scalanative_GC_yield();
        struct timespec ts = {0, 1000000};
        nanosleep(&ts, NULL);
    }
    assert(!atomic_load_explicit(&heap->youngGcActive, memory_order_acquire));
    assert(!atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));

    uint64_t hintsBefore =
        atomic_load_explicit(&heap->frameHintCount, memory_order_relaxed);
    atomic_store_explicit(&heap->frameLoopActiveUntilNs, 0ULL,
                          memory_order_relaxed);
    assert(!HelixFramePacing_IsActiveNow(heap));

    scalanative_GC_frame_hint(0ULL);
    scalanative_GC_frame_hint((uint64_t)(int64_t)-5000LL);
    scalanative_GC_frame_hint(UINT64_MAX);
    uint64_t nowNs = Time_current_nanos();
    assert(HelixFramePacing_IsActive(heap, nowNs));
    assert(HelixFramePacing_IsActiveNow(heap));
    assert(atomic_load_explicit(&heap->frameHintCount, memory_order_relaxed) ==
           hintsBefore + 3ULL);

    // Allocate enough ephemeral Young regions to cross the proactive 45%
    // frame-boundary threshold strictly WITHOUT tripping normal Young trigger,
    // then verify `scalanative_GC_frame_hint(1000000ULL)` (clamped huge budget)
    // triggers Young GC proactively.
    uint32_t commNow = HelixHeap_CommittedRegions(heap);
    uint32_t frameMaxY = HelixFramePacing_ComputeMaxYoungRegions(
        heap->heapMaxBytes, commNow, heap->regionSize, heap->regionShift);
    uint32_t targetProactiveR = (frameMaxY * 45U) / 100U;
    if (targetProactiveR < 6U) {
        targetProactiveR = 6U;
    }
    size_t chunkSz = 32768U;
    uint32_t maxIters =
        (uint32_t)(((size_t)(targetProactiveR + 4U) * heap->regionSize) /
                   chunkSz) +
        16U;
    uint64_t yBefore =
        atomic_load_explicit(&heap->youngGcCount, memory_order_acquire);
    for (uint32_t i = 0U; i < maxIters; i++) {
        uint32_t yNow =
            atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
        if (yNow >= targetProactiveR + 1U) {
            break;
        }
        (void)scalanative_GC_alloc_array(byteArrayRtti, chunkSz, 1U);
    }
    // Non-vacuity check: normal Young GC must NOT have fired during allocation;
    // the upcoming `scalanative_GC_frame_hint` call itself must be the trigger.
    assert(atomic_load_explicit(&heap->youngGcCount, memory_order_acquire) ==
           yBefore);
    scalanative_GC_frame_hint(1000000ULL);
    // Poll safepoint (`scalanative_GC_yield`) while waiting so the background
    // coordinator can execute Init-Young / Finish-Young STW cleanly.
    for (int w = 0;
         w < 1000 && atomic_load_explicit(&heap->youngGcCount,
                                          memory_order_acquire) == yBefore;
         w++) {
        scalanative_GC_yield();
        struct timespec ts = {0, 1000000};
        nanosleep(&ts, NULL);
    }
    assert(atomic_load_explicit(&heap->youngGcCount, memory_order_acquire) >
           yBefore);
    // Wait for the triggered Young GC to finish cleanly before testing the
    // idle bounded-assist fast path and returning.
    for (int w = 0; w < 1000 && atomic_load_explicit(&heap->youngGcActive,
                                                     memory_order_acquire);
         w++) {
        scalanative_GC_yield();
        struct timespec ts = {0, 1000000};
        nanosleep(&ts, NULL);
    }
    assert(!atomic_load_explicit(&heap->youngGcActive, memory_order_acquire));

    // Bounded assist API is safe and zero-overhead when no GC is active.
    assert(HelixAssist_HelpWithinBudget(heap, 0ULL) == 0U);
    assert(HelixAssist_HelpWithinBudget(heap, 1000ULL) == 0U);

    // Calling `scalanative_GC_frame_hint` from an `Unmanaged` mutator thread
    // (e.g. `@blocking` native Metal/SDL callback) must preserve `Unmanaged`
    // state without flipping it back to `Managed`.
    if (currentMutatorThread != NULL) {
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        scalanative_GC_frame_hint(8000ULL);
        assert(atomic_load_explicit(&currentMutatorThread->state,
                                    memory_order_acquire) ==
               GC_MutatorThreadState_Unmanaged);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    }

    // Restore frame-loop window cleanly so subsequent runs start neutral.
    atomic_store_explicit(&heap->frameLoopActiveUntilNs, 0ULL,
                          memory_order_relaxed);
    printf("[Test 62] PASSED (6 platform strategies, P-core reservation across "
           "1c..64c, frame-loop planner, Eco boost & VSync-slack frameHint "
           "verified)\n");
}

static void *test63PinnedAnchorRoot = NULL;
static void *test63TailFillerRoot = NULL;
static void *test63FreshHolderRoot = NULL;
static void *test63PinnedObjs[16];
static uint32_t test63PinnedCount = 0U;

static void test63RecordPin(void *obj) {
    scalanative_GC_helix_pin(obj);
    if (test63PinnedCount < 16U) {
        test63PinnedObjs[test63PinnedCount++] = obj;
    }
}

static void test63UnpinObject(HelixHeap *heap, void *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return;
    }
    uintptr_t addr = (uintptr_t)obj;
    size_t g = HelixHeap_GranuleIndex(heap, addr);
    if (HelixBitmap_Test(&heap->pinBitmap, g)) {
        HelixBitmap_ClearBitAtomic(&heap->pinBitmap, g);
        uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
        atomic_fetch_sub_explicit(&heap->regions[rIdx].permanentPinCount, 1U,
                                  memory_order_acq_rel);
    }
}

static NOINLINE uint32_t test63BuildPinnedYoungWithCorpse(
    HelixHeap *heap, uintptr_t mask, uintptr_t *outMaskedCorpseAddr,
    uint32_t *outVictimRIdx) {
    assert(currentMutatorThread != NULL);
    // Start cleanly in a fresh Young region R2 for the dead victim target.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *victim = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(victim != NULL);
    victim->magic = 0x63DEAD01ULL;
    victim->id = 6301U;
    uint32_t victimRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)victim);

    // Move to a strictly separate fresh Young region R1 for anchor + corpse +
    // pinned tail filler (so R1's reclaimable gap is < minGap and Full STW
    // retains R1 as a non-zero-swept pinned Young region with r->tams > base).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *anchor = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(anchor != NULL);
    anchor->magic = 0x63A1C001ULL;
    anchor->id = 6302U;
    uint32_t anchorRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)anchor);
    assert(anchorRIdx != victimRIdx);

    // Allocate dead `corpse` in the SAME 512B card as `anchor` and point it
    // at `victim` in R2.
    TestNode *corpse = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(corpse != NULL);
    corpse->magic = 0x63C0495EULL;
    corpse->id = 6303U;
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)corpse) == anchorRIdx);
    assert(HelixHeap_CardIndex(heap, (uintptr_t)corpse) ==
           HelixHeap_CardIndex(heap, (uintptr_t)anchor));
    helixRawStoreField((void *)&corpse->next, victim);

    // Permanently pin `anchor` and fill almost all of R1 with pinned filler
    // arrays so Full STW's pin-aware sweep sees `reclaimableBytes < minGap`
    // and keeps R1 as YOUNG (`r->tams > base`, dead `corpse` un-zeroed with
    // `liveBitmap == 0`).
    scalanative_GC_helix_pin(anchor);
    test63PinnedAnchorRoot = anchor;

    HelixRegion *r1 = &heap->regions[anchorRIdx];
    uintptr_t r1End =
        HelixRegion_End(heap->heapBase, heap->regionShift, anchorRIdx);
    uintptr_t curTop = atomic_load_explicit(&r1->top, memory_order_acquire);
    size_t rem = (r1End > curTop) ? (size_t)(r1End - curTop) : 0U;
    if (rem > 2048U) {
        size_t half = (heap->regionSize >> 2);
        void *f1 = scalanative_GC_alloc_array(byteArrayRtti, half, 1U);
        if (f1 != NULL &&
            HelixHeap_RegionIndex(heap, (uintptr_t)f1) == anchorRIdx) {
            test63RecordPin(f1);
            test63TailFillerRoot = f1;
        }
        for (int k = 0; k < 12; k++) {
            curTop = atomic_load_explicit(&r1->top, memory_order_acquire);
            if (curTop + 3072U >= r1End) {
                break;
            }
            size_t chunk = (size_t)(r1End - curTop) - 1024U;
            if (chunk > 32768U) {
                chunk = 32768U;
            }
            if (chunk < 64U) {
                break;
            }
            void *fk = scalanative_GC_alloc_array(byteArrayRtti, chunk, 1U);
            if (fk == NULL ||
                HelixHeap_RegionIndex(heap, (uintptr_t)fk) != anchorRIdx) {
                break;
            }
            test63RecordPin(fk);
            test63FreshHolderRoot = fk;
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    *outMaskedCorpseAddr = ((uintptr_t)corpse) ^ mask;
    *outVictimRIdx = victimRIdx;
    return anchorRIdx;
}

static void test63CountingVisitor(HelixHeap *heap, void *slot, bool isWide,
                                  Object *owner, void *ctx) {
    (void)heap;
    (void)slot;
    (void)isWide;
    (void)owner;
    size_t *hits = (size_t *)ctx;
    (*hits)++;
}

static NOINLINE void test63AllocChildAndStore(TestNode *anchor, uint64_t magic,
                                              uint32_t id) {
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *child = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(child != NULL);
    child->magic = magic;
    child->id = id;
    helixStoreRef(&anchor->next, child);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void
test_wave31_pinned_young_tenure_tams_and_phase4_young_limit(void) {
    printf("[Test 63] Wave 3.1 pinned-Young in-place tenure TAMS preservation, "
           "ANCHORS_ONLY pre-TAMS filter & decoupled Phase-4 Young limit...\n");
    HelixHeap *heap = &helixHeap;

    scalanative_GC_add_roots(&test63PinnedAnchorRoot,
                             &test63PinnedAnchorRoot + 1);
    scalanative_GC_add_roots(&test63TailFillerRoot, &test63TailFillerRoot + 1);
    scalanative_GC_add_roots(&test63FreshHolderRoot,
                             &test63FreshHolderRoot + 1);

    bool savedVerify =
        atomic_load_explicit(&heap->verifyEnabled, memory_order_relaxed);
    bool savedCheckmark =
        atomic_load_explicit(&heap->checkmarkEnabled, memory_order_relaxed);
    HelixVerify_SetEnabled(heap, true);
    test63PinnedCount = 0U;

    // 1. Quiesce prior test garbage, then build pinned Young region R1
    //    containing live `anchor` + dead `corpse` (in the same 512B card)
    //    pointing into dead `victim` in Young region R2. XOR-mask `corpseAddr`
    //    so conservative stack scan never pins it!
    HelixCollector_CollectFullSTW(heap, true, true);
    const uintptr_t ptrMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uintptr_t maskedCorpseAddr = 0U;
    uint32_t victimRIdx = UINT32_MAX;
    uint32_t r1Idx = test63BuildPinnedYoungWithCorpse(
        heap, ptrMask, &maskedCorpseAddr, &victimRIdx);
    test61ScrubStack();

    // 2. Run Full STW: frees R2 (`victim`), keeps R1 pinned with `r1->tams >
    //    base` and `oldLiveBitmapValid == true` while `corpse` has
    //    `liveBitmap == 0` (dead pre-TAMS corpse).
    uint64_t verifyBefore =
        atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed);
    HelixCollector_CollectFullSTW(heap, true, true);
    assert(atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed) >
           verifyBefore);
    assert(
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire));

    uintptr_t corpseAddr = maskedCorpseAddr ^ ptrMask;
    HelixRegionState victimSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[victimRIdx].state, memory_order_acquire);
    // R2 (`victim`) was reclaimed by Full STW (left FREE or immediately
    // recycled as a compacted OLD destination by LAFF).
    assert(victimSt != HELIX_REGION_YOUNG &&
           victimSt != HELIX_REGION_YOUNG_SURVIVOR);
    HelixRegion *r1 = &heap->regions[r1Idx];
    uintptr_t r1Base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, r1Idx);
    uintptr_t savedTams = atomic_load_explicit(&r1->tams, memory_order_acquire);
    HelixRegionState r1StAfterFull = (HelixRegionState)atomic_load_explicit(
        &r1->state, memory_order_acquire);
    assert(r1StAfterFull == HELIX_REGION_YOUNG ||
           r1StAfterFull == HELIX_REGION_YOUNG_SURVIVOR);
    assert(savedTams > r1Base);
    assert(corpseAddr < savedTams);
    assert(!HelixBitmap_Test(&heap->liveBitmap,
                             HelixHeap_GranuleIndex(heap, corpseAddr)));

    // 3. Allocate a fresh Young object `child1` in a separate unpinned region
    //    via NOINLINE helper and link `anchor->next = child1`, dirtying the
    //    SAME 512B card as dead `corpse` (zero stack pins on `child1`).
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *anchor = (TestNode *)test63PinnedAnchorRoot;
    test63AllocChildAndStore(anchor, 0x63C411D1ULL, 6311U);
    test61ScrubStack();

    // 4. Young GC #1: in-place tenures permanently-pinned R1 from YOUNG -> OLD!
    //    MUST preserve `r1->tams >= savedTams > r1Base` (never clobbering to
    //    `r1Base`), evacuate `child1` via R1's dirty card, and pass
    //    `GC_HELIX_VERIFY=1` cleanly.
    verifyBefore =
        atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed);
    HelixCollector_CollectYoung(heap, true);
    assert(atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed) >
           verifyBefore);
    assert(atomic_load_explicit(&r1->state, memory_order_acquire) ==
           HELIX_REGION_OLD);
    assert(atomic_load_explicit(&r1->tams, memory_order_acquire) >= savedTams);
    TestNode *survChild1 = (TestNode *)helixRawLoadField((void *)&anchor->next);
    assert(survChild1 != NULL && survChild1->magic == 0x63C411D1ULL &&
           survChild1->id == 6311U);

    // 5. Young GC #2: dirty R1's card again while R1 is now OLD with
    //    `oldLiveBitmapValid == true`; scanning the card containing BOTH live
    //    `anchor` and dead `corpse` MUST skip dead `corpse` (zero dangling
    //    ref into freed/reused R2) and survive `child2` cleanly.
    test63AllocChildAndStore(anchor, 0x63C411D2ULL, 6312U);
    test61ScrubStack();
    verifyBefore =
        atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed);
    HelixCollector_CollectYoung(heap, true);
    assert(atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed) >
           verifyBefore);
    TestNode *survChild2 = (TestNode *)helixRawLoadField((void *)&anchor->next);
    assert(survChild2 != NULL && survChild2->magic == 0x63C411D2ULL &&
           survChild2->id == 6312U);

    // 6. Direct unit check of `helix_scanYoungRangePreciseSlots` pre-TAMS live
    //    filter on an ANCHORS_ONLY Young region (`liveBitmap == 0` corpse below
    //    `r->tams` MUST be skipped while post-TAMS live objects are visited).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *aoPre = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    TestNode *aoPost = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(aoPre != NULL && aoPost != NULL);
    uint32_t aoRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)aoPre);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)aoPost) == aoRIdx);
    helixRawStoreField((void *)&aoPre->next, anchor);
    helixRawStoreField((void *)&aoPost->next, anchor);
    HelixRegion *aoR = &heap->regions[aoRIdx];
    uintptr_t aoBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, aoRIdx);
    uintptr_t prevAoTams =
        atomic_load_explicit(&aoR->tams, memory_order_acquire);
    assert(prevAoTams == aoBase);
    // Simulate Mark-Start TAMS between `aoPre` (unmarked dead) and `aoPost`
    // (allocated black after Mark-Start): clear `liveBitmap` on `aoPre` just
    // as Init-Old-Mark does before raising `r->tams`, then prove BOTH branches
    // (`liveBitmap == 0` skips dead `aoPre` -> 2 slots; `liveBitmap == 1`
    // visits live pre-TAMS `aoPre` + post-TAMS `aoPost` -> 4 slots).
    size_t aoPreGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)aoPre);
    HelixBitmap_ClearBitAtomic(&heap->liveBitmap, aoPreGranule);
    atomic_store_explicit(&aoR->tams, (uintptr_t)aoPost, memory_order_release);
    assert(!HelixBitmap_Test(&heap->liveBitmap, aoPreGranule));
    size_t visitedSlots = 0U;
    helix_scanYoungRangePreciseSlots(
        heap, aoRIdx, (uintptr_t)aoPre, (uintptr_t)aoPost + nodeSz, 0U, false,
        HELIX_VISIT_ALL_REFS_FOR_UPDATE, test63CountingVisitor, &visitedSlots);
    // TestNode has 2 ref fields (`next`, `aux`), so visiting ONLY `aoPost`
    // (skipping dead pre-TAMS `aoPre`) yields exactly 2 slots (never 4).
    assert(visitedSlots == 2U);
    HelixBitmap_SetAtomic(&heap->liveBitmap, aoPreGranule);
    visitedSlots = 0U;
    helix_scanYoungRangePreciseSlots(
        heap, aoRIdx, (uintptr_t)aoPre, (uintptr_t)aoPost + nodeSz, 0U, false,
        HELIX_VISIT_ALL_REFS_FOR_UPDATE, test63CountingVisitor, &visitedSlots);
    assert(visitedSlots == 4U);
    HelixBitmap_ClearBitAtomic(&heap->liveBitmap, aoPreGranule);
    atomic_store_explicit(&aoR->tams, prevAoTams, memory_order_release);

    // 7. Verify `oldPhase4YoungLimitOff` decouples Phase 4.3 Young scan limits
    //    from `r->tams`: run an Old GC with Checkmark + Verify enabled and
    //    assert `oldPhase4YoungLimitOff != NULL` and all post-Old-GC Young
    //    allocations start with `r->tams == base` and `oldPhase4YoungLimitOff
    //    == 0`.
    HelixVerify_SetCheckmark(heap, true);
    HelixCollector_CollectOld(heap, true);
    assert(heap->oldPhase4YoungLimitOff != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *postOldNode =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(postOldNode != NULL);
    uint32_t postRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)postOldNode);
    uintptr_t postBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, postRIdx);
    assert(atomic_load_explicit(&heap->regions[postRIdx].tams,
                                memory_order_acquire) == postBase);
    assert(atomic_load_explicit(&heap->oldPhase4YoungLimitOff[postRIdx],
                                memory_order_acquire) == 0U);

    // Cleanup pinned test objects and restore verify/checkmark flags.
    test63UnpinObject(heap, test63PinnedAnchorRoot);
    for (uint32_t pi = 0U; pi < test63PinnedCount; pi++) {
        test63UnpinObject(heap, test63PinnedObjs[pi]);
        test63PinnedObjs[pi] = NULL;
    }
    test63PinnedCount = 0U;
    test63PinnedAnchorRoot = NULL;
    test63TailFillerRoot = NULL;
    test63FreshHolderRoot = NULL;
    HelixVerify_SetEnabled(heap, savedVerify);
    HelixVerify_SetCheckmark(heap, savedCheckmark);

    printf("[Test 63] PASSED (pinned-Young tenure TAMS preservation, "
           "ANCHORS_ONLY pre-TAMS live filter & decoupled Phase-4 Young limit "
           "verified under GC_HELIX_VERIFY=1 + GC_HELIX_CHECKMARK=1)\n");
}

// =============================================================================
// Test 64: Wave 3.1 Step-1 Non-Resurrection of Dead Corpses During Co-Running
//          Old Phase 1 Mark + Finish-Young STW `youngEvacArraySliceQueue` Drain
// =============================================================================
static NOINLINE void setupTest64Objects(
    _Atomic(uintptr_t) *deadOldRoot, _Atomic(uintptr_t) *liveOldRoot,
    _Atomic(uintptr_t) *evacHolderRoot, _Atomic(uintptr_t) *pinAnchorRoot,
    uintptr_t *outDeadOldXor, uintptr_t *outLiveOldXor, uintptr_t *outEvacXor,
    uint32_t *outPinR, uintptr_t *outPinAnchorXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestNode *deadOldChild = (TestNode *)helixLoadRef(deadOldRoot);
    TestNode *liveOldChild = (TestNode *)helixLoadRef(liveOldRoot);
    TestNode *evacHolderOld = (TestNode *)helixLoadRef(evacHolderRoot);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Allocate a permanently-pinned anchor AND an unreachable dead corpse in
    // the SAME Young region `pinR`, with `deadCorpse->next = deadOldChild`.
    TestNode *pinAnchor = allocNode(640101ULL);
    TestNode *deadCorpse = allocNode(640102ULL);
    helixStoreRef((HelixAtomicRef_t *)&deadCorpse->next, deadOldChild);
    scalanative_GC_helix_pin(pinAnchor);
    helixStoreRef(pinAnchorRoot, pinAnchor);
    uint32_t pinR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinAnchor);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadCorpse) == pinR);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Allocate a movable Young CSet parent in a separate unpinned region
    // `evacR`, held by `evacHolderOld`, pointing to `liveOldChild`.
    TestNode *evacParent = allocNode(640103ULL);
    helixStoreRef((HelixAtomicRef_t *)&evacParent->next, liveOldChild);
    helixStoreRef((HelixAtomicRef_t *)&evacHolderOld->next, evacParent);
    uint32_t evacR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)evacParent);
    assert(evacR != pinR);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    *outDeadOldXor = (uintptr_t)deadOldChild ^ mask;
    *outLiveOldXor = (uintptr_t)liveOldChild ^ mask;
    *outEvacXor = (uintptr_t)evacParent ^ mask;
    *outPinR = pinR;
    *outPinAnchorXor = (uintptr_t)pinAnchor ^ mask;
}

static NOINLINE void
setupTest64LargeArraySlice(_Atomic(uintptr_t) *arrHolderRoot,
                           uintptr_t *outOrigChildXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 1536U, sizeof(HelixRef_t));
    assert(arr != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *tailChild = allocNode(640201ULL);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    helixStoreRef(&slots[1500U], tailChild);
    TestNode *holderOld = (TestNode *)helixLoadRef(arrHolderRoot);
    helixStoreRef((HelixAtomicRef_t *)&holderOld->next, (Object *)arr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    *outOrigChildXor = (uintptr_t)tailChild ^ mask;
}

NOINLINE void
test_wave31_step1_no_corpse_resurrection_and_array_slice_drain(void) {
    printf("[Test 64] Wave 3.1 Step-1 non-resurrection of dead corpses during "
           "co-running OldMark & Finish-Young array-slice queue drain...\n");
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    static _Atomic(uintptr_t) t64DeadOldRoot = 0;
    static _Atomic(uintptr_t) t64LiveOldRoot = 0;
    static _Atomic(uintptr_t) t64EvacHolderRoot = 0;
    static _Atomic(uintptr_t) t64PinAnchorRoot = 0;
    static _Atomic(uintptr_t) t64ArrHolderRoot = 0;
    static bool t64Registered = false;
    if (!t64Registered) {
        HelixHeap_AddCustomRoots(&helixHeap, &t64DeadOldRoot,
                                 &t64DeadOldRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64LiveOldRoot,
                                 &t64LiveOldRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64EvacHolderRoot,
                                 &t64EvacHolderRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64PinAnchorRoot,
                                 &t64PinAnchorRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64ArrHolderRoot,
                                 &t64ArrHolderRoot + 1);
        t64Registered = true;
    }

    // Part 1: Promote `deadOldChild`, `liveOldChild`, `evacHolderOld`, and
    // `arrHolderOld` cleanly into HELIX_REGION_OLD via Full STW.
    {
        helixStoreRef(&t64DeadOldRoot, allocNode(640001ULL));
        helixStoreRef(&t64LiveOldRoot, allocNode(640002ULL));
        helixStoreRef(&t64EvacHolderRoot, allocNode(640003ULL));
        helixStoreRef(&t64ArrHolderRoot, allocNode(640004ULL));
    }
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

    uintptr_t deadOldXor = 0U, liveOldXor = 0U, evacXor = 0U, pinAnchorXor = 0U;
    uint32_t pinR = 0U;
    setupTest64Objects(&t64DeadOldRoot, &t64LiveOldRoot, &t64EvacHolderRoot,
                       &t64PinAnchorRoot, &deadOldXor, &liveOldXor, &evacXor,
                       &pinR, &pinAnchorXor);

    // Simulate active Old Phase 1 Mark window (`oldLiveBitmapValid = false`,
    // `tams = top`, clean `liveBitmap`) and drop direct roots to both Old
    // children so ONLY Step 1 (dead corpse in pinned `pinR`) sees
    // `deadOldChild` and ONLY Step 2 (evacuated copy of `evacParent`) sees
    // `liveOldChild`.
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

    atomic_store_explicit(&t64DeadOldRoot, 0U, memory_order_release);
    atomic_store_explicit(&t64LiveOldRoot, 0U, memory_order_release);
    scrubStackFrame();

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranCoY = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(ranCoY);

    uintptr_t deadOldAddr = deadOldXor ^ mask;
    uintptr_t liveOldAddr = liveOldXor ^ mask;
    uintptr_t origEvacAddr = evacXor ^ mask;
    uintptr_t pinAnchorAddr = pinAnchorXor ^ mask;

    // `evacParent` genuinely evacuated; Step 2 (`fromEvacuatedCopy == true`)
    // marked `liveOldChild`, while Step 1 (`fromEvacuatedCopy == false`) MUST
    // NOT resurrect `deadOldChild` from the dead corpse in pinned `pinR`.
    TestNode *holderOld = (TestNode *)helixLoadRef(&t64EvacHolderRoot);
    TestNode *movedEvac =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holderOld->next);
    assert(movedEvac != NULL && (uintptr_t)movedEvac != origEvacAddr);
    verifyNode(movedEvac, 640103ULL);
    assert(HelixBitmap_Test(&helixHeap.liveBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, liveOldAddr)));
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap,
                             HelixHeap_GranuleIndex(&helixHeap, deadOldAddr)));

    // Restore simulated Old Mark state & undo temporary permanent pin.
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
    HelixBitmap_ClearBitAtomic(
        &helixHeap.pinBitmap,
        HelixHeap_GranuleIndex(&helixHeap, pinAnchorAddr));
    atomic_fetch_sub_explicit(&helixHeap.regions[pinR].permanentPinCount, 1U,
                              memory_order_acq_rel);
    atomic_store_explicit((HelixAtomicRef_t *)&holderOld->next, 0U,
                          memory_order_release);
    atomic_store_explicit(&t64PinAnchorRoot, 0U, memory_order_release);
    quiesceBgGcEnd();

    // Part 2: Large Young Object[] (> 1024 elems) evacuated during Young GC
    // with `GC_HELIX_VERIFY=1` must fully drain `youngEvacArraySliceQueue`
    // inside Finish-Young STW and relocate its tail element `[1500]`.
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_relaxed);
    HelixVerify_SetEnabled(&helixHeap, true);
    uintptr_t origChildXor = 0U;
    setupTest64LargeArraySlice(&t64ArrHolderRoot, &origChildXor);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixArraySliceQueue_Count(&helixHeap.youngEvacArraySliceQueue) ==
           0U);
    {
        TestNode *arrHolder = (TestNode *)helixLoadRef(&t64ArrHolderRoot);
        ArrayHeader *movedArr =
            (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&arrHolder->next);
        assert(movedArr != NULL && movedArr->length == 1536U);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(movedArr + 1);
        TestNode *movedTail = (TestNode *)helixLoadRef(&slots[1500U]);
        assert(movedTail != NULL &&
               (uintptr_t)movedTail != (origChildXor ^ mask));
        verifyNode(movedTail, 640201ULL);
        atomic_store_explicit((HelixAtomicRef_t *)&arrHolder->next, 0U,
                              memory_order_release);
    }
    HelixVerify_SetEnabled(&helixHeap, savedVerify);

    atomic_store_explicit(&t64EvacHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&t64ArrHolderRoot, 0U, memory_order_release);
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("[Test 64] PASS (Step-1 dead corpse non-resurrection & "
           "Finish-Young youngEvacArraySliceQueue drain OK)\n");
}

// =============================================================================
// [Test 65] Wave 3.1: Near-Ceiling Young To-Space Reserve (growableR > 0),
//           Decay/TryShrinkTail Evacuation Guard, and Medium preZeroed Slot
//           Isolation
// =============================================================================
NOINLINE void
test_wave31_near_cap_young_reserve_decay_guard_and_medium_copy_isolation(void) {
    // 1. Near-ceiling Young CSet budget & To-Space reserve:
    //    Right after Old GC TryShrinkTail leaves `growableR = 3` or `15` below
    //    `maxRegions`, `ComputeYoungCSetBudget` must stay on the conservative
    //    `nearMaxCap` floor (`0.50`) and `ComputeYoungToSpaceReserve` must
    //    still engage `> reserveR` (preventing mutators from exhausting
    //    `freeNow + growableR` and triggering Young Evac Abort + multi-ms
    //    `rescuePinnedCSetRegionsSTW`). On unconstrained dynamic heaps
    //    (`growableR = 10000`), `ComputeYoungToSpaceReserve` must still return
    //    `0` (zero premature growth).
    {
        HelixYoungBudgetInput bin = {0};
        bin.committed = 381U;
        bin.freeNow = 79U;
        bin.growableR = 3U;
        bin.reserveR = 11U;
        bin.youngSurvivalPermille = 120U;
        bin.youngSurvivalPeakPermille = 180U;
        bin.youngGcCount = 20ULL;
        bin.normalWorkers = 4U;
        bin.maxPromotionAge = 8U;
        HelixYoungBudgetOutput bout = {0};
        HelixPolicy_ComputeYoungCSetBudget(&bin, &bout);
        assert(bout.estSurv >= 0.499);
        assert(bout.toSpaceBudgetCap > bin.reserveR &&
               bout.toSpaceBudgetCap <= bin.freeNow + bin.growableR);

        HelixYoungToSpaceReserveInput rin = {0};
        rin.committed = bin.committed;
        rin.freeNow = bin.freeNow;
        rin.growableR = bin.growableR;
        rin.reserveR = bin.reserveR;
        rin.csetCount = 71U;
        rin.estSurv = bout.estSurv;
        rin.toSpaceBudgetCap = bout.toSpaceBudgetCap;
        rin.youngSurvivalPermille = bin.youngSurvivalPermille;
        rin.youngSurvivalPeakPermille = bin.youngSurvivalPeakPermille;
        rin.youngGcCount = bin.youngGcCount;
        rin.normalWorkers = bin.normalWorkers;
        rin.maxPromotionAge = bin.maxPromotionAge;
        uint32_t resNearCap = HelixPolicy_ComputeYoungToSpaceReserve(&rin);
        assert(resNearCap > rin.reserveR && resNearCap <= rin.freeNow &&
               resNearCap <= rin.toSpaceBudgetCap);

        // Unconstrained dynamic heap (`growableR = 10000`) returns 0.
        rin.growableR = 10000U;
        rin.toSpaceBudgetCap = 5000U;
        assert(HelixPolicy_ComputeYoungToSpaceReserve(&rin) == 0U);
    }

    // 2. DecayFreeRegionsMode & TryShrinkTail evacuation guard:
    //    While `youngGcActive` or `oldGroupEvacActive` is true, neither
    //    `HelixHeap_DecayFreeRegionsMode` nor `HelixHeap_TryShrinkTail` may
    //    unlink free regions into `HELIX_REGION_RECLAIMING` or shrink tail.
    {
        quiesceBgGcBegin();
        uint32_t commBefore = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t freeBefore = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                   memory_order_acquire);
        atomic_store_explicit(&helixHeap.youngGcActive, true,
                              memory_order_release);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        uint32_t shrunkY = HelixHeap_TryShrinkTail(&helixHeap);
        assert(shrunkY == 0U);
        assert(HelixHeap_CommittedRegions(&helixHeap) == commBefore);
        assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                    memory_order_acquire) == freeBefore);
        atomic_store_explicit(&helixHeap.youngGcActive, false,
                              memory_order_release);

        atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                              memory_order_release);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        uint32_t shrunkO = HelixHeap_TryShrinkTail(&helixHeap);
        assert(shrunkO == 0U);
        assert(HelixHeap_CommittedRegions(&helixHeap) == commBefore);
        atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                              memory_order_release);
        quiesceBgGcEnd();
    }

    // 3. Medium Super-Region `preZeroed` slot isolation for objects with
    //    references (non-vacuous):
    //    Reset `activeMediumPool` so `HelixHeap_AllocMediumCopy` opens a
    //    brand-new `preZeroed == false` evacuation slot; poison the adjacent
    //    tail inside that super-region; verify mutator
    //    `helix_allocMediumObjectMode` refuses to bump from the `preZeroed ==
    //    false` super-region (opening a distinct `preZeroed == true`
    //    super-region whose payload is strictly zeroed).
    {
        size_t medSz = (helixHeap.regionSize >> 1) + 64U;
        if (HelixHeap_IsMediumSuperEligibleSize(&helixHeap, medSz)) {
            quiesceBgGcBegin();
            HelixMediumPool_Reset(&helixHeap.activeMediumPool);
            void *copyPtr =
                HelixHeap_AllocMediumCopy(&helixHeap, medSz, false, true);
            assert(copyPtr != NULL);
            uint32_t copyHead = HelixHeap_SuperHeadId(
                &helixHeap,
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)copyPtr));
            // Confirm `copyHead` was installed in `activeMediumPool` with
            // `preZeroed == false`.
            bool sawCopySlotNotPreZeroed = false;
            for (uint32_t si = 0U; si < HELIX_MEDIUM_POOL_SLOTS; si++) {
                if (atomic_load_explicit(
                        &helixHeap.activeMediumPool.slots[si].headId,
                        memory_order_acquire) == copyHead) {
                    assert(helixHeap.activeMediumPool.slots[si].fill ==
                           HELIX_MEDIUM_FILL_COPY);
                    sawCopySlotNotPreZeroed = true;
                }
            }
            assert(sawCopySlotNotPreZeroed);
            // Poison the copy payload AND the adjacent next-slot tail inside
            // the same un-preZeroed super-region, then clear the unpublished
            // header so scanners ignore it.
            memset((uint8_t *)copyPtr + sizeof(uintptr_t), 0xA5,
                   medSz - sizeof(uintptr_t));
            uintptr_t copySpanEnd =
                HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift,
                                 copyHead) +
                ((size_t)HELIX_MEDIUM_SUPER_SPAN << helixHeap.regionShift);
            if ((uintptr_t)copyPtr + medSz + 256U <= copySpanEnd) {
                memset((uint8_t *)copyPtr + medSz, 0x5A, 256U);
            }
            HelixHeap_UndoCopy(&helixHeap, NULL, copyPtr, medSz);

            void *mutPtr = helix_allocMediumObjectMode(&helixHeap, medSz, false,
                                                       HELIX_RESERVE_GC);
            assert(mutPtr != NULL);
            uint32_t mutHead = HelixHeap_SuperHeadId(
                &helixHeap,
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)mutPtr));
            // Strictly MUST NOT reuse the `preZeroed == false` evacuation
            // super-region, and payload must be strictly zeroed.
            assert(mutHead != copyHead);
            const uint8_t *bytes = (const uint8_t *)mutPtr;
            for (size_t off = 0U; off < 256U; off++) {
                assert(bytes[off] == 0U);
            }
            // Clear the unpublished mutator raw slot header before leaving.
            HelixObject_StoreHeaderRelaxed((Object *)mutPtr, 0U);
            quiesceBgGcEnd();
        }
    }

    // 4. Primitive arrays are zeroed one by one on heaps with small regions:
    //    their payload is all zero in a dirty super-region too, also across a
    //    region boundary. They stay out of the super-regions of copies.
    {
        size_t medSz = (helixHeap.regionSize >> 1) + 64U;
        if (HelixHeap_IsMediumSuperEligibleSize(&helixHeap, medSz) &&
            (helixHeap.regionSize << 1) <= HELIX_MEDIUM_LAZY_ZERO_MAX) {
            quiesceBgGcBegin();
            HelixMediumPool_Reset(&helixHeap.activeMediumLeafPool);
            void *copyPtr =
                HelixHeap_AllocMediumCopy(&helixHeap, medSz, true, true);
            assert(copyPtr != NULL);
            uint32_t copyHead = HelixHeap_SuperHeadId(
                &helixHeap,
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)copyPtr));
            uint8_t *opener = (uint8_t *)helix_allocMediumObjectMode(
                &helixHeap, medSz, true, HELIX_RESERVE_GC);
            assert(opener != NULL);
            uint32_t dirtyHead =
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)opener);
            assert(HelixHeap_SuperHeadId(&helixHeap, dirtyHead) == dirtyHead);
            assert(dirtyHead != copyHead);
            HelixHeap_UndoCopy(&helixHeap, NULL, copyPtr, medSz);
            for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
                HelixRegion *rk = &helixHeap.regions[dirtyHead + k];
                uintptr_t base = HelixRegion_Base(
                    helixHeap.heapBase, helixHeap.regionShift, rk->id);
                memset((void *)base, 0xA5, helixHeap.regionSize);
                atomic_store_explicit(&rk->dirtyLimit,
                                      base + helixHeap.regionSize,
                                      memory_order_release);
            }

            uint32_t crossing = 0U;
            uint8_t *prev = opener;
            for (uint32_t n = 0U; n < 3U; n++) {
                uint8_t *arr = (uint8_t *)helix_allocMediumObjectMode(
                    &helixHeap, medSz, true, HELIX_RESERVE_GC);
                assert(arr == prev + medSz);
                crossing += HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr) !=
                            HelixHeap_RegionIndex(&helixHeap,
                                                  (uintptr_t)arr + medSz - 1U);
                for (size_t off = 0U; off < medSz; off++) {
                    assert(arr[off] == 0U);
                }
                // The neighbors keep their bytes.
                assert(arr[-1] == 0xA5U && arr[medSz] == 0xA5U);
                memset(arr, 0xA5, medSz);
                prev = arr;
            }
            assert(crossing > 0U);
            // Leave no unpublished bytes behind.
            memset(opener, 0, medSz * 4U);

            // A super-region that such an array opens: only what lies below the
            // dirty limit of a region is zeroed, and only for the object that
            // covers it.
            HelixMediumPool_Reset(&helixHeap.activeMediumLeafPool);
            uint8_t *head = (uint8_t *)helix_allocMediumObjectMode(
                &helixHeap, medSz, true, HELIX_RESERVE_GC);
            assert(head != NULL);
            uint32_t lazyHead =
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)head);
            assert(HelixHeap_SuperHeadId(&helixHeap, lazyHead) == lazyHead);
            HelixRegion *second = &helixHeap.regions[lazyHead + 1U];
            uintptr_t secondBase = HelixRegion_Base(
                helixHeap.heapBase, helixHeap.regionShift, second->id);
            uint8_t *dirtyEnd = (uint8_t *)(secondBase + 32U);
            uint8_t *tail = head + medSz;
            memset(tail, 0, medSz);
            memset((void *)secondBase, 0xA5, 32U);
            atomic_store_explicit(&second->dirtyLimit, (uintptr_t)dirtyEnd,
                                  memory_order_release);
            dirtyEnd[0] = 0x77U; // Above the limit: must be left alone.
            uint8_t *next = (uint8_t *)helix_allocMediumObjectMode(
                &helixHeap, medSz, true, HELIX_RESERVE_GC);
            assert(next == tail);
            assert(next < dirtyEnd && dirtyEnd < next + medSz);
            for (uint8_t *b = (uint8_t *)secondBase; b < dirtyEnd; b++) {
                assert(*b == 0U);
            }
            assert(dirtyEnd[0] == 0x77U);
            dirtyEnd[0] = 0U;
            atomic_store_explicit(&second->dirtyLimit,
                                  secondBase + helixHeap.regionSize,
                                  memory_order_release);
            quiesceBgGcEnd();
        }
    }

    // 5. After an Old GC the free regions are released at once, unless it was
    //    a background cycle soon after the last one: then only at a set time.
    {
        quiesceBgGcBegin();
        const uint64_t gap = HELIX_OLD_GC_RECURRING_NS;
        const uint64_t end = 100ULL * gap;
        bool wasRunning = atomic_load(&helixHeap.bgOldRunning);
        uint32_t wasInit = atomic_load(&helixHeap.oldBgInitState);
        HelixMemoryController *mc = &helixHeap.memCtrl;
        struct {
            uint64_t prevEnd;
            uint64_t start;
            uint64_t due;
            uint32_t freePermille;
            bool mutator;
            bool coordinator;
            bool youngActive;
            uint64_t dueAfter;
        } cases[] = {
            // Scheduled; an earlier schedule stays, and is served in time.
            {end - gap, end - 10U, 0U, 900U, false, true, false, end + gap},
            {end - gap, end - 10U, end + 5U, 900U, false, true, false,
             end + 5U},
            {end - gap, end - 10U, end, 900U, false, true, false, 0U},
            // A Young GC runs: the release stays pending.
            {end - gap, end - 10U, end, 900U, false, true, true, end},
            // Rare cycles, and the first one.
            {end - gap - 11U, end - 10U, end + 5U, 900U, false, true, false,
             0U},
            {0U, end - 10U, 0U, 900U, false, true, false, 0U},
            // A mutator's cycle, no coordinator, little free memory.
            {end - gap, end - 10U, end + 5U, 900U, true, true, false, 0U},
            {end - gap, end - 10U, end + 5U, 900U, false, false, false, 0U},
            {end - gap, end - 10U, end + 5U, 100U, false, true, false, 0U},
        };
        for (uint32_t c = 0U; c < sizeof(cases) / sizeof(cases[0]); c++) {
            atomic_store(&helixHeap.lastOldGcEndNs, cases[c].prevEnd);
            atomic_store(&helixHeap.oldDecayDueNs, cases[c].due);
            atomic_store(&helixHeap.bgOldRunning, true);
            atomic_store(&helixHeap.oldBgInitState, cases[c].coordinator
                                                        ? HELIX_BG_RUNNING
                                                        : HELIX_BG_FAILED);
            atomic_store(&mc->freeHostMemPermille, cases[c].freePermille);
            atomic_store(&mc->lastHostMemProbeNs, Time_current_nanos());
            atomic_store(&helixHeap.youngGcActive, cases[c].youngActive);
            HelixHeap_DecayAfterOldGC(&helixHeap, cases[c].mutator,
                                      cases[c].start, end);
            atomic_store(&helixHeap.youngGcActive, false);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
            assert(atomic_load(&helixHeap.oldDecayDueNs) == cases[c].dueAfter);
#endif
            assert(atomic_load(&helixHeap.lastOldGcEndNs) == end);
        }
        // 5b. Fixed-cap non-ECO heap with healthy host RAM must keep resident
        //     hot free regions DIRTY across due recurring background Old GC
        //     (zero mid-load MADV_DONTNEED page-fault storm) while clearing
        //     `oldDecayDueNs`; explicit mutator `callerIsMutator=true` or low
        //     host RAM (<350‰) must still release aggressively.
        if (helixHeap.powerMode != HELIX_POWER_MODE_ECO &&
            (helixHeap.backingStore == NULL ||
             helixHeap.backingStore->supportsPageRelease)) {
            size_t savedMin65 = helixHeap.minHeapSize;
            helixHeap.minHeapSize = helixHeap.maxHeapSize;
            uint32_t probeIds65[48];
            uint32_t probeN65 = 0U;
            for (uint32_t k = 0U; k < 48U; k++) {
                HelixRegion *pr = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_YOUNG, 0, true);
                if (pr == NULL) {
                    break;
                }
                uintptr_t pb = HelixRegion_Base(helixHeap.heapBase,
                                                helixHeap.regionShift, pr->id);
                // PITFALL: Never overwrite `pr->dirtyLimit` downward! A
                // recycled region may still hold non-zero bytes above `8192U`
                // from earlier tests; setting `pr->top = pb + 8192U` lets
                // `HelixHeap_FreeRegion` raise `dirtyLimit` monotonically via
                // `helixRegionRaiseDirtyLimit`.
                memset((void *)pb, 0x5AU, 8192U);
                atomic_store_explicit(&pr->top, pb + 8192U,
                                      memory_order_release);
                probeIds65[probeN65++] = pr->id;
            }
            for (uint32_t k = 0U; k < probeN65; k++) {
                HelixHeap_FreeRegion(&helixHeap, probeIds65[k]);
                assert(helixHeap.regions[probeIds65[k]].decayState ==
                       HELIX_REGION_DECAY_DIRTY);
            }
            atomic_store(&helixHeap.lastOldGcEndNs, end - 10U);
            atomic_store(&helixHeap.oldDecayDueNs, end);
            atomic_store(&helixHeap.bgOldRunning, true);
            atomic_store(&helixHeap.oldBgInitState, HELIX_BG_RUNNING);
            atomic_store(&mc->freeHostMemPermille, 900U);
            atomic_store(&mc->lastHostMemProbeNs, Time_current_nanos());
            HelixHeap_DecayAfterOldGC(&helixHeap, false, end - 5U, end);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
            assert(atomic_load(&helixHeap.oldDecayDueNs) == 0ULL);
#endif
            for (uint32_t k = 0U; k < probeN65; k++) {
                assert(helixHeap.regions[probeIds65[k]].decayState ==
                       HELIX_REGION_DECAY_DIRTY);
            }
            // Positive control: low host RAM (<350‰) still triggers aggressive
            // release even on fixed-cap non-ECO heaps.
            atomic_store(&helixHeap.lastOldGcEndNs, end - 10U);
            atomic_store(&helixHeap.oldDecayDueNs, end);
            atomic_store(&mc->freeHostMemPermille, 100U);
            atomic_store(&mc->lastHostMemProbeNs, Time_current_nanos());
            HelixHeap_DecayAfterOldGC(&helixHeap, false, end - 5U, end);
            uint32_t releasedLowMem = 0U;
            for (uint32_t k = 0U; k < probeN65; k++) {
                if (helixHeap.regions[probeIds65[k]].decayState !=
                    HELIX_REGION_DECAY_DIRTY) {
                    releasedLowMem++;
                }
            }
            assert(releasedLowMem > 0U);
            helixHeap.minHeapSize = savedMin65;
        }
        atomic_store(&mc->lastHostMemProbeNs, 0ULL);
        atomic_store(&helixHeap.oldDecayDueNs, 0ULL);
        atomic_store(&helixHeap.lastOldGcEndNs, 0ULL);
        atomic_store(&helixHeap.bgOldRunning, wasRunning);
        atomic_store(&helixHeap.oldBgInitState, wasInit);
        quiesceBgGcEnd();
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 6. The coordinator serves a scheduled release while it is idle.
    {
        assert(HELIX_PERIODIC_GC_MIN_NS < 1000000000ULL);
        uint64_t due = (uint64_t)Time_current_nanos() + 1000000000ULL;
        atomic_store(&helixHeap.oldDecayDueNs, due);
        uint64_t before = atomic_load(&helixHeap.periodicGcIntervalNs);
        bool ticking = true;
        // Periodic ticks make it look at the schedule.
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, HELIX_PERIODIC_GC_MIN_NS);
        uint64_t giveUp = due + 60000000000ULL;
        while (atomic_load(&helixHeap.oldDecayDueNs) != 0ULL) {
            uint64_t now = (uint64_t)Time_current_nanos();
            assert(now < giveUp);
            if (ticking && now + 200000000ULL >= due) {
                HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 0ULL);
                ticking = false;
            }
            scalanative_GC_yield();
            thread_yield();
        }
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, before);
    }
#endif

    printf("[Test 65] PASS (Near-cap Young reserve, Decay/Shrink evac guard, "
           "& Medium preZeroed slot isolation OK)\n");
}

// =============================================================================
// Test 94: Relocation & Forwarding Boundary Guards
//   1. Separate lockWord (`USES_SEPARATE_LOCKWORD`) post-forwarding seq_cst
//      sealing (`0x3U`), hash propagation, and SafeRtti target check (plus
//      default single-word 64-bit compact header invariance)
//   2. `helix_scanYoungRangePreciseSlots` zero-header (`fh == 0`), double-
//      forwarded (`IsForwardedWord(fh)`), and off-heap (`!ContainsPtr(fwd)`)
//      shell guards
//   3. `HelixFullGC` `fullUpdateAllSurvivingRefsSTW` `HUMONGOUS_START`
//      `ReferentSlot` update parity with ordinary objects under Verify
// =============================================================================
static _Atomic(uintptr_t) test91Roots[4];

static NOINLINE void test91SetupMovableAndHash(_Atomic(uintptr_t) *roots,
                                               uintptr_t *outOrigXor,
                                               int32_t *outHash,
                                               int32_t *outInteriorIdHash,
                                               int32_t *outInteriorPay2Hash) {
    const uintptr_t kMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    // Keep `holder` in a separate region because `customRoots` conservatively
    // cycle-pins its direct target's region; `n` lives in a fresh unpinned
    // Young region reachable only via `holder->next`.
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
    TestNode *holder = allocNode(910000ULL);
    assert(holder != NULL);
    atomic_store_explicit(&roots[0], (uintptr_t)holder, memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
    TestNode *n = allocNode(910001ULL);
    assert(n != NULL);
    uint32_t nR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
    assert(nR != HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder));
    int32_t h = scalanative_GC_helix_identity_hash_code((void *)n);
    assert(h != 0);
    int32_t hId =
        scalanative_GC_helix_interior_identity_hash_code((void *)&n->id);
    int32_t hPay2 = scalanative_GC_helix_interior_identity_hash_code(
        (void *)&n->payload[2]);
    assert(hId != hPay2);
#ifdef USES_LOCKWORD
    assert(atomic_load_explicit(&helixHeap.regions[nR].permanentPinCount,
                                memory_order_acquire) == 0U);
#endif
    *outOrigXor = (uintptr_t)n ^ kMask;
    *outHash = h;
    *outInteriorIdHash = hId;
    *outInteriorPay2Hash = hPay2;
    helixStoreRef((HelixAtomicRef_t *)&holder->next, n);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    quiesceBgGcEnd();
}

static NOINLINE void test91SetupHumongousWeakTarget(_Atomic(uintptr_t) *roots,
                                                    uintptr_t *outTgtOrigXor) {
    const uintptr_t kMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    // Place `holder` in an immortal Old region (`customRoots` pins its region)
    // and promote `tgt` into a distinct sparse unpinned Old region (<1% live)
    // reachable only via `holder->next` + `humRef->referent` so Full STW GC
    // compacts `tgt` to a new address and must update `humRef`'s ReferentSlot.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *holder = (TestNode *)HelixHeap_AllocImmortal(
        &helixHeap, nodeRtti,
        Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(holder != NULL);
    holder->magic = 0xCAFEBABE12345678ULL ^ 913000ULL;
    holder->id = 913000ULL;
    for (int i = 0; i < 4; i++) {
        holder->payload[i] = 913000ULL * 31ULL + (uint64_t)i;
    }
    atomic_store_explicit(&roots[1], (uintptr_t)holder, memory_order_release);
    uint32_t holderR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder);

    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
    HelixActivePool_ResetAll(&helixHeap.activeOldCopyPool);
    TestNode *tgt = allocNode(913001ULL);
    assert(tgt != NULL);
    helixStoreRef((HelixAtomicRef_t *)&holder->next, tgt);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    quiesceBgGcEnd();
    scrubStackFrame();
    bool promotedToOld = false;
    for (int y = 0; y < (int)HELIX_MAX_PROMOTION_AGE + 2; y++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        TestNode *cur =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cur);
        if (atomic_load_explicit(&helixHeap.regions[rIdx].state,
                                 memory_order_acquire) == HELIX_REGION_OLD) {
            promotedToOld = true;
            break;
        }
    }
    assert(promotedToOld);
    (void)promotedToOld;

    // Allocate a Humongous WeakReference (`size = 528 KiB > 2 * 256 KiB`) in
    // `HELIX_REGION_HUMONGOUS_START` BEFORE capturing `oldTgt` from
    // `holder->next`, so any GC triggered by the large allocation cannot leave
    // `oldTgt` pointing at a stale From-Space address.
    TestWeakRef *humRef = (TestWeakRef *)scalanative_GC_alloc_large(
        humongousWeakRefRtti, (size_t)humongousWeakRefRtti->size);
    assert(humRef != NULL);
    uint32_t humR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)humRef);
    assert(atomic_load_explicit(&helixHeap.regions[humR].state,
                                memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_START);
    // Quiesce any in-flight or queued background Old/Periodic GC before
    // snapshotting `oldTgt`, so a concurrent Old GC cannot evacuate `oldTgt`
    // (R_A -> R_B) right before `CollectFullSTW` compacts it back into
    // LAFF-recycled R_A (`newTgt == oldTgt`).
    for (;;) {
        while (atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgYoungRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgOldRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.periodicGcRunning,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            Helix_MicroYield();
        }
        quiesceBgGcBegin();
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_seq_cst);
        if (!atomic_load_explicit(&helixHeap.bgOldRunning,
                                  memory_order_seq_cst) &&
            !atomic_load_explicit(&helixHeap.periodicGcRunning,
                                  memory_order_seq_cst)) {
            break;
        }
        quiesceBgGcEnd();
    }
    TestNode *oldTgt =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    uint32_t oldR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldTgt);
    assert(atomic_load_explicit(&helixHeap.regions[oldR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(oldR != holderR);
    *outTgtOrigXor = (uintptr_t)oldTgt ^ kMask;
    helixStoreRef(
        (HelixAtomicRef_t *)HelixObject_ReferentSlot((Object *)humRef), oldTgt);
    atomic_store_explicit(&roots[0], (uintptr_t)humRef, memory_order_release);
    quiesceBgGcEnd();
}

static NOINLINE void
test91VerifyHumongousMovedAndDropStrong(_Atomic(uintptr_t) *roots,
                                        uintptr_t tgtOrigXor) {
    const uintptr_t kMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestWeakRef *humRef =
        (TestWeakRef *)atomic_load_explicit(&roots[0], memory_order_acquire);
    TestNode *holder =
        (TestNode *)atomic_load_explicit(&roots[1], memory_order_acquire);
    assert(humRef != NULL && holder != NULL);
    TestNode *newTgt =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    assert(newTgt != NULL);
    uint32_t humR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)humRef);
    assert(atomic_load_explicit(&helixHeap.regions[humR].state,
                                memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_START);
    assert((uintptr_t)newTgt != (tgtOrigXor ^ kMask));
    verifyNode(newTgt, 913001ULL);

    TestNode *refLoaded = (TestNode *)helixRawLoadField(
        HelixObject_ReferentSlot((Object *)humRef));
    assert(refLoaded == newTgt);
    verifyNode(refLoaded, 913001ULL);

    // Drop the sole strong reference via write barrier so a subsequent Full STW
    // GC must clear `humRef`'s ReferentSlot to NULL.
    helixStoreRef((HelixAtomicRef_t *)&holder->next, NULL);
}

static NOINLINE void test91RunLockWordBoundary(HelixHeap *heap) {
    const uintptr_t kMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    // -------------------------------------------------------------------------
    // 1. Separate lockWord sealing/propagation vs compact 64-bit header
    // -------------------------------------------------------------------------
    {
        uintptr_t origXor = 0U;
        int32_t origHash = 0;
        int32_t origInteriorIdHash = 0;
        int32_t origInteriorPay2Hash = 0;
        test91SetupMovableAndHash(test91Roots, &origXor, &origHash,
                                  &origInteriorIdHash, &origInteriorPay2Hash);
        scrubStackFrame();
        bool yOk = HelixCollector_CollectYoung(heap, true);
        assert(yOk);
        (void)yOk;
        TestNode *holder = (TestNode *)atomic_load_explicit(
            &test91Roots[0], memory_order_acquire);
        assert(holder != NULL);
        TestNode *moved =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
        assert(moved != NULL);
#ifdef USES_LOCKWORD
        assert((uintptr_t)moved != (origXor ^ kMask));
#else
        // Single-threaded non-compact builds without `USES_LOCKWORD` pin on
        // `identityHashCode`; movement assertion applies to lock-word builds
        // (both 64-bit compact single-word headers and separate-lockWord MT).
        (void)origXor;
        (void)kMask;
#endif
        verifyNode(moved, 910001ULL);
        assert(scalanative_GC_helix_identity_hash_code((void *)moved) ==
               origHash);
        assert(scalanative_GC_helix_interior_identity_hash_code(
                   (void *)&moved->id) == origInteriorIdHash);
        assert(scalanative_GC_helix_interior_identity_hash_code(
                   (void *)&moved->payload[2]) == origInteriorPay2Hash);
        assert(scalanative_GC_helix_interior_identity_hash_code(NULL) == 0);
        uint64_t offHeapWord = 0x12345678ULL;
        int32_t offHash =
            scalanative_GC_helix_interior_identity_hash_code(&offHeapWord);
        assert(offHash ==
               scalanative_GC_helix_interior_identity_hash_code(&offHeapWord));
        (void)offHash;
        atomic_store_explicit(&test91Roots[0], 0U, memory_order_release);
    }
#ifdef USES_SEPARATE_LOCKWORD
    {
        // Direct separate-lockWord whitebox check: verify post-forwarding
        // From-Space lockWord is atomically sealed to `HELIX_FORWARDING_TAG`,
        // To-Space copy preserves the 29-bit identity hash, `SafeRtti` checks
        // To-Space (not sealed From-Space), and `identityHashCode(fromSpace)`
        // redirects cleanly via `0x3U`. Drain `youngWorkQueue` and neutralize
        // the synthetic forwarded shell before restoring `csetTable` and
        // leaving quiesce so zero stale queue items or `0b11` shells survive.
        quiesceBgGcBegin();
        assert(HelixWorkQueue_IsEmpty(&heap->youngWorkQueue));
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetAll(&heap->activeYoungPool);
        TestNode *src = allocNode(910002ULL);
        assert(src != NULL);
        uint32_t srcR = HelixHeap_RegionIndex(heap, (uintptr_t)src);
        uintptr_t origSrcHeader =
            HelixObject_LoadHeaderAcquire((const Object *)src);
        const uint32_t kHashVal = 0x1FFFFFFFU;
        const uint32_t kExpectedLw = (kHashVal << 3);
        __atomic_store_n(&src->header.lockWord, kExpectedLw, __ATOMIC_RELEASE);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);

        uint8_t savedCset = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[srcR], memory_order_acquire);
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[srcR],
                              HELIX_CSET_YOUNG, memory_order_release);
        Object *copyObj = HelixCollector_EvacuateObjectVerifiedEx(
            heap, (Object *)src, NULL, NULL, NULL);

        assert(copyObj != NULL && copyObj != (Object *)src);
        uint32_t sealedLw =
            __atomic_load_n(&src->header.lockWord, __ATOMIC_ACQUIRE);
        assert(sealedLw == (uint32_t)HELIX_FORWARDING_TAG);
        (void)sealedLw;
        uint32_t copyLw =
            __atomic_load_n(&copyObj->header.lockWord, __ATOMIC_ACQUIRE);
        assert(copyLw == kExpectedLw);
        (void)copyLw;
        assert(HelixObject_SafeRtti((const Object *)src) == nodeRtti);
        assert(HelixObject_SafeRtti(copyObj) == nodeRtti);
        assert(scalanative_GC_helix_identity_hash_code((void *)src) ==
               (int32_t)kHashVal);
        assert(scalanative_GC_helix_identity_hash_code((void *)copyObj) ==
               (int32_t)kHashVal);
        assert(scalanative_GC_helix_interior_identity_hash_code(
                   (void *)&src->payload[1]) ==
               scalanative_GC_helix_interior_identity_hash_code(
                   (void *)&((TestNode *)copyObj)->payload[1]));
        verifyNode((const TestNode *)copyObj, 910002ULL);

        // Drain the synthetic verified-copy work item pushed by
        // `EvacuateObjectVerifiedEx` and restore `src` cleanly inside quiesce.
        HelixWorkChunk *ch = HelixWorkQueue_PopChunk(&heap->youngWorkQueue);
        assert(ch != NULL && ch->count == 1U);
        assert((Object *)((uintptr_t)ch->items[0] & ~(uintptr_t)1U) == copyObj);
        HelixWorkQueue_RecycleChunk(&heap->youngWorkQueue, ch);
        assert(HelixWorkQueue_IsEmpty(&heap->youngWorkQueue));

        __atomic_store_n(&src->header.lockWord, 0U, __ATOMIC_RELAXED);
        atomic_store_explicit((_Atomic(uintptr_t) *)&src->header, origSrcHeader,
                              memory_order_release);
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[srcR],
                              savedCset, memory_order_release);
        quiesceBgGcEnd();
    }
#endif
}

static NOINLINE void test91RunScanGuards(HelixHeap *heap) {
    // -------------------------------------------------------------------------
    // 2. `helix_scanYoungRangePreciseSlots` forwarded-shell header guards
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    const size_t nodeSz =
        Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *n0 = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    TestNode *n1 = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    TestNode *n2 = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(n0 != NULL && n1 != NULL && n2 != NULL);
    uint32_t aoR = HelixHeap_RegionIndex(heap, (uintptr_t)n0);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)n1) == aoR);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)n2) == aoR);
    assert((uintptr_t)n0 < (uintptr_t)n1 && (uintptr_t)n1 < (uintptr_t)n2);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *tA = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    TestNode *tB = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(tA != NULL && tB != NULL);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)tA) != aoR);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)tB) != aoR);

    uintptr_t origH0 = HelixObject_LoadHeaderAcquire((const Object *)n0);
    uintptr_t origTA = HelixObject_LoadHeaderAcquire((const Object *)tA);
    uintptr_t origTB = HelixObject_LoadHeaderAcquire((const Object *)tB);
    uintptr_t rangeStart = (uintptr_t)n0;
    uintptr_t rangeEnd = (uintptr_t)n2 + nodeSz;

    // 2a. Valid forwarded shell `n0 -> tA`: resolves `n0` size via `tA`,
    //     skips dead From-Space `n0`, and walks on to visit `n1` + `n2`
    //     (4 ref slots total).
    HelixObject_StoreHeaderRelaxed(
        (Object *)n0, HelixObject_MakeForwardingWord((Object *)tA));
    size_t visited = 0U;
    helix_scanYoungRangePreciseSlots(heap, aoR, rangeStart, rangeEnd, 0U, false,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     test63CountingVisitor, &visited);
    assert(visited == 4U);

    // 2b. Target header zeroed (`fh == 0U`): must break cleanly (0 visits).
    HelixObject_StoreHeaderRelaxed((Object *)tA, 0U);
    visited = 0U;
    helix_scanYoungRangePreciseSlots(heap, aoR, rangeStart, rangeEnd, 0U, false,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     test63CountingVisitor, &visited);
    assert(visited == 0U);

    // 2c. Multi-hop still-forwarded target (`HelixObject_ResolveForwarded`
    //     is single-hop by contract, so `n0 -> tA -> tB -> tA` yields
    //     `fwd == tB` still carrying `0b11`): must break cleanly without
    //     dereferencing a forwarding tag as RTTI.
    HelixObject_StoreHeaderRelaxed(
        (Object *)tA, HelixObject_MakeForwardingWord((Object *)tB));
    HelixObject_StoreHeaderRelaxed(
        (Object *)tB, HelixObject_MakeForwardingWord((Object *)tA));
    visited = 0U;
    helix_scanYoungRangePreciseSlots(heap, aoR, rangeStart, rangeEnd, 0U, false,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     test63CountingVisitor, &visited);
    assert(visited == 0U);

    // 2d. Off-heap forwarding target (`!HelixHeap_ContainsPtr(heap, first)`):
    //     forwarding words hold full-width raw pointers across all wide &
    //     compressed configs; use unmapped `0x1000` so any dereference
    //     before `ContainsPtr` would SIGSEGV in both
    //     `helix_scanYoungRangePreciseSlots` and
    //     `helixSafeAlignedObjectSize` (`HelixHeap_FindObjectContaining`).
    Object *badOffHeap = (Object *)(uintptr_t)0x1000U;
    uintptr_t badFwdWord = HelixObject_MakeForwardingWord(badOffHeap);
    assert(HelixObject_ForwardedAddr(badFwdWord) == badOffHeap);
    HelixObject_StoreHeaderRelaxed((Object *)n0, badFwdWord);
    visited = 0U;
    helix_scanYoungRangePreciseSlots(heap, aoR, rangeStart, rangeEnd, 0U, false,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     test63CountingVisitor, &visited);
    assert(visited == 0U);
    assert(HelixHeap_FindObjectContaining(heap, (uintptr_t)n0) == NULL);

    // Restore valid headers immediately.
    HelixObject_StoreHeaderRelaxed((Object *)n0, origH0);
    HelixObject_StoreHeaderRelaxed((Object *)tA, origTA);
    HelixObject_StoreHeaderRelaxed((Object *)tB, origTB);
    quiesceBgGcEnd();
}

static NOINLINE void test91RunHumongousWeakRef(HelixHeap *heap,
                                               bool savedVerify) {
    // -------------------------------------------------------------------------
    // 3. Full STW GC `HUMONGOUS_START` WeakReference `ReferentSlot`
    // -------------------------------------------------------------------------
    uintptr_t tgtOrigXor = 0U;
    test91SetupHumongousWeakTarget(test91Roots, &tgtOrigXor);
    scrubStackFrame();
    HelixVerify_SetEnabled(heap, true);
    HelixCollector_CollectFullSTW(heap, true, false);

    test91VerifyHumongousMovedAndDropStrong(test91Roots, tgtOrigXor);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(heap, true, false);
    TestWeakRef *humRefAfter = (TestWeakRef *)atomic_load_explicit(
        &test91Roots[0], memory_order_acquire);
    assert(humRefAfter != NULL);
    assert(helixRawLoadField(HelixObject_ReferentSlot((Object *)humRefAfter)) ==
           NULL);
    humRefAfter = NULL;

    atomic_store_explicit(&test91Roots[0], 0U, memory_order_release);
    atomic_store_explicit(&test91Roots[1], 0U, memory_order_release);
    HelixVerify_SetEnabled(heap, savedVerify);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(heap, true, false);
}

void test_relocation_forwarding_boundaries(void) {
    printf("[Test 94] Relocation & Forwarding Boundary Guards...\n");
    HelixHeap *heap = &helixHeap;
    for (int i = 0; i < 4; i++) {
        atomic_init(&test91Roots[i], 0U);
    }
    scalanative_GC_add_roots(&test91Roots[0], &test91Roots[4]);
    bool savedVerify =
        atomic_load_explicit(&heap->verifyEnabled, memory_order_acquire);

    // Isolate each subtest in its own NOINLINE frame + `scrubStackFrame()` so
    // dead `-O1` sanitizer locals from Parts 1/2 can never conservatively pin
    // recycled regions allocated in Part 3.
    test91RunLockWordBoundary(heap);
    scrubStackFrame();
    test91RunScanGuards(heap);
    scrubStackFrame();
    test91RunHumongousWeakRef(heap, savedVerify);

    scalanative_GC_remove_roots(&test91Roots[0], &test91Roots[4]);
    printf("  [Test 94] PASS (separate-lockWord seal/merge + "
           "scanYoungRange fh=0/fwd/offheap guards + FullGC HUMONGOUS "
           "ReferentSlot update & clear OK)\n");
}

static _Atomic(uintptr_t) test95Roots[2];

static NOINLINE void test95SetupHugeObjArray(size_t elemCount,
                                             size_t *outArrSize) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)elemCount, sizeof(HelixRef_t));
    assert(arr != NULL);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(arr + 1);
    TestNode *n0 = allocNode(95001ULL);
    TestNode *nMid = allocNode(95002ULL);
    TestNode *nEnd = allocNode(95003ULL);
    helixStoreRef(&elems[0], n0);
    helixStoreRef(&elems[elemCount >> 1], nMid);
    helixStoreRef(&elems[elemCount - 1U], nEnd);
    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)arr);
    assert(h != 0U && !HelixObject_IsForwardedWord(h));
    *outArrSize = HelixObject_SizeFromHeader((Object *)arr, h);
    atomic_store_explicit(&test95Roots[0], (uintptr_t)arr,
                          memory_order_release);
}

static NOINLINE void test95VerifyHugeObjArray(size_t elemCount) {
    ArrayHeader *arr = (ArrayHeader *)helixLoadWideRef(&test95Roots[0]);
    assert(arr != NULL);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(arr + 1);
    TestNode *n0 = (TestNode *)helixLoadRef(&elems[0]);
    TestNode *nMid = (TestNode *)helixLoadRef(&elems[elemCount >> 1]);
    TestNode *nEnd = (TestNode *)helixLoadRef(&elems[elemCount - 1U]);
    verifyNode(n0, 95001ULL);
    verifyNode(nMid, 95002ULL);
    verifyNode(nEnd, 95003ULL);
}

void test_medium_burst_pacing_grouping_satb_and_oldmark_accounting(void) {
    printf("[Test 95] Sparse Survivor Ping-Pong Guard, High-Promo Grouping "
           "Cap, Unmanaged SATB Pre-Flush & Sliced OldMark Accounting...\n");

    // 1. Sparse Survivor ping-pong suppression boundary matrix.
    {
        HelixHeap *mock = helixTestAllocZeroedHeap();
        atomic_init(&mock->youngGcCount, 1ULL);
        atomic_init(&mock->stressEvacEnabled, false);
        mock->youngTriggerExplicit = false;
        atomic_init(&mock->oldRegionCount, 180U);
        atomic_init(&mock->humongousRegionCount, 0U);
        atomic_init(&mock->activeYoungPool.stripeCount, 2U);
        atomic_init(&mock->lastYoungPostRegions, 4U);
        atomic_init(&mock->lastYoungAllocatedRegions, 100ULL);
        atomic_init(&mock->youngAllocatedRegions, 102ULL);

        // Old-dominated, <= stripeCount new Eden regions, sparse Survivors ->
        // suppress zero-yield Young GC loop.
        assert(HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 16U));
        // If current Young regions exceed `postSurvR + stripes` -> never
        // suppress.
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 7U, 16U));
        // Zero prior Survivors (`postSurvR == 0`) -> never suppress.
        atomic_store_explicit(&mock->lastYoungPostRegions, 0U,
                              memory_order_relaxed);
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 2U, 16U));
        atomic_store_explicit(&mock->lastYoungPostRegions, 4U,
                              memory_order_relaxed);
        // Once mutators fill > stripeCount Eden regions -> allow Young GC.
        atomic_store_explicit(&mock->youngAllocatedRegions, 103ULL,
                              memory_order_relaxed);
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 16U));
        // Emergency low free headroom (<= 2) -> never suppress.
        atomic_store_explicit(&mock->youngAllocatedRegions, 101ULL,
                              memory_order_relaxed);
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 2U));
        // Young-dominated heap (oldR * 2 < committed) -> never suppress.
        atomic_store_explicit(&mock->oldRegionCount, 100U,
                              memory_order_relaxed);
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 16U));
        // Large Survivor footprint (> HELIX_MAX_PROMOTION_AGE) -> never
        // suppress.
        atomic_store_explicit(&mock->oldRegionCount, 180U,
                              memory_order_relaxed);
        atomic_store_explicit(&mock->lastYoungPostRegions,
                              (uint32_t)HELIX_MAX_PROMOTION_AGE + 1U,
                              memory_order_relaxed);
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 16U));
        // Explicit trigger or stress-evac mode -> never suppress.
        atomic_store_explicit(&mock->lastYoungPostRegions, 4U,
                              memory_order_relaxed);
        atomic_store_explicit(&mock->stressEvacEnabled, true,
                              memory_order_relaxed);
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 16U));
        atomic_store_explicit(&mock->stressEvacEnabled, false,
                              memory_order_relaxed);
        mock->youngTriggerExplicit = true;
        assert(!HelixCollector_IsSparseSurvivorPingPong(mock, 256U, 6U, 16U));
        free(mock);
    }

    // 2. High direct-Old promotion rate must not collapse Group 0 to 1 region
    //    and shatter 32 Super-Regions into 20-32 tiny groups.
    {
        const uint32_t totalR = 256U;
        const size_t regSz = (size_t)256U << 10;
        HelixRegion *regs = (HelixRegion *)helixTestAlignedCalloc(
            _Alignof(HelixRegion), (size_t)totalR * sizeof(HelixRegion));
        for (uint32_t i = 0U; i < totalR; i++) {
            regs[i].id = i;
            atomic_init(&regs[i].groupId, -1);
            if (i < 128U) {
                uint32_t off = i % HELIX_MEDIUM_SUPER_SPAN;
                atomic_init(&regs[i].state, HELIX_REGION_OLD);
                atomic_init(&regs[i].tams, (uintptr_t)(i + 1U) * regSz);
                atomic_init(&regs[i].top, (uintptr_t)(i + 1U) * regSz);
                atomic_init(&regs[i].liveBytes, regSz / 2U);
                regs[i].humongousSpan =
                    (off == 0U) ? HELIX_MEDIUM_SUPER_SPAN : off;
                atomic_init(&regs[i].regionFlags,
                            off == 0U ? HELIX_REGION_FLAG_SUPER_HEAD
                                      : HELIX_REGION_FLAG_SUPER_CONT);
            } else {
                atomic_init(&regs[i].state, HELIX_REGION_FREE);
            }
        }
        HelixGroupingInput gIn = {
            .regions = regs,
            .regionCount = totalR,
            .regionSize = regSz,
            .freeRegionCount = 70U,
            .promotionRateBytesPerSec = 6.0e9,
            .estimatedGcTimeSec = 0.004,
            .liveThreshold = 0.85,
            .youngRatio = 0.25,
            .maxGroups = HELIX_MAX_GROUPS,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
            .hotMutationSketch = NULL,
        };
        size_t est = HelixGrouping_EstimateFreeSpace(&gIn);
        // 50% promo cap preserves >= 35 * 256 KiB * 0.75 = 6.56 MiB instead of
        // collapsing to 256 KiB.
        assert(est >= (size_t)6U << 20);
        HelixGroupPlan plan;
        HelixGroupPlan_Init(&plan);
        HelixGrouping_ConstructGroups(&gIn, &plan);
        assert(plan.totalSelectedRegions == 128U);
        assert(plan.groupCount >= 1U && plan.groupCount <= 4U);
        HelixGroupPlan_Destroy(&plan);
        free(regs);
    }

    // 3. Unmanaged SATB pre-flush clears `satb.count` and `satbHasPending`
    //    before parking Unmanaged.
    {
        quiesceBgGcBegin();
        MutatorThread *self = currentMutatorThread;
        assert(self != NULL);
        TestNode *n = allocNode(95010ULL);
        assert(n != NULL);
        if (self->satb.count > 0U) {
            HelixBarrier_FlushMutatorSatb(&helixHeap, self);
        }
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        // Zero-overhead fast no-op when empty.
        HelixMutatorThread_PreFlushSatb(self);
        assert(self->satb.count == 0U);
        assert(atomic_load_explicit(&self->satbHasPending,
                                    memory_order_acquire) == 0U);
        // Enqueue 1 pending SATB item and verify pre-flush drains it cleanly.
        self->satb.items[0] = (void *)n;
        self->satb.count = 1U;
        atomic_store_explicit(&self->satbHasPending, 1U, memory_order_release);
        HelixMutatorThread_PreFlushSatb(self);
        assert(self->satb.count == 0U);
        assert(atomic_load_explicit(&self->satbHasPending,
                                    memory_order_acquire) == 0U);
        assert(HelixWorkQueue_ChunkCount(&helixHeap.satbQueue) > 0U);
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        // Also exercise the real Managed -> Unmanaged transition API so a
        // regression dropping the pre-flush hook in `EnterUnmanaged` is caught.
        self->satb.items[0] = (void *)n;
        self->satb.count = 1U;
        atomic_store_explicit(&self->satbHasPending, 1U, memory_order_release);
        HelixMutatorThread_EnterUnmanaged(self);
        assert(atomic_load_explicit(&self->state, memory_order_acquire) ==
               GC_MutatorThreadState_Unmanaged);
        assert(self->satb.count == 0U);
        assert(atomic_load_explicit(&self->satbHasPending,
                                    memory_order_acquire) == 0U);
        assert(HelixWorkQueue_ChunkCount(&helixHeap.satbQueue) > 0U);
        HelixMutatorThread_Admit(self);
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        quiesceBgGcEnd();
    }

    // 4. Sliced huge Old `Object[]` preserves exact `liveBytes` without
    //    double-counting the array in `OldMark` `lastBytesTotal` (pre-fix
    //    slicing inflated `delta` to ~1.75x `arrSize` under parallel workers).
    {
        const size_t hugeLen = (size_t)HELIX_ARRAY_SLICE_THRESHOLD * 4U;
        atomic_init(&test95Roots[0], 0U);
        atomic_init(&test95Roots[1], 0U);
        scalanative_GC_add_roots(&test95Roots[0], &test95Roots[2]);

        quiesceBgGcBegin();
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        scrubStackFrame();
        atomic_store_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
            0ULL, memory_order_release);
        HelixCollector_CollectOld(&helixHeap, true);
        uint64_t omBytesBefore = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
            memory_order_acquire);

        size_t arrSize = 0U;
        test95SetupHugeObjArray(hugeLen, &arrSize);
        scrubStackFrame();
        // Promote the huge array (if allocated in Young) into Old/Humongous.
        for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scrubStackFrame();
        MutatorThread *self = currentMutatorThread;
        if (self != NULL && self->satb.count > 0U) {
            HelixBarrier_FlushMutatorSatb(&helixHeap, self);
        }
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        atomic_store_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
            0ULL, memory_order_release);
        HelixCollector_CollectOld(&helixHeap, true);

        uint64_t omBytesAfter = atomic_load_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
            memory_order_acquire);
        uint64_t omDelta = omBytesAfter > omBytesBefore
                               ? (omBytesAfter - omBytesBefore)
                               : 0ULL;
        uint64_t minPayload = (uint64_t)hugeLen * (uint64_t)sizeof(HelixRef_t);
        assert(omDelta >= minPayload);
        assert(omDelta < (uint64_t)arrSize + ((uint64_t)arrSize >> 1));
        assert(HelixArraySliceQueue_IsEmpty(&helixHeap.oldMarkArraySliceQueue));
        test95VerifyHugeObjArray(hugeLen);

        atomic_store_explicit(&test95Roots[0], 0U, memory_order_release);
        scalanative_GC_remove_roots(&test95Roots[0], &test95Roots[2]);
        quiesceBgGcEnd();
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 95] PASS (sparse Survivor ping-pong guard + 50%% promo "
           "grouping cap + Unmanaged SATB pre-flush + non-double-counted "
           "sliced OldMark OK)\n");
}

// =============================================================================
// Test 97: Finish-Group-g Early Prefix Reclaim Before OLD_MERGE_CARDS
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test97CardWriterArgs {
    uint8_t *cardTable;
    size_t baseCard;
    size_t cardCount;
    atomic_bool started;
    atomic_bool stop;
    atomic_uint_fast64_t writes;
} Test97CardWriterArgs;

static void *test97ConcurrentCardWriter(void *arg) {
    Test97CardWriterArgs *ctx = (Test97CardWriterArgs *)arg;
    uint64_t localWrites = 0ULL;
    // Complete one full sweep of even cards [2..62] BEFORE publishing
    // `started = true` so the main thread's OLD_MERGE_CARDS passes always
    // observe actively dirtied cards even under heavy scheduler contention.
    bool publishedStart = false;
    do {
        for (size_t c = 2U; c < ctx->cardCount && c < 64U; c += 2U) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&ctx->cardTable[ctx->baseCard + c],
                HELIX_CARD_DIRTY, memory_order_relaxed);
            localWrites++;
        }
        if (!publishedStart) {
            atomic_store_explicit(&ctx->started, true, memory_order_release);
            publishedStart = true;
        }
    } while (!atomic_load_explicit(&ctx->stop, memory_order_acquire));
    atomic_store_explicit(&ctx->writes, localWrites, memory_order_release);
    return NULL;
}
#endif

static _Atomic(uintptr_t) test97Roots[3];

NOINLINE static void test97PopulateMultiGroupGraph(uint32_t targetRegions) {
    const size_t nodeSz = sizeof(TestNode);
    const size_t perReg = helixHeap.regionSize / (nodeSz * 2U);
    TestNode *liveHead = NULL;
    TestNode *dropHead = NULL;
    uint64_t nextId = 9700000ULL;
    for (uint32_t r = 0U; r < targetRegions; r++) {
        for (size_t k = 0U; k < perReg; k++) {
            TestNode *live = allocNode(nextId++);
            helixStoreRef(&live->next, liveHead);
            liveHead = live;
            // Keep interleaved siblings rooted until promoted to Old, then drop
            // `test97Roots[2]` so each Old region is ~50% live (<
            // liveThreshold) and enters Phase 4 group evacuation cleanly.
            TestNode *ephem = allocNode(nextId++);
            helixStoreRef(&ephem->next, dropHead);
            dropHead = ephem;
        }
    }
    atomic_store_explicit(&test97Roots[0], (uintptr_t)liveHead,
                          memory_order_release);
    atomic_store_explicit(&test97Roots[2], (uintptr_t)dropHead,
                          memory_order_release);
}

NOINLINE static void test97AttachYoungChild(void) {
    TestNode *liveHead = (TestNode *)helixLoadWideRef(&test97Roots[0]);
    assert(liveHead != NULL);
    TestNode *youngLeaf = allocNode(97999999ULL);
    helixStoreRef(&liveHead->aux, youngLeaf);
    atomic_store_explicit(&test97Roots[1], (uintptr_t)youngLeaf,
                          memory_order_release);
}

NOINLINE static void test97VerifyMultiGroupGraph(void) {
    TestNode *cur = (TestNode *)helixLoadWideRef(&test97Roots[0]);
    assert(cur != NULL);
    TestNode *youngChild = (TestNode *)helixLoadRef(&cur->aux);
    assert(youngChild != NULL);
    verifyNode(youngChild, 97999999ULL);
    uint64_t count = 0ULL;
    while (cur != NULL) {
        assert(cur->id >= 9700000ULL && cur->id < 97999999ULL);
        verifyNode(cur, cur->id);
        cur = (TestNode *)helixLoadRef(&cur->next);
        count++;
    }
    assert(count > 256ULL);
}

NOINLINE void test_finish_group_early_reclaim_and_card_merge_safety(void) {
    printf("[Test 97] Finish-Group-g Early Prefix Reclaim, Deficit Reserve "
           "Crossing, and Concurrent OLD_MERGE_CARDS Isolation...\n");

    // 1. Formula contract: idle bypass, emergNeed false-wakeup prevention,
    //    deficit compensation, burst sizing, stalled clamping, and 64-bit
    //    overflow safety.
    {
        const size_t r1M = (size_t)1U << 20;
        const size_t r2M = (size_t)2U << 20;
        const size_t r4M = (size_t)4U << 20;

        // Zero deferred or ample headroom with zero stalled mutators -> 0.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(0U, 0U, 6U, 0U,
                                                             1ULL, r1M) == 0U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(8U, 7U, 6U, 0U,
                                                             0ULL, r1M) == 0U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(8U, 7U, 6U, 1U,
                                                             0ULL, r1M) == 0U);

        // False-wakeup prevention when emergNeed == 1:
        // freeNow(4) + deferred(3) == 7 == reserve(6) + emergNeed(1) =>
        // refilling emergency reserve would drop free back to 6 <= reserve.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(3U, 4U, 6U, 1U,
                                                             1ULL, r1M) == 0U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(3U, 4U, 6U, 1U,
                                                             0ULL, r1M) == 0U);
        // With deferred == 4: 4 + 4 - 1 == 7 > 6 => safely triggers with 4.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(4U, 4U, 6U, 1U,
                                                             1ULL, r1M) == 4U);
        // Above reserve with stalled waiter (e.g. Humongous) & emergNeed == 1:
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(1U, 7U, 6U, 1U,
                                                             1ULL, r1M) == 1U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(10U, 7U, 6U, 1U,
                                                             1ULL, r1M) == 4U);

        // Deficit compensation (naive fixed-4 fails: freeNow(1)+4=5 <= 6):
        // deficit=5, emerg=0, burst=4 -> want=9, clamped to deferred=8 ->
        // 1+8>6.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(8U, 1U, 6U, 0U,
                                                             1ULL, r1M) == 8U);
        // With deferred=12: returns exact deficit(5)+burst(4)=9 (3 left late).
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(12U, 1U, 6U, 0U,
                                                             1ULL, r1M) == 9U);
        // With emergNeed=1 & deferred=12: deficit(5)+emerg(1)+burst(4)=10.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(12U, 1U, 6U, 1U,
                                                             1ULL, r1M) == 10U);

        // Region-size burst step (<=2 MiB -> 4, >2 MiB -> 2) & stalled clamp.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(16U, 6U, 6U, 0U,
                                                             1ULL, r2M) == 4U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(16U, 6U, 6U, 0U,
                                                             1ULL, r4M) == 2U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(16U, 6U, 6U, 0U,
                                                             6ULL, r4M) == 6U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(16U, 6U, 6U, 0U,
                                                             64ULL, r1M) == 8U);

        // 64-bit overflow safety at UINT32_MAX boundaries.
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(
                   UINT32_MAX, 0U, UINT32_MAX, 1U, UINT64_MAX, r1M) == 0U);
        assert(HelixCollector_ComputeFinishGroupEarlyReclaim(
                   UINT32_MAX, UINT32_MAX, UINT32_MAX, 1U, UINT64_MAX, r1M) ==
               9U);

        // Exhaustive post-condition sweep: whenever m > 0, m <= d and
        // freeNow + m > reserve + emergNeed strictly holds.
        const uint64_t stalledVals[4] = {0ULL, 1ULL, 5ULL, 16ULL};
        for (uint32_t res = 0U; res <= 8U; res++) {
            for (uint32_t freeR = 0U; freeR <= 10U; freeR++) {
                for (uint32_t def = 0U; def <= 10U; def++) {
                    for (uint32_t em = 0U; em <= 1U; em++) {
                        for (size_t si = 0U; si < 4U; si++) {
                            uint32_t m =
                                HelixCollector_ComputeFinishGroupEarlyReclaim(
                                    def, freeR, res, em, stalledVals[si], r1M);
                            assert(m <= def);
                            if (m > 0U) {
                                assert(stalledVals[si] > 0ULL || freeR <= res);
                                assert((uint64_t)freeR + (uint64_t)m >
                                       (uint64_t)res + (uint64_t)em);
                            } else if (def > 0U && (stalledVals[si] > 0ULL ||
                                                    freeR <= res)) {
                                assert((uint64_t)freeR + (uint64_t)def <=
                                       (uint64_t)res + (uint64_t)em);
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. Real-heap early reclaim -> recycle as OLD/YOUNG -> parallel
    //    HELIX_TASK_OLD_MERGE_CARDS interleaving (unwritten zero-ghost check +
    //    concurrent mutator dirty-card preservation + surviving Old merge).
    {
        quiesceBgGcBegin();
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        scrubStackFrame();
        // Ensure Old GC auxiliary card tables are mapped.
        HelixCollector_CollectOld(&helixHeap, true);
        assert(HelixHeap_HasOldMetadata(&helixHeap));
        assert(helixHeap.oldGroupDrainCards != NULL);
        assert(helixHeap.oldGroupCardSnapshot != NULL);
        assert(helixHeap.oldGroupDeltaSnap != NULL);
        assert(helixHeap.oldDeltaCards != NULL);
        assert(atomic_load_explicit(&helixHeap.quarantineCap,
                                    memory_order_acquire) == 0U);

        HelixRegion *rEarly =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, true);
        HelixRegion *rEarlyYoung =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, true);
        HelixRegion *rLate =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, true);
        HelixRegion *rSurv =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, true);
        assert(rEarly != NULL && rEarlyYoung != NULL && rLate != NULL &&
               rSurv != NULL);
        uint32_t idEarly = rEarly->id;
        uint32_t idEarlyYoung = rEarlyYoung->id;
        uint32_t idLate = rLate->id;
        uint32_t idSurv = rSurv->id;
        assert(idEarly != idEarlyYoung && idEarly != idLate &&
               idEarly != idSurv && idEarlyYoung != idLate &&
               idEarlyYoung != idSurv && idLate != idSurv);

        size_t cardsPerRegion = helixHeap.regionSize >> HELIX_CARD_SHIFT;
        assert(cardsPerRegion >= 64U);
        size_t baseEarly = HelixHeap_CardIndex(
            &helixHeap, HelixRegion_Base(helixHeap.heapBase,
                                         helixHeap.regionShift, idEarly));
        size_t baseEarlyYoung = HelixHeap_CardIndex(
            &helixHeap, HelixRegion_Base(helixHeap.heapBase,
                                         helixHeap.regionShift, idEarlyYoung));
        size_t baseLate = HelixHeap_CardIndex(
            &helixHeap, HelixRegion_Base(helixHeap.heapBase,
                                         helixHeap.regionShift, idLate));
        size_t baseSurv = HelixHeap_CardIndex(
            &helixHeap, HelixRegion_Base(helixHeap.heapBase,
                                         helixHeap.regionShift, idSurv));

        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_seq_cst);

        // Defer all 3 evacuated source regions into HELIX_REGION_RECLAIMING,
        // mirroring Finish-Group-g STW.
        uint32_t deferIds[3] = {idEarly, idEarlyYoung, idLate};
        HelixHeap_DeferFreeOldBatchSTW(&helixHeap, deferIds, 3U);

        // Seed stale non-zero residues in all 6 card tables on every deferred
        // region (simulating previous-life dirty writes & frozen snapshots).
        for (uint32_t idx = 0U; idx < 3U; idx++) {
            size_t b = HelixHeap_CardIndex(
                &helixHeap,
                HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift,
                                 deferIds[idx]));
            memset(&helixHeap.cardTable[b], HELIX_CARD_DIRTY, cardsPerRegion);
            memset(&helixHeap.cardSnapshot[b], HELIX_CARD_YOUNG_ONLY,
                   cardsPerRegion);
            memset(&helixHeap.oldGroupDrainCards[b], HELIX_CARD_DIRTY,
                   cardsPerRegion);
            memset(&helixHeap.oldGroupCardSnapshot[b], HELIX_CARD_YOUNG_ONLY,
                   cardsPerRegion);
            HelixHeap_MarkOldDeltaCardRange(&helixHeap, b, cardsPerRegion);
            memset(&helixHeap.oldGroupDeltaSnap[b], HELIX_CARD_DIRTY,
                   cardsPerRegion);
            if (helixHeap.oldGroupDeltaBundleSnap.words != NULL &&
                cardsPerRegion > 0U) {
                for (size_t cb = b >> 6; cb <= ((b + cardsPerRegion - 1U) >> 6);
                     cb++) {
                    HelixBitmap_SetAtomic(&helixHeap.oldGroupDeltaBundleSnap,
                                          cb);
                }
            }
        }

        // Seed known cards on surviving Old region `idSurv`.
        memset(&helixHeap.cardTable[baseSurv], HELIX_CARD_CLEAN,
               cardsPerRegion);
        memset(&helixHeap.cardSnapshot[baseSurv], HELIX_CARD_CLEAN,
               cardsPerRegion);
        memset(&helixHeap.oldGroupDrainCards[baseSurv], HELIX_CARD_CLEAN,
               cardsPerRegion);
        memset(&helixHeap.oldGroupCardSnapshot[baseSurv], HELIX_CARD_CLEAN,
               cardsPerRegion);
        memset(&helixHeap.oldDeltaCards[baseSurv], HELIX_CARD_CLEAN,
               cardsPerRegion);
        memset(&helixHeap.oldGroupDeltaSnap[baseSurv], HELIX_CARD_CLEAN,
               cardsPerRegion);
        helixHeap.oldGroupDrainCards[baseSurv + 1U] = HELIX_CARD_DIRTY;
        helixHeap.oldGroupCardSnapshot[baseSurv + 2U] = HELIX_CARD_YOUNG_ONLY;
        helixHeap.oldGroupDeltaSnap[baseSurv + 3U] = HELIX_CARD_DIRTY;
        if (helixHeap.oldGroupDeltaBundleSnap.words != NULL) {
            HelixBitmap_SetAtomic(&helixHeap.oldGroupDeltaBundleSnap,
                                  (baseSurv + 3U) >> 6);
        }

        // Early prefix reclaim of `{idEarly, idEarlyYoung}` BEFORE
        // `OLD_MERGE_CARDS` (`idLate` stays RECLAIMING with dirty snapshots).
        HelixHeap_FinishDeferredReclaim(&helixHeap, deferIds, 2U, true);
        assert(atomic_load_explicit(&helixHeap.regions[idEarly].state,
                                    memory_order_acquire) == HELIX_REGION_FREE);
        assert(atomic_load_explicit(&helixHeap.regions[idEarlyYoung].state,
                                    memory_order_acquire) == HELIX_REGION_FREE);
        assert(atomic_load_explicit(&helixHeap.regions[idLate].state,
                                    memory_order_acquire) ==
               HELIX_REGION_RECLAIMING);
        for (size_t c = 0U; c < cardsPerRegion; c++) {
            assert(helixHeap.cardTable[baseEarly + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.cardSnapshot[baseEarly + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupDrainCards[baseEarly + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupCardSnapshot[baseEarly + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldDeltaCards[baseEarly + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupDeltaSnap[baseEarly + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.cardTable[baseEarlyYoung + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.cardSnapshot[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupDrainCards[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupCardSnapshot[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldDeltaCards[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupDeltaSnap[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
        }

        // Re-allocate `idEarly` as non-leaf OLD and `idEarlyYoung` as YOUNG
        // (draining any lower-ID free regions temporarily so both exact IDs are
        // actively scanned by `HELIX_TASK_OLD_MERGE_CARDS`).
        uint32_t tempCap = helixHeap.maxRegions + 4U;
        uint32_t *tempHeld = (uint32_t *)calloc(tempCap, sizeof(uint32_t));
        assert(tempHeld != NULL);
        uint32_t tempHeldCount = 0U;
        bool gotEarly = false;
        bool gotEarlyYoung = false;
        bool stashedEarlyYoung = false;
        while ((!gotEarly || (!gotEarlyYoung && !stashedEarlyYoung)) &&
               tempHeldCount < tempCap) {
            HelixRegionState wantSt =
                !gotEarly ? HELIX_REGION_OLD : HELIX_REGION_YOUNG;
            HelixRegion *allocR =
                HelixHeap_AllocRegion(&helixHeap, wantSt, 0, true);
            assert(allocR != NULL);
            if (allocR->id == idEarly && !gotEarly) {
                gotEarly = true;
            } else if (allocR->id == idEarlyYoung && !gotEarlyYoung) {
                if (wantSt != HELIX_REGION_YOUNG) {
                    // Re-mark as YOUNG after `idEarly` is obtained.
                    tempHeld[tempHeldCount++] = allocR->id;
                    stashedEarlyYoung = true;
                } else {
                    gotEarlyYoung = true;
                }
            } else {
                tempHeld[tempHeldCount++] = allocR->id;
            }
        }
        if (!gotEarlyYoung) {
            // idEarlyYoung was grabbed while hunting idEarly; release & re-grab
            // directly as YOUNG.
            for (uint32_t k = 0U; k < tempHeldCount; k++) {
                if (tempHeld[k] == idEarlyYoung) {
                    HelixHeap_DeferFreeOldBatchSTW(&helixHeap, &tempHeld[k],
                                                   1U);
                    HelixHeap_FinishDeferredReclaim(&helixHeap, &tempHeld[k],
                                                    1U, true);
                    tempHeld[k] = tempHeld[--tempHeldCount];
                    break;
                }
            }
            while (!gotEarlyYoung && tempHeldCount < tempCap) {
                HelixRegion *allocR = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_YOUNG, 0, true);
                assert(allocR != NULL);
                if (allocR->id == idEarlyYoung) {
                    gotEarlyYoung = true;
                } else {
                    tempHeld[tempHeldCount++] = allocR->id;
                }
            }
        }
        assert(gotEarly && gotEarlyYoung);
        assert(atomic_load_explicit(&helixHeap.regions[idEarly].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[idEarly],
                                    HELIX_REGION_FLAG_LEAF));
        assert(atomic_load_explicit(&helixHeap.regions[idEarlyYoung].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG);

        // 2a. Unwritten recycled regions: run parallel OLD_MERGE_CARDS and
        //     verify zero ghost-card resurrection on both `idEarly` (OLD) and
        //     `idEarlyYoung` (YOUNG), while `idSurv` merges cleanly.
        size_t mergeCards = HelixHeap_CommittedCards(&helixHeap);
        HelixHeap_RunParallelTask(&helixHeap, HELIX_TASK_OLD_MERGE_CARDS,
                                  mergeCards, false);
        for (size_t c = 0U; c < cardsPerRegion; c++) {
            assert(helixHeap.cardTable[baseEarly + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldDeltaCards[baseEarly + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.cardTable[baseEarlyYoung + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldDeltaCards[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
        }
        assert(helixHeap.oldDeltaCards[baseSurv + 1U] == HELIX_CARD_DIRTY);
        assert(helixHeap.cardTable[baseSurv + 1U] == HELIX_CARD_YOUNG_ONLY);
        assert(helixHeap.oldGroupDrainCards[baseSurv + 1U] == HELIX_CARD_CLEAN);
        assert(helixHeap.cardTable[baseSurv + 2U] == HELIX_CARD_YOUNG_ONLY);
        assert(helixHeap.oldDeltaCards[baseSurv + 2U] == HELIX_CARD_CLEAN);
        assert(helixHeap.oldGroupCardSnapshot[baseSurv + 2U] ==
               HELIX_CARD_CLEAN);
        assert(helixHeap.oldGroupDeltaSnap[baseSurv + 3U] == HELIX_CARD_CLEAN);
        assert(helixHeap.cardTable[baseSurv + 3U] == HELIX_CARD_CLEAN);

        // 2b. Freshly dirtied recycled region + concurrent mutator writer vs
        //     parallel OLD_MERGE_CARDS (TSan race-freedom & zero downgrade).
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.cardTable[baseEarly + 0U],
            HELIX_CARD_DIRTY, memory_order_release);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.cardTable[baseEarly + 7U],
            HELIX_CARD_DIRTY, memory_order_release);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap
                                  .cardTable[baseEarly + cardsPerRegion - 1U],
                              HELIX_CARD_DIRTY, memory_order_release);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.cardTable[baseEarlyYoung + 5U],
            HELIX_CARD_DIRTY, memory_order_release);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        Test97CardWriterArgs wArgs;
        wArgs.cardTable = helixHeap.cardTable;
        wArgs.baseCard = baseEarly;
        wArgs.cardCount = cardsPerRegion;
        atomic_init(&wArgs.started, false);
        atomic_init(&wArgs.stop, false);
        atomic_init(&wArgs.writes, 0ULL);
        pthread_t writerTid;
        int createRc = pthread_create(&writerTid, NULL,
                                      test97ConcurrentCardWriter, &wArgs);
        assert(createRc == 0);
        while (!atomic_load_explicit(&wArgs.started, memory_order_acquire)) {
            thread_yield();
        }
        for (int iter = 0; iter < 8; iter++) {
            HelixHeap_RunParallelTask(&helixHeap, HELIX_TASK_OLD_MERGE_CARDS,
                                      mergeCards, false);
        }
        atomic_store_explicit(&wArgs.stop, true, memory_order_release);
        int joinRc = pthread_join(writerTid, NULL);
        assert(joinRc == 0);
        assert(atomic_load_explicit(&wArgs.writes, memory_order_acquire) >
               0ULL);
#else
        for (size_t c = 2U; c < cardsPerRegion && c < 64U; c += 2U) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.cardTable[baseEarly + c],
                HELIX_CARD_DIRTY, memory_order_relaxed);
        }
        HelixHeap_RunParallelTask(&helixHeap, HELIX_TASK_OLD_MERGE_CARDS,
                                  mergeCards, false);
#endif

        assert(helixHeap.cardTable[baseEarly + 0U] == HELIX_CARD_DIRTY);
        assert(helixHeap.cardTable[baseEarly + 7U] == HELIX_CARD_DIRTY);
        assert(helixHeap.cardTable[baseEarly + cardsPerRegion - 1U] ==
               HELIX_CARD_DIRTY);
        assert(helixHeap.cardTable[baseEarlyYoung + 5U] == HELIX_CARD_DIRTY);
        for (size_t c = 2U; c < cardsPerRegion && c < 64U; c += 2U) {
            assert(helixHeap.cardTable[baseEarly + c] == HELIX_CARD_DIRTY);
        }
        for (size_t c = 1U; c < cardsPerRegion && c < 64U; c += 2U) {
            if (c != 7U && c != cardsPerRegion - 1U) {
                assert(helixHeap.cardTable[baseEarly + c] == HELIX_CARD_CLEAN);
            }
        }
        for (size_t c = 0U; c < cardsPerRegion; c++) {
            if (c != 5U) {
                assert(helixHeap.cardTable[baseEarlyYoung + c] ==
                       HELIX_CARD_CLEAN);
            }
            assert(helixHeap.oldDeltaCards[baseEarly + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldDeltaCards[baseEarlyYoung + c] ==
                   HELIX_CARD_CLEAN);
        }

        // Reclaim suffix `idLate` AFTER `OLD_MERGE_CARDS` and verify all 6
        // card tables on `idLate` are now zero.
        HelixHeap_FinishDeferredReclaim(&helixHeap, &deferIds[2], 1U, true);
        assert(atomic_load_explicit(&helixHeap.regions[idLate].state,
                                    memory_order_acquire) == HELIX_REGION_FREE);
        for (size_t c = 0U; c < cardsPerRegion; c++) {
            assert(helixHeap.cardTable[baseLate + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.cardSnapshot[baseLate + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldDeltaCards[baseLate + c] == HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupDrainCards[baseLate + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupCardSnapshot[baseLate + c] ==
                   HELIX_CARD_CLEAN);
            assert(helixHeap.oldGroupDeltaSnap[baseLate + c] ==
                   HELIX_CARD_CLEAN);
        }

        // Return all test-allocated regions through deferred Old reclaim so
        // every auxiliary card slice (including `idSurv`'s `oldDeltaCards`) is
        // scrubbed clean.
        uint32_t *cleanupIds =
            (uint32_t *)calloc(tempHeldCount + 3U, sizeof(uint32_t));
        assert(cleanupIds != NULL);
        uint32_t cleanupCount = 0U;
        cleanupIds[cleanupCount++] = idEarly;
        cleanupIds[cleanupCount++] = idEarlyYoung;
        cleanupIds[cleanupCount++] = idSurv;
        for (uint32_t k = 0U; k < tempHeldCount; k++) {
            cleanupIds[cleanupCount++] = tempHeld[k];
        }
        HelixHeap_DeferFreeOldBatchSTW(&helixHeap, cleanupIds, cleanupCount);
        HelixHeap_FinishDeferredReclaim(&helixHeap, cleanupIds, cleanupCount,
                                        true);
        free(cleanupIds);
        free(tempHeld);
        assert(helixHeap.reclaimingDeferredCount == 0U);
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_release);
        quiesceBgGcEnd();
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // 3. End-to-end multi-group `HelixCollector_CollectOld` exercising the live
    //    Finish-Group-g early-reclaim path with depleted emergency reserve and
    //    active stalled pressure, verifying cross-group + Old->Young liveness
    //    and emergency refill.
    {
        quiesceBgGcBegin();
        atomic_store_explicit(&test97Roots[0], 0U, memory_order_release);
        atomic_store_explicit(&test97Roots[1], 0U, memory_order_release);
        atomic_store_explicit(&test97Roots[2], 0U, memory_order_release);
        scalanative_GC_add_roots(&test97Roots[0], &test97Roots[3]);

        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        scrubStackFrame();

        test97PopulateMultiGroupGraph(14U);
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        // Drop interleaved Old siblings now that all nodes reside in Old
        // regions (~50% liveness per region -> guaranteed Phase 4 group evac).
        atomic_store_explicit(&test97Roots[2], 0U, memory_order_release);
        test97AttachYoungChild();
        scrubStackFrame();

        // Deplete emergency reserve cleanly & raise stalledMutators so
        // Finish-Group-g enters the early-reclaim + emergency-refill path.
        uint32_t oldReserve = atomic_exchange_explicit(
            &helixHeap.emergencyRegionId, UINT32_MAX, memory_order_acq_rel);
        assert(oldReserve != UINT32_MAX);
        atomic_store_explicit(&helixHeap.emergencyClaimed, true,
                              memory_order_release);
        HelixHeap_FreeRegion(&helixHeap, oldReserve);
        atomic_fetch_add_explicit(&helixHeap.stalledMutators, 1ULL,
                                  memory_order_acq_rel);

        uint64_t reclaimBatchesBefore = atomic_load_explicit(
            &helixHeap.reclaimStreamBatches, memory_order_acquire);
        atomic_store_explicit(
            &helixHeap.taskSkewReports[HELIX_TASK_OLD_MERGE_CARDS]
                 .lastWorkTotal,
            0ULL, memory_order_release);

        bool prevVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                               memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);
        bool ranOld = HelixCollector_CollectOld(&helixHeap, true);
        assert(ranOld);

        // Non-vacuity: confirm Phase 4 actually evacuated & merged cards and
        // reclaimed Old source regions across Finish-Group-g.
        assert(atomic_load_explicit(&helixHeap.reclaimStreamBatches,
                                    memory_order_acquire) >
               reclaimBatchesBefore);
        assert(atomic_load_explicit(
                   &helixHeap.taskSkewReports[HELIX_TASK_OLD_MERGE_CARDS]
                        .lastWorkTotal,
                   memory_order_acquire) > 0ULL);

        atomic_fetch_sub_explicit(&helixHeap.stalledMutators, 1ULL,
                                  memory_order_acq_rel);
        assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                    memory_order_acquire) == 0ULL);
        assert(atomic_load_explicit(&helixHeap.emergencyRegionId,
                                    memory_order_acquire) != UINT32_MAX);
        assert(!atomic_load_explicit(&helixHeap.emergencyClaimed,
                                     memory_order_acquire));
        assert(helixHeap.reclaimingDeferredCount == 0U);

        test97VerifyMultiGroupGraph();
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        test97VerifyMultiGroupGraph();

        const char *verifyErr = NULL;
        HelixSynchronizer_AcquireBlocking(true);
        bool verifyOk = HelixVerify_CheckSTWEx(
            &helixHeap, HELIX_VERIFY_FINISH_GROUP, HELIX_CSET_OLD,
            HELIX_CYCLE_PIN_OLD_GROUP, false, &verifyErr);
        HelixSynchronizer_Release(true);
        if (!verifyOk) {
            fprintf(stderr, "FAIL [Test 97.3]: HelixVerify failed: %s\n",
                    verifyErr != NULL ? verifyErr : "(null)");
            abort();
        }
        HelixVerify_SetEnabled(&helixHeap, prevVerify);

        atomic_store_explicit(&test97Roots[0], 0U, memory_order_release);
        atomic_store_explicit(&test97Roots[1], 0U, memory_order_release);
        scalanative_GC_remove_roots(&test97Roots[0], &test97Roots[3]);
        quiesceBgGcEnd();
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 97] PASS (Finish-Group-g early prefix reclaim formula, "
           "zero ghost cards, concurrent OLD_MERGE_CARDS TSan safety, and "
           "multi-group emergency refill OK)\n");
}

// =============================================================================
// Test 101: Page-Centric Cross-Object Edge Buffer (`SINGLE|rep` Self-Upgrade,
// Small `<16` Object[] Buffering, CRDT Precision) & Bounded Span-Ring /
// Strip-Mined Large-Array Mutator Assist When `satbQueue` Is Empty
// =============================================================================
static bool test101CrdtHasRegion(const HelixCRDT *crdt, size_t cardIdx,
                                 uint32_t targetRegion) {
    uint32_t entry = HelixCRDT_Load(crdt, cardIdx);
    if (entry == HELIX_CRDT_OVERFLOW) {
        return true;
    }
    uint32_t enc = targetRegion + 1U;
    return ((entry & 0xFFFFU) == enc) || ((entry >> 16) == enc);
}

static ArrayHeader *test101AllocObjArray(size_t len) {
    size_t bytes = sizeof(ArrayHeader) + len * sizeof(HelixRef_t);
    ArrayHeader *ah = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, len, sizeof(HelixRef_t));
    assert(ah != NULL);
    ah->length = (int32_t)len;
    ah->stride = (int32_t)sizeof(HelixRef_t);
    (void)bytes;
    return ah;
}

static _Atomic(uintptr_t) test101Roots[8];

NOINLINE void test_page_centric_edge_buf_and_span_ring_assist(void) {
    printf("[Test 101] Page-Centric Cross-Object Edge Buffer, SINGLE|rep "
           "Self-Upgrade & Bounded Span-Ring / Array-Slice Assist...\n");

    // -------------------------------------------------------------------------
    // 1. Unit check: `HelixSpanRingPool_TryPopOne` (SPMC 1-item pop + overflow
    //    FIFO 1-item pop without over-stealing) & owner 16-span ownSpmc reclaim
    // -------------------------------------------------------------------------
    {
        HelixSpanRingPool *pool = HelixSpanRingPool_Create();
        assert(pool != NULL);
        HelixSpanLocal owner;
        HelixSpanLocal_InitAttached(&owner, pool, 0);

        // Push 70 spans: triggers delayed spill (`64 -> 16`) into own SPMC slot
        // 0 with oldest 16 spans `[100..115]`.
        for (uint32_t i = 0U; i < 70U; i++) {
            HelixSpanLocal_Push(&owner, 100U + i);
        }
        assert(owner.mayHaveOwnSpill);

        // Unattached mutator assist pops exactly ONE oldest span (100) from
        // SPMC slot 0 without touching the other 15.
        uint32_t popped = 0U;
        assert(HelixSpanRingPool_TryPopOne(pool, &popped));
        assert(popped == 100U);

        // Owner reclaims all remaining 15 self-spilled spans `[101..115]` in a
        // SINGLE CAS and clears `mayHaveOwnSpill` immediately.
        uint32_t firstOwn = 0U;
        assert(HelixSpanLocal_Pop(&owner, &firstOwn));
        assert(firstOwn == 101U);
        assert(!owner.mayHaveOwnSpill);
        for (uint32_t exp = 102U; exp < 170U; exp++) {
            uint32_t got = 0U;
            assert(HelixSpanLocal_Pop(&owner, &got));
            assert(got == exp);
        }
        assert(!HelixSpanLocal_Pop(&owner, &popped));

        // Overflow single-element FIFO pop: push 5 spans into overflow, pop 1
        // at a time via `TryPopOne`, verifying strict FIFO and exact count.
        uint32_t ovSpans[5] = {501U, 502U, 503U, 504U, 505U};
        helixSpanOverflowPushArray(pool, ovSpans, 5U);
        assert(atomic_load_explicit(&pool->overflowCount,
                                    memory_order_acquire) == 5U);
        for (uint32_t i = 0U; i < 5U; i++) {
            uint32_t got = 0U;
            assert(HelixSpanRingPool_TryPopOne(pool, &got));
            assert(got == ovSpans[i]);
            assert(atomic_load_explicit(&pool->overflowCount,
                                        memory_order_acquire) ==
                   (size_t)(4U - i));
        }
        assert(!HelixSpanRingPool_TryPopOne(pool, &popped));
        assert(HelixSpanRingPool_IsEmpty(pool));
        HelixSpanRingPool_Destroy(pool);
    }

    // -------------------------------------------------------------------------
    // 2. `sweepOldSpan` SINGLE|rep same-span sibling self-upgrade BEFORE
    //    CAS(SINGLE -> IDLE), small `<16` Object[] buffering, Young CSet
    //    handoff & CRDT cross-region card recording
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test101Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test101Roots[0], &test101Roots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    scrubStackFrame();

    // Allocate `rep`, `sibling`, and an 8-element `Object[]` (`< 16`)
    // consecutively in the same TLAB so `rep` and `sibling` share the exact
    // same 8 KiB span once promoted to Old, while `targetOld` / `targetOld2`
    // sit in a distinct Old region.
    TestNode *rep = allocNode(10101ULL);
    TestNode *sibling = allocNode(10102ULL);
    ArrayHeader *smallArr = test101AllocObjArray(8U);
    atomic_store_explicit(&test101Roots[0], (uintptr_t)rep,
                          memory_order_release);
    atomic_store_explicit(&test101Roots[1], (uintptr_t)sibling,
                          memory_order_release);
    atomic_store_explicit(&test101Roots[2], (uintptr_t)smallArr,
                          memory_order_release);
    // Promote first wave into Old Region A.
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    rep = (TestNode *)atomic_load_explicit(&test101Roots[0],
                                           memory_order_acquire);
    sibling = (TestNode *)atomic_load_explicit(&test101Roots[1],
                                               memory_order_acquire);
    smallArr = (ArrayHeader *)atomic_load_explicit(&test101Roots[2],
                                                   memory_order_acquire);
    uint32_t regA = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rep);
    assert(atomic_load_explicit(&helixHeap.regions[regA].state,
                                memory_order_acquire) == HELIX_REGION_OLD);

    // Fill Old Region A's remaining copy slot by resetting activeOldCopyPool so
    // `targetOld` and `targetOld2` land in a DIFFERENT Old Region B (`regB !=
    // regA`).
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    TestNode *targetOld = allocNode(10103ULL);
    TestNode *targetOld2 = allocNode(10104ULL);
    atomic_store_explicit(&test101Roots[3], (uintptr_t)targetOld,
                          memory_order_release);
    atomic_store_explicit(&test101Roots[4], (uintptr_t)targetOld2,
                          memory_order_release);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    rep = (TestNode *)atomic_load_explicit(&test101Roots[0],
                                           memory_order_acquire);
    sibling = (TestNode *)atomic_load_explicit(&test101Roots[1],
                                               memory_order_acquire);
    smallArr = (ArrayHeader *)atomic_load_explicit(&test101Roots[2],
                                                   memory_order_acquire);
    targetOld = (TestNode *)atomic_load_explicit(&test101Roots[3],
                                                 memory_order_acquire);
    targetOld2 = (TestNode *)atomic_load_explicit(&test101Roots[4],
                                                  memory_order_acquire);
    uint32_t regB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)targetOld);
    uint32_t regB2 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)targetOld2);
    assert(regB != regA && regB2 != regA);
    assert(atomic_load_explicit(&helixHeap.regions[regB].state,
                                memory_order_acquire) == HELIX_REGION_OLD);

    // Ensure `rep` and `sibling` are truly in the exact same 8 KiB span!
    uint32_t spanRep = HelixHeap_SpanIndex(&helixHeap, (uintptr_t)rep);
    uint32_t spanSib = HelixHeap_SpanIndex(&helixHeap, (uintptr_t)sibling);
    assert(spanRep == spanSib);

    // Allocate a fresh Young object `yObj` referenced by `sibling->aux`.
    TestNode *yObj = allocNode(10105ULL);
    atomic_store_explicit(&test101Roots[5], (uintptr_t)yObj,
                          memory_order_release);
    uint32_t regY = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yObj);
    assert(atomic_load_explicit(&helixHeap.regions[regY].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    // Wire graph:
    //   rep->next     = sibling   (SAME 8 KiB span! Must trigger SINGLE->MULTI)
    //   rep->aux      = smallArr  (small 8-elem Object[], < 16 threshold)
    //   sibling->next = targetOld (cross-region Old->Old, regA -> regB)
    //   sibling->aux  = yObj      (Old->Young handoff into oldMarkYoungQueue)
    //   smallArr[3]   = targetOld2 (cross-region Old->Old via <16 array tail)
    helixRawStoreField(&rep->next, sibling);
    helixRawStoreField(&rep->aux, smallArr);
    helixRawStoreField(&sibling->next, targetOld);
    helixRawStoreField(&sibling->aux, yObj);
    HelixRef_t *smallElems = (HelixRef_t *)(smallArr + 1);
    helixRawStoreField(&smallElems[3], targetOld2);

    // Set up clean Old Phase 1 mark metadata (bitmaps + CRDT + spanQueueState +
    // oldSpanRing) and seed ONLY `rep` as `SINGLE|rep` in `oldSpanRing`.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    HelixBitmap_ClearAll(&helixHeap.liveBitmap);
    HelixBitmap_ClearAll(&helixHeap.scannedBitmap);
    HelixCRDT_ClearAll(&helixHeap.crdt);
    memset(helixHeap.spanQueueState, 0,
           helixHeap.spanCount * sizeof(_Atomic(uint16_t)));
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixArraySliceQueue_Clear(&helixHeap.oldMarkArraySliceQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t r = 0U; r < committed; r++) {
        uintptr_t top = atomic_load_explicit(&helixHeap.regions[r].top,
                                             memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[r].tams, top,
                              memory_order_release);
        if (atomic_load_explicit(&helixHeap.regions[r].state,
                                 memory_order_acquire) == HELIX_REGION_OLD) {
            HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, r);
        }
    }

    size_t gRep = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)rep);
    size_t gSib = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)sibling);
    size_t gArr = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)smallArr);
    size_t gT1 = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)targetOld);
    size_t gT2 = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)targetOld2);
    assert(HelixBitmap_SetAtomicSeqCst(&helixHeap.liveBitmap, gRep));
    uint16_t singleWord = (uint16_t)(HELIX_SPAN_STATE_SINGLE |
                                     (uint16_t)(gRep & HELIX_SPAN_REP_MASK));
    atomic_store_explicit(&helixHeap.spanQueueState[spanRep], singleWord,
                          memory_order_release);
    HelixSpanRingPool_PushOne(helixHeap.oldSpanRing, spanRep);

    // Run single-worker mark (exercises `sweepOldSpan` SINGLE|rep -> edgeBuf
    // drain -> same-span MULTI self-upgrade -> small `<16` Object[] buffering).
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                        /*recordCRDT=*/true, /*allowObjectTracer=*/false,
                        /*pinConservative=*/false, /*isConcurrent=*/false,
                        /*isParallel=*/false);

    // Every transitive target MUST be live, `spanRep` MUST be IDLE with both
    // `rep` and `sibling` scanned, and BOTH cross-region CRDT cards MUST exist.
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gRep));
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gSib));
    assert(HelixBitmap_Test(&helixHeap.scannedBitmap, gRep));
    assert(HelixBitmap_Test(&helixHeap.scannedBitmap, gSib));
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gArr));
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gT1));
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gT2));
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yObj)));
    assert((atomic_load_explicit(&helixHeap.spanQueueState[spanRep],
                                 memory_order_acquire) &
            HELIX_SPAN_STATE_MASK) == HELIX_SPAN_STATE_IDLE);
    assert(test101CrdtHasRegion(
        &helixHeap.crdt,
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&sibling->next), regB));
    assert(test101CrdtHasRegion(
        &helixHeap.crdt,
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&smallElems[3]), regB2));

    // -------------------------------------------------------------------------
    // 3. `assistOldMarkSlice` (`HelixAssist_TryHelpActiveGC` &
    //    `HelixAssist_HelpWithinBudget`) with EMPTY `satbQueue` and a 32768-
    //    element Old/Humongous `Object[]` in `oldSpanRing`: verifies bounded
    //    strip-mining (`<= 2048` elems per slice) and CRDT recording!
    // -------------------------------------------------------------------------
    const size_t hugeLen = 32768U;
    ArrayHeader *hugeArr = test101AllocObjArray(hugeLen);
    atomic_store_explicit(&test101Roots[6], (uintptr_t)hugeArr,
                          memory_order_release);
    uint32_t regHuge = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hugeArr);
    HelixRegionState hugeSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[regHuge].state, memory_order_acquire);
    if (hugeSt == HELIX_REGION_YOUNG || hugeSt == HELIX_REGION_YOUNG_SURVIVOR) {
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        hugeArr = (ArrayHeader *)atomic_load_explicit(&test101Roots[6],
                                                      memory_order_acquire);
        targetOld = (TestNode *)atomic_load_explicit(&test101Roots[3],
                                                     memory_order_acquire);
        targetOld2 = (TestNode *)atomic_load_explicit(&test101Roots[4],
                                                      memory_order_acquire);
        regHuge = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hugeArr);
        regB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)targetOld);
        regB2 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)targetOld2);
    }
    hugeSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[regHuge].state, memory_order_acquire);
    assert(hugeSt == HELIX_REGION_OLD ||
           hugeSt == HELIX_REGION_HUMONGOUS_START);
    assert(regHuge != regB && regHuge != regB2);

    HelixRef_t *hugeElems = (HelixRef_t *)(hugeArr + 1);
    helixRawStoreField(&hugeElems[10], targetOld);
    helixRawStoreField(&hugeElems[30000], targetOld2);

    // Reset mark state with EMPTY `satbQueue` and seed ONLY `hugeArr`'s span.
    committed = HelixHeap_CommittedRegions(&helixHeap);
    HelixBitmap_ClearAll(&helixHeap.liveBitmap);
    HelixBitmap_ClearAll(&helixHeap.scannedBitmap);
    HelixCRDT_ClearAll(&helixHeap.crdt);
    memset(helixHeap.spanQueueState, 0,
           helixHeap.spanCount * sizeof(_Atomic(uint16_t)));
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixArraySliceQueue_Clear(&helixHeap.oldMarkArraySliceQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t r = 0U; r < committed; r++) {
        uintptr_t top = atomic_load_explicit(&helixHeap.regions[r].top,
                                             memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[r].tams, top,
                              memory_order_release);
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[r].state, memory_order_acquire);
        if (st == HELIX_REGION_OLD || st == HELIX_REGION_HUMONGOUS_START) {
            HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, r);
        }
    }

    size_t gHuge = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)hugeArr);
    gT1 = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)targetOld);
    gT2 = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)targetOld2);
    uint32_t spanHuge = HelixHeap_SpanIndex(&helixHeap, (uintptr_t)hugeArr);
    assert(HelixBitmap_SetAtomicSeqCst(&helixHeap.liveBitmap, gHuge));
    atomic_store_explicit(&helixHeap.spanQueueState[spanHuge],
                          (uint16_t)(HELIX_SPAN_STATE_SINGLE |
                                     (uint16_t)(gHuge & HELIX_SPAN_REP_MASK)),
                          memory_order_release);
    HelixSpanRingPool_PushOne(helixHeap.oldSpanRing, spanHuge);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));

    // Open Old Phase 1 assist gate and invoke `HelixAssist_TryHelpActiveGC`.
    // Reset leaky-bucket CPU window so the single-slice assist always runs, and
    // leave the thread counts unresolved so that there is always one slot, even
    // on a host under CPU pressure.
    bool resolved = atomic_exchange_explicit(&helixHeap.threadCountsResolved,
                                             false, memory_order_acq_rel);
    atomic_store_explicit(&helixHeap.assistWindowState, 0ULL,
                          memory_order_relaxed);
    HelixAssist_OpenOldMark(&helixHeap);
    bool helped1 = HelixAssist_TryHelpActiveGC(&helixHeap);
    assert(helped1);

    // Proof of bounded TTSP strip-mining:
    //   - First 2048 elements scanned -> `hugeElems[10]` (`targetOld`) marked +
    //     CRDT recorded!
    //   - Tail `[2048, 32768)` pushed to `oldMarkArraySliceQueue` (NOT scanned
    //     synchronously -> `hugeElems[30000]` (`targetOld2`) is NOT yet
    //     marked!).
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gT1));
    assert(test101CrdtHasRegion(
        &helixHeap.crdt,
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hugeElems[10]), regB));
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap, gT2));
    assert(HelixArraySliceQueue_Count(&helixHeap.oldMarkArraySliceQueue) == 1U);

    // Now invoke `HelixAssist_HelpWithinBudget` (`GC.frameHint` path) to drain
    // the strip-mined array slice in bounded `<= 2048`-element slices.
    for (int iter = 0; iter < 32 && HelixArraySliceQueue_Count(
                                        &helixHeap.oldMarkArraySliceQueue) > 0U;
         iter++) {
        atomic_store_explicit(&helixHeap.assistWindowState, 0ULL,
                              memory_order_relaxed);
        uint32_t slices = HelixAssist_HelpWithinBudget(&helixHeap, 5000ULL);
        assert(slices > 0U);
    }
    atomic_store_explicit(&helixHeap.threadCountsResolved, resolved,
                          memory_order_release);
    HelixAssist_CloseOldMark(&helixHeap);
    assert(HelixArraySliceQueue_Count(&helixHeap.oldMarkArraySliceQueue) == 0U);
    assert(HelixBitmap_Test(&helixHeap.liveBitmap, gT2));
    assert(test101CrdtHasRegion(
        &helixHeap.crdt,
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hugeElems[30000]), regB2));
    assert(atomic_load_explicit(&helixHeap.oldMarkAssistInFlight,
                                memory_order_acquire) == 0);

    // Clean up test roots and run full verified Old GC cycle end-to-end.
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixVerify_SetEnabled(&helixHeap, prevVerify);

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test101Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test101Roots[0], &test101Roots[8]);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 101] PASS (TryPopOne SPMC+overflow, ownSpmc 16-batch "
           "reclaim, SINGLE|rep same-span edgeBuf self-upgrade, <16 Object[] "
           "buffering, CRDT precision & bounded span/array-slice assist OK)\n");
}

// =============================================================================
// Test 102: Zero-ABI-Bloat Register-Inline 5-Slot RTTI Reference Bitmap
// =============================================================================
typedef struct Test102MixedObj {
    ObjectHeader header;
    HelixRef_t slots[5];
} Test102MixedObj;

typedef struct Test102PureObj {
    ObjectHeader header;
    uint64_t payload0;
    uint64_t payload1;
} Test102PureObj;

typedef struct Test102WideFallbackObj {
    ObjectHeader header;
    uintptr_t wideRef0;
    uint64_t scalar1;
} Test102WideFallbackObj;

static _Atomic(uintptr_t) test102Roots[8];
static const HelixRef_t test102ScalarSentinel1 = (HelixRef_t)0x5A5A1234U;
static const HelixRef_t test102ScalarSentinel3 = (HelixRef_t)0x3C3C9876U;

static NOINLINE void test102AllocHolder(void) {
    size_t sz = Helix_AlignUp(sizeof(ArrayHeader) + 4U * sizeof(HelixRef_t),
                              HELIX_ALLOC_ALIGNMENT);
    ArrayHeader *holder =
        (ArrayHeader *)HelixHeap_AllocSmall(&helixHeap, objArrayRtti, sz);
    assert(holder != NULL);
    holder->length = 4;
    holder->stride = (int32_t)sizeof(HelixRef_t);
    atomic_store_explicit(&test102Roots[0], (uintptr_t)holder,
                          memory_order_release);
}

static NOINLINE void test102SeedObjects(Rtti *pureRtti, Rtti *mixedRtti,
                                        Rtti *legacyWideRtti) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test102Roots[0], memory_order_acquire);
    assert(holder != NULL);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    size_t pureSz =
        Helix_AlignUp(sizeof(Test102PureObj), HELIX_ALLOC_ALIGNMENT);
    Test102PureObj *pureObj =
        (Test102PureObj *)HelixHeap_AllocSmall(&helixHeap, pureRtti, pureSz);
    assert(pureObj != NULL);
    pureObj->payload0 = 0xDEADBEEFCAFEBABEULL;
    pureObj->payload1 = 0x0123456789ABCDEFULL;

    TestNode *t0 = allocNode(10200);
    TestNode *t2 = allocNode(10202);
    TestNode *t4 = allocNode(10204);
    TestNode *tw = allocNode(10299);
    assert(t0 != NULL && t2 != NULL && t4 != NULL && tw != NULL);

    size_t mixedSz =
        Helix_AlignUp(sizeof(Test102MixedObj), HELIX_ALLOC_ALIGNMENT);
    Test102MixedObj *mixed =
        (Test102MixedObj *)HelixHeap_AllocSmall(&helixHeap, mixedRtti, mixedSz);
    assert(mixed != NULL);
    HelixSlot_Store(&mixed->slots[0], false, (uintptr_t)t0,
                    memory_order_release);
    HelixSlot_Store(&mixed->slots[2], false, (uintptr_t)t2,
                    memory_order_release);
    HelixSlot_Store(&mixed->slots[4], false, (uintptr_t)t4,
                    memory_order_release);
    // Deliberately populate non-ref slots 1 & 3 with distinct non-zero bit
    // patterns that must remain untouched.
    mixed->slots[1] = test102ScalarSentinel1;
    mixed->slots[3] = test102ScalarSentinel3;

    size_t wideSz =
        Helix_AlignUp(sizeof(Test102WideFallbackObj), HELIX_ALLOC_ALIGNMENT);
    Test102WideFallbackObj *wideObj =
        (Test102WideFallbackObj *)HelixHeap_AllocSmall(&helixHeap,
                                                       legacyWideRtti, wideSz);
    assert(wideObj != NULL);
    HelixSlot_Store(&wideObj->wideRef0, true, (uintptr_t)tw,
                    memory_order_release);
    wideObj->scalar1 = 0xCAFEBABE11223344ULL;

    HelixSlot_Store(&hSlots[0], false, (uintptr_t)pureObj,
                    memory_order_release);
    HelixSlot_Store(&hSlots[1], false, (uintptr_t)mixed, memory_order_release);
    HelixSlot_Store(&hSlots[2], false, (uintptr_t)wideObj,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)hSlots,
                                3U * sizeof(HelixRef_t));
}

static NOINLINE void test102AttachYoungTarget(void) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test102Roots[0], memory_order_acquire);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);
    Test102MixedObj *mixedAfter = (Test102MixedObj *)HelixSlot_Load(
        &hSlots[1], false, memory_order_acquire);
    TestNode *freshY = allocNode(10255);
    assert(freshY != NULL);
    HelixSlot_Store(&mixedAfter->slots[2], false, (uintptr_t)freshY,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&mixedAfter->slots[2],
                                sizeof(HelixRef_t));
}

static NOINLINE uintptr_t test102ReadMixedAddrObf(uintptr_t obfMask) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test102Roots[0], memory_order_acquire);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);
    return HelixSlot_Load(&hSlots[1], false, memory_order_acquire) ^ obfMask;
}

NOINLINE void test_rtti_inline_ref_bitmap(void) {
    printf("[Test 102] Register-inline 5-slot RTTI reference bitmap, guards & "
           "Young/Old zero-chase scanning...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    // 1. Pure predicate & guard contract checks across all 32 masks and high
    //    16-bit classKey values (without touching refFieldOffsets!).
    for (uint32_t m = 0U; m < 32U; m++) {
        int32_t classKey = (int32_t)((0xA500U | m) << RTTI_CLASS_KEY_SHIFT);
        int32_t encoded = classKey | RTTI_FLAG_HAS_INLINE_REF_MAP |
                          (int32_t)(m << RTTI_INLINE_REF_SLOT_SHIFT);
        assert(HelixRtti_HasInlineRefMap(encoded));
        assert(HelixRtti_InlineRefSlotMask(encoded) == m);
        assert(((uint32_t)encoded >> RTTI_CLASS_KEY_SHIFT) == (0xA500U | m));

        // Guard rejection on interface, array, and conservative-field classes.
        assert(!HelixRtti_HasInlineRefMap(encoded | RTTI_FLAG_IS_INTERFACE));
        assert(!HelixRtti_HasInlineRefMap(encoded | RTTI_FLAG_IS_ARRAY));
        assert(!HelixRtti_HasInlineRefMap(encoded |
                                          RTTI_FLAG_HAS_CONSERVATIVE_FIELDS));
        // Legacy RTTI with bit 10 clear must never take the inline fast path.
        assert(!HelixRtti_HasInlineRefMap(
            classKey | (int32_t)(m << RTTI_INLINE_REF_SLOT_SHIFT)));
    }

    // 2. Zero-chase `HelixObject_IsPointerFree` & `HelixObject_HasRawPtrFields`
    //    with `refFieldOffsets == NULL` (would fault or fail if chased).
    static Rtti pureRtti;
    memset(&pureRtti, 0, sizeof(pureRtti));
    pureRtti.size = (int32_t)sizeof(Test102PureObj);
    pureRtti.refFieldOffsets = NULL;
    pureRtti.rt.flags = (int32_t)(0x1234U << RTTI_CLASS_KEY_SHIFT) |
                        RTTI_FLAG_HAS_INLINE_REF_MAP;
    assert(HelixRtti_HasInlineRefMap(pureRtti.rt.flags));
    assert(HelixRtti_InlineRefSlotMask(pureRtti.rt.flags) == 0U);
    assert(HelixObject_IsPointerFree(&pureRtti));
    assert(!HelixObject_HasRawPtrFields(&pureRtti));
    assert(!HelixObject_HasConservativeFields(&pureRtti));

    // Reference subclass with slotMask==0 is NOT pointer-free (has referent).
    Rtti weakInlineRtti = pureRtti;
    weakInlineRtti.rt.flags |= RTTI_REFERENCE_KIND_WEAK;
    assert(HelixRtti_HasInlineRefMap(weakInlineRtti.rt.flags));
    assert(!HelixObject_IsPointerFree(&weakInlineRtti));
    assert(!HelixObject_HasRawPtrFields(&weakInlineRtti));

    // ObjectTracer class with slotMask==0 is NOT pointer-free and IS
    // conservative, yet has no section-2 raw pointer offsets.
    Rtti tracerInlineRtti = pureRtti;
    tracerInlineRtti.rt.flags |= RTTI_FLAG_HAS_OBJECT_TRACER;
    assert(HelixRtti_HasInlineRefMap(tracerInlineRtti.rt.flags));
    assert(!HelixObject_IsPointerFree(&tracerInlineRtti));
    assert(HelixObject_HasConservativeFields(&tracerInlineRtti));
    assert(!HelixObject_HasRawPtrFields(&tracerInlineRtti));

    // Conservative-field class rejects inline ref map even if bit 10 set.
    Rtti consRtti = pureRtti;
    consRtti.rt.flags |= RTTI_FLAG_HAS_CONSERVATIVE_FIELDS;
    assert(!HelixRtti_HasInlineRefMap(consRtti.rt.flags));
    assert(!HelixObject_IsPointerFree(&consRtti));
    assert(HelixObject_HasRawPtrFields(&consRtti));
    assert(HelixObject_HasConservativeFields(&consRtti));

    // 3. End-to-end Young GC evacuation + Old GC concurrent mark & evacuation
    //    on a mixed 5-slot class (`slotMask = 0b10101`, ref slots 0, 2, 4 and
    //    non-ref scalar slots 1, 3) with `refFieldOffsets == NULL`.
    static Rtti mixedRtti;
    memset(&mixedRtti, 0, sizeof(mixedRtti));
    mixedRtti.size = (int32_t)sizeof(Test102MixedObj);
    mixedRtti.refFieldOffsets = NULL; // proves scanners never chase offsets
    mixedRtti.rt.flags = (int32_t)(0x5678U << RTTI_CLASS_KEY_SHIFT) |
                         RTTI_FLAG_HAS_INLINE_REF_MAP |
                         (int32_t)(0x15U << RTTI_INLINE_REF_SLOT_SHIFT);
    assert(HelixRtti_HasInlineRefMap(mixedRtti.rt.flags));
    assert(HelixRtti_InlineRefSlotMask(mixedRtti.rt.flags) == 0x15U);
    assert(!HelixObject_IsPointerFree(&mixedRtti));
    assert(!HelixObject_HasRawPtrFields(&mixedRtti));

    // Legacy wide-ref fallback RTTI (bit 10 clear, WideRefOffsetBit in
    // compressed mode, normal offset otherwise).
    static int32_t legacyWideOffsets[3] = {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
        (int32_t)offsetof(Test102WideFallbackObj, wideRef0) |
            HELIX_REF_OFFSET_WIDE_BIT,
#else
        (int32_t)offsetof(Test102WideFallbackObj, wideRef0),
#endif
        LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
    static Rtti legacyWideRtti;
    memset(&legacyWideRtti, 0, sizeof(legacyWideRtti));
    legacyWideRtti.size = (int32_t)sizeof(Test102WideFallbackObj);
    legacyWideRtti.refFieldOffsets = legacyWideOffsets;
    legacyWideRtti.rt.flags = (int32_t)(0x9ABCU << RTTI_CLASS_KEY_SHIFT);
    assert(!HelixRtti_HasInlineRefMap(legacyWideRtti.rt.flags));
    assert(!HelixObject_IsPointerFree(&legacyWideRtti));

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test102Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test102Roots[0], &test102Roots[8]);

    // Allocate an Object[] holder and promote it to Old first so that
    // `pureObj`, `mixed`, and `wideObj` sit in a fresh unpinned Young region
    // reachable strictly via precise heap slots.
    test102AllocHolder();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    test102SeedObjects(&pureRtti, &mixedRtti, &legacyWideRtti);
    const uintptr_t obfMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uintptr_t mixedOrigObf = test102ReadMixedAddrObf(obfMask);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

    // Promote through multiple Young GCs (exercises `visitObjectPreciseSlots`
    // in Young evacuation and Young card scanning) then run verified Old GC
    // (exercises `oldMarkVisitObjectPrecise` + `sweepOldSpan` + Old evac).
    for (int cyc = 0; cyc < HELIX_PROMOTION_AGE + 3; cyc++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    uintptr_t mixedPromotedObf = test102ReadMixedAddrObf(obfMask);
    assert(mixedPromotedObf != mixedOrigObf);

    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixVerify_SetEnabled(&helixHeap, prevVerify);

    ArrayHeader *holderAfter = (ArrayHeader *)atomic_load_explicit(
        &test102Roots[0], memory_order_acquire);
    assert(holderAfter != NULL);
    HelixRef_t *hSlots = (HelixRef_t *)(holderAfter + 1);
    Test102PureObj *pureAfter = (Test102PureObj *)HelixSlot_Load(
        &hSlots[0], false, memory_order_acquire);
    Test102MixedObj *mixedAfter = (Test102MixedObj *)HelixSlot_Load(
        &hSlots[1], false, memory_order_acquire);
    Test102WideFallbackObj *wideAfter =
        (Test102WideFallbackObj *)HelixSlot_Load(&hSlots[2], false,
                                                 memory_order_acquire);
    assert(pureAfter != NULL && mixedAfter != NULL && wideAfter != NULL);
    assert(pureAfter->payload0 == 0xDEADBEEFCAFEBABEULL);
    assert(pureAfter->payload1 == 0x0123456789ABCDEFULL);
    assert(mixedAfter->slots[1] == test102ScalarSentinel1);
    assert(mixedAfter->slots[3] == test102ScalarSentinel3);
    TestNode *t0After = (TestNode *)HelixSlot_Load(&mixedAfter->slots[0], false,
                                                   memory_order_acquire);
    TestNode *t2After = (TestNode *)HelixSlot_Load(&mixedAfter->slots[2], false,
                                                   memory_order_acquire);
    TestNode *t4After = (TestNode *)HelixSlot_Load(&mixedAfter->slots[4], false,
                                                   memory_order_acquire);
    TestNode *twAfter = (TestNode *)HelixSlot_Load(&wideAfter->wideRef0, true,
                                                   memory_order_acquire);
    assert(t0After != NULL && t0After->id == 10200);
    assert(t2After != NULL && t2After->id == 10202);
    assert(t4After != NULL && t4After->id == 10204);
    assert(twAfter != NULL && twAfter->id == 10299);
    assert(wideAfter->scalar1 == 0xCAFEBABE11223344ULL);

    // Also test cross-generation card scanning on Old `mixedAfter` pointing to
    // a fresh Young target in slot 2.
    test102AttachYoungTarget();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    holderAfter = (ArrayHeader *)atomic_load_explicit(&test102Roots[0],
                                                      memory_order_acquire);
    hSlots = (HelixRef_t *)(holderAfter + 1);
    mixedAfter = (Test102MixedObj *)HelixSlot_Load(&hSlots[1], false,
                                                   memory_order_acquire);
    TestNode *freshYAfter = (TestNode *)HelixSlot_Load(
        &mixedAfter->slots[2], false, memory_order_acquire);
    assert(freshYAfter != NULL && freshYAfter->id == 10255);
    assert(mixedAfter->slots[1] == test102ScalarSentinel1);
    assert(mixedAfter->slots[3] == test102ScalarSentinel3);

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test102Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test102Roots[0], &test102Roots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 102] PASS (inline 5-slot RTTI ref bitmap zero-chase "
           "IsPointerFree/HasRawPtrFields, guard rejection, Young/Old/card "
           "scanning & legacy wide-ref fallback OK)\n");
}

// =============================================================================
// Test 103: Scale-Invariant Starved-Nursery Old Preference & Bounded OOM
//           Escalation (8M/1C .. 128G/64C Policy + Live Tight-Heap
//           Verification)
// =============================================================================
NOINLINE static size_t test103TopUpOldBlobs(_Atomic(uintptr_t) *holderRoot,
                                            size_t filled, size_t maxSlots,
                                            size_t blobBytes,
                                            uint32_t stopFreeR) {
    while (filled < maxSlots &&
           atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) > stopFreeR) {
        ArrayHeader *blob = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, blobBytes, 1U);
        assert(blob != NULL);
        ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hCur + 1);
        helixStoreRef(&slots[filled], blob);
        filled++;
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return filled;
}

NOINLINE static size_t test103PopulateOldBlobs(_Atomic(uintptr_t) *holderRoot,
                                               size_t blobBytes,
                                               uint32_t stopFreeR) {
    const size_t maxSlots = 512U;
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, maxSlots, sizeof(HelixRef_t));
    assert(holder != NULL);
    helixStoreRef(holderRoot, holder);
    return test103TopUpOldBlobs(holderRoot, 0U, maxSlots, blobBytes, stopFreeR);
}

NOINLINE static void
test103AllocateLiveSmallNursery(_Atomic(uintptr_t) *burstRoot,
                                uint32_t liveRegions) {
    const size_t chunkPayload = 4096U;
    const size_t totalBytes = (size_t)liveRegions * helixHeap.regionSize;
    const size_t count = (totalBytes / chunkPayload) + 4U;
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    assert(holder != NULL);
    helixStoreRef(burstRoot, holder);
    for (size_t i = 0U; i < count; i++) {
        ArrayHeader *chunk = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, chunkPayload, 1U);
        assert(chunk != NULL);
        ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(burstRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hCur + 1);
        helixStoreRef(&slots[i], chunk);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE static void test103UnlinkHalfBlobs(_Atomic(uintptr_t) *holderRoot,
                                            size_t filled) {
    ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
    assert(hCur != NULL);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hCur + 1);
    const size_t keep = filled / 2U;
    for (size_t i = keep; i < filled; i++) {
        helixStoreRef(&slots[i], NULL);
    }
}

NOINLINE static void test103AllocateSmallBurst(uint32_t targetRegions) {
    // Allocate small objects while retiring TLABs to force fresh 1-region
    // Young allocations (`minRegionsNeeded == 1U`) across the reserve floor.
    const size_t nodeSz = sizeof(TestNode);
    for (uint32_t r = 0U; r < targetRegions; r++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        for (uint32_t i = 0U; i < 64U; i++) {
            TestNode *n =
                (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
            assert(n != NULL);
            n->id = 103000ULL + (uint64_t)r * 64ULL + (uint64_t)i;
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_starved_nursery_old_escalation_and_oom_bounds(void) {
    printf("[Test 103] Scale-invariant starved-nursery Old preference & "
           "bounded OOM escalation...\n");

    // 1. Pure policy ABI & scale-invariance sweep (8M/1C .. 128G/64C).
    size_t abiSizes[14] = {0};
    assert(HelixPolicy_AbiStructSizes(abiSizes, 14U) == 14U);
    assert(abiSizes[12] == sizeof(HelixStallOldPreferenceInput));
    assert(abiSizes[13] == sizeof(HelixAllocEscalationInput));
    assert(HelixPolicy_ComputeStarvedNurseryCap(32U, 1U) == 2U);
    assert(HelixPolicy_ComputeStarvedNurseryCap(64U, 2U) == 4U);
    assert(HelixPolicy_ComputeStarvedNurseryCap(512U, 4U) == 8U);
    assert(HelixPolicy_ComputeStarvedNurseryCap(1024U, 8U) == 16U);
    assert(HelixPolicy_ComputeStarvedNurseryCap(8192U, 64U) == 32U);
    assert(HelixPolicy_ComputeMaxActiveStalls(1U) == 8U);
    assert(HelixPolicy_ComputeMaxActiveStalls(4U) == 8U);
    assert(HelixPolicy_ComputeMaxActiveStalls(6U) == 12U);
    assert(HelixPolicy_ComputeMaxActiveStalls(16U) == 16U);
    assert(HelixPolicy_ComputeMaxActiveStalls(64U) == 16U);

    static const struct {
        uint32_t committed;
        uint32_t maxRegions;
        uint32_t stripes;
    } kGeoms[6] = {
        {64U, 64U, 1U},      // 8M / 1C
        {128U, 128U, 2U},    // 16M / 2C
        {512U, 512U, 4U},    // 128M / 4C
        {1024U, 1024U, 8U},  // 512M / 8C
        {8192U, 8192U, 16U}, // 16G / 64C
        {2048U, 2048U, 64U}, // 128G / 64C
    };
    for (size_t g = 0U; g < 6U; g++) {
        uint32_t comm = kGeoms[g].committed;
        uint32_t maxR = kGeoms[g].maxRegions;
        uint32_t stripes = kGeoms[g].stripes;
        uint32_t resR = HelixPolicy_MinFreeReserveForCommitted(comm, maxR);
        uint32_t capR = HelixPolicy_ComputeStarvedNurseryCap(comm, stripes);
        uint32_t actCap = HelixPolicy_ComputeMaxActiveStalls(stripes);
        uint32_t oldR = comm - resR - (capR < comm - resR ? capR : 1U);
        uint32_t evacY = comm - resR - oldR;
        assert(oldR * 2U >= comm && evacY <= capR);

        HelixStallOldPreferenceInput pIn = {
            .committed = comm,
            .maxRegions = maxR,
            .oldR = oldR,
            .evacYoungR = evacY,
            .freeR = resR,
            .baseReserveR = resR,
            .activeStripes = stripes,
            .minRegionsNeeded = 1U,
            .forceOld = 0U,
            .triedFreshOldThisStall = 0U,
            .repeatedZeroReclaimOld = 0U,
            .pad = 0U,
        };
        assert(HelixPolicy_ShouldPreferOldOnStall(&pIn));
        // Pure-Young control (oldR == 0): never spuriously prefer Old GC.
        pIn.oldR = 0U;
        assert(!HelixPolicy_ShouldPreferOldOnStall(&pIn));
        pIn.oldR = oldR;
        // Headroom above reserve control: stay on Young GC when freeR > resR.
        pIn.freeR = resR + 1U;
        assert(!HelixPolicy_ShouldPreferOldOnStall(&pIn));
        pIn.freeR = resR;
        // Repeated zero-reclaim control: suppress Old preference.
        pIn.repeatedZeroReclaimOld = 1U;
        assert(!HelixPolicy_ShouldPreferOldOnStall(&pIn));

        // Escalation state-machine bounds: must force 1 fresh Old GC before
        // Full STW, and bound to Full STW after forcedOld or repeated
        // 0-reclaim.
        HelixAllocEscalationInput eIn = {
            .entryOldTarget = 10ULL,
            .curOldGcCount = 9ULL,
            .stalls = actCap,
            .activeStripes = stripes,
            .oldR = oldR,
            .gcActiveOrPending = 1U,
            .forcedOldThisAlloc = 0U,
            .hasUsableRecycledGaps = 0U,
            .repeatedZeroReclaimOld = 0U,
        };
        assert(HelixPolicy_ChooseAllocEscalation(&eIn) ==
               HELIX_ESCALATE_STALL_FORCE_OLD);
        eIn.forcedOldThisAlloc = 1U;
        assert(HelixPolicy_ChooseAllocEscalation(&eIn) ==
               HELIX_ESCALATE_FULL_STW);
        eIn.forcedOldThisAlloc = 0U;
        eIn.repeatedZeroReclaimOld = 1U;
        assert(HelixPolicy_ChooseAllocEscalation(&eIn) ==
               HELIX_ESCALATE_FULL_STW);
        eIn.repeatedZeroReclaimOld = 0U;
        eIn.oldR = 0U;
        assert(HelixPolicy_ChooseAllocEscalation(&eIn) ==
               HELIX_ESCALATE_FULL_STW);
    }

    // 2. Live tight-heap starved-nursery small-TLAB regression:
    //    Reproduce the post-TAMS hysteresis state where `oldTriggerMinRegions`
    //    is pinned at `maxRegions`, Old dominates >= 50% of committed regions
    //    with ~50% dead Old garbage, `free == reserve`, and `minRegionsNeeded
    //    == 1U` small allocations enter the stall path. Verify concurrent Old
    //    GC fires and reclaims dead Old with ZERO Full STW collapses.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Ensure full heap is committed so `free` reaches the true reserve floor
    // without elastic growth masking the starved-nursery boundary.
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    if (commNow < helixHeap.maxRegions) {
        (void)HelixHeap_TryGrow(&helixHeap, helixHeap.maxRegions - commNow);
    }

    static _Atomic(uintptr_t) t103HolderRoot = 0;
    scalanative_GC_add_roots(&t103HolderRoot, &t103HolderRoot + 1);

    quiesceBgGcBegin();
    uint32_t savedOldMin = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                                memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();

    const uint32_t reserveR = HelixHeap_MinFreeReserveRegions(&helixHeap);
    // Use 1-region Humongous/Old byte arrays so we pack tightly right down to
    // `reserveR + 2U` free regions with >= 50% Old occupancy.
    const size_t oneRegBlobBytes = (helixHeap.regionSize / 2U) + 4096U;
    size_t filled = test103PopulateOldBlobs(&t103HolderRoot, oneRegBlobBytes,
                                            reserveR + 2U);
    assert(filled >= 8U);

    // Drain any transient background GC triggered during setup, then keep
    // `oldTriggerMinRegions == maxRegions` so proactive triggers stay silent.
    scrubStackFrame();
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.bgYoungRunning, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.bgOldRunning, memory_order_acquire)) {
        scalanative_GC_yield();
        Helix_MicroYield();
    }
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();

    // Top up any regions reclaimed by transient setup Old GC so free headroom
    // above `reserveR` is strictly `<= 2` regions before unlinking half of Old.
    if (atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire) >
        reserveR + 2U) {
        filled = test103TopUpOldBlobs(&t103HolderRoot, filled, 512U,
                                      oneRegBlobBytes, reserveR + 1U);
        scrubStackFrame();
        while (atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgYoungRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgOldRunning,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            Helix_MicroYield();
        }
        quiesceBgGcBegin();
        atomic_store_explicit(&helixHeap.oldTriggerMinRegions,
                              helixHeap.maxRegions, memory_order_release);
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                              memory_order_release);
        quiesceBgGcEnd();
    }

    static _Atomic(uintptr_t) t103BurstRoot = 0;
    scalanative_GC_add_roots(&t103BurstRoot, &t103BurstRoot + 1);

    // Unlink half the Old blobs (~40% dead Old) while leaving free <= reserve+2
    // and only a tiny nursery, then drive live small-TLAB allocations (`3`
    // regions <= `starveCap`, exceeding the `<= 2`-region headroom above
    // `reserveR` even when proactive Young GC runs continuously under
    // `--nocache`) plus retired small-TLAB bursts (`minRegionsNeeded == 1U`).
    test103UnlinkHalfBlobs(&t103HolderRoot, filled);
    scrubStackFrame();

    const uint64_t oldBefore =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    const uint64_t fullBefore =
        atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);

    test103AllocateLiveSmallNursery(&t103BurstRoot, 3U);
    test103AllocateSmallBurst(2U);

    // The allocations need not wait for the collection that they asked for: on
    // a busy machine its thread may not have taken the request yet. Asked in
    // the order in which the thread publishes them the other way round.
    while (
        atomic_load_explicit(&helixHeap.bgRequestOld, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.bgOldRunning, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire)) {
        scalanative_GC_yield();
        Helix_MicroYield();
    }

    const uint64_t oldAfter =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    const uint64_t fullAfter =
        atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
    assert(oldAfter > oldBefore);
    assert(fullAfter == fullBefore);
    assert(atomic_load_explicit(&helixHeap.consecutiveZeroReclaimOldGcs,
                                memory_order_acquire) == 0U);

    // 3. Verify `consecutiveZeroReclaimOldGcs` recovery reset via BOTH:
    //    (a) Full-STW reclamation (`HelixFullGC.c`), and
    //    (b) healthy Young GC restoring `freePostY > healthyFloor`
    //        (`HelixYoungGC.c`).
    atomic_store_explicit(&t103BurstRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t103BurstRoot, &t103BurstRoot + 1);
    atomic_store_explicit(&t103HolderRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t103HolderRoot, &t103HolderRoot + 1);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldMin,
                          memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.consecutiveZeroReclaimOldGcs, 2U,
                          memory_order_release);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.consecutiveZeroReclaimOldGcs,
                                memory_order_acquire) == 0U);

    // Allocate transient Young regions on a clean heap (`free >>
    // healthyFloor`), seed `consecutiveZeroReclaimOldGcs = 2U`, run Young GC,
    // and verify reset.
    test103AllocateSmallBurst(3U);
    scrubStackFrame();
    atomic_store_explicit(&helixHeap.consecutiveZeroReclaimOldGcs, 2U,
                          memory_order_release);
    bool ranHealthyY = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ranHealthyY);
    assert(atomic_load_explicit(&helixHeap.consecutiveZeroReclaimOldGcs,
                                memory_order_acquire) == 0U);

    printf("  [Test 103] PASS (8M/1C..128G/64C policy bounds, starved-nursery "
           "small-TLAB -> concurrent Old GC [old=%llu->%llu, full=%llu->%llu, "
           "0 Full STW] & zero-reclaim recovery reset OK)\n",
           (unsigned long long)oldBefore, (unsigned long long)oldAfter,
           (unsigned long long)fullBefore, (unsigned long long)fullAfter);
}

// =============================================================================
// Test 106: 4x Medium Super-Region SWAR Quad Segregation, Pre-Old HotMag Flush,
// 256 KiB Reclaim-Steal Intact-Quad Guard & Tight-Heap Zero-Full-GC Evacuation
// =============================================================================
static _Atomic(uintptr_t) test106HolderRoot;

NOINLINE static void test106RunTightSuperRegionChurn(void) {
    const int slotsCap = 32;
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, slotsCap, sizeof(HelixRef_t));
    assert(holder != NULL);
    atomic_store_explicit(&test106HolderRoot, (uintptr_t)holder,
                          memory_order_release);

    // 256 KiB base regions -> 0.58R (~148 KiB) leaf byte[] and 1.25R (~320 KiB)
    // pointer-bearing Object[] pack into 4x (1 MiB) Medium Super-Regions.
    const size_t regSz = helixHeap.regionSize;
    const size_t leafPayload = (regSz * 58U) / 100U;
    const size_t refArrBytes = (regSz * 125U) / 100U;
    const size_t refLen = refArrBytes / sizeof(HelixRef_t);

    for (int round = 0; round < 3; round++) {
        // Interleave bimodal 4x Super-Region allocations with single-region
        // Young TestNode churn so partial quads and full quads coexist under
        // evacuation pressure.
        for (int s = 0; s < 12; s++) {
            ArrayHeader *curH = (ArrayHeader *)atomic_load_explicit(
                &test106HolderRoot, memory_order_acquire);
            HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(curH + 1);
            if ((s & 1) == 0) {
                ArrayHeader *ba = (ArrayHeader *)scalanative_GC_alloc_array(
                    byteArrayRtti, (int32_t)leafPayload, 1);
                assert(ba != NULL);
                uint8_t *bytes = (uint8_t *)(ba + 1);
                bytes[0] = (uint8_t)(0x30U + round * 16 + s);
                bytes[leafPayload - 1U] = (uint8_t)(0xC0U + round * 16 + s);
                curH = (ArrayHeader *)atomic_load_explicit(
                    &test106HolderRoot, memory_order_acquire);
                hSlots = (HelixAtomicRef_t *)(curH + 1);
                helixStoreRef(&hSlots[s], ba);
            } else {
                ArrayHeader *oa = (ArrayHeader *)scalanative_GC_alloc_array(
                    objArrayRtti, (int32_t)refLen, sizeof(HelixRef_t));
                assert(oa != NULL);
                TestNode *c0 =
                    allocNode(990000ULL + (uint64_t)(round * 100 + s));
                TestNode *c1 =
                    allocNode(995000ULL + (uint64_t)(round * 100 + s));
                HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa + 1);
                helixStoreRef(&oSlots[0], c0);
                helixStoreRef(&oSlots[refLen - 1U], c1);
                curH = (ArrayHeader *)atomic_load_explicit(
                    &test106HolderRoot, memory_order_acquire);
                hSlots = (HelixAtomicRef_t *)(curH + 1);
                helixStoreRef(&hSlots[s], oa);
            }
            for (int e = 0; e < 48; e++) {
                TestNode *ephem = allocNode(
                    999000ULL + (uint64_t)(round * 1000 + s * 64 + e));
                assert(ephem != NULL);
            }
        }

        // Drop 2/3 of the bimodal Super-Region objects so every opened 4x
        // Super-Region becomes < 50% live and qualifies for multi-group Old
        // Phase-4 evacuation without falling back to Full STW.
        ArrayHeader *curH = (ArrayHeader *)atomic_load_explicit(
            &test106HolderRoot, memory_order_acquire);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(curH + 1);
        for (int s = 0; s < 12; s++) {
            if ((s % 3) != 0) {
                helixStoreRef(&hSlots[s], NULL);
            }
        }

        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);

        curH = (ArrayHeader *)atomic_load_explicit(&test106HolderRoot,
                                                   memory_order_acquire);
        hSlots = (HelixAtomicRef_t *)(curH + 1);
        for (int s = 0; s < 12; s += 3) {
            if ((s & 1) == 0) {
                ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&hSlots[s]);
                assert(ba != NULL);
                uint8_t *bytes = (uint8_t *)(ba + 1);
                assert(bytes[0] == (uint8_t)(0x30U + round * 16 + s));
                assert(bytes[leafPayload - 1U] ==
                       (uint8_t)(0xC0U + round * 16 + s));
            } else {
                ArrayHeader *oa = (ArrayHeader *)helixLoadRef(&hSlots[s]);
                assert(oa != NULL);
                HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa + 1);
                verifyNode((TestNode *)helixLoadRef(&oSlots[0]),
                           990000ULL + (uint64_t)(round * 100 + s));
                verifyNode((TestNode *)helixLoadRef(&oSlots[refLen - 1U]),
                           995000ULL + (uint64_t)(round * 100 + s));
            }
        }
    }
}

void test_super_region_quad_swar_and_reclaim_contiguity(void) {
    printf("[Test 106] 4x Medium Super-Region SWAR Quad Segregation, Pre-Old "
           "HotMag Flush, 256 KiB Reclaim-Steal Intact-Quad Guard & Tight-Heap "
           "Evacuation...\n");

    // 1. Exhaustive SWAR 3-way quad partition algebra, non-multiple-of-4
    //    `TryShrinkTail` padded-tail invariance, and quad prefix alignment.
    {
        const uint32_t shifts[4] = {0U, 4U, 28U, 60U};
        for (size_t si = 0U; si < 4U; si++) {
            uint32_t sh = shifts[si];
            uint64_t nibMask = 0xFULL << sh;
            for (uint64_t fNib = 0ULL; fNib < 16ULL; fNib++) {
                for (uint64_t yNib = 0ULL; yNib < 16ULL; yNib++) {
                    if ((fNib & yNib) != 0ULL) {
                        continue;
                    }
                    for (uint64_t tNib = 0ULL; tNib < 16ULL; tNib++) {
                        if ((tNib & ~fNib) != 0ULL) {
                            continue;
                        }
                        uint64_t tierBits = tNib << sh;
                        uint64_t freeComb = fNib << sh;
                        uint64_t youngBits = yNib << sh;
                        uint64_t yp = 0ULL, op = 0ULL, pf = 0ULL;
                        HelixSwar_PartitionQuadClasses64(tierBits, freeComb,
                                                         youngBits, ~0ULL, &yp,
                                                         &op, &pf);
                        assert((yp & op) == 0ULL);
                        assert((yp & pf) == 0ULL);
                        assert((op & pf) == 0ULL);
                        assert((yp | op | pf) == tierBits);

                        uint64_t nonYoungNib = (~fNib & ~yNib) & 0xFULL;
                        if (fNib == 0xFULL) {
                            assert((pf & nibMask) == tierBits);
                            assert(((yp | op) & nibMask) == 0ULL);
                        } else if (nonYoungNib != 0ULL) {
                            assert((op & nibMask) == tierBits);
                            assert(((yp | pf) & nibMask) == 0ULL);
                        } else {
                            assert((yp & nibMask) == tierBits);
                            assert(((op | pf) & nibMask) == 0ULL);
                        }
                    }
                }
            }
        }

        // Non-multiple-of-4 clean committed tails (`committed = 57, 58, 59`)
        // must classify `[56..committed-1]` as `paddedFull` so partial-first
        // pops never push single-region allocations into a shrinkable tail.
        for (uint32_t comm = 57U; comm <= 59U; comm++) {
            uint64_t vMask = HelixSwar_ValidWordMask64(comm, 0U);
            uint64_t tailValid = vMask & (0xFULL << 56);
            // Low partial quad `[4..7]` has 1 free bit (bit 5); tail `[56..]`
            // is completely free.
            uint64_t freeComb = (1ULL << 5) | tailValid;
            uint64_t yp = 0ULL, op = 0ULL, pf = 0ULL;
            HelixSwar_PartitionQuadClasses64(freeComb, freeComb, 0ULL, vMask,
                                             &yp, &op, &pf);
            assert(((yp | op) & tailValid) == 0ULL);
            assert((pf & tailValid) == tailValid);
            assert(op == (1ULL << 5));
        }

        const uint32_t qIds[8] = {4U, 5U, 6U, 7U, 12U, 13U, 14U, 15U};
        assert(HelixSwar_AlignReclaimPrefixToQuad(qIds, 8U, 0U) == 0U);
        for (uint32_t w = 1U; w <= 4U; w++) {
            assert(HelixSwar_AlignReclaimPrefixToQuad(qIds, 8U, w) == 4U);
        }
        for (uint32_t w = 5U; w <= 9U; w++) {
            assert(HelixSwar_AlignReclaimPrefixToQuad(qIds, 8U, w) == 8U);
        }
    }

    // 2. Isolated 64-region (256 KiB x 64 = 16 MiB) heap verification of:
    //    (a) partial-first protection of lower-address full 4-aligned quads,
    //    (b) generational YOUNG (`youngPartial`) vs OLD (`oldPartial`) split,
    //    (c) `span == 2` partial-pair preference over full 4-quads,
    //    (d) pre-Old `hotFreeMag` flush preventing full-quad shattering, and
    //    (e) 256 KiB `reclaimOldHead` intact 4-quad steal protection +
    //        quad-aligned `DrainQueuedReclaim`.
    {
        HelixHeap *iso = helixTestAllocZeroedHeap();
        HelixHeap_Init(iso, 16U * 1024U * 1024U, 16U * 1024U * 1024U);
        assert(iso->initialized);
        assert(iso->regionSize == 256U * 1024U);
        assert(HelixHeap_CommittedRegions(iso) == 64U);
        HelixHeap_EnsureYoungMetadata(iso);
        HelixHeap_EnsureOldMetadata(iso);
        atomic_store_explicit(&iso->mediumSuperRegionsOpened, 1ULL,
                              memory_order_relaxed);

        // Drain all free regions as DIRTY OLD (`allowReserve = true`) so freed
        // regions enter `freeHotBitmap` (realistic hot working-set state).
        for (;;) {
            HelixRegion *r =
                HelixHeap_AllocRegion(iso, HELIX_REGION_OLD, 0U, true);
            if (r == NULL) {
                break;
            }
            uintptr_t rBase =
                HelixRegion_Base(iso->heapBase, iso->regionShift, r->id);
            raiseTestDirtyLimit(r, rBase + 4096U);
            r->decayState = HELIX_REGION_DECAY_DIRTY;
        }
        assert(atomic_load_explicit(&iso->freeRegionCount,
                                    memory_order_acquire) == 0U);

        // Quad 1 (`[4..7]`): LOW-ADDRESS intact 4-aligned FREE quad.
        for (uint32_t id = 4U; id < 8U; id++) {
            HelixHeap_FreeRegion(iso, id);
        }
        // Quad 2 (`[8..11]`): pure-Young partial quad (`8` is YOUNG, `9,10,11`
        // FREE with 2-aligned partial pair `[10, 11]`).
        HelixHeap_FreeRegion(iso, 8U);
        HelixRegion *rYoungAnchor =
            HelixHeap_AllocRegion(iso, HELIX_REGION_YOUNG, 0U, true);
        assert(rYoungAnchor != NULL && rYoungAnchor->id == 8U);
        HelixHeap_FreeRegion(iso, 9U);
        HelixHeap_FreeRegion(iso, 10U);
        HelixHeap_FreeRegion(iso, 11U);

        // Quad 3 (`[12..15]`): Old-tainted partial quad (`12,13` OLD, `14,15`
        // FREE).
        HelixHeap_FreeRegion(iso, 14U);
        HelixHeap_FreeRegion(iso, 15U);

        mutex_lock(&iso->regionLock);
        HelixHeap_DrainHotFreeMagLocked(iso);
        mutex_unlock(&iso->regionLock);
        assert(HelixHeap_CountDisjointFreeRunsEx(iso, 4U, true) == 1U);

        // 2a. Ephemeral YOUNG pop chooses `youngPartial` (`9` in `[8..11]`),
        //     never shattering lower-address full quad `[4..7]`!
        HelixRegion *popY =
            HelixHeap_AllocRegion(iso, HELIX_REGION_YOUNG, 0U, true);
        assert(popY != NULL && popY->id == 9U);
        assert(HelixHeap_CountDisjointFreeRunsEx(iso, 4U, true) == 1U);

        // 2b. Long-lived OLD pop chooses `oldPartial` (`14` in `[12..15]`),
        //     never tainting `youngPartial` `[8..11]` or breaking `[4..7]`!
        HelixRegion *popO =
            HelixHeap_AllocRegion(iso, HELIX_REGION_OLD, 0U, true);
        assert(popO != NULL && popO->id == 14U);
        assert(HelixHeap_CountDisjointFreeRunsEx(iso, 4U, true) == 1U);

        // 2c. 2-region aligned Humongous allocation prefers 2-aligned pair
        //     `[10, 11]` inside partial quad `[8..11]` over breaking `[4..7]`!
        HelixRegion *hum2 = HelixHeap_AllocHumongousRegionsEx(iso, 2U, true);
        assert(hum2 != NULL && hum2->id == 10U);
        assert(HelixHeap_CountDisjointFreeRunsEx(iso, 4U, true) == 1U);

        // 2d. Apalache-discovered pre-Old `hotFreeMag` flush:
        //     Stage `15` (the sole remaining `oldPartial` slot) into
        //     `hotFreeMag` while `freeHotBitmap` only holds `[4..7]`. An OLD
        //     allocation must flush `hotFreeMag` and reuse `15` rather than
        //     shattering `[4..7]`!
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
        mutex_lock(&iso->regionLock);
        assert((iso->freeHotBitmap[0] & (1ULL << 15)) != 0ULL);
        iso->freeHotBitmap[0] &= ~(1ULL << 15);
        if (iso->decayWheel.nodes != NULL) {
            HelixDecayWheel_Deschedule(&iso->decayWheel, 15U);
        }
        atomic_store_explicit(&iso->hotFreeMag.slots[0], 15U,
                              memory_order_release);
        atomic_store_explicit(&iso->hotFreeMag.count, 1U, memory_order_release);
        mutex_unlock(&iso->regionLock);
#endif
        HelixRegion *popO2 =
            HelixHeap_AllocRegion(iso, HELIX_REGION_OLD, 0U, true);
        assert(popO2 != NULL && popO2->id == 15U);
        assert(HelixHeap_CountDisjointFreeRunsEx(iso, 4U, true) == 1U);

        // 2e. Zero-livelock fallback when zero partial quads remain: breaks
        //     `[4..7]` cleanly at `4` rather than returning false OOM, then
        //     consumes `[5..7]`.
        for (uint32_t expId = 4U; expId < 8U; expId++) {
            HelixRegion *r =
                HelixHeap_AllocRegion(iso, HELIX_REGION_YOUNG, 0U, true);
            assert(r != NULL && r->id == expId);
        }
        assert(atomic_load_explicit(&iso->freeRegionCount,
                                    memory_order_acquire) == 0U);

        // 2f. 256 KiB `reclaimOldHead` intact 4-quad steal protection:
        //     Defer an evacuated 4-aligned Old quad `[16..19]`. A Managed
        //     1-region allocation (`allowReserve = false`) must NOT shatter
        //     `[16..19]` via a 1-region steal; adding singleton `20` steals
        //     ONLY `20`; and `DrainQueuedReclaim` releases `[16..19]` as an
        //     intact 4-aligned free quad!
        const uint32_t quad16[4] = {16U, 17U, 18U, 19U};
        HelixHeap_DeferFreeYoungBatchSTW(iso, quad16, 4U, true);
        assert(iso->reclaimOldQueuedCount == 4U);

        // Ensure `freeCount (0) + totalReclaimQueued (16) > minFree` by also
        // deferring 3 more intact Old quads `[24..27]`, `[28..31]`, `[32..35]`.
        const uint32_t extraQuads[12] = {24U, 25U, 26U, 27U, 28U, 29U,
                                         30U, 31U, 32U, 33U, 34U, 35U};
        HelixHeap_DeferFreeYoungBatchSTW(iso, extraQuads, 12U, true);
        assert(iso->reclaimOldQueuedCount == 16U);

        HelixRegion *blockedSteal =
            HelixHeap_AllocRegion(iso, HELIX_REGION_YOUNG, 0U, false);
        assert(blockedSteal == NULL);
        assert(iso->reclaimOldQueuedCount == 16U);

        // Enqueue non-complete singleton `20` (`21..23` remain OLD): Managed
        // mutator steal unlinks `20` while keeping all 4 intact quads
        // untouched!
        const uint32_t single20 = 20U;
        HelixHeap_DeferFreeYoungBatchSTW(iso, &single20, 1U, true);
        assert(iso->reclaimOldQueuedCount == 17U);
        HelixRegion *stoleSingle =
            HelixHeap_AllocRegion(iso, HELIX_REGION_YOUNG, 0U, false);
        assert(stoleSingle != NULL && stoleSingle->id == 20U);
        assert(iso->reclaimOldQueuedCount == 16U);

        HelixHeap_DrainQueuedReclaim(iso, true);
        assert(iso->reclaimOldQueuedCount == 0U);
        assert(HelixHeap_CountDisjointFreeRunsEx(iso, 4U, true) == 4U);

        HelixHeap_Shutdown(iso);
        free(iso);
    }

    // 3. Zero-active-mutator STW `YieldPointTrap_arm/disarm` elision handshake
    //    + live `&helixHeap` tight-heap bimodal 4x Super-Region churn with
    //    `Full == 0` under full `HelixVerify`.
    {
        quiesceBgGcBegin();
        MutatorThread *self = currentMutatorThread;
        assert(self != NULL);

        // Exercise zero-active-mutator STW handshake (`firstStraggler == NULL`
        // -> elides `mprotect` arm/disarm) and normal self-at-safepoint STW.
        HelixMutatorThread_EnterUnmanaged(self);
        HelixSynchronizer_AcquireBlocking(false);
        HelixSynchronizer_Release(false);
        HelixMutatorThread_Admit(self);
        HelixSynchronizer_AcquireBlocking(true);
        HelixSynchronizer_Release(true);

        atomic_store_explicit(&test106HolderRoot, 0U, memory_order_release);
        scalanative_GC_add_roots(&test106HolderRoot, &test106HolderRoot + 1);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        scrubStackFrame();

        bool prevVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                               memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);
        uint64_t fullBefore =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);

        test106RunTightSuperRegionChurn();
        scrubStackFrame();

        // Also exercise bimodal 4x Super-Region + single-region churn under
        // `GC_HELIX_NOCACHE=1` slow-path stress (`HelixVerify_SetNocache`) with
        // online `HelixLockdep` active.
        bool prevNocache = atomic_load_explicit(&helixHeap.nocacheEnabled,
                                                memory_order_acquire);
        HelixVerify_SetNocache(&helixHeap, true);
        test106RunTightSuperRegionChurn();
        HelixVerify_SetNocache(&helixHeap, prevNocache);
        scrubStackFrame();

        uint64_t fullAfter =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        assert(fullAfter == fullBefore);

        HelixVerify_SetEnabled(&helixHeap, prevVerify);
        atomic_store_explicit(&test106HolderRoot, 0U, memory_order_release);
        scalanative_GC_remove_roots(&test106HolderRoot, &test106HolderRoot + 1);
        quiesceBgGcEnd();
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 106] PASS (SWAR 3-way quad algebra, padded TryShrinkTail, "
           "pre-Old hotFreeMag flush, 256 KiB reclaimOldHead 4-quad steal "
           "guard, zero-active-mutator STW elision & 0-Full-GC bimodal 4x "
           "Super-Region churn OK)\n");
}

// =============================================================================
// Test 107: Generation-Weighted Young CSet Budget / To-Space Reserve,
// Abort-Aware Survival Metrics, and Word-Batched STW Rescue & Scrub
// =============================================================================
static _Atomic(uintptr_t) test107Roots[4];

void test_weighted_young_budget_and_fast_stw_rescue_scrub(void) {
    printf("[Test 107] Generation-Weighted Young Budget, Abort-Aware Survival, "
           "& Word-Batched STW Rescue/Scrub...\n");

    // 1. Tight fixed-cap high-retention aged-Survivor burst profile (512R,
    //    freeNow=89, reserveR=32, 57 aged Survivors + 35 Edens) vs low-
    //    retention ephemeral age-1 Survivor streaming profile (126 Edens + 28
    //    age-1 Survivors fitting in a single Young GC without partial CSet):
    {
        HelixYoungBudgetInput bin = {0};
        bin.committed = 512U;
        bin.freeNow = 89U;
        bin.growableR = 0U;
        bin.reserveR = 32U;
        bin.youngSurvivalPermille = 350U;
        bin.youngSurvivalPeakPermille = 450U;
        bin.youngGcCount = 20ULL;
        bin.normalWorkers = 1U;
        bin.maxPromotionAge = 8U;

        HelixYoungBudgetOutput bout = {0};
        HelixPolicy_ComputeYoungCSetBudget(&bin, &bout);
        HelixYoungWeightedBudget wb = {0};
        HelixPolicy_ComputeYoungWeightedBudget(&bin, &bout, 850U, 950U, &wb);

        assert(bout.toSpaceBudgetCap == 70U);
        assert(wb.applyWeightedCap == 1U);
        assert(wb.survivorAge1WeightPm == 1000U);
        assert(wb.survivorAgedWeightPm == 1000U);
        assert(wb.resSurvAge1WeightPm == 1000U);
        assert(wb.resSurvAgedWeightPm == 1000U);
        assert(wb.edenWeightPm >= 500U && wb.edenWeightPm <= 550U);
        assert(wb.resEdenWeightPm >= 525U);
        assert(wb.plabSlack == 9U);
        assert(wb.usableToSpaceRegions == 61U);
        assert(wb.usableToSpaceMilliR == 61000ULL);

        const size_t regSz = (size_t)256U << 10;
        uint32_t edenUnit =
            HelixPolicy_RegionWeightedMilliR(regSz, regSz, wb.edenWeightPm);
        uint32_t survUnit = HelixPolicy_RegionWeightedMilliR(
            regSz, regSz, wb.survivorAgedWeightPm);
        assert(edenUnit == wb.edenWeightPm);
        assert(survUnit == 1000U);

        uint64_t totalEdenDemand = 35ULL * (uint64_t)edenUnit;
        uint64_t totalSurvDemand = 57ULL * (uint64_t)survUnit;
        uint64_t edenB = 0ULL;
        uint64_t survB = 0ULL;
        HelixPolicy_SplitYoungWeightedBudget(wb.usableToSpaceMilliR,
                                             totalEdenDemand, totalSurvDemand,
                                             &edenB, &survB);
        assert(edenB == totalEdenDemand);
        assert(survB == wb.usableToSpaceMilliR - totalEdenDemand);
        assert(edenB + survB == wb.usableToSpaceMilliR);
        uint32_t admittedSurv = (uint32_t)(survB / survUnit);
        assert(admittedSurv >= 41U && admittedSurv <= 43U);

        uint64_t csetResMilliR =
            35ULL * (uint64_t)HelixPolicy_RegionWeightedMilliR(
                        regSz, regSz, wb.resEdenWeightPm) +
            (uint64_t)admittedSurv * (uint64_t)HelixPolicy_RegionWeightedMilliR(
                                         regSz, regSz, wb.resSurvAgedWeightPm);
        HelixYoungToSpaceReserveInput rin = {0};
        rin.committed = bin.committed;
        rin.freeNow = bin.freeNow;
        rin.growableR = bin.growableR;
        rin.reserveR = bin.reserveR;
        rin.csetCount = 35U + admittedSurv;
        rin.estSurv = bout.estSurv;
        rin.toSpaceBudgetCap = bout.toSpaceBudgetCap;
        rin.youngSurvivalPermille = bin.youngSurvivalPermille;
        rin.youngSurvivalPeakPermille = bin.youngSurvivalPeakPermille;
        rin.youngGcCount = bin.youngGcCount;
        rin.normalWorkers = bin.normalWorkers;
        rin.maxPromotionAge = bin.maxPromotionAge;
        uint32_t weightedRes =
            HelixPolicy_ComputeYoungToSpaceReserveWeighted(&rin, csetResMilliR);
        assert(weightedRes == 70U);

        // Unconstrained dynamic heap still returns 0 reserve.
        rin.growableR = 2048U;
        assert(HelixPolicy_ComputeYoungToSpaceReserveWeighted(
                   &rin, csetResMilliR) == 0U);

        // Ephemeral streaming profile (low overall survival & low Survivor
        // cohort retention): age-1 Survivors track measured retention instead
        // of forcing premature partial CSets, while aged (age >= 2) Survivors
        // remain conservatively protected (>= 900 permille).
        HelixYoungBudgetInput streamIn = bin;
        streamIn.freeNow = 100U;
        streamIn.youngSurvivalPermille = 180U;
        streamIn.youngSurvivalPeakPermille = 300U;
        HelixYoungBudgetOutput streamOut = {0};
        HelixPolicy_ComputeYoungCSetBudget(&streamIn, &streamOut);
        HelixYoungWeightedBudget streamWb = {0};
        HelixPolicy_ComputeYoungWeightedBudget(&streamIn, &streamOut, 250U,
                                               350U, &streamWb);
        assert(streamWb.edenWeightPm == 350U);
        assert(streamWb.survivorAge1WeightPm == 450U);
        assert(streamWb.survivorAgedWeightPm == 900U);
        assert(streamWb.resEdenWeightPm == 400U);
        assert(streamWb.resSurvAge1WeightPm == 500U);
        assert(streamWb.resSurvAgedWeightPm == 950U);
        uint64_t streamDemand = 126ULL * (uint64_t)streamWb.edenWeightPm +
                                28ULL * (uint64_t)streamWb.survivorAge1WeightPm;
        assert(streamDemand <= streamWb.usableToSpaceMilliR);
    }

    // 2. Anti-starvation (>= 25% Survivor floor at usable >= 4R) & tiny-budget
    //    liveness (no sub-region split below 1000 mR at usable < 4R):
    {
        uint64_t edenB = 0ULL;
        uint64_t survB = 0ULL;
        HelixPolicy_SplitYoungWeightedBudget(6000ULL, 50000ULL, 50000ULL,
                                             &edenB, &survB);
        assert(edenB == 4500ULL && survB == 1500ULL);
        HelixPolicy_SplitYoungWeightedBudget(1000ULL, 1000ULL, 1000ULL, &edenB,
                                             &survB);
        assert(edenB == 1000ULL && survB == 0ULL);
        HelixPolicy_SplitYoungWeightedBudget(1000ULL, 0ULL, 1000ULL, &edenB,
                                             &survB);
        assert(edenB == 0ULL && survB == 1000ULL);
    }

    // 3. Abort-aware survival metrics, mini-GC peak non-erosion, & empirical
    //    Survivor cohort retention decay/abort-snap:
    {
        const size_t regSz = (size_t)256U << 10;
        uint32_t instPm = 0U;
        uint64_t nextEwma = 0ULL;
        uint64_t nextPeak = 0ULL;
        HelixPolicy_UpdateYoungSurvivalMetrics(
            10ULL, 400ULL, 500ULL, 87U, regSz, (uint64_t)15879U << 10, 47U,
            47ULL * (uint64_t)regSz, &instPm, &nextEwma, &nextPeak);
        assert(instPm == 1000U);
        assert(nextPeak == 1000U);
        assert(nextEwma == 700ULL);

        // Preemptive mini-GC (< 4 regions, zero abort) keeps peak >= prevPeak.
        HelixPolicy_UpdateYoungSurvivalMetrics(10ULL, 600ULL, 800ULL, 2U, regSz,
                                               0ULL, 0U, 0ULL, &instPm,
                                               &nextEwma, &nextPeak);
        assert(instPm == 0U);
        assert(nextPeak == 800ULL);
        assert(nextEwma == 450ULL);

        // Survivor cohort retention decays smoothly on low-retention cohorts,
        // ignores sub-region noise, and snaps to 1000 on any evacuation abort.
        uint64_t retEwma = 750ULL;
        uint64_t retPeak = 800ULL;
        HelixPolicy_UpdateSurvivorRetentionMetrics(retEwma, retPeak, regSz,
                                                   (uint64_t)regSz / 2ULL, 0ULL,
                                                   0U, &retEwma, &retPeak);
        assert(retEwma == 750ULL && retPeak == 800ULL);
        HelixPolicy_UpdateSurvivorRetentionMetrics(
            retEwma, retPeak, regSz, 10ULL * (uint64_t)regSz,
            2ULL * (uint64_t)regSz, 0U, &retEwma, &retPeak);
        assert(retEwma == 475ULL && retPeak == 680ULL);
        HelixPolicy_UpdateSurvivorRetentionMetrics(
            retEwma, retPeak, regSz, 10ULL * (uint64_t)regSz,
            2ULL * (uint64_t)regSz, 1U, &retEwma, &retPeak);
        assert(retEwma == 1000ULL && retPeak == 1000ULL);
    }

    // 4. Live-heap word-batched STW rescue & scrub across multiple 64-bit
    //    bitmap words with interleaved pointer-free leaf arrays, forwarded
    //    shells, surviving objects in the same bitmap word, transitive pin, and
    //    unreferenced-region negative control:
    {
        quiesceBgGcBegin();
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

        // Region Dest (non-CSet): holds canonical To-Space targets.
        TestNode *destA = allocNode(103001ULL);
        TestNode *destB = allocNode(103002ULL);
        uint32_t destRegId =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)destA);
        HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, destRegId);

        // Region C (CSet, unreferenced negative control).
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *regCObj = allocNode(103003ULL);
        uint32_t regCId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regCObj);

        // Region B (CSet): one forwarded shell -> destB, one unforwarded live
        // node that regA points to (forcing transitive cycle-pin of regB).
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *regBFwdShell = allocNode(103004ULL);
        TestNode *regBLivePeer = allocNode(103005ULL);
        uint32_t regBId =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regBFwdShell);
        assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regBLivePeer) ==
               regBId);

        // Region A (CSet, emergency-pinned): mix > 24 objects spanning >= 2
        // 64-bit allocBitmap words: pointer-free char[] leaves, forwarded
        // shells -> destA, and surviving nodes interleaved in the same words.
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *regALive[16];
        TestNode *regAFwd[16];
        ArrayHeader *regALeaves[8];
        for (int i = 0; i < 16; i++) {
            regALive[i] = allocNode(103100ULL + (uint64_t)i);
            regAFwd[i] = allocNode(103200ULL + (uint64_t)i);
            if ((i & 1) == 0) {
                ArrayHeader *leaf = (ArrayHeader *)HelixHeap_AllocSmall(
                    &helixHeap, charArrayRtti,
                    Helix_AlignUp(sizeof(ArrayHeader) + 32U,
                                  HELIX_ALLOC_ALIGNMENT));
                assert(leaf != NULL);
                leaf->length = 16;
                leaf->stride = 2;
                regALeaves[i >> 1] = leaf;
            }
        }
        uint32_t regAId =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regALive[0]);
        assert(regAId != regBId && regAId != regCId && regAId != destRegId &&
               regBId != regCId && regBId != destRegId && regCId != destRegId);
        for (int i = 0; i < 16; i++) {
            assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regALive[i]) ==
                   regAId);
            assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regAFwd[i]) ==
                   regAId);
        }

        // Wire live references out of regA into regB (forwarded + unforwarded).
        helixRawStoreField(&regALive[0]->next, regBFwdShell);
        helixRawStoreField(&regALive[1]->next, regBLivePeer);

        // Forward regBFwdShell -> destB and all regAFwd[i] -> destA.
        uintptr_t hB = HelixObject_LoadHeaderRelaxed((Object *)regBFwdShell);
        assert(HelixObject_TryInstallForwarding((Object *)regBFwdShell, &hB,
                                                (Object *)destB));
        for (int i = 0; i < 16; i++) {
            uintptr_t hA = HelixObject_LoadHeaderRelaxed((Object *)regAFwd[i]);
            assert(HelixObject_TryInstallForwarding((Object *)regAFwd[i], &hA,
                                                    (Object *)destA));
        }
        HelixRegion_SetFlag(&helixHeap.regions[regAId],
                            HELIX_REGION_FLAG_HAS_FORWARDED);
        HelixRegion_SetFlag(&helixHeap.regions[regBId],
                            HELIX_REGION_FLAG_HAS_FORWARDED);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);

        // Also seed one liveBitmap bit on regAFwd[0] (if liveBitmap is mapped)
        // to verify lazy word-batched liveBitmap clearing.
        size_t fwd0Gran =
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)regAFwd[0]);
        bool hadLiveBm = HelixHeap_HasOldMetadata(&helixHeap) &&
                         (helixHeap.liveBitmap.words != NULL);
        if (hadLiveBm) {
            HelixBitmap_SetAtomic(&helixHeap.liveBitmap, fwd0Gran);
        }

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
        helix_rescuePinnedCSetRegionsSTW(&helixHeap, HELIX_CSET_YOUNG,
                                         rescueIds, 3U);

        // Slot to forwarded regBFwdShell must be healed to destB; regB must be
        // transitively cycle-pinned; unreferenced regC must stay unpinned.
        assert(helixRawLoadField(&regALive[0]->next) == (void *)destB);
        assert(helixRawLoadField(&regALive[1]->next) == (void *)regBLivePeer);
        assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[regBId],
                                             HELIX_CYCLE_PIN_YOUNG));
        assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[regCId],
                                              HELIX_CYCLE_PIN_YOUNG));

        // Word-batched STW scrub across both pinned regions (exercises parallel
        // STW scrub dispatch when regionCount >= 2).
        uint32_t scrubIds[2] = {regAId, regBId};
        helix_scrubPinnedCSetRegionsSTW(&helixHeap, scrubIds, 2U);

        assert(!HelixRegion_HasFlag(&helixHeap.regions[regAId],
                                    HELIX_REGION_FLAG_HAS_FORWARDED));
        assert(!HelixRegion_HasFlag(&helixHeap.regions[regBId],
                                    HELIX_REGION_FLAG_HAS_FORWARDED));
        for (int i = 0; i < 16; i++) {
            // Forwarded shells must have zeroed header and cleared allocBitmap.
            assert(HelixObject_LoadHeaderRelaxed((Object *)regAFwd[i]) == 0U);
            size_t fg =
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)regAFwd[i]);
            assert(!HelixBitmap_Test(&helixHeap.allocBitmap, fg));
            // Adjacent surviving objects in the same 64-bit words must stay
            // completely intact!
            assert(HelixObject_LoadHeaderRelaxed((Object *)regALive[i]) != 0U);
            size_t lg =
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)regALive[i]);
            assert(HelixBitmap_Test(&helixHeap.allocBitmap, lg));
            assert(regALive[i]->id == 103100ULL + (uint64_t)i);
        }
        for (int i = 0; i < 8; i++) {
            size_t leafG =
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)regALeaves[i]);
            assert(HelixBitmap_Test(&helixHeap.allocBitmap, leafG));
            assert(HelixObject_SafeRtti((Object *)regALeaves[i]) ==
                   charArrayRtti);
        }
        assert(HelixObject_LoadHeaderRelaxed((Object *)regBFwdShell) == 0U);
        assert(!HelixBitmap_Test(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)regBFwdShell)));
        assert(HelixBitmap_Test(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)regBLivePeer)));
        if (hadLiveBm) {
            assert(!HelixBitmap_Test(&helixHeap.liveBitmap, fwd0Gran));
        }

        // Clean up manual CSet/pin state and verify full heap soundness under
        // HelixVerify across real Young + Old collections.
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

        atomic_store_explicit(&test107Roots[0], (uintptr_t)regALive[0],
                              memory_order_release);
        atomic_store_explicit(&test107Roots[1], (uintptr_t)regALive[1],
                              memory_order_release);
        atomic_store_explicit(&test107Roots[2], (uintptr_t)destA,
                              memory_order_release);
        atomic_store_explicit(&test107Roots[3], (uintptr_t)destB,
                              memory_order_release);
        scalanative_GC_add_roots(&test107Roots[0], &test107Roots[4]);
        quiesceBgGcEnd();

        bool prevVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                               memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        HelixVerify_SetEnabled(&helixHeap, prevVerify);

        TestNode *live0After = (TestNode *)atomic_load_explicit(
            &test107Roots[0], memory_order_acquire);
        TestNode *live1After = (TestNode *)atomic_load_explicit(
            &test107Roots[1], memory_order_acquire);
        assert(live0After != NULL && live0After->id == 103100ULL);
        assert(live1After != NULL && live1After->id == 103101ULL);
        TestNode *peerB =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&live1After->next);
        assert(peerB != NULL && peerB->id == 103005ULL);

        for (int i = 0; i < 4; i++) {
            atomic_store_explicit(&test107Roots[i], 0U, memory_order_release);
        }
        scalanative_GC_remove_roots(&test107Roots[0], &test107Roots[4]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 107] PASS (generation-weighted Young budget & reserve, "
           "abort-aware survival metrics, & word-batched STW rescue/scrub "
           "OK)\n");
}

// =============================================================================
// Test 108: O(1) Init-Young STW `HELIX_REGION_FLAG_YOUNG_FULL_SCAN`, Deferred
//           Card-Scan / In-Place Tenured Cleanup & Cold-Start Nursery-Cap /
//           Proportional PLAB-Slack Budget Safety
// =============================================================================
static _Atomic(uintptr_t) t106PinHolderRoot;

NOINLINE static uintptr_t test106SeedPinnedYoungAndCleanEdge(
    uint64_t nodeId, uintptr_t obfMask, uint32_t *outPinRegionId,
    size_t *outCleanCard, size_t *outDirtyCard, bool markSeparateDirtyCard) {
    // Allocate a 256-slot Object[] (> 1 KiB -> spans >= 2 distinct 512B cards)
    // inside a fresh Young region `rPin` and permanently pin it.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 256U, sizeof(HelixRef_t));
    assert(holder != NULL);
    helixStoreRef(&t106PinHolderRoot, holder);
    scalanative_GC_helix_pin(holder);
    uint32_t rPin = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder);
    assert(atomic_load_explicit(&helixHeap.regions[rPin].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    // Force target node into a separate unpinned Young region `rTarget`.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *target = allocNode(nodeId);
    assert(target != NULL);
    uint32_t rTarget = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    assert(rTarget != rPin);
    assert(atomic_load_explicit(&helixHeap.regions[rTarget].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    // Write `holder[0] = target` and explicitly clear `cardTable` for card 0
    // to `HELIX_CARD_CLEAN` so ONLY `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` can
    // discover and update the edge during Young GC.
    ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&t106PinHolderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hCur + 1);
    HelixSlot_Store(&slots[0], false, (uintptr_t)target, memory_order_release);
    size_t cClean = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&slots[0]);
    size_t cDirty = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&slots[200]);
    assert(cDirty != cClean);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cClean],
                          HELIX_CARD_CLEAN, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cDirty],
                          markSeparateDirtyCard ? HELIX_CARD_DIRTY
                                                : HELIX_CARD_CLEAN,
                          memory_order_release);

    uintptr_t origTargetObf = (uintptr_t)target ^ obfMask;
    *outPinRegionId = rPin;
    *outCleanCard = cClean;
    *outDirtyCard = cDirty;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return origTargetObf;
}

NOINLINE static uintptr_t test106VerifyHolder(uint64_t expectedNodeId,
                                              uintptr_t obfMask) {
    ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&t106PinHolderRoot);
    assert(hCur != NULL);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hCur + 1);
    TestNode *moved =
        (TestNode *)HelixSlot_Load(&slots[0], false, memory_order_acquire);
    assert(moved != NULL);
    assert(moved->id == expectedNodeId);
    return (uintptr_t)moved ^ obfMask;
}

NOINLINE static uint32_t test106AllocTransientOnlyPinned(void) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *onlyPinned = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 16U, sizeof(HelixRef_t));
    assert(onlyPinned != NULL);
    helixStoreRef(&t106PinHolderRoot, onlyPinned);
    uint32_t rOnly = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)onlyPinned);
    HelixRegion_AddTransientPin(&helixHeap.regions[rOnly]);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return rOnly;
}

NOINLINE static uint32_t test106TransientPinTargetFromHolder(void) {
    ArrayHeader *hSkip = (ArrayHeader *)helixLoadRef(&t106PinHolderRoot);
    assert(hSkip != NULL);
    HelixAtomicRef_t *skipSlots = (HelixAtomicRef_t *)(hSkip + 1);
    uintptr_t skipTargetAddr =
        HelixSlot_Load(&skipSlots[0], false, memory_order_acquire);
    assert(skipTargetAddr != 0U);
    uint32_t rTargetSkip = HelixHeap_RegionIndex(&helixHeap, skipTargetAddr);
    HelixRegion_AddTransientPin(&helixHeap.regions[rTargetSkip]);
    return rTargetSkip;
}

NOINLINE void test_young_full_scan_flag_and_cold_start_budget_safety(void) {
    printf("[Test 108] O(1) Init-Young YOUNG_FULL_SCAN flag, tenured/skip "
           "cleanup & cold-start nursery-cap / PLAB-slack budget...\n");

    // 1. Pure policy checks: cold-start (`youngGcCount == 0`) calibration cap
    //    and proportional chasing-worker PLAB slack (reproducing the 12G
    //    prefill burst parameters).
#if UINTPTR_MAX == UINT64_MAX
    {
        HelixYoungTriggerInput y12 = {0};
        y12.committed = 1536U;
        y12.maxRegions = 1536U;
        y12.minRegions = 1536U;
        y12.regionShift = 23U; // 8 MiB -> 12 GiB fixed
        y12.regionSize = (size_t)8U << 20;
        y12.heapMaxBytes = (size_t)12ULL << 30;
        y12.youngGcCount = 0ULL;
        y12.youngSurvivalPermille = 800U;
        y12.youngSurvivalPeakPermille = 800U;
        y12.estimatedYoungGcNs = 1000000ULL;
        y12.maxRecentYoungGcNs = 1000000ULL;
        y12.youngTriggerRatio = 0.25;
        y12.minYoungRatio = 0.25;
        y12.maxYoungRatio = 0.50;
        y12.maxYoungCapRegions = 0U;
        y12.softMaxCeiling = 1536U;
        // Auto mode (`maxYoungCapRegions == 0U`): 127 regions (< 1 GiB) stays
        // silent; 128 regions (1 GiB) MUST trigger calibration Young GC #0
        // instead of waiting for 384 (3 GiB).
        y12.youngR = 127U;
        y12.freeR = 1536U - 127U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&y12));
        y12.youngR = 128U;
        y12.freeR = 1536U - 128U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&y12));
        // Explicit user cap larger than 1 GiB (256 regions = 2 GiB) MUST take
        // precedence over auto half-cap calibration on cycle #0.
        y12.maxYoungCapRegions = 256U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&y12));
        y12.youngR = 256U;
        y12.freeR = 1536U - 256U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&y12));
        // Explicit user cap smaller than 1 GiB (64 regions = 512 MiB) MUST also
        // be enforced on cycle #0 (with 63 staying silent).
        y12.maxYoungCapRegions = 64U;
        y12.youngR = 63U;
        y12.freeR = 1536U - 63U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&y12));
        y12.youngR = 64U;
        y12.freeR = 1536U - 64U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&y12));
    }
#endif
    {
        HelixYoungBudgetInput bIn = {
            .committed = 1536U,
            .freeNow = 612U,
            .growableR = 0U,
            .reserveR = 96U,
            .youngSurvivalPermille = 800U,
            .youngSurvivalPeakPermille = 800U,
            .youngGcCount = 0ULL,
            .normalWorkers = 4U,
            .maxPromotionAge = 8U,
        };
        HelixYoungBudgetOutput bOut = {0};
        HelixPolicy_ComputeYoungCSetBudget(&bIn, &bOut);
        assert(bOut.estSurv == 1.0);
        assert(bOut.toSpaceBudgetCap == 440U);
        assert(bOut.maxYoungCSet == 397U);
        HelixYoungToSpaceReserveInput rIn = {
            .committed = 1536U,
            .freeNow = 612U,
            .growableR = 0U,
            .reserveR = 96U,
            .csetCount = bOut.maxYoungCSet,
            .estSurv = bOut.estSurv,
            .toSpaceBudgetCap = bOut.toSpaceBudgetCap,
            .youngSurvivalPermille = 800U,
            .youngSurvivalPeakPermille = 800U,
            .youngGcCount = 0ULL,
            .normalWorkers = 4U,
            .maxPromotionAge = 8U,
        };
        uint32_t yRes = HelixPolicy_ComputeYoungToSpaceReserve(&rIn);
        assert(yRes == 437U && yRes <= bOut.toSpaceBudgetCap &&
               yRes <= bIn.freeNow);
        HelixYoungWeightedBudget wb12 = {0};
        HelixPolicy_ComputeYoungWeightedBudget(&bIn, &bOut, 800U, 800U, &wb12);
        assert(wb12.edenWeightPm == 1000U && wb12.resEdenWeightPm == 1000U);
        uint32_t yResW = HelixPolicy_ComputeYoungToSpaceReserveWeighted(
            &rIn, (uint64_t)bOut.maxYoungCSet * 1000ULL);
        assert(yResW == 437U && yResW <= bOut.toSpaceBudgetCap &&
               yResW <= bIn.freeNow);
    }

    // 2. Live O(1) `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` verification under
    //    `GC_HELIX_VERIFY=1` across:
    //    (a) in-place tenured pinned Young -> OLD region with CLEAN card edge,
    //    (b) `csetCount == 0` early bailout flag cleanup (normal + tenured
    //    OLD), (c) co-running `oldActive` genuine `DIRTY -> oldDeltaCards`
    //        preservation (without polluting clean cards!), and
    //    (d) mid-Young-GC `fork()` child recovery (`HelixHeap_AfterForkChild`)
    //        preserving `OLD -> Young` edges on an in-place tenured region.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    // Hold `gcCycleLock` across 2A..2D so no ambient background Old/Full GC
    // races with deterministic synchronous `CollectYoung` assertions.
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);

    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);

    atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&t106PinHolderRoot, &t106PinHolderRoot + 1);
    const uintptr_t obfMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    // 2A: Pinned Young region tenured in-place to OLD (`!oldActive`) with CLEAN
    //     card pointing to unpinned Young CSet target.
    uint32_t rPinA = UINT32_MAX;
    size_t cCleanA = 0U, cDirtyA = 0U;
    uintptr_t origTargetAObf = test106SeedPinnedYoungAndCleanEdge(
        106001ULL, obfMask, &rPinA, &cCleanA, &cDirtyA, false);
    scrubStackFrame();
    bool ranA = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ranA);
    assert(atomic_load_explicit(&helixHeap.regions[rPinA].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(!HelixRegion_HasFlag(&helixHeap.regions[rPinA],
                                HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
    uintptr_t movedAObf = test106VerifyHolder(106001ULL, obfMask);
    assert(movedAObf != origTargetAObf);
    // Card for `holder[0]` (now OLD -> Young Survivor) must be re-dirtied so a
    // second Young GC also moves `target` safely.
    assert(
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cCleanA],
                             memory_order_acquire) != HELIX_CARD_CLEAN);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uintptr_t movedA2Obf = test106VerifyHolder(106001ULL, obfMask);
    assert(movedA2Obf != movedAObf);

    atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
    scrubStackFrame();
    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);

    // 2B: `csetCount == 0` early bailout (only a transient-pinned Young region
    //     exists) must clear `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` before
    //     releasing STW.
    {
        uint32_t rOnly = test106AllocTransientOnlyPinned();
        scrubStackFrame();
        bool ranZero = HelixCollector_CollectYoung(&helixHeap, true);
        assert(!ranZero);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[rOnly],
                                    HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
        assert(HelixRegion_ReleaseTransientPin(&helixHeap.regions[rOnly]));
        atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
        scrubStackFrame();
        quiesceBgGcEnd();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_seq_cst);
    }

    // 2B2: `csetCount == 0` when a permanently-pinned Young region `rPin` is
    //      tenured in-place to `OLD` while holding a CLEAN-card reference to a
    //      transiently-pinned sibling Young region `rTarget`: the skip path
    //      MUST clear `YOUNG_FULL_SCAN` AND conservatively dirty `rPin`'s
    //      populated cards so the NEXT Young GC (after `rTarget` unpins) still
    //      discovers and evacuates `target`.
    {
        uint32_t rPinSkip = UINT32_MAX;
        size_t cCleanSkip = 0U, cDirtySkip = 0U;
        uintptr_t origSkipObf = test106SeedPinnedYoungAndCleanEdge(
            106003ULL, obfMask, &rPinSkip, &cCleanSkip, &cDirtySkip, false);
        // Transiently pin `rTarget` so EVERY Young region is pinned ->
        // `csetCount == 0`.
        uint32_t rTargetSkip = test106TransientPinTargetFromHolder();
        assert(rTargetSkip != rPinSkip);
        scrubStackFrame();
        bool ranSkipTenured = HelixCollector_CollectYoung(&helixHeap, true);
        assert(!ranSkipTenured);
        assert(atomic_load_explicit(&helixHeap.regions[rPinSkip].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[rPinSkip],
                                    HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&helixHeap.cardTable[cCleanSkip],
                   memory_order_acquire) != HELIX_CARD_CLEAN);
        // Release transient pin on `rTargetSkip`; next Young GC must evacuate
        // `target` via the conservatively dirtied `rPinSkip` (now OLD) card.
        assert(
            HelixRegion_ReleaseTransientPin(&helixHeap.regions[rTargetSkip]));
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        uintptr_t movedSkipObf = test106VerifyHolder(106003ULL, obfMask);
        assert(movedSkipObf != origSkipObf);
        atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
        scrubStackFrame();
        quiesceBgGcEnd();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_seq_cst);
    }

    // 2C: Co-running `oldActive == true`: pinned Young stays YOUNG_SURVIVOR,
    //     clean card `cCleanC` still discovers & evacuates Young CSet target
    //     WITHOUT polluting `oldDeltaCards[cCleanC]`, while pre-existing
    //     `HELIX_CARD_DIRTY` on `cDirtyC` IS strictly preserved into
    //     `oldDeltaCards[cDirtyC]` (never clobbered by legacy YOUNG_ONLY!).
    uint32_t rPinC = UINT32_MAX;
    size_t cCleanC = 0U, cDirtyC = 0U;
    uintptr_t origTargetCObf = test106SeedPinnedYoungAndCleanEdge(
        106002ULL, obfMask, &rPinC, &cCleanC, &cDirtyC, true);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cCleanC],
                          HELIX_CARD_CLEAN, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cDirtyC],
                          HELIX_CARD_CLEAN, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    scrubStackFrame();
    bool ranC = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    assert(ranC);
    assert(atomic_load_explicit(&helixHeap.regions[rPinC].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(!HelixRegion_HasFlag(&helixHeap.regions[rPinC],
                                HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cDirtyC],
               memory_order_acquire) == HELIX_CARD_DIRTY);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cCleanC],
               memory_order_acquire) == HELIX_CARD_CLEAN);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cDirtyC],
                          HELIX_CARD_CLEAN, memory_order_release);
    uintptr_t movedCObf = test106VerifyHolder(106002ULL, obfMask);
    assert(movedCObf != origTargetCObf);
    atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
    scrubStackFrame();
    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 2D: Mid-Young-GC `fork()` child recovery (`HelixHeap_AfterForkChild`):
    //     an in-place tenured `OLD` region carrying `YOUNG_FULL_SCAN` with a
    //     CLEAN `cardTable` edge to a Young target MUST have its populated
    //     cards dirtied before `YOUNG_FULL_SCAN` is cleared so the child's next
    //     Young GC discovers & evacuates the target without dangling pointers.
#if !defined(_WIN32) && !defined(HELIX_TEST_HAS_TSAN)
    {
        quiesceBgGcBegin();
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_seq_cst);
        uint32_t rPinF = UINT32_MAX;
        size_t cCleanF = 0U, cDirtyF = 0U;
        uintptr_t origForkObf = test106SeedPinnedYoungAndCleanEdge(
            106004ULL, obfMask, &rPinF, &cCleanF, &cDirtyF, false);
        quiesceBgGcEnd();
        fflush(stdout);
        fflush(stderr);
        pid_t child = fork();
        assert(child >= 0);
        if (child == 0) {
            // Simulate mid-Young-GC parent state right after Init-Young STW
            // tenured `rPinF` in-place to `OLD` with `YOUNG_FULL_SCAN` and
            // swapped `cardTable <-> cardSnapshot` (both CLEAN at `cCleanF`)
            // before parallel card scanning ran.
            HelixRegion *rf = &helixHeap.regions[rPinF];
            atomic_store_explicit(&rf->state, HELIX_REGION_OLD,
                                  memory_order_relaxed);
            HelixRegion_SetFlag(rf, HELIX_REGION_FLAG_YOUNG_FULL_SCAN);
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.cardTable[cCleanF],
                HELIX_CARD_CLEAN, memory_order_relaxed);
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.cardSnapshot[cCleanF],
                HELIX_CARD_CLEAN, memory_order_relaxed);
            atomic_store_explicit(&helixHeap.youngGcActive, true,
                                  memory_order_relaxed);
            HelixMutatorThreads_AfterForkChild();
            HelixHeap_AfterForkChild(&helixHeap);
            assert(!HelixRegion_HasFlag(rf, HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
            assert(atomic_load_explicit(
                       (_Atomic(uint8_t) *)&helixHeap.cardTable[cCleanF],
                       memory_order_acquire) == HELIX_CARD_DIRTY);
            scrubStackFrame();
            bool childRanY = HelixCollector_CollectYoung(&helixHeap, true);
            assert(childRanY);
            uintptr_t movedForkObf = test106VerifyHolder(106004ULL, obfMask);
            assert(movedForkObf != origForkObf);
            _exit(0);
        }
        int status = 0;
        pid_t waited;
        do {
            waited = waitpid(child, &status, 0);
        } while (waited < 0 && errno == EINTR);
        assert(waited == child);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
        atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }
#endif

    // Final clean teardown & zero-leak check across all committed regions.
    atomic_store_explicit(&t106PinHolderRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t106PinHolderRoot, &t106PinHolderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    uint32_t commFinal = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t id = 0U; id < commFinal; id++) {
        assert(!HelixRegion_HasFlag(&helixHeap.regions[id],
                                    HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
    }
    HelixVerify_SetEnabled(&helixHeap, prevVerify);

    printf("  [Test 108] PASS (12G cold-start 1GiB cap + PLAB slack 397/440, "
           "O(1) YOUNG_FULL_SCAN tenured/skip cleanup & oldActive DIRTY "
           "preservation OK)\n");
}

// =============================================================================
// Test 109: Pinned-Young 3-Cycle Convergence, Zero-Lag `youngCleanHandle` Fast
// Path, `runtimeClassPoolUsed` Clamping, STW Roofline Wakeup Gate & Movable
// `StableRef` Thread-Create Handoff
// =============================================================================
static _Atomic(uint64_t) test109TraceCalls;
static _Atomic(uintptr_t) test109Roots[4];

static void test109ObjectTracer(void **fields, GC_ScanRangeFn *scan,
                                void *ctx) {
    MockCapturedStack *st = (MockCapturedStack *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&fields[0], memory_order_acquire);
    if (st == NULL || st->skipScan) {
        return;
    }
    atomic_fetch_add_explicit(&test109TraceCalls, 1ULL, memory_order_relaxed);
    scan(ctx, &st->words[0], &st->words[16]);
}

#define TEST109_ADDR_MASK ((uintptr_t)0x5A5AA5A55A5AA5A5ULL)

static NOINLINE uintptr_t test109AllocPinnedYoungInOwner(
    _Atomic(uintptr_t) *ownerRoot, MockCapturedStack *stackBuf, uint64_t nodeId,
    uint32_t *outPinReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *target = allocNode(nodeId);
    assert(target != NULL);
    uint32_t regId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    assert(atomic_load_explicit(&helixHeap.regions[regId].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    *outPinReg = regId;
    uintptr_t origAddr = (uintptr_t)target;
    stackBuf->words[0] = origAddr;

    // Isolate the owner wrapper in a separate Young region so ONLY `stackBuf`
    // pins `regId`.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(owner != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner) != regId);
    owner->capturedStackBuf = (void *)stackBuf;
    scalanative_GC_trace_owned(owner, test109ObjectTracer, test109ObjectTracer);
    helixStoreRef(ownerRoot, owner);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return origAddr ^ TEST109_ADDR_MASK;
}

static NOINLINE void test109AllocFreshDummyYoung(uint64_t nodeId) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dummy = allocNode(nodeId);
    assert(dummy != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void test109AllocNonVtPinnedYoung(_Atomic(uintptr_t) *rootSlot,
                                                  uint64_t nodeId,
                                                  uint32_t *outReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *obj = allocNode(nodeId);
    assert(obj != NULL);
    *outReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)obj);
    helixStoreRef(rootSlot, obj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void test109ResumeOwner(_Atomic(uintptr_t) *ownerRoot,
                                        MockCapturedStack *stackBuf) {
    MockSuspendedStacks *owner = (MockSuspendedStacks *)helixLoadRef(ownerRoot);
    assert(owner != NULL);
    atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0U,
                          memory_order_release);
    atomic_store_explicit(ownerRoot, 0U, memory_order_release);
    stackBuf->words[0] = 0U;
}

static NOINLINE void test109VerifyStackTarget(const MockCapturedStack *stackBuf,
                                              uintptr_t maskedAddr,
                                              uint64_t expectedId) {
    uintptr_t actual = stackBuf->words[0];
    assert((actual ^ TEST109_ADDR_MASK) == maskedAddr);
    verifyNode((TestNode *)actual, expectedId);
}

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
typedef struct Test109CArg {
    uint64_t magic;
    _Atomic(uint64_t) observed;
} Test109CArg;

static _Atomic(uint64_t) test109ThreadObserved[8];
static _Atomic(uint32_t) test109ThreadStarted;

static ThreadRoutineReturnType test109ExactNodeThreadFn(void *arg) {
    TestNode *n = (TestNode *)arg;
    assert(n != NULL);
    uint64_t id = n->id;
    verifyNode(n, id);
    TestNode *child = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
    assert(child != NULL);
    verifyNode(child, id + 1000ULL);
    uint32_t slot = (uint32_t)(id - 109400ULL);
    assert(slot < 4U);
    atomic_store_explicit(&test109ThreadObserved[slot], id,
                          memory_order_release);
    atomic_fetch_add_explicit(&test109ThreadStarted, 1U, memory_order_release);
    return (ThreadRoutineReturnType)0;
}

static ThreadRoutineReturnType test109InteriorPtrThreadFn(void *arg) {
    uint64_t *idPtr = (uint64_t *)arg;
    assert(idPtr != NULL);
    uint64_t id = *idPtr;
    assert(id >= 109500ULL && id < 109504ULL);
    uint32_t slot = 4U + (uint32_t)(id - 109500ULL);
    atomic_store_explicit(&test109ThreadObserved[slot], id,
                          memory_order_release);
    atomic_fetch_add_explicit(&test109ThreadStarted, 1U, memory_order_release);
    return (ThreadRoutineReturnType)0;
}

static ThreadRoutineReturnType test109NonHeapArgThreadFn(void *arg) {
    Test109CArg *cArg = (Test109CArg *)arg;
    assert(cArg != NULL && cArg->magic == 0xC0FFEE109ULL);
    atomic_store_explicit(&cArg->observed, cArg->magic, memory_order_release);
    return (ThreadRoutineReturnType)0;
}

static NOINLINE void
test109SpawnManagedArgThread(pthread_t *th, uint64_t nodeId, bool interiorPtr) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *node = allocNode(nodeId);
    assert(node != NULL);
    if (!interiorPtr) {
        TestNode *child = allocNode(nodeId + 1000ULL);
        assert(child != NULL);
        helixStoreRef((HelixAtomicRef_t *)&node->next, child);
    }
    void *arg = interiorPtr ? (void *)&node->id : (void *)node;
    ThreadStartRoutine fn =
        interiorPtr ? test109InteriorPtrThreadFn : test109ExactNodeThreadFn;
    int rc = scalanative_GC_pthread_create(th, NULL, fn, arg);
    assert(rc == 0);
}
#endif

NOINLINE void test_pinned_vt_convergence_root_gate_and_pthread_handoff(void) {
    printf("[Test 109] Pinned-Young 3-cycle convergence, zero-lag "
           "youngCleanHandle fast path, runtimeClassPool clamping & movable "
           "pthread handoff...\n");

    // -------------------------------------------------------------------------
    // 1. Pure policy contracts: pinned promo age cap, exact zero-lag tenure
    //    parity, and overflow-free STW root Roofline wakeup gate.
    // -------------------------------------------------------------------------
    assert(HelixPolicy_ComputePinnedYoungPromoAge(8U, 8U, true) == 3U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(4U, 4U, true) == 3U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(2U, 8U, true) == 2U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(0U, 8U, true) == 2U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(8U, 1U, true) == 1U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(8U, 8U, false) == 8U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(5U, 8U, false) == 5U);
    assert(HelixPolicy_ComputePinnedYoungPromoAge(2U, 8U, false) == 2U);

    assert(
        !HelixPolicy_WillPinnedRegionTenureThisStw(true, 10U, 3U, 1U, false));
    assert(
        !HelixPolicy_WillPinnedRegionTenureThisStw(false, 10U, 3U, 1U, true));
    assert(
        !HelixPolicy_WillPinnedRegionTenureThisStw(false, 10U, 0U, 1U, false));
    assert(
        !HelixPolicy_WillPinnedRegionTenureThisStw(false, 0U, 3U, 0U, false));
    assert(
        !HelixPolicy_WillPinnedRegionTenureThisStw(false, 1U, 3U, 0U, false));
    assert(HelixPolicy_WillPinnedRegionTenureThisStw(false, 2U, 3U, 0U, false));
    assert(HelixPolicy_WillPinnedRegionTenureThisStw(false, 0U, 3U, 1U, false));

    const size_t wakeB = (size_t)128U << 10;
    const size_t specEstB = (size_t)4U << 10;
    assert(HelixPolicy_ComputeStwRootWorkUnits(40U << 10, 20U << 10, 0U, 0U, 0U,
                                               36U, true, wakeB,
                                               specEstB) == 1U);
    assert(HelixPolicy_ComputeStwRootWorkUnits(200U << 10, 20U << 10, 0U, 0U,
                                               0U, 36U, true, wakeB,
                                               specEstB) == 2U);
    assert(HelixPolicy_ComputeStwRootWorkUnits(16U << 10, 16U << 10, 64U, 0U,
                                               0U, 36U, true, wakeB,
                                               specEstB) >= 2U);
    assert(HelixPolicy_ComputeStwRootWorkUnits(SIZE_MAX, SIZE_MAX, SIZE_MAX,
                                               SIZE_MAX, SIZE_MAX, 16U, true,
                                               wakeB, specEstB) == 16U);
    assert(HelixPolicy_ComputeStwRootWorkUnits(40U << 10, 20U << 10, 0U, 0U, 0U,
                                               0U, true, wakeB,
                                               specEstB) == 0U);

    // -------------------------------------------------------------------------
    // 2. Live-heap pinned-Young 3-cycle bounded convergence + zero-lag same-STW
    //    `youngCleanHandle` caching + zero-allocBitmap fast path & invalidation
    //    + transient 2-cycle unpin reclamation + non-VT root-pin negative
    //    control (retains full `tenuringThreshold == 8`!).
    // -------------------------------------------------------------------------
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint8_t savedMaxPromo = helixHeap.maxPromotionAge;
    uint32_t savedOldTrig = atomic_load_explicit(
        &helixHeap.oldTriggerMinRegions, memory_order_acquire);
    GC_ObjectTracerFn *savedTracer =
        atomic_load_explicit(&helixHeap.objectTracer, memory_order_acquire);
    atomic_store_explicit(&helixHeap.objectTracer, NULL, memory_order_release);
    helixHeap.maxPromotionAge = 8U;
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    for (int i = 0; i < 4; i++) {
        atomic_store_explicit(&test109Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test109Roots[0], &test109Roots[4]);
    atomic_store_explicit(&test109TraceCalls, 0ULL, memory_order_release);

    MockCapturedStack *pinStack =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    MockCapturedStack *transStack =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    assert(pinStack != NULL && transStack != NULL);

    uint32_t pinReg = UINT32_MAX;
    uint32_t transReg = UINT32_MAX;
    uint32_t nonVtPinReg = UINT32_MAX;
    uintptr_t pinMask = test109AllocPinnedYoungInOwner(
        &test109Roots[0], pinStack, 109100ULL, &pinReg);
    uintptr_t transMask = test109AllocPinnedYoungInOwner(
        &test109Roots[1], transStack, 109200ULL, &transReg);
    // Negative control: a Young region pinned ONLY by a non-VT conservative
    // root (`test109Roots[2]`) must NOT prematurely tenure at age 3 when
    // `tenuringThreshold == 8`!
    test109AllocNonVtPinnedYoung(&test109Roots[2], 109300ULL, &nonVtPinReg);
    assert(pinReg != transReg && pinReg != nonVtPinReg &&
           transReg != nonVtPinReg);

    // Cycle 1 (`age 0 -> 1`): all pinned Young regions stay YOUNG_SURVIVOR;
    // both immutable VT owners scan once and cache `(youngCleanHandle,
    // youngPinR0)` for O(1) pin-replay on cycles 2 and 3.
    test109AllocFreshDummyYoung(109901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[pinReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[pinReg].age,
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&helixHeap.regions[transReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[nonVtPinReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) == 0ULL);
    uint64_t callsAfter1 =
        atomic_load_explicit(&test109TraceCalls, memory_order_acquire);
    assert(callsAfter1 == 2ULL);
    // The pause traced two special objects of unknown depth. The count of
    // mutators that scales the GC intensity must still be the real one.
    assert(atomic_load_explicit(&helixHeap.lastStwMutatorCount,
                                memory_order_acquire) >= 1U);

    // Cycle 2 (`age 1 -> 2`): keep `tenuringThreshold = 8` explicitly; ALL
    // still remain YOUNG_SURVIVOR (`age == 2 < vtPinnedPromoAge == 3`), proving
    // transient 1-2 cycle pins are NOT prematurely promoted while both dormant
    // VT stacks replay their cached pins in O(1) with ZERO stack re-walks!
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    quiesceBgGcEnd();
    test109AllocFreshDummyYoung(109902ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[pinReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[pinReg].age,
                                memory_order_acquire) == 2U);
    assert(atomic_load_explicit(&helixHeap.regions[transReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[nonVtPinReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) == 2ULL);
    uint64_t callsAfter2 =
        atomic_load_explicit(&test109TraceCalls, memory_order_acquire);
    assert(callsAfter2 == 2ULL);

    // Unpin `transStack` after Cycle 2: proves transient 2-cycle pin reclaims
    // cleanly to FREE on Cycle 3 while persistent VT `pinStack` converges to
    // OLD in O(1) and non-VT `nonVtPinReg` stays YOUNG_SURVIVOR (`age == 3 <
    // 8`)!
    test109ResumeOwner(&test109Roots[1], transStack);

    // Cycle 3 (`age 2 -> 3 == vtPinnedPromoAge`, despite
    // `tenuringThreshold=8`):
    // - `transReg` MUST reclaim to FREE.
    // - `pinReg` (VT-pinned) MUST tenure in-place to OLD via O(1) pin replay.
    // - `nonVtPinReg` (non-VT root-pinned) MUST stay YOUNG_SURVIVOR (`age ==
    // 3`)
    //   and MUST NOT prematurely promote to OLD!
    // - `pinStack`'s owner MUST clear its cached `youngPinR0` slot during
    //   Cycle 3 itself (zero extra stack walk and zero stale region ID!).
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    quiesceBgGcEnd();
    test109AllocFreshDummyYoung(109903ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[transReg].state,
                                memory_order_acquire) == HELIX_REGION_FREE);
    assert(atomic_load_explicit(&helixHeap.regions[pinReg].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[nonVtPinReg].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[nonVtPinReg].age,
                                memory_order_acquire) == 3U);
    // Ephemeral `HELIX_REGION_FLAG_YOUNG_VT_PIN` MUST be 0 on EVERY committed
    // region once Init-Young STW has released!
    uint32_t comm109 = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t rId = 0U; rId < comm109; rId++) {
        assert(!HelixRegion_HasFlag(&helixHeap.regions[rId],
                                    HELIX_REGION_FLAG_YOUNG_VT_PIN));
    }
    uint64_t callsAfter3 =
        atomic_load_explicit(&test109TraceCalls, memory_order_acquire);
    assert(callsAfter3 == 2ULL);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) >= 1ULL);

    // Release non-VT root so `nonVtPinReg` reclaims cleanly in Young on Cycle 4
    // (zero Old pollution!), while VT `pinStack`'s owner hits the O(1)
    // zero-allocBitmap `youngCleanHandle` fast path without invoking
    // `test109ObjectTracer`!
    atomic_store_explicit(&test109Roots[2], 0U, memory_order_release);
    test109AllocFreshDummyYoung(109904ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[nonVtPinReg].state,
                                memory_order_acquire) == HELIX_REGION_FREE);
    assert(atomic_load_explicit(&test109TraceCalls, memory_order_acquire) ==
           callsAfter3);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) >= 1ULL);
    test109VerifyStackTarget(pinStack, pinMask, 109100ULL);
    (void)transMask;

    // Fast-path invalidation on resume: clearing `capturedStackBuf = NULL`
    // MUST fall through the fast path, clear `youngCleanHandle`, bump
    // `stwResumedSpecials`, and prune the entry!
    test109ResumeOwner(&test109Roots[0], pinStack);
    test109AllocFreshDummyYoung(109905ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.stwResumedSpecials,
                                memory_order_acquire) >= 1U);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) == 0ULL);

    free(pinStack);
    free(transStack);
    scalanative_GC_remove_roots(&test109Roots[0], &test109Roots[4]);

    // -------------------------------------------------------------------------
    // 3. `HelixRoots_EffectiveCustomRootEnd` (`runtimeClassPoolUsed` clamping)
    //    + single-threaded small-root Init-Young STW gate + zero diag overhead.
    // -------------------------------------------------------------------------
    {
        void *poolBase = scalanative_runtime_class_pool();
        size_t poolSize = scalanative_runtime_class_pool_size();
        size_t poolUsed = scalanative_runtime_class_pool_used();
        assert(poolBase != NULL && poolSize >= 4096U && poolUsed <= poolSize);
        void *poolEnd = (uint8_t *)poolBase + poolSize;
        void *effEnd = HelixRoots_EffectiveCustomRootEnd(poolBase, poolEnd);
        assert(effEnd == (uint8_t *)poolBase + poolUsed);
        if (poolUsed < poolSize) {
            assert(effEnd < poolEnd);
        }
        // Non-pool custom ranges must remain completely untouched.
        uintptr_t localBuf[4] = {0};
        assert(HelixRoots_EffectiveCustomRootEnd(&localBuf[0], &localBuf[4]) ==
               (void *)&localBuf[4]);

        // With 0 specials and shallow main stack, exact stack measurement +
        // runtimeClassPool clamping keeps Init-Young STW root scan on 1 worker.
        test109AllocFreshDummyYoung(109906ULL);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        assert(atomic_load_explicit(&helixHeap.lastStwRootWorkers,
                                    memory_order_acquire) == 1U);
        if (HelixSynchronizer_DiagSlowStwNs() == 0ULL) {
            assert(atomic_load_explicit(&helixHeap.lastStwDiagStackBytes,
                                        memory_order_acquire) == 0ULL);
        }
    }

    // -------------------------------------------------------------------------
    // 4. `scalanative_GC_pthread_create`: movable `StableRef` handoff for both
    //    exact managed objects and interior pointers + non-heap C bypass +
    //    Managed->Unmanaged transition with zero `StableRef` / footprint leaks.
    // -------------------------------------------------------------------------
#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
    {
        size_t activeBefore = atomic_load_explicit(
            &helixHeap.stableRefs.activeCount, memory_order_acquire);
        atomic_store_explicit(&test109ThreadStarted, 0U, memory_order_release);
        for (int i = 0; i < 8; i++) {
            atomic_store_explicit(&test109ThreadObserved[i], 0ULL,
                                  memory_order_release);
        }

        pthread_t ths[8];
        for (int i = 0; i < 4; i++) {
            test109SpawnManagedArgThread(&ths[i], 109400ULL + (uint64_t)i,
                                         false);
            test109SpawnManagedArgThread(&ths[4 + i], 109500ULL + (uint64_t)i,
                                         true);
            // Force a Young GC right after spawning while child threads may
            // still be bootstrapping through `helixProxyThreadStart`: `args`
            // MUST survive relocation via `argsStableRef` without UAF!
            scrubStackFrame();
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        for (int i = 0; i < 8; i++) {
            assert(pthread_join(ths[i], NULL) == 0);
        }
        assert(atomic_load_explicit(&test109ThreadStarted,
                                    memory_order_acquire) == 8U);
        for (int i = 0; i < 4; i++) {
            assert(atomic_load_explicit(&test109ThreadObserved[i],
                                        memory_order_acquire) ==
                   109400ULL + (uint64_t)i);
            assert(atomic_load_explicit(&test109ThreadObserved[4 + i],
                                        memory_order_acquire) ==
                   109500ULL + (uint64_t)i);
        }
        // Non-heap C pointer argument bypasses StableRef cleanly.
        Test109CArg cArg;
        cArg.magic = 0xC0FFEE109ULL;
        atomic_init(&cArg.observed, 0ULL);
        pthread_t cTh;
        assert(scalanative_GC_pthread_create(
                   &cTh, NULL, test109NonHeapArgThreadFn, &cArg) == 0);
        assert(pthread_join(cTh, NULL) == 0);
        assert(atomic_load_explicit(&cArg.observed, memory_order_acquire) ==
               0xC0FFEE109ULL);

        assert(atomic_load_explicit(&helixHeap.stableRefs.activeCount,
                                    memory_order_acquire) == activeBefore);
    }
#endif

    // Restore heap settings and clean up with Full STW.
    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = savedMaxPromo;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldTrig,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.objectTracer, savedTracer,
                          memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 109] PASS (pinned-Young 3-cycle convergence, zero-lag "
           "youngCleanHandle fast path, runtimeClassPool clamping, STW root "
           "gate & movable StableRef pthread handoff OK)\n");
}

// =============================================================================
// Test 111: Lock-Free Async-Signal-Safe StackTrace Formatter, 3-Tier Symbol
//           Fallback (Zero Dropped Frames), Reentrancy Guard & 4-Thread TSan
// =============================================================================
#include "StackTrace.h"

#ifndef _WIN32
static SN_ThreadLocal int test111ReentrantFd = -1;
static SN_ThreadLocal int test111ReentrantHookHits = 0;

static void test111ReentrantStepHook(int stepIndex) {
    if (stepIndex == 1 && test111ReentrantFd >= 0) {
        test111ReentrantHookHits++;
        int savedErr = errno;
        errno = EBUSY;
        // Simulate nested signal handler re-entering StackTrace on same thread:
        // must detect g_stackTraceOwner == selfTag immediately, write 0 bytes,
        // preserve errno, and leave outer walk intact.
        StackTrace_PrintStackTraceToFd(test111ReentrantFd);
        assert(errno == EBUSY);
        errno = savedErr;
    }
}

static size_t test111ReadAllFd(int fd, char *buf, size_t cap) {
    assert(lseek(fd, 0, SEEK_SET) == 0);
    size_t total = 0U;
    while (total + 1U < cap) {
        ssize_t n = read(fd, buf + total, cap - 1U - total);
        if (n > 0) {
            total += (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
    buf[total] = '\0';
    return total;
}

static size_t test111CountSubstr(const char *hay, const char *needle) {
    size_t c = 0U;
    size_t nlen = strlen(needle);
    const char *p = hay;
    while ((p = strstr(p, needle)) != NULL) {
        c++;
        p += nlen;
    }
    return c;
}

static void *test111ConcurrentWorker(void *arg) {
    int fd = *(const int *)arg;
    HelixTestMockFrame localFrames[4] = {
        {0x401000U, 0, "_SM11app.Worker$D4stepE", 0x18U, -1, NULL, 0U},
        {0x402000U, 0, "app_bin+0x2000", 0U, -1, NULL, 0U},
        {0x403000U, -1, NULL, 0U, 0, "c_runtime_entry", 0x44U},
        {0x404abcU, -1, NULL, 0U, -1, NULL, 0U},
    };
    helixTestConfigureMockUnwind(localFrames, 4, NULL);
    for (int iter = 0; iter < 24; iter++) {
        StackTrace_PrintStackTraceToFd(fd);
    }
    helixTestConfigureMockUnwind(NULL, 0, NULL);
    return NULL;
}
#endif

NOINLINE void test_stacktrace_signal_safe_formatter_and_fallback(void) {
    printf("[Test 111] Lock-Free Async-Signal-Safe StackTrace Formatter, "
           "3-Tier Fallback & Reentrancy Guard...\n");
#ifdef _WIN32
    StackTrace_PrintStackTraceToFd(-1);
    printf("  [Test 111] PASS (Windows negative-fd guard OK)\n");
#else
    // 1. 3-tier resolution + same-thread signal reentrancy + errno
    // preservation:
    //    - Frame 0: SCALANATIVE_SYMBOL_TABLE hit with non-zero offset
    //    - Frame 1: module+0x<rva> hit with offset == 0 + nested reentrancy!
    //    - Frame 2: get_proc_name_by_ip miss -> cursor get_proc_name fallback
    //    - Frame 3: both miss -> raw 0x<hex_pc> fallback (ZERO dropped frames!)
    {
        HelixTestMockFrame frames[4] = {
            {0x550010U, 0, "_SM16scala.AppObject$D4mainE", 0x2cU, -1, NULL, 0U},
            {0x550080U, 0, "my_service+0x8080", 0U, -1, NULL, 0U},
            {0x550120U, -1, NULL, 0U, 0, "dladdr_cursor_fallback", 0xcU},
            {0x7f00deadU, -1, NULL, 0U, -1, NULL, 0U},
        };
        FILE *outerTmp = tmpfile();
        FILE *innerTmp = tmpfile();
        assert(outerTmp != NULL && innerTmp != NULL);
        int outerFd = fileno(outerTmp);
        int innerFd = fileno(innerTmp);
        test111ReentrantFd = innerFd;
        test111ReentrantHookHits = 0;

        helixTestConfigureMockUnwind(frames, 4, test111ReentrantStepHook);
        errno = EAGAIN;
        StackTrace_PrintStackTraceToFd(outerFd);
        assert(errno == EAGAIN);
        assert(test111ReentrantHookHits == 1);
        test111ReentrantFd = -1;
        helixTestConfigureMockUnwind(NULL, 0, NULL);

        char innerBuf[128];
        assert(test111ReadAllFd(innerFd, innerBuf, sizeof(innerBuf)) == 0U);

        char outerBuf[2048];
        size_t n = test111ReadAllFd(outerFd, outerBuf, sizeof(outerBuf));
        assert(n > 0U);
        const char *expected = "\tat _SM16scala.AppObject$D4mainE+0x2c\n"
                               "\tat my_service+0x8080\n"
                               "\tat dladdr_cursor_fallback+0xc\n"
                               "\tat 0x7f00dead\n";
        assert(strcmp(outerBuf, expected) == 0);
        fclose(innerTmp);
        fclose(outerTmp);
    }

    // 2. Exact MaxFrames (128) boundary, 131-frame summary, and 5000-step
    //    runaway cycle cap (4096 -> "... and 3968+ more").
    {
        FILE *tmp128 = tmpfile();
        assert(tmp128 != NULL);
        helixTestConfigureMockUnwind(NULL, 128, NULL);
        StackTrace_PrintStackTraceToFd(fileno(tmp128));
        char *buf = (char *)malloc(65536U);
        assert(buf != NULL);
        assert(test111ReadAllFd(fileno(tmp128), buf, 65536U) > 0U);
        assert(test111CountSubstr(buf, "\tat ") == 128U);
        assert(strstr(buf, "... and ") == NULL);
        fclose(tmp128);

        FILE *tmp131 = tmpfile();
        assert(tmp131 != NULL);
        helixTestConfigureMockUnwind(NULL, 131, NULL);
        StackTrace_PrintStackTraceToFd(fileno(tmp131));
        assert(test111ReadAllFd(fileno(tmp131), buf, 65536U) > 0U);
        assert(test111CountSubstr(buf, "\tat ") == 128U);
        assert(strstr(buf, "\t... and 3 more\n") != NULL);
        fclose(tmp131);

        FILE *tmp5000 = tmpfile();
        assert(tmp5000 != NULL);
        helixTestConfigureMockUnwind(NULL, 5000, NULL);
        StackTrace_PrintStackTraceToFd(fileno(tmp5000));
        assert(test111ReadAllFd(fileno(tmp5000), buf, 65536U) > 0U);
        assert(test111CountSubstr(buf, "\tat ") == 128U);
        assert(strstr(buf, "\t... and 3968+ more\n") != NULL);
        fclose(tmp5000);

        helixTestConfigureMockUnwind(NULL, 0, NULL);
        free(buf);
    }

    // 3. 4-thread TSan concurrent contention on shared fd: zero torn lines.
    {
        FILE *tmpMt = tmpfile();
        assert(tmpMt != NULL);
        int fd = fileno(tmpMt);
        pthread_t th[4];
        for (int i = 0; i < 4; i++) {
            assert(pthread_create(&th[i], NULL, test111ConcurrentWorker, &fd) ==
                   0);
        }
        for (int i = 0; i < 4; i++) {
            assert(pthread_join(th[i], NULL) == 0);
        }
        char *buf = (char *)malloc(65536U);
        assert(buf != NULL);
        size_t n = test111ReadAllFd(fd, buf, 65536U);
        fclose(tmpMt);
        assert(n > 0U && buf[n - 1U] == '\n');
        size_t lineCount = 0U;
        const char *p = buf;
        while (*p != '\0') {
            assert(*p == '\t');
            const char *nl = strchr(p, '\n');
            assert(nl != NULL);
            for (const char *c = p + 1; c < nl; c++) {
                assert(*c != '\t');
            }
            lineCount++;
            p = nl + 1;
        }
        assert(lineCount == 4U * 24U * 4U);
        free(buf);
    }
    printf("  [Test 111] PASS (3-tier symbol/PC fallback, 0 dropped frames, "
           "reentrancy guard, 128/4096 caps & 4-thread TSan contention OK)\n");
#endif
}

// =============================================================================
// [Test 112] Active-pool 64-bit filter zero-false-negative clearing, TTAS
//            pool clears, lock-free zero-gap `HelixHeap_ClearRecycledGaps`,
//            `RetireBuffersEx`, `YieldWhileStwActive`, Final-Mark region
//            worker sizing, and bounded TTSP timeout policy verification
// =============================================================================
static _Atomic(uintptr_t) test110PinRoot = 0U;

static NOINLINE void test110_allocAndPinIntoRoot(void) {
    TestNode *pNode = allocNode(11001ULL);
    assert(pNode != NULL);
    scalanative_GC_helix_pin(pNode);
    atomic_store_explicit(&test110PinRoot, (uintptr_t)pNode,
                          memory_order_release);
}

static NOINLINE void test110_verifyPoolFilterAndGaps(void) {
    // 3. `HelixHeap_DeferFreeOldBatchSTW` active-pool 64-bit filter soundness
    //    across all 8 pools including 4x Medium Super-Region interior
    //    constituents (on a clean isolated live Old/Medium region batch).
    quiesceBgGcBegin();
    {
        HelixRegion *oldA =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        HelixRegion *oldB =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        HelixRegion *oldKeep =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        HelixRegion *medHead = HelixHeap_AllocHumongousRegions(
            &helixHeap, HELIX_MEDIUM_SUPER_SPAN);
        assert(oldA != NULL && oldB != NULL && oldKeep != NULL &&
               medHead != NULL);

        uint32_t idA = oldA->id;
        uint32_t idB = oldB->id;
        uint32_t idKeep = oldKeep->id;
        uint32_t idMedHead = medHead->id;
        uint32_t idMedConstituent = idMedHead + 2U;

        // Place test IDs into active copy/survivor/pinned/raw/medium slots.
        atomic_store_explicit(&helixHeap.activeOldCopyPool.slots[1], idA,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeOldCopyPool.slots[2], idKeep,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeOldLeafCopyPool.slots[3], idB,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeSurvivorCopyPool.slots[4], idA,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activePinnedPool.slots[5], idB,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeRawPtrPool.slots[6], idA,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeSurvivorByAge[2], idB,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.activeSurvivorByAge[3], idKeep,
                              memory_order_release);

        mutex_lock(&helixHeap.activeMediumPool.lock);
        helixHeap.activeMediumPool.slots[0].cursor = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, idMedHead);
        helixHeap.activeMediumPool.slots[0].limit =
            helixHeap.activeMediumPool.slots[0].cursor +
            (size_t)HELIX_MEDIUM_SUPER_SPAN * helixHeap.regionSize;
        atomic_store_explicit(&helixHeap.activeMediumPool.slots[0].headId,
                              idMedHead, memory_order_release);
        atomic_fetch_or_explicit(&helixHeap.activeMediumPool.activeMask, 1U,
                                 memory_order_release);
        mutex_unlock(&helixHeap.activeMediumPool.lock);

        // Defer-free batch includes `idA`, `idB`, and ALL 4 constituents of
        // `medHead` (specifically testing constituent-based medium clear too).
        uint32_t batch[2 + HELIX_MEDIUM_SUPER_SPAN];
        batch[0] = idA;
        batch[1] = idB;
        batch[2] = idMedConstituent; // put interior constituent first!
        uint32_t bPos = 3U;
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            if (idMedHead + k != idMedConstituent) {
                batch[bPos++] = idMedHead + k;
            }
        }
        assert(bPos == 2U + HELIX_MEDIUM_SUPER_SPAN);

        HelixHeap_DeferFreeOldBatchSTW(&helixHeap, batch, bPos);

        // Every deferred region MUST be cleared from every active pool, while
        // `idKeep` (not in batch) MUST remain untouched.
        assert(atomic_load_explicit(&helixHeap.activeOldCopyPool.slots[1],
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activeOldCopyPool.slots[2],
                                    memory_order_acquire) == idKeep);
        assert(atomic_load_explicit(&helixHeap.activeOldLeafCopyPool.slots[3],
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activeSurvivorCopyPool.slots[4],
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activePinnedPool.slots[5],
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activeRawPtrPool.slots[6],
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activeSurvivorByAge[2],
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activeSurvivorByAge[3],
                                    memory_order_acquire) == idKeep);
        assert(atomic_load_explicit(&helixHeap.activeMediumPool.slots[0].headId,
                                    memory_order_acquire) == UINT32_MAX);
        assert(atomic_load_explicit(&helixHeap.activeMediumPool.activeMask,
                                    memory_order_acquire) == 0U);

        // Clean up `idKeep` and return all deferred test regions cleanly.
        HelixActivePool_ClearRegion(&helixHeap.activeOldCopyPool, idKeep);
        HelixHeap_ClearSurvivorAgeRegion(&helixHeap, idKeep);
        HelixHeap_DeferFreeOldBatchSTW(&helixHeap, &idKeep, 1U);
        HelixHeap_FinishDeferredReclaim(&helixHeap, batch, bPos, true);
        HelixHeap_FinishDeferredReclaim(&helixHeap, &idKeep, 1U, true);
    }

    // 4. `HelixHeap_ClearRecycledGaps` lock-free zero-gap fast path & slow
    //    clear path + `RetireBuffersEx` + `YieldWhileStwActive` smoke check.
    {
        HelixHeap_ClearRecycledGaps(&helixHeap);
        assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                    memory_order_acquire) == 0U);
        assert(atomic_load_explicit(&helixHeap.recycledGapBytes,
                                    memory_order_acquire) == 0U);
        assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                    memory_order_acquire) == 0U);
        // Second call hits the lock-free zero-gap fast path cleanly.
        HelixHeap_ClearRecycledGaps(&helixHeap);

        // Push a real gap on a live region and verify ClearRecycledGaps wipes
        // all 4 indicators when non-empty.
        HelixRegion *gapReg =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        assert(gapReg != NULL);
        uintptr_t gBase = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, gapReg->id);
        assert(HelixHeap_PushRecycledGapSTW(
            &helixHeap, gapReg->id, gBase,
            gBase + helixHeap.tlabMinRefillSize * 2U));
        atomic_store_explicit(&helixHeap.recycledGapMisses, 2U,
                              memory_order_release);
        assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                    memory_order_acquire) >= 1U);
        HelixHeap_ClearRecycledGaps(&helixHeap);
        assert(helixHeap.recycledGapCount == 0U);
        assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                    memory_order_acquire) == 0U);
        assert(atomic_load_explicit(&helixHeap.recycledGapBytes,
                                    memory_order_acquire) == 0U);
        assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                    memory_order_acquire) == 0U);
        HelixHeap_DeferFreeRegionSTW(&helixHeap, gapReg->id);
        HelixHeap_FinishDeferredReclaim(&helixHeap, &gapReg->id, 1U, false);

        // `RetireBuffersEx(self, false)` preserves activeYoungPool slot while
        // retiring thread-local TLAB; `RetireBuffersEx(self, true)` clears it.
        if (currentMutatorThread != NULL) {
            uint32_t sentinelRid = 4242U;
            atomic_store_explicit(&helixHeap.activeYoungPool.slots[0],
                                  sentinelRid, memory_order_release);
            currentMutatorThread->tlab.regionId = sentinelRid;
            currentMutatorThread->tlab.spanStart = 0U;
            currentMutatorThread->tlab.cursor = 0U;
            currentMutatorThread->tlab.limit = 0U;
            HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
            assert(currentMutatorThread->tlab.regionId == UINT32_MAX);
            assert(atomic_load_explicit(&helixHeap.activeYoungPool.slots[0],
                                        memory_order_acquire) == sentinelRid);

            currentMutatorThread->tlab.regionId = sentinelRid;
            HelixMutatorThread_RetireBuffersEx(currentMutatorThread, true);
            assert(currentMutatorThread->tlab.regionId == UINT32_MAX);
            assert(atomic_load_explicit(&helixHeap.activeYoungPool.slots[0],
                                        memory_order_acquire) == UINT32_MAX);
        }

        // Non-STW `YieldWhileStwActive` returns immediately when !stopThreads.
        HelixSynchronizer_YieldIfStwActive();
        HelixSynchronizer_YieldWhileStwActive();
    }
    quiesceBgGcEnd();
}

NOINLINE void test_pool_filter_recycled_gap_fastpath_and_ttsp_policy(void) {
    printf("[Test 112] Active-pool filter, TTAS pool clear, zero-gap "
           "ClearRecycledGaps, Final-Mark sizing & TTSP backoff policy...\n");

    // 1. Pure policy verification: RegionIdFilterBit,
    //    ComputeFinalMarkRegionUnits, and TtspWaitTimeoutNs across edge ranges.
    {
        uint64_t mask = 0ULL;
        for (uint32_t id = 0U; id < 1024U; id += 17U) {
            uint64_t bit = HelixPolicy_RegionIdFilterBit(id);
            assert(bit != 0ULL && (bit & (bit - 1ULL)) == 0ULL);
            mask |= bit;
        }
        for (uint32_t id = 0U; id < 1024U; id += 17U) {
            assert((mask & HelixPolicy_RegionIdFilterBit(id)) != 0ULL);
        }
        // Boundary super-region head near UINT32_MAX must not wrap or miss.
        uint32_t hiHead = UINT32_MAX - 3U;
        uint64_t hiMask = 0ULL;
        for (uint32_t off = 0U; off < HELIX_MEDIUM_SUPER_SPAN; off++) {
            if (hiHead <= UINT32_MAX - off) {
                hiMask |= HelixPolicy_RegionIdFilterBit(hiHead + off);
            }
        }
        for (uint32_t off = 0U; off < HELIX_MEDIUM_SUPER_SPAN; off++) {
            if (hiHead <= UINT32_MAX - off) {
                assert((hiMask & HelixPolicy_RegionIdFilterBit(hiHead + off)) !=
                       0ULL);
            }
        }

        // Roofline-calibrated Final-Mark STW region worker sizing.
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(0U, 0U) == 0U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(0U, 100U) == 0U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(1U, 0U) == 1U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 0U) == 1U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 1U) == 1U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 16U) == 1U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 256U) == 3U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(1024U, 1024U) == 9U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(4095U, 0U) == 1U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(4096U, 0U) == 2U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(8192U, 0U) == 4U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(256U, 256U) == 3U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(UINT32_MAX, 0U) ==
               2097152U);
        assert(HelixPolicy_ComputeFinalMarkRegionUnits(
                   UINT32_MAX, UINT32_MAX) == 35651584U);

        // Bounded TTSP futex safety-net timeout schedule and saturation.
        const uint64_t expectedMulti[5] = {50000ULL, 100000ULL, 120000ULL,
                                           120000ULL, 120000ULL};
        const uint64_t expectedLow[5] = {60000ULL, 120000ULL, 150000ULL,
                                         150000ULL, 150000ULL};
        for (uint32_t y = 0U; y < 5U; y++) {
            assert(HelixPolicy_ComputeTtspWaitTimeoutNs(y, false) ==
                   expectedMulti[y]);
            assert(HelixPolicy_ComputeTtspWaitTimeoutNs(y, true) ==
                   expectedLow[y]);
        }
        assert(HelixPolicy_ComputeTtspWaitTimeoutNs(UINT32_MAX, false) ==
               120000ULL);
        assert(HelixPolicy_ComputeTtspWaitTimeoutNs(UINT32_MAX, true) ==
               150000ULL);
    }

    // 2. TTAS load-before-CAS `HelixActivePool_ClearRegion` &
    //    `HelixHeap_ClearSurvivorAgeRegion`: exact match clearing without
    //    perturbing unrelated slots.
    {
        HelixActiveRegionPool pool;
        HelixActivePool_Init(&pool);
        atomic_store_explicit(&pool.slots[0], 11U, memory_order_release);
        atomic_store_explicit(&pool.slots[5], 22U, memory_order_release);
        atomic_store_explicit(&pool.slots[15], 11U, memory_order_release);
        HelixActivePool_ClearRegion(&pool, 99U); // miss
        assert(atomic_load_explicit(&pool.slots[0], memory_order_acquire) ==
               11U);
        assert(atomic_load_explicit(&pool.slots[5], memory_order_acquire) ==
               22U);
        assert(atomic_load_explicit(&pool.slots[15], memory_order_acquire) ==
               11U);
        HelixActivePool_ClearRegion(&pool, 11U); // hit 2 slots
        assert(atomic_load_explicit(&pool.slots[0], memory_order_acquire) ==
               UINT32_MAX);
        assert(atomic_load_explicit(&pool.slots[5], memory_order_acquire) ==
               22U);
        assert(atomic_load_explicit(&pool.slots[15], memory_order_acquire) ==
               UINT32_MAX);
    }

    test110_verifyPoolFilterAndGaps();

    // 5. End-to-end Old GC Final-Mark pinned-region hint roundtrip:
    //    baseline -> pin stamps hint -> live Old GC preserves >= 1 -> dropping
    //    root + Old GC clears back to baseline.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    uint32_t pinsBefore = atomic_load_explicit(
        &helixHeap.lastFinalMarkPinnedRegions, memory_order_acquire);

    atomic_store_explicit(&test110PinRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&test110PinRoot, &test110PinRoot + 1);
    test110_allocAndPinIntoRoot();
    assert(atomic_load_explicit(&helixHeap.lastFinalMarkPinnedRegions,
                                memory_order_acquire) >= 1U);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.lastFinalMarkPinnedRegions,
                                memory_order_acquire) >= 1U);

    atomic_store_explicit(&test110PinRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&test110PinRoot, &test110PinRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.lastFinalMarkPinnedRegions,
                                memory_order_acquire) == pinsBefore);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 112] PASS (active-pool 64-bit filter, TTAS pool clear, "
           "zero-gap ClearRecycledGaps, Final-Mark sizing, RetireBuffersEx & "
           "TTSP policy OK)\n");
}

// =============================================================================
// Test 114: Live-Filtered Verified-Start Card Scan (`youngOldLiveValid`
//           Single-Boolean Coupling) & Fast Zero-RFO Slice Materialization
// =============================================================================
static _Atomic(uintptr_t) test110OldHolderRoot;
static _Atomic(uintptr_t) test110CorpseHolderRoot;
static _Atomic(uintptr_t) test110FwdCopyRoot;

static NOINLINE uintptr_t test110AllocOldHolders(uintptr_t mask) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *holder = allocNode(110001ULL);
    TestNode *sameCardDead = allocNode(110004ULL);
    // Advance past `holder`'s 512B card so `corpse` (used in Part 2) lives on
    // a strictly disjoint Old card from `holder` / `sameCardDead` (Part 1/4).
    for (uint32_t pad = 0U; pad < 24U; pad++) {
        (void)allocNode(110050ULL + (uint64_t)pad);
    }
    TestNode *corpse = allocNode(110002ULL);
    TestNode *fwdCopy = allocNode(110003ULL);
    helixStoreRef(&test110OldHolderRoot, holder);
    helixStoreRef(&test110CorpseHolderRoot, corpse);
    helixStoreRef(&test110FwdCopyRoot, fwdCopy);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return (uintptr_t)sameCardDead ^ mask;
}

static NOINLINE void test110BuildYoungChainInFreshTlab(
    uintptr_t mask, uintptr_t *outDeadPrefixXor, uintptr_t *outParentXor,
    uintptr_t *outChildXor, uint32_t *outYoungRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Allocate a multi-object dead prefix in a single fresh ANCHORS_ONLY TLAB
    // slice before allocating `youngParent -> youngChild`.
    TestNode *firstDead = allocNode(110010ULL);
    TestNode *midDead = NULL;
    for (uint32_t i = 0U; i < 48U; i++) {
        TestNode *d = allocNode(110011ULL + (uint64_t)i);
        if (i == 16U) {
            midDead = d;
        }
    }
    TestNode *youngParent = allocNode(110101ULL);
    TestNode *youngChild = allocNode(110102ULL);
    helixStoreRef((HelixAtomicRef_t *)&youngParent->next, youngChild);

    TestNode *holder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
    assert(holder != NULL);
    helixStoreRef((HelixAtomicRef_t *)&holder->next, youngParent);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    uint32_t rFirst = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)firstDead);
    uint32_t rParent =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngParent);
    uint32_t rChild = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngChild);
    assert(rFirst == rParent && rParent == rChild);
    (void)rFirst;

    *outDeadPrefixXor = (uintptr_t)midDead ^ mask;
    *outParentXor = (uintptr_t)youngParent ^ mask;
    *outChildXor = (uintptr_t)youngChild ^ mask;
    *outYoungRegion = rParent;
}

static NOINLINE void test110BuildCoRunProbeTlab(uintptr_t mask,
                                                uintptr_t *outDeadPrefixXor,
                                                uintptr_t *outTargetXor,
                                                uint32_t *outRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    TestNode *midDead = NULL;
    for (uint32_t i = 0U; i < 32U; i++) {
        TestNode *d = allocNode(110200ULL + (uint64_t)i);
        if (i == 12U) {
            midDead = d;
        }
    }
    TestNode *target = allocNode(110250ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    *outDeadPrefixXor = (uintptr_t)midDead ^ mask;
    *outTargetXor = (uintptr_t)target ^ mask;
    *outRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
}

static NOINLINE void
test110RunPart1SteadyStateProbe(HelixHeap *heap, uintptr_t mask, bool isNocache,
                                uintptr_t sameCardDeadXor,
                                uintptr_t deadPrefixXor, uintptr_t parentXor,
                                uintptr_t childXor, uint32_t yReg) {
    quiesceBgGcBegin();
    TestNode *holder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
    assert(holder != NULL);
    assert(atomic_load_explicit(&heap->regions[yReg].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    uintptr_t sameCardDeadAddr = sameCardDeadXor ^ mask;
    uintptr_t deadPrefixAddr = deadPrefixXor ^ mask;
    uintptr_t parentAddr = parentXor ^ mask;
    uintptr_t childAddr = childXor ^ mask;
    size_t deadPrefixG = HelixHeap_GranuleIndex(heap, deadPrefixAddr);
    size_t parentG = HelixHeap_GranuleIndex(heap, parentAddr);
    size_t childG = HelixHeap_GranuleIndex(heap, childAddr);
    bool preDeadBitZero = !HelixBitmap_Test(&heap->allocBitmap, deadPrefixG);
    bool preParentBitZero = !HelixBitmap_Test(&heap->allocBitmap, parentG);
    bool preChildBitZero = !HelixBitmap_Test(&heap->allocBitmap, childG);
    if (!isNocache) {
        assert(preDeadBitZero);
        assert(preParentBitZero);
        assert(preChildBitZero);
    }

    size_t holderCard = HelixHeap_CardIndex(heap, (uintptr_t)&holder->next);
    bool savedHasRecycled =
        atomic_load_explicit(&heap->hasRecycledRegions, memory_order_acquire);
    uint8_t savedCsetY = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[yReg], memory_order_acquire);
    uint8_t savedSnapCard = heap->cardSnapshot[holderCard];
    size_t savedCardLimit = heap->youngCardLimit;
    size_t savedCardCursor =
        atomic_load_explicit(&heap->youngCardCursor, memory_order_acquire);
    uintptr_t savedParentHdr =
        HelixObject_LoadHeaderAcquire((const Object *)parentAddr);
    uintptr_t savedChildHdr =
        HelixObject_LoadHeaderAcquire((const Object *)childAddr);

    // Plant a synthetic interior pointer inside the pre-TAMS dead corpse on the
    // exact same Old card as `holder` (and temporarily re-arm its `allocBitmap`
    // bit to prove `filterLiveOld` skips it via `liveBitmap == 0` even before
    // `pruneDeadPreTamsAllocBitmap`).
    TestNode *sameCardDeadObj = (TestNode *)sameCardDeadAddr;
    size_t sameCardDeadG = HelixHeap_GranuleIndex(heap, sameCardDeadAddr);
    assert(HelixHeap_CardIndex(heap, (uintptr_t)&sameCardDeadObj->next) ==
           holderCard);
    uintptr_t deadInteriorPtr = parentAddr + offsetof(TestNode, next);
    helixRawStoreField((void *)&sameCardDeadObj->next, (void *)deadInteriorPtr);
    bool savedDeadAllocBit =
        HelixBitmap_Test(&heap->allocBitmap, sameCardDeadG);
    HelixBitmap_SetAtomic(&heap->allocBitmap, sameCardDeadG);

    atomic_store_explicit(&heap->hasRecycledRegions, true,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[yReg],
                          HELIX_CSET_YOUNG, memory_order_release);
    heap->cardSnapshot[holderCard] = HELIX_CARD_DIRTY;
    heap->youngCardLimit = holderCard + 1U;
    atomic_store_explicit(&heap->youngCardCursor, holderCard,
                          memory_order_release);
    atomic_store_explicit(&heap->youngOldLiveValid, true, memory_order_release);
    atomic_store_explicit(&heap->youngGcActive, true, memory_order_release);

    helix_workerYoungEvac(heap, HELIX_WORKER_ID_FALLBACK);

    atomic_store_explicit(&heap->youngGcActive, false, memory_order_release);
    atomic_store_explicit(&heap->youngOldLiveValid, false,
                          memory_order_release);
    atomic_store_explicit(&heap->youngCardCursor, savedCardCursor,
                          memory_order_release);
    heap->youngCardLimit = savedCardLimit;
    heap->cardSnapshot[holderCard] = savedSnapCard;
    atomic_store_explicit(&heap->hasRecycledRegions, savedHasRecycled,
                          memory_order_release);
    assert((uintptr_t)helixRawLoadField((void *)&sameCardDeadObj->next) ==
           deadInteriorPtr);
    helixRawStoreField((void *)&sameCardDeadObj->next, NULL);
    if (!savedDeadAllocBit) {
        HelixBitmap_ClearBitAtomic(&heap->allocBitmap, sameCardDeadG);
    }

    TestNode *newParent = (TestNode *)helixRawLoadField((void *)&holder->next);
    assert(newParent != NULL && (uintptr_t)newParent != parentAddr);
    verifyNode(newParent, 110101ULL);
    TestNode *newChild =
        (TestNode *)helixRawLoadField((void *)&newParent->next);
    assert(newChild != NULL && (uintptr_t)newChild != childAddr);
    verifyNode(newChild, 110102ULL);

    if (!isNocache && preDeadBitZero && preParentBitZero && preChildBitZero) {
        assert(!HelixBitmap_Test(&heap->allocBitmap, deadPrefixG));
        assert(!HelixBitmap_Test(&heap->allocBitmap, parentG));
        assert(!HelixBitmap_Test(&heap->allocBitmap, childG));
    }

#ifdef USES_SEPARATE_LOCKWORD
    __atomic_store_n(&((Object *)parentAddr)->header.lockWord, 0U,
                     __ATOMIC_RELAXED);
    __atomic_store_n(&((Object *)childAddr)->header.lockWord, 0U,
                     __ATOMIC_RELAXED);
#endif
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)parentAddr)->header,
                          savedParentHdr, memory_order_release);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)childAddr)->header,
                          savedChildHdr, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[yReg],
                          savedCsetY, memory_order_release);
    HelixRegion_ClearFlag(&heap->regions[yReg],
                          HELIX_REGION_FLAG_HAS_FORWARDED);
    quiesceBgGcEnd();
}

static NOINLINE void test110RunPart2CoRunProbe(HelixHeap *heap, uintptr_t mask,
                                               bool isNocache,
                                               uintptr_t dead2Xor,
                                               uintptr_t target2Xor,
                                               uint32_t yReg2) {
    quiesceBgGcBegin();
    uintptr_t dead2Addr = dead2Xor ^ mask;
    uintptr_t target2Addr = target2Xor ^ mask;
    uintptr_t interior2Addr = target2Addr + offsetof(TestNode, next);
    size_t dead2G = HelixHeap_GranuleIndex(heap, dead2Addr);
    size_t target2G = HelixHeap_GranuleIndex(heap, target2Addr);
    assert(atomic_load_explicit(&heap->regions[yReg2].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    if (!isNocache) {
        assert(!HelixBitmap_Test(&heap->allocBitmap, dead2G));
        assert(!HelixBitmap_Test(&heap->allocBitmap, target2G));
    }

    TestNode *holder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
    TestNode *corpseHolder = (TestNode *)helixLoadRef(&test110CorpseHolderRoot);
    assert(holder != NULL && corpseHolder != NULL);
    helixRawStoreField((void *)&corpseHolder->next, (void *)interior2Addr);
    helixRawStoreField((void *)&corpseHolder->aux, (void *)target2Addr);

    size_t holderCard = HelixHeap_CardIndex(heap, (uintptr_t)&holder->next);
    size_t corpseCard =
        HelixHeap_CardIndex(heap, (uintptr_t)&corpseHolder->next);
    size_t corpseAuxCard =
        HelixHeap_CardIndex(heap, (uintptr_t)&corpseHolder->aux);
    assert(corpseCard != holderCard && corpseAuxCard != holderCard);
    size_t scanLo = corpseCard < corpseAuxCard ? corpseCard : corpseAuxCard;
    size_t scanHi =
        (corpseCard > corpseAuxCard ? corpseCard : corpseAuxCard) + 1U;

    bool savedOldLiveValid =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire);
    uint8_t savedCsetY2 = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[yReg2], memory_order_acquire);
    size_t savedCardLimit = heap->youngCardLimit;
    size_t savedCardCursor =
        atomic_load_explicit(&heap->youngCardCursor, memory_order_acquire);
    uint8_t savedSnapLo = heap->cardSnapshot[corpseCard];
    uint8_t savedSnapHi = heap->cardSnapshot[corpseAuxCard];
    uintptr_t savedTarget2Hdr =
        HelixObject_LoadHeaderAcquire((const Object *)target2Addr);

    atomic_store_explicit(&heap->oldLiveBitmapValid, false,
                          memory_order_release);
    atomic_store_explicit(&heap->youngOldLiveValid, false,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[yReg2],
                          HELIX_CSET_YOUNG, memory_order_release);
    heap->cardSnapshot[corpseCard] = HELIX_CARD_DIRTY;
    heap->cardSnapshot[corpseAuxCard] = HELIX_CARD_DIRTY;
    heap->youngCardLimit = scanHi;
    atomic_store_explicit(&heap->youngCardCursor, scanLo, memory_order_release);
    atomic_store_explicit(&heap->youngGcActive, true, memory_order_release);

    helix_workerYoungEvac(heap, HELIX_WORKER_ID_FALLBACK);

    atomic_store_explicit(&heap->youngGcActive, false, memory_order_release);
    atomic_store_explicit(&heap->youngCardCursor, savedCardCursor,
                          memory_order_release);
    heap->youngCardLimit = savedCardLimit;
    heap->cardSnapshot[corpseCard] = savedSnapLo;
    heap->cardSnapshot[corpseAuxCard] = savedSnapHi;
    atomic_store_explicit(&heap->oldLiveBitmapValid, savedOldLiveValid,
                          memory_order_release);

    // Interior pointer MUST have been rejected untouched; valid target MUST
    // have been verified (`allocBitmap` materialized across the dead prefix)
    // and evacuated cleanly.
    assert((uintptr_t)helixRawLoadField((void *)&corpseHolder->next) ==
           interior2Addr);
    TestNode *evacTarget2 =
        (TestNode *)helixRawLoadField((void *)&corpseHolder->aux);
    assert(evacTarget2 != NULL && (uintptr_t)evacTarget2 != target2Addr);
    verifyNode(evacTarget2, 110250ULL);
    assert(HelixBitmap_Test(&heap->allocBitmap, target2G));
    assert(HelixBitmap_Test(&heap->allocBitmap, dead2G));

    helixRawStoreField((void *)&corpseHolder->next, NULL);
#ifdef USES_SEPARATE_LOCKWORD
    __atomic_store_n(&((Object *)target2Addr)->header.lockWord, 0U,
                     __ATOMIC_RELAXED);
#endif
    atomic_store_explicit(
        (_Atomic(uintptr_t) *)&((Object *)target2Addr)->header, savedTarget2Hdr,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[yReg2],
                          savedCsetY2, memory_order_release);
    HelixRegion_ClearFlag(&heap->regions[yReg2],
                          HELIX_REGION_FLAG_HAS_FORWARDED);
    quiesceBgGcEnd();
}

static NOINLINE void test110RunPart3SliceWalkProbe(HelixHeap *heap,
                                                   bool isNocache) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *s0 = allocNode(110300ULL);
    TestNode *s1 = allocNode(110301ULL);
    TestNode *s2 = allocNode(110302ULL);
    TestNode *s3 = allocNode(110303ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    uint32_t sReg = HelixHeap_RegionIndex(heap, (uintptr_t)s0);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)s3) == sReg);

    quiesceBgGcBegin();
    TestNode *fwdCopy = (TestNode *)helixLoadRef(&test110FwdCopyRoot);
    assert(fwdCopy != NULL);
    uintptr_t savedS1Hdr = HelixObject_LoadHeaderAcquire((const Object *)s1);
    uintptr_t fwdWord = HelixObject_MakeForwardingWord((Object *)fwdCopy);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)s1)->header,
                          fwdWord, memory_order_release);
    if (!isNocache) {
        assert(!HelixBitmap_Test(&heap->allocBitmap,
                                 HelixHeap_GranuleIndex(heap, (uintptr_t)s3)));
    }
    assert(HelixHeap_VerifyAndMaterializeObjectStartInSlice(
        heap, sReg, (const Object *)s3));
    assert(HelixHeap_VerifyAndMaterializeObjectStartInSlice(
        heap, sReg, (const Object *)s3));
    assert(HelixBitmap_Test(&heap->allocBitmap,
                            HelixHeap_GranuleIndex(heap, (uintptr_t)s3)));
    // The callers check the alignment.
    size_t interiorOffset =
        (offsetof(TestNode, next) + HELIX_ALLOC_ALIGNMENT - 1U) &
        HELIX_ALLOC_ALIGNMENT_MASK;
    Object *s2Interior = (Object *)((uintptr_t)s2 + interiorOffset);
    assert(!HelixHeap_VerifyAndMaterializeObjectStartInSlice(heap, sReg,
                                                             s2Interior));
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)s1)->header,
                          savedS1Hdr, memory_order_release);
    quiesceBgGcEnd();
    if (isNocache) {
        return; // every object has its own start bit
    }
    // A stale header ends the walk: neither it nor anything behind it becomes
    // an object start.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *t0 = allocNode(110310ULL);
    TestNode *t1 = allocNode(110311ULL);
    TestNode *t2 = allocNode(110312ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    uint32_t tReg = HelixHeap_RegionIndex(heap, (uintptr_t)t0);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)t2) == tReg);

    quiesceBgGcBegin();
    uintptr_t savedT1Hdr = HelixObject_LoadHeaderAcquire((const Object *)t1);
#ifdef USES_COMPACT_CLASS_REF
    uintptr_t staleHdr = savedT1Hdr + ((uintptr_t)4U << 32); // misaligned class
#else
    uintptr_t staleHdr = (uintptr_t)64U; // in the first page
#endif
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)t1)->header,
                          staleHdr, memory_order_release);
    assert(!HelixHeap_VerifyAndMaterializeObjectStartInSlice(
        heap, tReg, (const Object *)t1));
    assert(!HelixHeap_VerifyAndMaterializeObjectStartInSlice(
        heap, tReg, (const Object *)t2));
    assert(!HelixBitmap_Test(&heap->allocBitmap,
                             HelixHeap_GranuleIndex(heap, (uintptr_t)t1)));
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)t1)->header,
                          savedT1Hdr, memory_order_release);
    assert(HelixHeap_VerifyAndMaterializeObjectStartInSlice(
        heap, tReg, (const Object *)t2));
    quiesceBgGcEnd();
}

static NOINLINE void test110BuildRealCycleSentinel(HelixHeap *heap,
                                                   uintptr_t mask,
                                                   uintptr_t sameCardDeadXor,
                                                   uintptr_t *outRealParentXor,
                                                   uintptr_t *outSentinelXor,
                                                   bool *outSavedDeadBit) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *realParent = allocNode(110401ULL);
    TestNode *realChild = allocNode(110402ULL);
    TestNode *sentinel = allocNode(110403ULL);
    helixStoreRef((HelixAtomicRef_t *)&realParent->next, realChild);

    TestNode *holder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
    assert(holder != NULL);
    helixStoreRef((HelixAtomicRef_t *)&holder->next, realParent);

    // Plant `sentinel` ONLY inside the dead pre-TAMS corpse on `holder`'s exact
    // same Old card (with its `allocBitmap` bit re-armed): a REAL
    // `CollectYoung` that captures `youngOldLiveValid == true` MUST skip the
    // dead corpse (leaving `sameCardDeadObj->next == sentinel` untouched),
    // whereas hardwiring `youngOldLiveValid = false` would evacuate `sentinel`
    // and rewrite `sameCardDeadObj->next`!
    uintptr_t sameCardDeadAddr = sameCardDeadXor ^ mask;
    TestNode *sameCardDeadObj = (TestNode *)sameCardDeadAddr;
    size_t sameCardDeadG = HelixHeap_GranuleIndex(heap, sameCardDeadAddr);
    assert(HelixHeap_CardIndex(heap, (uintptr_t)&sameCardDeadObj->next) ==
           HelixHeap_CardIndex(heap, (uintptr_t)&holder->next));
    *outSavedDeadBit = HelixBitmap_Test(&heap->allocBitmap, sameCardDeadG);
    HelixBitmap_SetAtomic(&heap->allocBitmap, sameCardDeadG);
    helixRawStoreField((void *)&sameCardDeadObj->next, (void *)sentinel);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    *outRealParentXor = (uintptr_t)realParent ^ mask;
    *outSentinelXor = (uintptr_t)sentinel ^ mask;
}

static NOINLINE void test110VerifyRealCycleSentinel(
    HelixHeap *heap, uintptr_t mask, uintptr_t sameCardDeadXor,
    uintptr_t realParentXor, uintptr_t sentinelXor, bool savedDeadBit) {
    TestNode *holder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
    assert(holder != NULL);
    TestNode *newParent =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    assert(newParent != NULL && (uintptr_t)newParent != (realParentXor ^ mask));
    verifyNode(newParent, 110401ULL);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&newParent->next),
               110402ULL);

    uintptr_t sameCardDeadAddr = sameCardDeadXor ^ mask;
    TestNode *sameCardDeadObj = (TestNode *)sameCardDeadAddr;
    assert((uintptr_t)helixRawLoadField((void *)&sameCardDeadObj->next) ==
           (sentinelXor ^ mask));
    helixRawStoreField((void *)&sameCardDeadObj->next, NULL);
    if (!savedDeadBit) {
        HelixBitmap_ClearBitAtomic(
            &heap->allocBitmap, HelixHeap_GranuleIndex(heap, sameCardDeadAddr));
    }
}

NOINLINE void test_live_filtered_verified_card_scan_and_fast_slice_walk(void) {
    printf("[Test 114] Live-filtered verified-start card scan "
           "(youngOldLiveValid coupling) & fast zero-RFO slice walk...\n");
    HelixHeap *heap = &helixHeap;
    const uintptr_t mask = (uintptr_t)0x5A5AA5A55A5AA5A5ULL;
    const bool isNocache = HelixVerify_IsNocache(heap);
    bool savedVerify =
        atomic_load_explicit(&heap->verifyEnabled, memory_order_relaxed);
    bool savedCheckmark =
        atomic_load_explicit(&heap->checkmarkEnabled, memory_order_relaxed);

    atomic_store_explicit(&test110OldHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&test110CorpseHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&test110FwdCopyRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&test110OldHolderRoot, &test110OldHolderRoot + 1);
    scalanative_GC_add_roots(&test110CorpseHolderRoot,
                             &test110CorpseHolderRoot + 1);
    scalanative_GC_add_roots(&test110FwdCopyRoot, &test110FwdCopyRoot + 1);

    HelixVerify_SetEnabled(heap, true);
    HelixVerify_SetCheckmark(heap, true);

    uintptr_t sameCardDeadXor = test110AllocOldHolders(mask);
    scrubStackFrame();
    uint8_t savedTenuring =
        atomic_load_explicit(&heap->tenuringThreshold, memory_order_relaxed);
    atomic_store_explicit(&heap->tenuringThreshold, 1U, memory_order_release);
    for (int g = 0; g < 6; g++) {
        HelixCollector_CollectYoung(heap, true);
    }
    atomic_store_explicit(&heap->tenuringThreshold, savedTenuring,
                          memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectOld(heap, true);
    assert(atomic_load_explicit(&heap->oldReclaimedEver, memory_order_acquire));
    assert(
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire));
    assert(
        !atomic_load_explicit(&heap->youngOldLiveValid, memory_order_acquire));

    {
        TestNode *holder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
        assert(holder != NULL);
        uint32_t holderR = HelixHeap_RegionIndex(heap, (uintptr_t)holder);
        assert(atomic_load_explicit(&heap->regions[holderR].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        uintptr_t checkAddr = sameCardDeadXor ^ mask;
        assert(HelixHeap_RegionIndex(heap, checkAddr) == holderR &&
               checkAddr < atomic_load_explicit(&heap->regions[holderR].tams,
                                                memory_order_acquire) &&
               !HelixBitmap_Test(&heap->liveBitmap,
                                 HelixHeap_GranuleIndex(heap, checkAddr)));
    }
    scrubStackFrame();

    // Part 1: Steady-state Old card scan (`youngOldLiveValid == true`) -> 0
    // dead-prefix `allocBitmap` materialization in Step 1 & Step 2.
    uintptr_t deadPrefixXor = 0U, parentXor = 0U, childXor = 0U;
    uint32_t yReg = 0U;
    test110BuildYoungChainInFreshTlab(mask, &deadPrefixXor, &parentXor,
                                      &childXor, &yReg);
    scrubStackFrame();
    test110RunPart1SteadyStateProbe(heap, mask, isNocache, sameCardDeadXor,
                                    deadPrefixXor, parentXor, childXor, yReg);
    scrubStackFrame();

    // Part 2: Co-running Old Phase 1 Mark (`oldLiveBitmapValid == false`) ->
    // `cardVerified = false`, interior pointer rejected, valid target & dead
    // prefix materialized on a strictly disjoint Old card.
    uintptr_t dead2Xor = 0U, target2Xor = 0U;
    uint32_t yReg2 = 0U;
    test110BuildCoRunProbeTlab(mask, &dead2Xor, &target2Xor, &yReg2);
    scrubStackFrame();
    test110RunPart2CoRunProbe(heap, mask, isNocache, dead2Xor, target2Xor,
                              yReg2);
    scrubStackFrame();

    // Part 3: Direct `VerifyAndMaterializeObjectStartInSlice` stepping past
    // unforwarded + `HelixObject_MakeForwardingWord` shell & interior reject.
    test110RunPart3SliceWalkProbe(heap, isNocache);
    scrubStackFrame();

    // Part 4: Real production `HelixCollector_CollectYoung` non-vacuously
    // proves the set-side (`youngOldLiveValid == true` skips same-card dead
    // pre-TAMS corpse) AND clear-side (`youngOldLiveValid == false` on exit),
    // followed by full Old + Young cycles under VERIFY + CHECKMARK.
    uintptr_t realParentXor = 0U, sentinelXor = 0U;
    bool savedRealDeadBit = false;
    test110BuildRealCycleSentinel(heap, mask, sameCardDeadXor, &realParentXor,
                                  &sentinelXor, &savedRealDeadBit);
    scrubStackFrame();
    HelixVerify_SetEnabled(heap, false);
    HelixCollector_CollectYoung(heap, true);
    assert(
        !atomic_load_explicit(&heap->youngOldLiveValid, memory_order_acquire));
    test110VerifyRealCycleSentinel(heap, mask, sameCardDeadXor, realParentXor,
                                   sentinelXor, savedRealDeadBit);
    scrubStackFrame();

    HelixVerify_SetEnabled(heap, true);
    HelixCollector_CollectOld(heap, true);
    HelixCollector_CollectYoung(heap, true);
    assert(
        !atomic_load_explicit(&heap->youngOldLiveValid, memory_order_acquire));
    {
        TestNode *finalHolder = (TestNode *)helixLoadRef(&test110OldHolderRoot);
        TestNode *finalParent =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&finalHolder->next);
        verifyNode(finalParent, 110401ULL);
        verifyNode(
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&finalParent->next),
            110402ULL);
    }

    scalanative_GC_remove_roots(&test110OldHolderRoot,
                                &test110OldHolderRoot + 1);
    scalanative_GC_remove_roots(&test110CorpseHolderRoot,
                                &test110CorpseHolderRoot + 1);
    scalanative_GC_remove_roots(&test110FwdCopyRoot, &test110FwdCopyRoot + 1);
    atomic_store_explicit(&test110OldHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&test110CorpseHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&test110FwdCopyRoot, 0U, memory_order_release);
    HelixVerify_SetEnabled(heap, savedVerify);
    HelixVerify_SetCheckmark(heap, savedCheckmark);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(heap, true, false);

    printf("  [Test 114] PASS (steady-state live-filtered verified card scan "
           "0-walk Step-1/Step-2 propagation, co-running Phase-1 interior-ptr "
           "quarantine & fast forwarded-shell slice walk OK)\n");
}

static _Atomic(uintptr_t) test113PinRoot = 0;

static NOINLINE uintptr_t test113_allocAndPinYoungInterior(uint64_t magic) {
    TestNode *n = allocNode(magic);
    assert(n != NULL);
    helixStoreRef(&test113PinRoot, n);
    void *interior = (void *)((uint8_t *)n + offsetof(TestNode, id));
    void *pinned = scalanative_GC_helix_pin_raw_ptr(interior);
    assert(pinned == interior);
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
    HelixRegion *r = &helixHeap.regions[rIdx];
    assert(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    size_t granule = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)n);
    assert(HelixBitmap_Test(&helixHeap.pinBitmap, granule));
    assert(atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >=
           1U);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return (uintptr_t)n ^ (uintptr_t)0x5A5A5A5AU;
}

static NOINLINE uintptr_t test113_evacuateActiveCSetAndPin(uint64_t magic) {
    quiesceBgGcBegin();
    TestNode *n = allocNode(magic);
    assert(n != NULL);
    uintptr_t origHdr = HelixObject_LoadHeaderAcquire((Object *)n);
    uint32_t srcIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Arm synthetic active Young CSet so `scalanative_GC_helix_pin_raw_ptr`
    // MUST evacuate `n` to non-CSet To-Space before pinning.
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[srcIdx],
                          HELIX_CSET_YOUNG, memory_order_seq_cst);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_state.evacActive, 1U,
        memory_order_seq_cst);

    void *interior = (void *)((uint8_t *)n + offsetof(TestNode, id));
    void *pinnedInterior = scalanative_GC_helix_pin_raw_ptr(interior);
    assert(pinnedInterior != NULL);
    assert(pinnedInterior != interior);
    assert(*(uint64_t *)pinnedInterior == magic);

    TestNode *dst =
        (TestNode *)((uint8_t *)pinnedInterior - offsetof(TestNode, id));
    uint32_t dstIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dst);
    assert(dstIdx != srcIdx);
    assert(
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[dstIdx],
                             memory_order_acquire) == HELIX_CSET_NONE);
    HelixRegion *dstR = &helixHeap.regions[dstIdx];
    assert(HelixRegion_HasFlag(dstR, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    size_t dstGranule = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)dst);
    assert(HelixBitmap_Test(&helixHeap.pinBitmap, dstGranule));
    assert(atomic_load_explicit(&dstR->permanentPinCount,
                                memory_order_acquire) >= 1U);
    assert(HelixObject_IsForwardedWord(
        HelixObject_LoadHeaderAcquire((Object *)n)));

    // Restore synthetic test state so heap stays 100% consistent for Verify.
#ifdef USES_SEPARATE_LOCKWORD
    __atomic_store_n(&((Object *)n)->header.lockWord, 0U, __ATOMIC_RELAXED);
#endif
    HelixObject_StoreHeaderRelaxed((Object *)n, origHdr);
    HelixRegion_ClearFlag(&helixHeap.regions[srcIdx],
                          HELIX_REGION_FLAG_HAS_FORWARDED);
    atomic_thread_fence(memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[srcIdx],
                          HELIX_CSET_NONE, memory_order_seq_cst);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_state.evacActive, 0U,
        memory_order_seq_cst);
    assert(atomic_load_explicit(&helixHeap.regions[srcIdx].transientPinCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&dstR->transientPinCount,
                                memory_order_acquire) == 0U);

    helixStoreRef(&test113PinRoot, dst);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    quiesceBgGcEnd();
    return (uintptr_t)dst ^ (uintptr_t)0x5A5A5A5AU;
}

static NOINLINE void test113_assertRootEquals(uintptr_t maskedAddr,
                                              uint64_t expectedMagic) {
    TestNode *cur = (TestNode *)helixLoadRef(&test113PinRoot);
    assert(cur != NULL);
    assert(((uintptr_t)cur ^ (uintptr_t)0x5A5A5A5AU) == maskedAddr);
    assert(cur->id == expectedMagic);
}

NOINLINE void test_offheap_raw_ptr_pin_evacuate_and_auto_unpin(void) {
    printf("[Test 113] Off-heap raw-pointer pin (evacuate-before-pin, "
           "interior offset, Young immovability, Old auto-unpin)...\n");

    // 1. NULL and off-heap stack pointer passthrough.
    uint64_t stackWord = 0x113113ULL;
    assert(scalanative_GC_helix_pin_raw_ptr(NULL) == NULL);
    assert(scalanative_GC_helix_pin_raw_ptr(&stackWord) == (void *)&stackWord);

    // Baseline pinned-region count.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    uint32_t pinsBefore = atomic_load_explicit(
        &helixHeap.lastFinalMarkPinnedRegions, memory_order_acquire);

    atomic_store_explicit(&test113PinRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&test113PinRoot, &test113PinRoot + 1);

    // 2. Normal Young object interior pin stays immovable across Young GCs.
    uintptr_t maskedYoung = test113_allocAndPinYoungInterior(113001ULL);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    test113_assertRootEquals(maskedYoung, 113001ULL);

    // 3. Active-CSet object evacuates to non-CSet To-Space before pinning,
    //    preserving interior offset and remaining immovable thereafter.
    uintptr_t maskedEvac = test113_evacuateActiveCSetAndPin(113002ULL);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    test113_assertRootEquals(maskedEvac, 113002ULL);

    // 4. Dropping root + Old GC clears permanent pins cleanly back to baseline.
    atomic_store_explicit(&test113PinRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&test113PinRoot, &test113PinRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.lastFinalMarkPinnedRegions,
                                memory_order_acquire) == pinsBefore);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 113] PASS (off-heap raw-pointer pin, CSet evac-before-pin, "
           "interior offset & Old GC auto-unpin OK)\n");
}

// ============================================================================
// [Test 115] Ultra-low-survival weighted Young CSet budget + streaming nursery
//            + scalanative_GC_helix_alloc_pinned activePinnedPool packing
// ============================================================================
static _Atomic(uintptr_t) test115PinnedRoots[16];

static NOINLINE uint32_t test115_allocPackedPinnedHandles(uintptr_t *maskedOut,
                                                          uint32_t count) {
    uint32_t firstRegion = UINT32_MAX;
    for (uint32_t i = 0U; i < count; i++) {
        TestNode *n = (TestNode *)scalanative_GC_helix_alloc_pinned(
            nodeRtti, sizeof(TestNode));
        assert(n != NULL);
        n->id = 115000ULL + (uint64_t)i;
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
        assert(rIdx < HelixHeap_CommittedRegions(&helixHeap));
        HelixRegion *r = &helixHeap.regions[rIdx];
        assert(atomic_load_explicit(&r->state, memory_order_acquire) ==
               HELIX_REGION_OLD);
        assert(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
        size_t granule = HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)n);
        assert(HelixBitmap_Test(&helixHeap.pinBitmap, granule));
        assert(atomic_load_explicit(&r->permanentPinCount,
                                    memory_order_acquire) >= 1U);
        if (firstRegion == UINT32_MAX) {
            firstRegion = rIdx;
        } else {
            assert(rIdx == firstRegion);
        }
        // Idempotent O(1) pin_raw_ptr on an already-pinned Old handle returns
        // the exact same address without inflating permanentPinCount.
        uint32_t pinsBeforeCall =
            atomic_load_explicit(&r->permanentPinCount, memory_order_acquire);
        void *again = scalanative_GC_helix_pin_raw_ptr((void *)n);
        assert(again == (void *)n);
        assert(atomic_load_explicit(&r->permanentPinCount,
                                    memory_order_acquire) == pinsBeforeCall);
        helixStoreRef(&test115PinnedRoots[i], n);
        maskedOut[i] = (uintptr_t)n ^ (uintptr_t)0xA5A5A5A5U;
    }
    return firstRegion;
}

static NOINLINE void test115_verifyPackedHandles(const uintptr_t *maskedAddrs,
                                                 uint32_t count) {
    for (uint32_t i = 0U; i < count; i++) {
        TestNode *cur = (TestNode *)helixLoadRef(&test115PinnedRoots[i]);
        assert(cur != NULL);
        assert(((uintptr_t)cur ^ (uintptr_t)0xA5A5A5A5U) == maskedAddrs[i]);
        assert(cur->id == 115000ULL + (uint64_t)i);
    }
}

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
typedef struct Test115StwCtx {
    _Atomic(bool) stop;
    _Atomic(uint32_t) ready;
    _Atomic(uint32_t) yieldIters;
} Test115StwCtx;

static void *test115_stwResumeWorker(void *arg) {
    Test115StwCtx *ctx = (Test115StwCtx *)arg;
    atomic_fetch_add_explicit(&ctx->ready, 1U, memory_order_release);
    uint32_t step = 0U;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
        if ((step++ & 1U) == 0U) {
            if (UNLIKELY(
                    atomic_load_explicit(&scalanative_GC_helix_safepoint_action,
                                         memory_order_relaxed) != 0U)) {
                scalanative_GC_helix_yield_slow();
            }
        } else {
            scalanative_GC_yield();
        }
        atomic_fetch_add_explicit(&ctx->yieldIters, 1U, memory_order_relaxed);
        Helix_MicroYield();
    }
    return NULL;
}
#endif

void test_ultra_low_surv_weighted_cset_and_alloc_pinned(void) {
    printf("[Test 115] Ultra-low-survival weighted Young budget, streaming "
           "nursery & alloc_pinned packing...\n");

    // 1. Weighted Young CSet ultra-low-survival tier across 512..4096 regions
    //    (scale-invariant, zero 512-region cliff, aged Survivors protected).
    const uint32_t commSizes[4] = {512U, 1024U, 2048U, 4096U};
    for (uint32_t ci = 0U; ci < 4U; ci++) {
        HelixYoungBudgetInput in = {0};
        in.committed = commSizes[ci];
        in.freeNow = commSizes[ci] / 4U;
        in.growableR = 0U;
        in.reserveR = HelixPolicy_MinFreeReserveForCommitted(commSizes[ci],
                                                             commSizes[ci]);
        in.youngSurvivalPermille = 8U;
        in.youngSurvivalPeakPermille = 15U;
        in.youngGcCount = 6ULL;
        in.normalWorkers = 2U;
        in.maxPromotionAge = 8U;

        HelixYoungBudgetOutput baseOut = {0};
        HelixPolicy_ComputeYoungCSetBudget(&in, &baseOut);
        HelixYoungWeightedBudget wb = {0};
        HelixPolicy_ComputeYoungWeightedBudget(&in, &baseOut, 100U, 200U, &wb);
        assert(wb.applyWeightedCap == 1U);
        assert(wb.edenWeightPm == 150U);
        assert(wb.resEdenWeightPm == 180U);
        assert(wb.survivorAgedWeightPm >= 900U);
        assert(wb.resSurvAgedWeightPm >= 950U);

        // Cold-start cycle #0 stays at 1000 permille even with 0% survival.
        in.youngGcCount = 0ULL;
        HelixPolicy_ComputeYoungCSetBudget(&in, &baseOut);
        HelixPolicy_ComputeYoungWeightedBudget(&in, &baseOut, 0U, 0U, &wb);
        assert(wb.edenWeightPm == 1000U && wb.resEdenWeightPm == 1000U);
    }

    // 2. Streaming nursery ceiling boost to 58% (capped at 65% with climber so
    //    >=35% remains free for To-Space reserve + concurrent mutator runway)
    //    strictly on capped heaps after >=4 Young GCs with <2.5% EWMA & <5%
    //    peak.
    {
        HelixYoungTriggerInput yIn = {0};
        yIn.committed = 512U;
        yIn.maxRegions = 512U;
        yIn.minRegions = 512U;
        yIn.regionShift = 18U;
        yIn.regionSize = (size_t)256U << 10;
        yIn.heapMaxBytes = (size_t)128U << 20;
        yIn.youngR = 220U;
        yIn.freeR = 180U; // 55.0% of non-Old space
        yIn.youngGcCount = 8ULL;
        yIn.youngSurvivalPermille = 8U;
        yIn.youngSurvivalPeakPermille = 18U;
        yIn.estimatedYoungGcNs = 2000000ULL;
        yIn.maxRecentYoungGcNs = 2000000ULL;
        yIn.youngAllocRateBps = (uint64_t)120U << 20;
        yIn.youngTriggerRatio = 0.25;
        yIn.minYoungRatio = 0.25;
        yIn.maxYoungRatio = 0.50;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&yIn));
        yIn.youngR = 232U;
        yIn.freeR = 168U; // 58.0%
        assert(HelixPolicy_ShouldTriggerYoungGC(&yIn));
        // Positive climber offset stays capped at 65% runway limit.
        yIn.climberOffsetPermille = 200;
        yIn.youngR = 260U;
        yIn.freeR = 140U; // 65.0%
        assert(HelixPolicy_ShouldTriggerYoungGC(&yIn));
        yIn.climberOffsetPermille = 0;
        // Higher survival (5%/8%) keeps the 50% ceiling unchanged.
        yIn.youngR = 220U;
        yIn.freeR = 180U;
        yIn.youngSurvivalPermille = 50U;
        yIn.youngSurvivalPeakPermille = 80U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&yIn));
        // Lower ECO/custom maxYoungRatio (<0.50) is never overridden.
        yIn.youngSurvivalPermille = 8U;
        yIn.youngSurvivalPeakPermille = 18U;
        yIn.maxYoungRatio = 0.35;
        yIn.youngR = 140U;
        yIn.freeR = 260U; // 35.0%
        assert(HelixPolicy_ShouldTriggerYoungGC(&yIn));
    }

    // 3. `scalanative_GC_helix_alloc_pinned` packs 16 handles densely into one
    //    `activePinnedPool` Old region, stays immovable across Young/Old GCs,
    //    and auto-unpins cleanly once unreachable.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    uint32_t pinsBefore = atomic_load_explicit(
        &helixHeap.lastFinalMarkPinnedRegions, memory_order_acquire);

    for (uint32_t i = 0U; i < 16U; i++) {
        atomic_store_explicit(&test115PinnedRoots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test115PinnedRoots[0], &test115PinnedRoots[16]);

    uintptr_t maskedAddrs[16];
    uint32_t packedRegion = test115_allocPackedPinnedHandles(maskedAddrs, 16U);
    assert(packedRegion != UINT32_MAX);
    assert(
        atomic_load_explicit(&helixHeap.regions[packedRegion].permanentPinCount,
                             memory_order_acquire) >= 16U);

    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    test115_verifyPackedHandles(maskedAddrs, 16U);

    for (uint32_t i = 0U; i < 16U; i++) {
        atomic_store_explicit(&test115PinnedRoots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test115PinnedRoots[0],
                                &test115PinnedRoots[16]);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.lastFinalMarkPinnedRegions,
                                memory_order_acquire) == pinsBefore);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
    // 4. Multi-threaded back-to-back STW resume stress across 4 mutators to
    //    exercise per-CPU/per-thread 64-bucket futex / umtx / os_sync wakeups
    //    under TSan/ASan/UBSan with zero lost wakeups.
    {
        Test115StwCtx ctx;
        atomic_init(&ctx.stop, false);
        atomic_init(&ctx.ready, 0U);
        atomic_init(&ctx.yieldIters, 0U);

        pthread_t workers[4];
        for (uint32_t t = 0U; t < 4U; t++) {
            assert(scalanative_GC_pthread_create(
                       &workers[t], NULL, test115_stwResumeWorker, &ctx) == 0);
        }
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        while (atomic_load_explicit(&ctx.ready, memory_order_acquire) < 4U) {
            Helix_MicroYield();
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
        for (uint32_t r = 0U; r < 40U; r++) {
            HelixSynchronizer_AcquireBlocking(true);
            HelixSynchronizer_Release(true);
        }
        atomic_store_explicit(&ctx.stop, true, memory_order_release);
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        for (uint32_t t = 0U; t < 4U; t++) {
            assert(pthread_join(workers[t], NULL) == 0);
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&ctx.yieldIters, memory_order_acquire) >=
               4U);
    }
#endif

    printf("  [Test 115] PASS (ultra-low-surv weighted budget, 58%%/65%% "
           "streaming nursery, packed alloc_pinned & per-CPU STW wake OK)\n");
}

// =============================================================================
// Test 116: Multi-Socket NUMA Socket-Stripe Disjointness, 196 GiB
// (6,272-Region)
//           STW Young Root Bitmap & 64-Card Old Delta Bundle Acceleration
// =============================================================================
NOINLINE static void
test116PopulateCrossGenDeltaGraph(_Atomic(uintptr_t) *holderRoot,
                                  size_t slotCount) {
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
    assert(holder != NULL);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
    for (size_t i = 0U; i < slotCount; i++) {
        TestNode *n = allocNode(1110000ULL + (uint64_t)i);
        helixStoreRef(&slots[i], n);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_numa_striping_large_heap_delta_bundle_and_root_bitmap(void) {
    printf("[Test 116] Multi-Socket NUMA Disjoint Striping, 196 GiB "
           "(6,272-Region) Root Bitmap & 64-Card Delta Bundle...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // -------------------------------------------------------------------------
    // 1. Freestanding Linux sysfs/procfs range-list parser & NUMA block/mask
    //    geometry across 1..16 sockets (incl. non-pow2 3/6-node & 196 GiB 32M).
    // -------------------------------------------------------------------------
    {
        uint16_t ids[16];
        assert(HelixPolicy_ParseLinuxRangeList("0-1,4,6-7\n", 64U, ids, 16U) ==
               5U);
        assert(ids[0] == 0U && ids[1] == 1U && ids[2] == 4U && ids[3] == 6U &&
               ids[4] == 7U);
        assert(HelixPolicy_ParseLinuxRangeList("  8, 2-3, 3, 1024-2048 \n",
                                               512U, ids, 16U) == 3U);
        assert(ids[0] == 2U && ids[1] == 3U && ids[2] == 8U);
        assert(HelixPolicy_ParseLinuxRangeList(NULL, 64U, ids, 16U) == 0U);
        assert(HelixPolicy_ParseLinuxRangeList("   \n", 64U, ids, 16U) == 0U);
        assert(HelixPolicy_ParseLinuxRangeList("-1", 64U, ids, 16U) == 0U);
        assert(HelixPolicy_ParseLinuxRangeList("5-2", 64U, ids, 16U) == 0U);
        assert(HelixPolicy_ParseLinuxRangeList("0,", 64U, ids, 16U) == 0U);

        // 256 KiB -> shift 6 (64 regions = 16 MiB); 2 MiB -> shift 3 (8 = 16M);
        // 32 MiB (196 GiB heap) -> shift 2 (4 regions = 128 MiB Super-Quad).
        assert(HelixPolicy_ChooseNumaBlockShift((size_t)256U << 10) == 6U);
        assert(HelixPolicy_ChooseNumaBlockShift((size_t)2U << 20) == 3U);
        assert(HelixPolicy_ChooseNumaBlockShift((size_t)32U << 20) == 2U);

        // Multi-TB VMA-bounded block shift: keeps <= 4096 NUMA VMA blocks even
        // on 1 TiB / 4 MiB regions (shift 6) and 8 TiB / 4 MiB regions (shift
        // 9), while leaving <= 64 GiB heaps untouched.
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)32U << 20,
                                                       2048U) == 2U);
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)4U << 20,
                                                       262144U) == 6U);
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)128U << 20,
                                                       65536U) == 4U);
        assert(HelixPolicy_ChooseNumaBlockShiftForHeap((size_t)4U << 20,
                                                       2097152U) == 9U);

        // Adaptive 1..16-socket domain encoding: zero cross-socket aliasing
        // on 2-, 4-, 8-, and 16-socket topologies.
        const uint32_t domNodeCounts[5] = {1U, 2U, 4U, 8U, 16U};
        for (size_t di = 0U; di < 5U; di++) {
            uint32_t dn = domNodeCounts[di];
            for (uint32_t nA = 0U; nA < dn; nA++) {
                for (uint32_t nB = nA + 1U; nB < dn; nB++) {
                    for (uint32_t subA = 0U; subA < 8U; subA++) {
                        for (uint32_t subB = 0U; subB < 8U; subB++) {
                            uint8_t dA =
                                HelixPolicy_EncodeNumaDomain(nA, subA, dn);
                            uint8_t dB =
                                HelixPolicy_EncodeNumaDomain(nB, subB, dn);
                            assert(dA < HELIX_NUMA_MAX_DOMAINS &&
                                   dB < HELIX_NUMA_MAX_DOMAINS);
                            assert(dA != dB);
                        }
                    }
                }
            }
        }

        // Verify `blockShift > 6` (e.g. shift=9 on 8 TiB / 4 MiB) O(1) word
        // slot math matches `HelixPolicy_NumaSlotForRegion` bit-for-bit.
        for (uint32_t w = 0U; w < 64U; w++) {
            uint32_t wordSlot = (w >> (9U - 6U)) % 8U;
            for (uint32_t b = 0U; b < 64U; b++) {
                assert(HelixPolicy_NumaSlotForRegion((w << 6) + b, 9U, 8U) ==
                       wordSlot);
            }
        }

        const uint32_t nodeCounts[6] = {1U, 2U, 3U, 4U, 8U, 16U};
        for (size_t ni = 0U; ni < 6U; ni++) {
            uint32_t n = nodeCounts[ni];
            for (uint32_t bShift = 2U; bShift <= 6U; bShift++) {
                uint64_t masks[HELIX_NUMA_MAX_NODES][HELIX_NUMA_MAX_NODES];
                HelixPolicy_BuildNumaWordMasks(n, bShift, masks);
                for (uint32_t w = 0U; w < n * 3U; w++) {
                    uint32_t p = w % n;
                    uint64_t unionBits = 0ULL;
                    for (uint32_t s = 0U; s < n; s++) {
                        uint64_t m = masks[p][s];
                        assert((unionBits & m) == 0ULL);
                        unionBits |= m;
                        // Every 4-bit Super-Region quad nibble MUST be 0x0 or
                        // 0xF so NUMA masks commute with SWAR quad classes.
                        for (uint32_t q = 0U; q < 16U; q++) {
                            uint64_t nib = (m >> (q * 4U)) & 0xFULL;
                            assert(nib == 0ULL || nib == 0xFULL);
                        }
                        for (uint32_t b = 0U; b < 64U; b++) {
                            bool inMask = ((m >> b) & 1ULL) != 0ULL;
                            uint32_t expSlot = HelixPolicy_NumaSlotForRegion(
                                (w << 6) + b, bShift, n);
                            assert(inMask == (expSlot == s));
                        }
                    }
                    assert(unionBits == ~0ULL);
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // 2. Dual/Tri/Quad-Socket Xeon/EPYC Block CPU Disjointness (`0..31` vs
    //    `32..63` on 16 stripes): zero cross-socket TLAB/Copy stripe aliasing.
    // -------------------------------------------------------------------------
    {
        HelixHeap fakeNuma;
        memset(&fakeNuma, 0, sizeof(fakeNuma));
        fakeNuma.regionSize = (size_t)32U << 20;
        HelixHeap_ConfigureSyntheticNumaForTest(&fakeNuma, 2U, 32U);
        assert(fakeNuma.numaNodeCount == 2U);
        assert(fakeNuma.numaBlockShift == 2U);

        // On block-numbered dual-socket 64C (`Node 0 = 0..31`, `Node 1
        // = 32..63`), legacy `cpuId % 16` mapped CPU 0 and CPU 32 to identical
        // stripe 0. Socket-partitioned selection maps Socket 0 strictly into
        // `[0..8)` and Socket 1 strictly into `[8..16)`, even across collision
        // rehashes!
        uint32_t sCpu0 = HelixHeap_SelectStripeForHeapWithProbe(
            &fakeNuma, 0, 0U, 0x1111U, 16U);
        uint32_t sCpu32 = HelixHeap_SelectStripeForHeapWithProbe(
            &fakeNuma, 32, 0U, 0x2222U, 16U);
        assert(sCpu0 < 8U);
        assert(sCpu32 >= 8U && sCpu32 < 16U);
        assert(sCpu0 != sCpu32);

        for (int cpu = 0; cpu < 64; cpu++) {
            uint32_t probe = 0U;
            uint32_t expectedSock = (cpu < 32) ? 0U : 1U;
            uint32_t prevS = HelixHeap_SelectStripeForHeapWithProbe(
                &fakeNuma, cpu, probe, (uintptr_t)(cpu + 1), 16U);
            assert(HelixPolicy_NumaSlotForStripe(prevS, 16U, 2U) ==
                   expectedSock);
            for (uint32_t step = 1U; step <= 8U; step++) {
                HelixHeap_RehashPoolProbeForHeap(
                    &fakeNuma, &probe, cpu, (uintptr_t)(cpu + 1), step, 16U);
                uint32_t nextS = HelixHeap_SelectStripeForHeapWithProbe(
                    &fakeNuma, cpu, probe, (uintptr_t)(cpu + 1), 16U);
                assert(nextS != prevS);
                assert(HelixPolicy_NumaSlotForStripe(nextS, 16U, 2U) ==
                       expectedSock);
                prevS = nextS;
            }
        }

        // Non-power-of-two 3-node CXL topology on 16 stripes: `[0..5)`,
        // `[5..10)`,
        // `[10..16)` pairwise disjoint with exact `NumaSlotForStripe` inverse.
        for (uint32_t s = 0U; s < 16U; s++) {
            uint32_t owner = HelixPolicy_NumaSlotForStripe(s, 16U, 3U);
            uint32_t lo = (owner * 16U) / 3U;
            uint32_t hi = ((owner + 1U) * 16U) / 3U;
            assert(s >= lo && s < hi);
        }
    }

    // -------------------------------------------------------------------------
    // 3. `196 GiB` (`6,272` Regions @ `32 MiB` > `4,096` Legacy Cliff) STW
    //    Young Root Bitmap in `O(active Young + RAW_PTR words)`.
    // -------------------------------------------------------------------------
    {
        const uint32_t kRegions196G = 6272U;
        const uint32_t kWords196G = (kRegions196G + 63U) >> 6; // 98 words
        HelixRegion *bigRegs = (HelixRegion *)helixTestAlignedCalloc(
            64U, (size_t)kRegions196G * sizeof(HelixRegion));
        _Atomic(uint64_t) *bigYoungBm =
            (_Atomic(uint64_t) *)calloc(kWords196G, sizeof(_Atomic(uint64_t)));
        _Atomic(uint64_t) *bigRawBm =
            (_Atomic(uint64_t) *)calloc(kWords196G, sizeof(_Atomic(uint64_t)));
        uint64_t *bigOutBits = (uint64_t *)calloc(kWords196G, sizeof(uint64_t));
        assert(bigRegs != NULL && bigYoungBm != NULL && bigRawBm != NULL &&
               bigOutBits != NULL);

        for (uint32_t i = 0U; i < kRegions196G; i++) {
            bigRegs[i].id = i;
            atomic_init(&bigRegs[i].state, HELIX_REGION_OLD);
        }
        // Populate interesting regions across [0 .. 6,271], including well
        // above the old 4,096-region limit:
        // - 17: unpinned YOUNG -> MUST be set (1)
        // - 513: permanently pinned YOUNG (non-RAW_PTR) -> MUST be skipped (0)
        // - 4096: pinned YOUNG + RAW_PTR -> MUST be set (1)
        // - 5000: unpinned YOUNG_SURVIVOR -> MUST be set (1)
        // - 6271: tenured OLD + RAW_PTR -> MUST be set (1)
        const uint32_t rUnpinnedY = 17U;
        const uint32_t rPinnedY = 513U;
        const uint32_t rPinnedRawY = 4096U;
        const uint32_t rUnpinnedSurv = 5000U;
        const uint32_t rOldRaw = 6271U;

        atomic_store_explicit(&bigRegs[rUnpinnedY].state, HELIX_REGION_YOUNG,
                              memory_order_relaxed);
        bigYoungBm[rUnpinnedY >> 6] |= (1ULL << (rUnpinnedY & 63U));

        atomic_store_explicit(&bigRegs[rPinnedY].state, HELIX_REGION_YOUNG,
                              memory_order_relaxed);
        atomic_store_explicit(&bigRegs[rPinnedY].permanentPinCount, 1U,
                              memory_order_relaxed);
        bigYoungBm[rPinnedY >> 6] |= (1ULL << (rPinnedY & 63U));

        atomic_store_explicit(&bigRegs[rPinnedRawY].state, HELIX_REGION_YOUNG,
                              memory_order_relaxed);
        atomic_store_explicit(&bigRegs[rPinnedRawY].permanentPinCount, 1U,
                              memory_order_relaxed);
        HelixRegion_SetFlag(&bigRegs[rPinnedRawY], HELIX_REGION_FLAG_RAW_PTR);
        bigYoungBm[rPinnedRawY >> 6] |= (1ULL << (rPinnedRawY & 63U));
        bigRawBm[rPinnedRawY >> 6] |= (1ULL << (rPinnedRawY & 63U));

        atomic_store_explicit(&bigRegs[rUnpinnedSurv].state,
                              HELIX_REGION_YOUNG_SURVIVOR,
                              memory_order_relaxed);
        bigYoungBm[rUnpinnedSurv >> 6] |= (1ULL << (rUnpinnedSurv & 63U));

        atomic_store_explicit(&bigRegs[rOldRaw].state, HELIX_REGION_OLD,
                              memory_order_relaxed);
        HelixRegion_SetFlag(&bigRegs[rOldRaw], HELIX_REGION_FLAG_RAW_PTR);
        bigRawBm[rOldRaw >> 6] |= (1ULL << (rOldRaw & 63U));

        HelixHeap bigMock;
        memset(&bigMock, 0, sizeof(bigMock));
        bigMock.maxRegions = kRegions196G;
        bigMock.freeBitmapWords = kWords196G;
        bigMock.regions = bigRegs;
        bigMock.youngRegionBitmap = bigYoungBm;
        bigMock.rawPtrRegionBitmap = bigRawBm;
        bigMock.stwYoungRootBitmap = bigOutBits;

        memset(bigOutBits, 0xAA, kWords196G * sizeof(uint64_t));
        HelixRoots_BuildReadOnlyYoungBits(&bigMock, kRegions196G, bigOutBits);

        for (uint32_t i = 0U; i < kRegions196G; i++) {
            bool got = ((bigOutBits[i >> 6] >> (i & 63U)) & 1ULL) != 0ULL;
            bool exp = (i == rUnpinnedY || i == rPinnedRawY ||
                        i == rUnpinnedSurv || i == rOldRaw);
            assert(got == exp);
        }

        free(bigOutBits);
        free(bigRawBm);
        free(bigYoungBm);
        free(bigRegs);
    }

    // -------------------------------------------------------------------------
    // 4. `HelixSimd_SnapDirtyMask64` Bit-Exactness & End-to-End 2-Socket
    //    Simulated NUMA + `64-Card` `oldDeltaBundle` Multi-Group Old GC.
    // -------------------------------------------------------------------------
    {
        uint8_t snap64[64];
        uint8_t zero64[64];
        memset(zero64, 0, sizeof(zero64));
        for (uint32_t i = 0U; i < 64U; i++) {
            snap64[i] = (i % 7U == 0U) ? HELIX_CARD_DIRTY
                                       : ((i % 3U == 0U) ? HELIX_CARD_YOUNG_ONLY
                                                         : HELIX_CARD_CLEAN);
        }
        uint64_t mSnap = HelixSimd_SnapDirtyMask64(snap64);
        uint64_t mPair = HelixSimd_DeltaDirtyMask64(snap64, zero64);
        assert(mSnap == mPair);
        for (uint32_t i = 0U; i < 64U; i++) {
            assert((((mSnap >> i) & 1ULL) != 0ULL) == (i % 7U == 0U));
        }
    }

    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    uint32_t savedMaxGroups = helixHeap.maxGroups;
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    helixHeap.maxGroups = 4U;

    // Enable 2-socket synthetic NUMA topology on live `helixHeap` and run
    // multi-generation allocation, Young promotions, BoxedPtr RAW_PTR
    // allocations, 64-card delta bundle marking, and multi-group Old GC.
    HelixHeap_ConfigureSyntheticNumaForTest(&helixHeap, 2U, 2U);
    atomic_store_explicit(&helixHeap.numaLocalRegionPops, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&helixHeap.numaFallbackRegionPops, 0ULL,
                          memory_order_relaxed);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) numaRoot;
    atomic_store_explicit(&numaRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&numaRoot, &numaRoot + 1);

    const size_t kSlots = 256U;
    {
        ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, kSlots, sizeof(HelixRef_t));
        helixStoreRef(&numaRoot, holder);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int c = 0; c < HELIX_PROMOTION_AGE + 1; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    test116PopulateCrossGenDeltaGraph(&numaRoot, kSlots);
    // Also exercise `activeRawPtrPool` -> `rawPtrRegionBitmap` parity under
    // `HelixVerify_CheckSTW`.
    {
        TestRawPtrHolder *bp = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
            &helixHeap, rawPtrHolderRtti, sizeof(TestRawPtrHolder));
        assert(bp != NULL);
        uint32_t bpR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bp);
        assert((atomic_load_explicit(&helixHeap.rawPtrRegionBitmap[bpR >> 6],
                                     memory_order_acquire) &
                (1ULL << (bpR & 63U))) != 0ULL);
    }
    scrubStackFrame();
    for (int c = 0; c < HELIX_PROMOTION_AGE + 1; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    HelixHeap_EnsureOldMetadata(&helixHeap);
    assert(helixHeap.oldDeltaBundle.words != NULL);
    assert(helixHeap.oldGroupDeltaBundleSnap.words != NULL);

    // Mutate scattered cards via `HelixBarrier_MarkCardsRange` while running
    // Old GC so `oldDeltaBundle` <-> `oldGroupDeltaBundleSnap` swaps, skips
    // clean 64-card slices, updates moved references, and zeroes post-merge!
    {
        ArrayHeader *holder = (ArrayHeader *)helixLoadRef(&numaRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
        for (size_t i = 0U; i < kSlots; i += 17U) {
            TestNode *fresh = allocNode(1119000ULL + (uint64_t)i);
            helixStoreRef(&slots[i], fresh);
            HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[i],
                                        sizeof(HelixRef_t));
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    // Post-Old-GC zero-invariant check: `oldGroupDeltaBundleSnap` MUST be all 0
    // after `HELIX_TASK_OLD_MERGE_CARDS` + `FinishDeferredReclaim`.
    {
        size_t commCards = HelixHeap_CommittedCards(&helixHeap);
        size_t commBundles = (commCards + 63U) >> 6;
        for (size_t b = 0U; b < commBundles; b++) {
            assert(!HelixBitmap_Test(&helixHeap.oldGroupDeltaBundleSnap, b));
        }
        ArrayHeader *holder = (ArrayHeader *)helixLoadRef(&numaRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
        for (size_t i = 0U; i < kSlots; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
            uint64_t expId = ((i % 17U) == 0U) ? (1119000ULL + (uint64_t)i)
                                               : (1110000ULL + (uint64_t)i);
            verifyNode(n, expId);
        }
    }
    assert(atomic_load_explicit(&helixHeap.numaLocalRegionPops,
                                memory_order_relaxed) +
               atomic_load_explicit(&helixHeap.numaFallbackRegionPops,
                                    memory_order_relaxed) >
           0ULL);

    // 5. Multi-tier NUMA config resolution (`SCALANATIVE_GC_CONFIG_NUMA_MODE`
    //    compile-time default + `GC_HELIX_NUMA` runtime override + `nodes:<N>`
    //    cap + CXL CPU-less / container `cpuset` asymmetry filtering +
    //    `Auto` vs `Preferred` Humongous interleave differentiation).
    {
        HelixNumaResolvedConfig c0 =
            HelixPolicy_ResolveNumaConfig(NULL, HELIX_NUMA_CONFIG_INTERLEAVE);
        assert(c0.mode == HELIX_NUMA_CONFIG_INTERLEAVE &&
               c0.maxNodesCap == 0U && c0.simNodes == 0U && c0.envValid == 1U);
        HelixNumaResolvedConfig c1 =
            HelixPolicy_ResolveNumaConfig("   ", HELIX_NUMA_CONFIG_PREFERRED);
        assert(c1.mode == HELIX_NUMA_CONFIG_PREFERRED && c1.envValid == 1U);
        HelixNumaResolvedConfig c2 = HelixPolicy_ResolveNumaConfig(
            "  off ", HELIX_NUMA_CONFIG_INTERLEAVE);
        assert(c2.mode == HELIX_NUMA_CONFIG_OFF && c2.envValid == 1U);
        HelixNumaResolvedConfig c3 =
            HelixPolicy_ResolveNumaConfig("local", HELIX_NUMA_CONFIG_OFF);
        assert(c3.mode == HELIX_NUMA_CONFIG_PREFERRED && c3.envValid == 1U);
        HelixNumaResolvedConfig c4 =
            HelixPolicy_ResolveNumaConfig("nodes:2", HELIX_NUMA_CONFIG_OFF);
        assert(c4.mode == HELIX_NUMA_CONFIG_AUTO && c4.maxNodesCap == 2U &&
               c4.envValid == 1U);
        HelixNumaResolvedConfig c5 =
            HelixPolicy_ResolveNumaConfig("nodes:1", HELIX_NUMA_CONFIG_AUTO);
        assert(c5.mode == HELIX_NUMA_CONFIG_OFF && c5.maxNodesCap == 1U &&
               c5.envValid == 1U);
        HelixNumaResolvedConfig c6 = HelixPolicy_ResolveNumaConfig(
            "interleave:64", HELIX_NUMA_CONFIG_AUTO);
        assert(c6.mode == HELIX_NUMA_CONFIG_INTERLEAVE &&
               c6.maxNodesCap == HELIX_NUMA_MAX_NODES && c6.envValid == 1U);
        HelixNumaResolvedConfig c7 =
            HelixPolicy_ResolveNumaConfig("sim:4", HELIX_NUMA_CONFIG_PREFERRED);
        assert(c7.mode == HELIX_NUMA_CONFIG_PREFERRED && c7.simNodes == 4U &&
               c7.envValid == 1U);
        HelixNumaResolvedConfig c8 = HelixPolicy_ResolveNumaConfig(
            "bogus", HELIX_NUMA_CONFIG_INTERLEAVE);
        assert(c8.envValid == 0U && c8.mode == HELIX_NUMA_CONFIG_INTERLEAVE);

        // CXL CPU-less memory node (`nodeTotalCpus == 0`) & container single-
        // socket cpuset (`usableAffinityCpus == 0`): excluded in
        // Auto/Preferred, included in Interleave.
        assert(!HelixPolicy_ShouldIncludeNumaNode(HELIX_NUMA_CONFIG_AUTO, true,
                                                  0U, 0U, true));
        assert(!HelixPolicy_ShouldIncludeNumaNode(HELIX_NUMA_CONFIG_PREFERRED,
                                                  true, 16U, 0U, true));
        assert(HelixPolicy_ShouldIncludeNumaNode(HELIX_NUMA_CONFIG_AUTO, true,
                                                 16U, 8U, true));
        assert(HelixPolicy_ShouldIncludeNumaNode(HELIX_NUMA_CONFIG_INTERLEAVE,
                                                 true, 0U, 0U, true));
        assert(HelixPolicy_ShouldIncludeNumaNode(HELIX_NUMA_CONFIG_INTERLEAVE,
                                                 true, 16U, 0U, true));

        HelixHeap scratchCfg;
        memset(&scratchCfg, 0, sizeof(scratchCfg));
        scratchCfg.regionSize = (size_t)2U << 20;
        HelixHeap_ConfigureSyntheticNumaForTestEx(
            &scratchCfg, 2U, 8U, (uint8_t)HELIX_NUMA_CONFIG_AUTO);
        assert(scratchCfg.numaHumongousInterleave == 1U);
        HelixHeap_ConfigureSyntheticNumaForTestEx(
            &scratchCfg, 2U, 8U, (uint8_t)HELIX_NUMA_CONFIG_PREFERRED);
        assert(scratchCfg.numaHumongousInterleave == 0U);
    }

    // Restore single-node baseline and clean up roots/heap before inter-test
    // guard runs.
    helixStoreRef(&numaRoot, NULL);
    scalanative_GC_remove_roots(&numaRoot, &numaRoot + 1);
    quiesceBgGcBegin();
    HelixHeap_ConfigureSyntheticNumaForTest(&helixHeap, 1U, 1U);
    HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
    HelixActivePool_ResetAll(&helixHeap.activeOldCopyPool);
    HelixActivePool_ResetAll(&helixHeap.activeOldLeafCopyPool);
    HelixActivePool_ResetAll(&helixHeap.activeSurvivorCopyPool);
    helixHeap.maxGroups = savedMaxGroups;
    atomic_store_explicit(&helixHeap.verifyEnabled, savedVerify,
                          memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 116] PASS (NUMA socket-disjoint striping, 6,272-region "
           "196 GiB STW root bitmap, 64-card delta bundle & Verify OK)\n");
}

// =============================================================================
// Test 117: Green Tea PeekNext Lookahead, 4-Stage SIMD Kernels & Full-STW
//           Young/Survivor Span Unification
// =============================================================================
typedef struct Test117QuadObj {
    ObjectHeader header;
    HelixRef_t slots[4];
    uint64_t tag;
} Test117QuadObj;

typedef struct Test117QuintObj {
    ObjectHeader header;
    HelixRef_t slots[5];
    uint64_t tag;
} Test117QuintObj;

typedef struct Test117SparseObj {
    ObjectHeader header;
    HelixRef_t slots[5];
    uint64_t tag;
} Test117SparseObj;

_Static_assert(sizeof(Test117QuadObj) >=
                   sizeof(ObjectHeader) + 4U * sizeof(HelixRef_t),
               "Test117QuadObj inline slots 0..3 must be contiguous");
_Static_assert(offsetof(Test117QuadObj, slots[3]) ==
                   sizeof(ObjectHeader) + 3U * sizeof(HelixRef_t),
               "Test117QuadObj slots[0..3] must have zero padding");
_Static_assert(offsetof(Test117QuintObj, slots[4]) ==
                   sizeof(ObjectHeader) + 4U * sizeof(HelixRef_t),
               "Test117QuintObj slots[0..4] must have zero padding");

static _Atomic(uintptr_t) test117Roots[8];
static const HelixRef_t test117SparseSentinel1 = (HelixRef_t)0x51A71234U;
static const HelixRef_t test117SparseSentinel3 = (HelixRef_t)0x3E9B8765U;

static NOINLINE void test117VerifyPeekAndSimdKernels(void) {
    // 1. HelixSpanLocal_PeekNext FIFO lookahead & spill/overflow guards.
    HelixSpanLocal ls;
    memset(&ls, 0, sizeof(ls));
    uint32_t peeked = UINT32_MAX;
    assert(!HelixSpanLocal_PeekNext(&ls, &peeked));

    // Owner-private ring FIFO match (`!mayHaveOwnSpill &&
    // !mayHaveOwnOverflow`).
    ls.ring[0] = 17U;
    ls.ring[1] = 42U;
    ls.ring[2] = 99U;
    ls.head = 0U;
    ls.tail = 3U;
    assert(HelixSpanLocal_PeekNext(&ls, &peeked) && peeked == 17U);

    // `frontBuf` takes strict chronological priority over `ring`.
    ls.frontBuf[0] = 7U;
    ls.frontBuf[1] = 11U;
    ls.frontPos = 0U;
    ls.frontLen = 2U;
    assert(HelixSpanLocal_PeekNext(&ls, &peeked) && peeked == 7U);
    uint32_t popped = UINT32_MAX;
    assert(HelixSpanLocal_Pop(&ls, &popped) && popped == 7U);
    assert(HelixSpanLocal_PeekNext(&ls, &peeked) && peeked == 11U);
    assert(HelixSpanLocal_Pop(&ls, &popped) && popped == 11U);

    // Spill / overflow barriers must suppress `ring` lookahead so an older
    // spilled batch is never skipped in prefetch prediction.
    ls.mayHaveOwnSpill = true;
    assert(!HelixSpanLocal_PeekNext(&ls, &peeked));
    ls.mayHaveOwnSpill = false;
    ls.mayHaveOwnOverflow = true;
    assert(!HelixSpanLocal_PeekNext(&ls, &peeked));
    ls.mayHaveOwnOverflow = false;
    assert(HelixSpanLocal_PeekNext(&ls, &peeked) && peeked == 17U);
    assert(HelixSpanLocal_Pop(&ls, &popped) && popped == 17U);
    assert(HelixSpanLocal_PeekNext(&ls, &peeked) && peeked == 42U);
    assert(HelixSpanLocal_Pop(&ls, &popped) && popped == 42U);
    assert(HelixSpanLocal_PeekNext(&ls, &peeked) && peeked == 99U);
    assert(HelixSpanLocal_Pop(&ls, &popped) && popped == 99U);
    assert(!HelixSpanLocal_PeekNext(&ls, &peeked));

    // 2. HelixSimd_DeadAllocMask8 & HelixSimd_IntersectBitmap8STW across all
    //    256 8-word masks at an intentionally unaligned (+1 word = +8B) offset,
    //    covering all-live (0x00), all-dead (0xFF polarity check), bit-0, and
    //    bit-63 granules without touching adjacent guard words.
    _Atomic(uint64_t) allocBuf[11] __attribute__((aligned(64)));
    _Atomic(uint64_t) liveBuf[11] __attribute__((aligned(64)));
    const uint64_t kGuardLo = 0xA5A5F0F012345678ULL;
    const uint64_t kGuardHi = 0x5A5A0F0F87654321ULL;
    for (uint32_t m = 0U; m < 256U; m++) {
        atomic_store_explicit(&allocBuf[0], kGuardLo, memory_order_relaxed);
        atomic_store_explicit(&allocBuf[9], kGuardHi, memory_order_relaxed);
        atomic_store_explicit(&liveBuf[0], ~kGuardLo, memory_order_relaxed);
        atomic_store_explicit(&liveBuf[9], ~kGuardHi, memory_order_relaxed);
        uint64_t expectedKept[8];
        for (uint32_t k = 0U; k < 8U; k++) {
            uint64_t baseLive =
                0x0102040810204080ULL ^ ((uint64_t)(k + 1U) * 0x11111111ULL);
            uint64_t deadBit = ((k & 1U) == 0U) ? 1ULL : (1ULL << 63);
            uint64_t aWord = baseLive;
            uint64_t lWord = baseLive;
            if (((m >> k) & 1U) != 0U) {
                aWord |= deadBit;
                lWord &= ~deadBit;
            }
            expectedKept[k] = aWord & lWord;
            atomic_store_explicit(&allocBuf[1U + k], aWord,
                                  memory_order_relaxed);
            atomic_store_explicit(&liveBuf[1U + k], lWord,
                                  memory_order_relaxed);
        }
        uint32_t gotMask = HelixSimd_DeadAllocMask8(&allocBuf[1], &liveBuf[1]);
        assert(gotMask == m);
        bool changed = HelixSimd_IntersectBitmap8STW(&allocBuf[1], &liveBuf[1]);
        assert(changed == (m != 0U));
        assert(atomic_load_explicit(&allocBuf[0], memory_order_relaxed) ==
               kGuardLo);
        assert(atomic_load_explicit(&allocBuf[9], memory_order_relaxed) ==
               kGuardHi);
        for (uint32_t k = 0U; k < 8U; k++) {
            assert(
                atomic_load_explicit(&allocBuf[1U + k], memory_order_relaxed) ==
                expectedKept[k]);
        }
    }

    // 3. Direct 256-mask boundary test for HelixSimd_FilterHeapRefs8 across
    //    NULL, heapBase - 1, heapBase, interior, heapEnd - 8, heapEnd, and
    //    UINTPTR_MAX sentinels.
#if UINTPTR_MAX > UINT32_MAX
    const uintptr_t kSimHeapBase = (uintptr_t)0x0000400000000000ULL;
    const size_t kSimHeapSize = (size_t)0x0000000100000000ULL;
    const uintptr_t kSimHighOut = (uintptr_t)0x7FFF000000000000ULL;
#else
    const uintptr_t kSimHeapBase = (uintptr_t)0x20000000U;
    const size_t kSimHeapSize = (size_t)0x10000000U;
    const uintptr_t kSimHighOut = (uintptr_t)0x7FFF0000U;
#endif
    const uintptr_t kInVals[8] = {
        kSimHeapBase,
        kSimHeapBase + 16U,
        kSimHeapBase + 4096U,
        kSimHeapBase + (kSimHeapSize >> 1),
        kSimHeapBase + kSimHeapSize - 64U,
        kSimHeapBase + kSimHeapSize - 16U,
        kSimHeapBase + kSimHeapSize - 8U,
        kSimHeapBase + kSimHeapSize - 1U,
    };
    const uintptr_t kOutVals[8] = {
        0U,
        16U,
        kSimHeapBase - 8U,
        kSimHeapBase - 1U,
        kSimHeapBase + kSimHeapSize,
        kSimHeapBase + kSimHeapSize + 8U,
        kSimHighOut,
        UINTPTR_MAX,
    };
    for (uint32_t m = 0U; m < 256U; m++) {
        uintptr_t inBlock[8];
        uintptr_t expPtrs[8];
        size_t expSlots[8];
        size_t expN = 0U;
        const size_t baseSlot = 300U + (size_t)m;
        for (uint32_t k = 0U; k < 8U; k++) {
            if (((m >> k) & 1U) != 0U) {
                inBlock[k] = kInVals[k];
                expPtrs[expN] = kInVals[k];
                expSlots[expN] = baseSlot + (size_t)k;
                expN++;
            } else {
                inBlock[k] = kOutVals[k];
            }
        }
        uintptr_t gotPtrs[8] = {0};
        size_t gotSlots[8] = {0};
        size_t gotN = HelixSimd_FilterHeapRefs8(
            inBlock, kSimHeapBase, kSimHeapSize, gotPtrs, gotSlots, baseSlot);
        assert(gotN == expN);
        for (size_t j = 0U; j < gotN; j++) {
            assert(gotPtrs[j] == expPtrs[j]);
            assert(gotSlots[j] == expSlots[j]);
        }
    }
}

static NOINLINE void test117AllocRootHolder(void) {
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, sizeof(HelixRef_t));
    assert(holder != NULL);
    atomic_store_explicit(&test117Roots[0], (uintptr_t)holder,
                          memory_order_release);
}

static NOINLINE void test117SeedOldAndSurvivorGraph(Rtti *quadRtti,
                                                    Rtti *quintRtti,
                                                    Rtti *sparseRtti) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test117Roots[0], memory_order_acquire);
    assert(holder != NULL);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    // Build a 4-slot inline-ref object (`mask = 0x0F`, `refFieldOffsets ==
    // NULL`).
    size_t quadSz =
        Helix_AlignUp(sizeof(Test117QuadObj), HELIX_ALLOC_ALIGNMENT);
    Test117QuadObj *quad =
        (Test117QuadObj *)HelixHeap_AllocSmall(&helixHeap, quadRtti, quadSz);
    assert(quad != NULL);
    quad->tag = 0x1170004ULL;
    for (uint32_t k = 0U; k < 4U; k++) {
        TestNode *n = allocNode(117000ULL + k);
        assert(n != NULL);
        HelixSlot_Store(&quad->slots[k], false, (uintptr_t)n,
                        memory_order_release);
    }

    // Build a 5-slot inline-ref object (`mask = 0x1F`, `refFieldOffsets ==
    // NULL`).
    size_t quintSz =
        Helix_AlignUp(sizeof(Test117QuintObj), HELIX_ALLOC_ALIGNMENT);
    Test117QuintObj *quint =
        (Test117QuintObj *)HelixHeap_AllocSmall(&helixHeap, quintRtti, quintSz);
    assert(quint != NULL);
    quint->tag = 0x1170005ULL;
    for (uint32_t k = 0U; k < 5U; k++) {
        TestNode *n = allocNode(117100ULL + k);
        assert(n != NULL);
        HelixSlot_Store(&quint->slots[k], false, (uintptr_t)n,
                        memory_order_release);
    }

    // Build a sparse 5-slot inline-ref object (`mask = 0x15`, slots 0, 2, 4).
    size_t sparseSz =
        Helix_AlignUp(sizeof(Test117SparseObj), HELIX_ALLOC_ALIGNMENT);
    Test117SparseObj *sparse = (Test117SparseObj *)HelixHeap_AllocSmall(
        &helixHeap, sparseRtti, sparseSz);
    assert(sparse != NULL);
    sparse->tag = 0x1170015ULL;
    for (uint32_t k = 0U; k < 5U; k += 2U) {
        TestNode *n = allocNode(117200ULL + k);
        assert(n != NULL);
        HelixSlot_Store(&sparse->slots[k], false, (uintptr_t)n,
                        memory_order_release);
    }
    sparse->slots[1] = test117SparseSentinel1;
    sparse->slots[3] = test117SparseSentinel3;

    // Build a 93-element Object[] exercising 16-wide / 8-wide SIMD + 4-wide
    // tail + scalar tail + cross-object edgeBuf residual handoff.
    ArrayHeader *arr93 = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 93, sizeof(HelixRef_t));
    assert(arr93 != NULL);
    HelixRef_t *a93Slots = (HelixRef_t *)(arr93 + 1);
    for (uint32_t i = 0U; i < 93U; i++) {
        if ((i % 7U) == 3U) {
            HelixSlot_Store(&a93Slots[i], false, 0U, memory_order_release);
        } else {
            TestNode *n = allocNode(117300ULL + i);
            assert(n != NULL);
            HelixSlot_Store(&a93Slots[i], false, (uintptr_t)n,
                            memory_order_release);
        }
    }

    // Allocate unreferenced garbage nodes so pre-TAMS dead-alloc pruning has
    // mixed live + dead words within the same 8-word SIMD bitmap blocks.
    for (uint32_t g = 0U; g < 64U; g++) {
        TestNode *dead = allocNode(1179000ULL + g);
        assert(dead != NULL);
    }

    HelixSlot_Store(&hSlots[0], false, (uintptr_t)quad, memory_order_release);
    HelixSlot_Store(&hSlots[1], false, (uintptr_t)quint, memory_order_release);
    HelixSlot_Store(&hSlots[2], false, (uintptr_t)sparse, memory_order_release);
    HelixSlot_Store(&hSlots[3], false, (uintptr_t)arr93, memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)hSlots,
                                4U * sizeof(HelixRef_t));
}

static NOINLINE void test117DropHalfOldArrayForPrune(void) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test117Roots[0], memory_order_acquire);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);
    ArrayHeader *arr93 =
        (ArrayHeader *)HelixSlot_Load(&hSlots[3], false, memory_order_acquire);
    assert(arr93 != NULL && arr93->length == 93);
    HelixRef_t *a93Slots = (HelixRef_t *)(arr93 + 1);
    // Drop odd slots inside promoted Old `arr93` and allocate dead Old garbage
    // so concurrent `pruneDeadPreTamsAllocBitmap` exercises
    // `HelixSimd_DeadAllocMask8`.
    for (uint32_t i = 1U; i < 93U; i += 2U) {
        HelixSlot_Store(&a93Slots[i], false, 0U, memory_order_release);
    }
}

static NOINLINE void test117SeedYoungAndSurvivorForFullSTW(Rtti *quadRtti) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test117Roots[0], memory_order_acquire);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    // Cohort 1: allocate in Young, then run 1 Young GC below so it sits in
    // `HELIX_REGION_YOUNG_SURVIVOR` when Full STW runs.
    size_t quadSz =
        Helix_AlignUp(sizeof(Test117QuadObj), HELIX_ALLOC_ALIGNMENT);
    Test117QuadObj *survQuad =
        (Test117QuadObj *)HelixHeap_AllocSmall(&helixHeap, quadRtti, quadSz);
    assert(survQuad != NULL);
    survQuad->tag = 0x1175555ULL;
    for (uint32_t k = 0U; k < 4U; k++) {
        TestNode *n = allocNode(117500ULL + k);
        assert(n != NULL);
        HelixSlot_Store(&survQuad->slots[k], false, (uintptr_t)n,
                        memory_order_release);
    }
    HelixSlot_Store(&hSlots[4], false, (uintptr_t)survQuad,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&hSlots[4],
                                sizeof(HelixRef_t));
}

static NOINLINE void test117SeedFreshYoungLeafAndLargeSlice(Rtti *quadRtti) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test117Roots[0], memory_order_acquire);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    // Fresh Young `Test117QuadObj` pointing to pointer-free Young `byte[]`
    // arrays (placed in a `HELIX_REGION_YOUNG` `LEAF` region!) so Full STW
    // marks them via zero-deref `HELIX_REGION_FLAG_LEAF_HIT` and accounts
    // their `liveBytes` in `helix_workerOldAccountLeafBytes`.
    size_t quadSz =
        Helix_AlignUp(sizeof(Test117QuadObj), HELIX_ALLOC_ALIGNMENT);
    Test117QuadObj *youngQuad =
        (Test117QuadObj *)HelixHeap_AllocSmall(&helixHeap, quadRtti, quadSz);
    assert(youngQuad != NULL);
    youngQuad->tag = 0x1176666ULL;
    for (uint32_t k = 0U; k < 4U; k++) {
        ArrayHeader *ba =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 256, 1);
        assert(ba != NULL);
        uint8_t *bytes = (uint8_t *)(ba + 1);
        for (uint32_t b = 0U; b < 256U; b++) {
            bytes[b] = (uint8_t)((b + k * 19U + 0x5AU) & 0xFFU);
        }
        HelixSlot_Store(&youngQuad->slots[k], false, (uintptr_t)ba,
                        memory_order_release);
    }

    // Fresh Young `Object[]` larger than `HELIX_ARRAY_SLICE_THRESHOLD` (4096)
    // to exercise `oldMarkVisitObjectPrecise` Young large-array slice bisection
    // during `HELIX_PHASE_FULL_STW`.
    const size_t bigLen = (size_t)HELIX_ARRAY_SLICE_THRESHOLD + 96U;
    ArrayHeader *bigYoungArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, bigLen, sizeof(HelixRef_t));
    assert(bigYoungArr != NULL);
    HelixRef_t *bigSlots = (HelixRef_t *)(bigYoungArr + 1);
    for (size_t idx = 0U; idx < bigLen; idx += 257U) {
        TestNode *n = allocNode(1178000ULL + (uint64_t)idx);
        assert(n != NULL);
        HelixSlot_Store(&bigSlots[idx], false, (uintptr_t)n,
                        memory_order_release);
    }
    // Also populate tail element > HELIX_ARRAY_SLICE_THRESHOLD so bisected
    // remainder slice must be drained to preserve it!
    TestNode *tailNode = allocNode(1178999ULL);
    assert(tailNode != NULL);
    HelixSlot_Store(&bigSlots[bigLen - 1U], false, (uintptr_t)tailNode,
                    memory_order_release);

    // Dead fresh Young objects in both normal Young and Young LEAF regions so
    // `HelixSimd_IntersectBitmap8STW` prunes dead bits cleanly during Full STW.
    for (uint32_t g = 0U; g < 32U; g++) {
        (void)allocNode(1179900ULL + g);
        (void)scalanative_GC_alloc_array(byteArrayRtti, 192, 1);
    }

    HelixSlot_Store(&hSlots[5], false, (uintptr_t)youngQuad,
                    memory_order_release);
    HelixSlot_Store(&hSlots[6], false, (uintptr_t)bigYoungArr,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&hSlots[5],
                                2U * sizeof(HelixRef_t));
}

static NOINLINE void test117VerifySurvivedGraph(bool includeFullStwAdditions) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test117Roots[0], memory_order_acquire);
    assert(holder != NULL && holder->length == 8);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    Test117QuadObj *quad = (Test117QuadObj *)HelixSlot_Load(
        &hSlots[0], false, memory_order_acquire);
    assert(quad != NULL && quad->tag == 0x1170004ULL);
    for (uint32_t k = 0U; k < 4U; k++) {
        TestNode *n = (TestNode *)HelixSlot_Load(&quad->slots[k], false,
                                                 memory_order_acquire);
        verifyNode(n, 117000ULL + k);
    }

    Test117QuintObj *quint = (Test117QuintObj *)HelixSlot_Load(
        &hSlots[1], false, memory_order_acquire);
    assert(quint != NULL && quint->tag == 0x1170005ULL);
    for (uint32_t k = 0U; k < 5U; k++) {
        TestNode *n = (TestNode *)HelixSlot_Load(&quint->slots[k], false,
                                                 memory_order_acquire);
        verifyNode(n, 117100ULL + k);
    }

    Test117SparseObj *sparse = (Test117SparseObj *)HelixSlot_Load(
        &hSlots[2], false, memory_order_acquire);
    assert(sparse != NULL && sparse->tag == 0x1170015ULL);
    assert(sparse->slots[1] == test117SparseSentinel1);
    assert(sparse->slots[3] == test117SparseSentinel3);
    for (uint32_t k = 0U; k < 5U; k += 2U) {
        TestNode *n = (TestNode *)HelixSlot_Load(&sparse->slots[k], false,
                                                 memory_order_acquire);
        verifyNode(n, 117200ULL + k);
    }

    ArrayHeader *arr93 =
        (ArrayHeader *)HelixSlot_Load(&hSlots[3], false, memory_order_acquire);
    assert(arr93 != NULL && arr93->length == 93);
    HelixRef_t *a93Slots = (HelixRef_t *)(arr93 + 1);
    for (uint32_t i = 0U; i < 93U; i++) {
        uintptr_t p = HelixSlot_Load(&a93Slots[i], false, memory_order_acquire);
        if ((i & 1U) == 1U || (i % 7U) == 3U) {
            assert(p == 0U);
        } else {
            verifyNode((const TestNode *)p, 117300ULL + i);
        }
    }

    if (includeFullStwAdditions) {
        Test117QuadObj *survQuad = (Test117QuadObj *)HelixSlot_Load(
            &hSlots[4], false, memory_order_acquire);
        assert(survQuad != NULL && survQuad->tag == 0x1175555ULL);
        for (uint32_t k = 0U; k < 4U; k++) {
            TestNode *n = (TestNode *)HelixSlot_Load(&survQuad->slots[k], false,
                                                     memory_order_acquire);
            verifyNode(n, 117500ULL + k);
        }

        Test117QuadObj *youngQuad = (Test117QuadObj *)HelixSlot_Load(
            &hSlots[5], false, memory_order_acquire);
        assert(youngQuad != NULL && youngQuad->tag == 0x1176666ULL);
        for (uint32_t k = 0U; k < 4U; k++) {
            ArrayHeader *ba = (ArrayHeader *)HelixSlot_Load(
                &youngQuad->slots[k], false, memory_order_acquire);
            assert(ba != NULL && ba->length == 256);
            const uint8_t *bytes = (const uint8_t *)(ba + 1);
            for (uint32_t b = 0U; b < 256U; b++) {
                assert(bytes[b] == (uint8_t)((b + k * 19U + 0x5AU) & 0xFFU));
            }
        }

        const size_t bigLen = (size_t)HELIX_ARRAY_SLICE_THRESHOLD + 96U;
        ArrayHeader *bigArr = (ArrayHeader *)HelixSlot_Load(
            &hSlots[6], false, memory_order_acquire);
        assert(bigArr != NULL && (size_t)bigArr->length == bigLen);
        HelixRef_t *bigSlots = (HelixRef_t *)(bigArr + 1);
        for (size_t idx = 0U; idx < bigLen; idx += 257U) {
            TestNode *n = (TestNode *)HelixSlot_Load(&bigSlots[idx], false,
                                                     memory_order_acquire);
            verifyNode(n, 1178000ULL + (uint64_t)idx);
        }
        TestNode *tailNode = (TestNode *)HelixSlot_Load(
            &bigSlots[bigLen - 1U], false, memory_order_acquire);
        verifyNode(tailNode, 1178999ULL);
    }
}

NOINLINE void
test_greentea_peek_simd_prune_and_full_stw_span_unification(void) {
    printf("[Test 117] Green Tea PeekNext lookahead, 4-stage SIMD kernels & "
           "Full-STW Young/Survivor span unification...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    test117VerifyPeekAndSimdKernels();

#ifdef USES_COMPACT_CLASS_REF
    extern char __scalanative_class_base[];
    Rtti *quadRtti = (Rtti *)(__scalanative_class_base + 8192);
    Rtti *quintRtti = (Rtti *)(__scalanative_class_base + 8704);
    Rtti *sparseRtti = (Rtti *)(__scalanative_class_base + 9216);
#else
    static Rtti sQuadRtti, sQuintRtti, sSparseRtti;
    Rtti *quadRtti = &sQuadRtti;
    Rtti *quintRtti = &sQuintRtti;
    Rtti *sparseRtti = &sSparseRtti;
#endif
    memset(quadRtti, 0, sizeof(Rtti));
    memset(quintRtti, 0, sizeof(Rtti));
    memset(sparseRtti, 0, sizeof(Rtti));

    quadRtti->size = (int32_t)sizeof(Test117QuadObj);
    quadRtti->refFieldOffsets = NULL;
    quadRtti->rt.flags = (int32_t)(0x1174U << RTTI_CLASS_KEY_SHIFT) |
                         RTTI_FLAG_HAS_INLINE_REF_MAP |
                         (int32_t)(0x0FU << RTTI_INLINE_REF_SLOT_SHIFT);

    quintRtti->size = (int32_t)sizeof(Test117QuintObj);
    quintRtti->refFieldOffsets = NULL;
    quintRtti->rt.flags = (int32_t)(0x1175U << RTTI_CLASS_KEY_SHIFT) |
                          RTTI_FLAG_HAS_INLINE_REF_MAP |
                          (int32_t)(0x1FU << RTTI_INLINE_REF_SLOT_SHIFT);

    sparseRtti->size = (int32_t)sizeof(Test117SparseObj);
    sparseRtti->refFieldOffsets = NULL;
    sparseRtti->rt.flags = (int32_t)(0x117AU << RTTI_CLASS_KEY_SHIFT) |
                           RTTI_FLAG_HAS_INLINE_REF_MAP |
                           (int32_t)(0x15U << RTTI_INLINE_REF_SLOT_SHIFT);

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test117Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test117Roots[0], &test117Roots[8]);

    test117AllocRootHolder();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Seed inline-RTTI quad/quint/sparse objects + 93-elem Object[], promote to
    // Old, drop half of arr93, and run verified Concurrent Old GC (exercising
    // PeekNext, 0x0F/0x1F/0x15 inline RTTI SIMD, 8/16-wide Object[] SIMD, and
    // concurrent HelixSimd_DeadAllocMask8 pre-TAMS dead-alloc pruning).
    test117SeedOldAndSurvivorGraph(quadRtti, quintRtti, sparseRtti);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    for (int cyc = 0; cyc < HELIX_PROMOTION_AGE + 2; cyc++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    test117DropHalfOldArrayForPrune();
    scrubStackFrame();

    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    bool prevCheckmark =
        atomic_load_explicit(&helixHeap.checkmarkEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                          memory_order_release);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    test117VerifySurvivedGraph(false);

    // Seed one Survivor cohort (`YOUNG_SURVIVOR`) and one fresh Young cohort
    // (`YOUNG` + `YOUNG` `LEAF` byte[] + >4096 `Object[]` slice) and execute
    // Full STW with Green Tea span unification across Old + Young + Survivor!
    test117SeedYoungAndSurvivorForFullSTW(quadRtti);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    if (atomic_load_explicit(&helixHeap.tenuringThreshold,
                             memory_order_relaxed) > 1U) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    test117SeedFreshYoungLeafAndLargeSlice(quadRtti);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    test117VerifySurvivedGraph(true);

    // Explicit post-Full-STW Green Tea hygiene assertions (including shrunk
    // `[committedGranules, highWaterGranules)` tail).
    assert(helixHeap.oldSpanRing == NULL ||
           HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    if (helixHeap.scannedBitmap.words != NULL) {
        size_t hwGranules =
            (size_t)helixHeap.highWaterCommitted *
            (helixHeap.regionSize >> HELIX_ALLOC_ALIGNMENT_SHIFT);
        size_t dirtyG = 0U;
        assert(!HelixBitmap_FindNextSet(&helixHeap.scannedBitmap, 0U,
                                        hwGranules, &dirtyG));
    }
    if (helixHeap.spanQueueState != NULL) {
        size_t cSpans = HelixHeap_CommittedSpans(&helixHeap);
        for (size_t s = 0U; s < cSpans; s++) {
            assert(atomic_load_explicit(&helixHeap.spanQueueState[s],
                                        memory_order_relaxed) ==
                   HELIX_SPAN_STATE_IDLE);
        }
    }
    uint32_t cRegs = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t rId = 0U; rId < cRegs; rId++) {
        assert(!HelixRegion_HasFlag(&helixHeap.regions[rId],
                                    HELIX_REGION_FLAG_LEAF_HIT));
    }

    atomic_store_explicit(&helixHeap.checkmarkEnabled, prevCheckmark,
                          memory_order_release);
    HelixVerify_SetEnabled(&helixHeap, prevVerify);
    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test117Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test117Roots[0], &test117Roots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 117] PASS (PeekNext lookahead, 0x0F/0x1F/0x15 inline RTTI "
           "& 64B Object[] SIMD, DeadAllocMask8/IntersectBitmap8STW & Full-STW "
           "Young/Survivor Green Tea spans OK)\n");
}

// =============================================================================
// Test 118: Per-Partition Old-Prefix Skip on Young VT Resumes, Final-Mark O(1)
// Zero-RTTI VT Trace Fast Path & Old-Dominated Multi-Region Preemption Policy
// =============================================================================
static _Atomic(uintptr_t) test118Roots[16];
static MockCapturedStack test118Stacks[16];

static NOINLINE void test118AllocVtOwner(_Atomic(uintptr_t) *rootSlot,
                                         MockCapturedStack *stackBuf,
                                         uint64_t payloadId) {
    memset(stackBuf, 0, sizeof(*stackBuf));
    TestNode *payload = allocNode(payloadId);
    assert(payload != NULL);
    stackBuf->words[0] = (uintptr_t)payload;
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(owner != NULL);
    owner->capturedStackBuf = (void *)stackBuf;
    scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(rootSlot, owner);
}

static NOINLINE void test118ResumeVt(_Atomic(uintptr_t) *rootSlot,
                                     MockCapturedStack *stackBuf) {
    MockSuspendedStacks *owner = (MockSuspendedStacks *)helixLoadRef(rootSlot);
    assert(owner != NULL);
    atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0U,
                          memory_order_release);
    stackBuf->words[0] = 0U;
}

void test_vt_old_prefix_skip_final_mark_fastpath_and_multirun_preempt(void) {
    printf("[Test 118] Old-prefix specialObjects skip on Young VT resumes, "
           "Final-Mark O(1) VT trace & Old-dominated multi-region "
           "preemption...\n");

    // -------------------------------------------------------------------------
    // 1. Pure policy contracts: Old-dominated multi-region stall/preemption
    // -------------------------------------------------------------------------
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(0U, 4U) == 4U);
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(16U, 4U) == 4U);
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(32U, 4U) == 8U);
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(64U, 4U) == 16U);
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(1024U, 4U) == 16U);
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(1024U, 2U) == 8U);
    assert(HelixPolicy_ComputeOldDominatedMultiRunYoungMin(1024U, 100U) == 32U);

    // 256M Medium-Buffer workload state: 951/1024 Old, 66 Free (> 24 reserve),
    // minRegionsNeeded=4, evacY=4..15 -> prefer Old & do not preempt Old!
    HelixStallOldPreferenceInput mPref = {
        .committed = 1024U,
        .maxRegions = 1024U,
        .oldR = 951U,
        .evacYoungR = 4U,
        .freeR = 66U,
        .baseReserveR = 24U,
        .activeStripes = 4U,
        .minRegionsNeeded = 4U,
        .forceOld = 0U,
        .triedFreshOldThisStall = 0U,
        .repeatedZeroReclaimOld = 0U,
        .pad = 0U,
    };
    assert(HelixPolicy_ShouldPreferOldForMultiRunStall(&mPref));
    mPref.evacYoungR = 15U;
    assert(HelixPolicy_ShouldPreferOldForMultiRunStall(&mPref));
    mPref.evacYoungR = 16U;
    assert(!HelixPolicy_ShouldPreferOldForMultiRunStall(&mPref));
    mPref.evacYoungR = 4U;
    mPref.minRegionsNeeded = 1U;
    assert(!HelixPolicy_ShouldPreferOldForMultiRunStall(&mPref));
    mPref.minRegionsNeeded = 4U;
    mPref.oldR = 400U; // Not Old-dominated
    assert(!HelixPolicy_ShouldPreferOldForMultiRunStall(&mPref));

    HelixOldPreemptYoungInput pyIn = {
        .committed = 1024U,
        .oldR = 951U,
        .evacY = 4U,
        .freeR = 64U,
        .reserveR = 64U,
        .minRegionsNeeded = 4U,
        .skipsNow = 0U,
        .fixedCapOldGroup = 1U,
        .pad = {0U, 0U, 0U},
    };
    assert(!HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));
    pyIn.fixedCapOldGroup = 0U;
    assert(!HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));
    pyIn.evacY = 15U;
    assert(!HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));
    pyIn.evacY = 16U;
    assert(HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));
    // 1-region TLAB stall or critical-floor stall (`freeR <= reserveR >> 1`)
    // still preempts promptly.
    pyIn.evacY = 4U;
    pyIn.minRegionsNeeded = 1U;
    assert(HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));
    pyIn.minRegionsNeeded = 4U;
    pyIn.freeR = 32U; // at critical floor (`reserveR >> 1`)
    assert(HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));
    pyIn.freeR = 64U;
    pyIn.oldR = 300U; // Young-heavy heap
    assert(HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn));

    HelixOldPhase4YoungInput p4In = {
        .committed = 1024U,
        .oldR = 951U,
        .evacY = 4U,
        .freeNow = 64U,
        .availFreeNow = 8U,
        .growableNow = 0U,
        .reserveR = 64U,
        .skipsNow = 0U,
        .mutatorStalledAtFloor = 1U,
        .pad = {0U, 0U, 0U},
    };
    assert(!HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(&p4In));
    p4In.evacY = 15U;
    assert(!HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(&p4In));
    p4In.evacY = 16U;
    assert(HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(&p4In));
    p4In.evacY = 1U;
    p4In.freeNow = 32U;
    p4In.availFreeNow = 2U;
    p4In.mutatorStalledAtFloor = 1U;
    assert(HelixPolicy_ShouldRunPreemptedYoungInOldPhase4(&p4In));

    // -------------------------------------------------------------------------
    // 2. Live-heap: dormant Old-prefix VTs skipped across Young-suffix resumes
    //    + Old-prefix prune when dormant Old VT resumes + Final-Mark O(1) VT
    //    fast path (`oldMarkScannedHandle` zero-RTTI skip & mark_cycle stamp).
    // -------------------------------------------------------------------------
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_relaxed);
    HelixVerify_SetEnabled(&helixHeap, true);

    for (int i = 0; i < 16; i++) {
        atomic_store_explicit(&test118Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test118Roots[0], &test118Roots[16]);

    // Allocate 6 payloads first, then retire the active Young region so the 6
    // dormant VT owners live in an unpinned Young region and promote cleanly
    // into OLD (`specialOldPrefix >= 6`) across Young GCs.
    for (int i = 0; i < 6; i++) {
        memset(&test118Stacks[i], 0, sizeof(test118Stacks[i]));
        TestNode *payload = allocNode(11800ULL + (uint64_t)i);
        assert(payload != NULL);
        test118Stacks[i].words[0] = (uintptr_t)payload;
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    for (int i = 0; i < 6; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)scalanative_GC_alloc_small(
                suspendedStacksRtti, sizeof(MockSuspendedStacks));
        assert(owner != NULL);
        owner->capturedStackBuf = (void *)&test118Stacks[i];
        scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                   mockVThreadStackTracer);
        helixStoreRef(&test118Roots[i], owner);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    for (int y = 0; y < 4; y++) {
        (void)allocNode(11850ULL + (uint64_t)y);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    // Run one Old GC so Final-Mark exercises the O(1) zero-RTTI cached-handle
    // VT fast path (`oldMarkScannedHandle`) and verifies `markedIn` stamping!
    assert(HelixCollector_CollectOld(&helixHeap, true));
    uint64_t expectedCycle = scalanative_GC_mark_cycle();
    assert(atomic_load_explicit(&helixHeap.lastOldFinalMarkVtSkipped,
                                memory_order_acquire) >= 6ULL);
    for (int i = 0; i < 6; i++) {
        assert(atomic_load(&test118Stacks[i].markedIn) == expectedCycle);
        verifyNode((TestNode *)test118Stacks[i].words[0],
                   11800ULL + (uint64_t)i);
    }

    helix_mutex_lock(&helixHeap.specialObjectsLock);
    size_t oldPrefBefore = helixHeap.specialOldPrefix;
    helix_mutex_unlock(&helixHeap.specialObjectsLock);
    assert(oldPrefBefore >= 6U);

    // Allocate 4 fresh Young VT owners (appended after `specialOldPrefix`) plus
    // a separate unpinned dummy Young region, run one Young GC so those 4
    // owners flush into `specialObjects[specialOldPrefix..count)` while still
    // suspended, THEN resume ONLY those Young VTs (`curHandle == NULL`).
    for (int i = 6; i < 10; i++) {
        test118AllocVtOwner(&test118Roots[i], &test118Stacks[i],
                            11800ULL + (uint64_t)i);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(11880ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    helix_mutex_lock(&helixHeap.specialObjectsLock);
    oldPrefBefore = helixHeap.specialOldPrefix;
    assert(helixHeap.specialObjectCount >= oldPrefBefore + 4U);
    helix_mutex_unlock(&helixHeap.specialObjectsLock);

    for (int i = 6; i < 10; i++) {
        test118ResumeVt(&test118Roots[i], &test118Stacks[i]);
    }
    (void)allocNode(11881ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

    // Young GC must observe Young-suffix resumes (`stwResumedSpecials >= 4`)
    // while keeping `stwResumedOldPrefixSpecials == 0` and preserving the
    // entire `specialOldPrefix` untouched via `skipOldPrefix`!
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.stwResumedSpecials,
                                memory_order_acquire) >= 4U);
    assert(atomic_load_explicit(&helixHeap.stwResumedOldPrefixSpecials,
                                memory_order_acquire) == 0U);
    helix_mutex_lock(&helixHeap.specialObjectsLock);
    assert(helixHeap.specialOldPrefix == oldPrefBefore);
    helix_mutex_unlock(&helixHeap.specialObjectsLock);
    for (int i = 0; i < 6; i++) {
        verifyNode((TestNode *)test118Stacks[i].words[0],
                   11800ULL + (uint64_t)i);
    }

    // Now resume 1 dormant Old-prefix VT (`test118Roots[0]`) and allocate a
    // dummy Young object so Young GC runs: `stwResumedOldPrefixSpecials` must
    // fire (>= 1) and Finish-Young STW must prune that resumed Old VT cleanly.
    test118ResumeVt(&test118Roots[0], &test118Stacks[0]);
    (void)allocNode(11899ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.stwResumedOldPrefixSpecials,
                                memory_order_acquire) >= 1U);
    helix_mutex_lock(&helixHeap.specialObjectsLock);
    assert(helixHeap.specialOldPrefix < oldPrefBefore);
    helix_mutex_unlock(&helixHeap.specialObjectsLock);
    for (int i = 1; i < 6; i++) {
        verifyNode((TestNode *)test118Stacks[i].words[0],
                   11800ULL + (uint64_t)i);
    }

    // Re-run Old GC with 5 dormant Old VTs + 1 newly suspended VT (miss path)
    // to verify both zero-RTTI hit path and RTTI miss path in Final-Mark STW.
    test118AllocVtOwner(&test118Roots[10], &test118Stacks[10], 11810ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    uint64_t expectedCycle2 = scalanative_GC_mark_cycle();
    assert(atomic_load(&test118Stacks[10].markedIn) == expectedCycle2);
    verifyNode((TestNode *)test118Stacks[10].words[0], 11810ULL);
    for (int i = 1; i < 6; i++) {
        assert(atomic_load(&test118Stacks[i].markedIn) == expectedCycle2);
        verifyNode((TestNode *)test118Stacks[i].words[0],
                   11800ULL + (uint64_t)i);
    }

    HelixVerify_SetEnabled(&helixHeap, prevVerify);
    for (int i = 0; i < 16; i++) {
        atomic_store_explicit(&test118Roots[i], 0U, memory_order_release);
        test118Stacks[i].words[0] = 0U;
    }
    scalanative_GC_remove_roots(&test118Roots[0], &test118Roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 118] PASS (Old-prefix skip under Young VT resumes, "
           "Final-Mark O(1) zero-RTTI VT fast path & Old-dominated "
           "multi-region preemption policy OK)\n");
}

// ============================================================================
// Test 119: Formally Verified Green Tea Fast Path — oldRegionBitmap +
//           liveBitmap Duplicate-Edge Short-Circuit, Pinned In-Place Promotion
//           & Late-Pin Scrub Publication, Sparse Cross-Word Span Lookahead,
//           and 64-bit / 0x0F visitObjectPreciseSlotsRange SIMD
// ============================================================================

static _Atomic(uintptr_t) test119Roots[8];

typedef struct Test119VisitMaskCtx {
    uintptr_t baseAddr;
    uint64_t highMask;
    uint64_t lowMask;
    uint32_t count;
} Test119VisitMaskCtx;

static void test119RecordSlotVisitor(HelixHeap *heap, void *slot, bool isWide,
                                     Object *owner, void *rawCtx) {
    (void)owner;
    Test119VisitMaskCtx *vctx = (Test119VisitMaskCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_acquire);
    if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
        return;
    }
    size_t idx = ((uintptr_t)slot - vctx->baseAddr) / sizeof(HelixRef_t);
    assert(idx < 128U);
    if (idx < 64U) {
        vctx->lowMask |= (1ULL << idx);
    } else {
        vctx->highMask |= (1ULL << (idx - 64U));
    }
    vctx->count++;
}

static NOINLINE void
test119VerifyRangeSimdAndInlineBoundaries(Rtti *quintRtti) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test119Roots[0], memory_order_acquire);
    assert(holder != NULL);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    // 1. 75-element Object[] testing 8-lane wide / 16-lane compressed SIMD
    // +
    //    unaligned sub-range [startIdx=3, endIdx=59) + UINTPTR_MAX full
    //    range.
    ArrayHeader *arr75 = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 75, sizeof(HelixRef_t));
    assert(arr75 != NULL);
    HelixSlot_Store(&hSlots[4], false, (uintptr_t)arr75, memory_order_release);
    HelixRef_t *elems = (HelixRef_t *)(arr75 + 1);
    uint64_t expFullLow = 0ULL;
    uint64_t expFullHigh = 0ULL;
    uint64_t expSubLow = 0ULL;
    uint64_t expSubHigh = 0ULL;
    for (uint32_t i = 0U; i < 75U; i++) {
        bool liveSlot = ((i % 5U) != 1U) && ((i % 11U) != 0U);
        if (liveSlot) {
            TestNode *n = allocNode(119500ULL + i);
            assert(n != NULL);
            HelixSlot_Store(&elems[i], false, (uintptr_t)n,
                            memory_order_release);
            if (i < 64U) {
                expFullLow |= (1ULL << i);
                if (i >= 3U && i < 59U) {
                    expSubLow |= (1ULL << i);
                }
            } else {
                expFullHigh |= (1ULL << (i - 64U));
            }
        } else {
            HelixSlot_Store(&elems[i], false, 0U, memory_order_release);
        }
    }

    Test119VisitMaskCtx fullCtx = {(uintptr_t)elems, 0ULL, 0ULL, 0U};
    visitObjectPreciseSlotsRange(&helixHeap, (Object *)arr75, 0U, UINTPTR_MAX,
                                 true, HELIX_VISIT_STRONG,
                                 test119RecordSlotVisitor, &fullCtx);
    assert(fullCtx.lowMask == expFullLow);
    assert(fullCtx.highMask == expFullHigh);

    Test119VisitMaskCtx subCtx = {(uintptr_t)elems, 0ULL, 0ULL, 0U};
    uintptr_t subLo = (uintptr_t)elems + 3U * sizeof(HelixRef_t);
    uintptr_t subHi = (uintptr_t)elems + 59U * sizeof(HelixRef_t);
    visitObjectPreciseSlotsRange(&helixHeap, (Object *)arr75, subLo, subHi,
                                 true, HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                 test119RecordSlotVisitor, &subCtx);
    assert(subCtx.lowMask == expSubLow);
    assert(subCtx.highMask == expSubHigh);

    // 2. 5-slot inline-RTTI (`mask = 0x1F`) across full `[0, UINTPTR_MAX)`,
    //    `[base, base + 4*ref)` (0x0F SIMD fast path with slot 4 excluded
    //    by rangeEnd), and `[base + ref, base + 5*ref)` (scalar fallback
    //    with slot 0 excluded by rangeStart).
    size_t quintSz =
        Helix_AlignUp(sizeof(Test117QuintObj), HELIX_ALLOC_ALIGNMENT);
    Test117QuintObj *quint =
        (Test117QuintObj *)HelixHeap_AllocSmall(&helixHeap, quintRtti, quintSz);
    assert(quint != NULL);
    HelixSlot_Store(&hSlots[5], false, (uintptr_t)quint, memory_order_release);
    quint->tag = 0x119001FULL;
    for (uint32_t k = 0U; k < 5U; k++) {
        if (k == 2U) {
            HelixSlot_Store(&quint->slots[k], false, 0U, memory_order_release);
        } else {
            TestNode *n = allocNode(119700ULL + k);
            assert(n != NULL);
            HelixSlot_Store(&quint->slots[k], false, (uintptr_t)n,
                            memory_order_release);
        }
    }
    uintptr_t qBase = (uintptr_t)quint + sizeof(ObjectHeader);
    Test119VisitMaskCtx qFull = {qBase, 0ULL, 0ULL, 0U};
    visitObjectPreciseSlotsRange(&helixHeap, (Object *)quint, 0U, UINTPTR_MAX,
                                 true, HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                 test119RecordSlotVisitor, &qFull);
    // Slots {0, 1, 3, 4} non-null -> 0b11011 = 0x1BU
    assert(qFull.lowMask == 0x1BULL && qFull.count == 4U);

    Test119VisitMaskCtx qLow4 = {qBase, 0ULL, 0ULL, 0U};
    visitObjectPreciseSlotsRange(&helixHeap, (Object *)quint, qBase,
                                 qBase + 4U * sizeof(HelixRef_t), true,
                                 HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                 test119RecordSlotVisitor, &qLow4);
    // Slot 4 excluded by rangeEnd -> {0, 1, 3} = 0b01011 = 0x0BU
    assert(qLow4.lowMask == 0x0BULL && qLow4.count == 3U);

    Test119VisitMaskCtx qTail4 = {qBase, 0ULL, 0ULL, 0U};
    visitObjectPreciseSlotsRange(
        &helixHeap, (Object *)quint, qBase + sizeof(HelixRef_t),
        qBase + 5U * sizeof(HelixRef_t), true, HELIX_VISIT_ALL_REFS_FOR_UPDATE,
        test119RecordSlotVisitor, &qTail4);
    // Slot 0 excluded by rangeStart -> {1, 3, 4} = 0b11010 = 0x1AU
    assert(qTail4.lowMask == 0x1AULL && qTail4.count == 3U);
}

static const uintptr_t kTest119ObfMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

static NOINLINE uint32_t test119SeedGraphAndPinOne(uintptr_t *outPinnedObf) {
    // 1. Pinned Young object in its own isolated region that will tenure
    //    in-place to HELIX_REGION_OLD, verifying `oldRegionBitmap`
    //    transitions `0 -> 1` before `r->state` and `1 -> 0` upon region
    //    reclamation.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *pinnedNode = allocNode(1190001ULL);
    assert(pinnedNode != NULL);
    scalanative_GC_helix_pin(pinnedNode);
    uint32_t pinR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedNode);
    assert(((atomic_load_explicit(&helixHeap.oldRegionBitmap[pinR >> 6],
                                  memory_order_acquire) >>
             (pinR & 63U)) &
            1ULL) == 0ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, sizeof(HelixRef_t));
    assert(holder != NULL);
    atomic_store_explicit(&test119Roots[0], (uintptr_t)holder,
                          memory_order_release);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);
    HelixSlot_Store(&hSlots[0], false, (uintptr_t)pinnedNode,
                    memory_order_release);
    // Isolate `holder` (conservatively scanned via `test119Roots[0]`) from
    // the movable DAG + sparse-span regions so Young GC genuinely evacuates
    // them.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // 2. High-fan-in duplicate-edge hub DAG (16 shared target nodes
    // referenced
    //    across 24 hub arrays = 384 duplicate edges) exercising P1-A
    //    `oldRegionBitmap` + `liveBitmap` pre-TAMS short-circuit + CRDT
    //    cache.
    ArrayHeader *targets = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 16, sizeof(HelixRef_t));
    assert(targets != NULL);
    HelixRef_t *tSlots = (HelixRef_t *)(targets + 1);
    for (uint32_t t = 0U; t < 16U; t++) {
        TestNode *tn = allocNode(119100ULL + t);
        assert(tn != NULL);
        HelixSlot_Store(&tSlots[t], false, (uintptr_t)tn, memory_order_release);
    }
    ArrayHeader *hubs = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 24, sizeof(HelixRef_t));
    assert(hubs != NULL);
    HelixRef_t *hubSlots = (HelixRef_t *)(hubs + 1);
    for (uint32_t h = 0U; h < 24U; h++) {
        ArrayHeader *fan = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 16, sizeof(HelixRef_t));
        assert(fan != NULL);
        HelixRef_t *fSlots = (HelixRef_t *)(fan + 1);
        for (uint32_t t = 0U; t < 16U; t++) {
            uintptr_t tv = HelixSlot_Load(&tSlots[(h + t) & 15U], false,
                                          memory_order_acquire);
            HelixSlot_Store(&fSlots[t], false, tv, memory_order_release);
        }
        HelixSlot_Store(&hubSlots[h], false, (uintptr_t)fan,
                        memory_order_release);
    }
    HelixSlot_Store(&hSlots[1], false, (uintptr_t)targets,
                    memory_order_release);
    HelixSlot_Store(&hSlots[2], false, (uintptr_t)hubs, memory_order_release);

    // 3. Sparse cross-word Green-Tea span chain: 12 live nodes separated by
    //    ~544B unreferenced byte[] spacers so live objects land in distinct
    //    512B bitmap words (< 32 live objects per 8 KiB span -> P1-C flat
    //    2-ahead L1 lookahead).
    ArrayHeader *sparseChain = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 12, sizeof(HelixRef_t));
    assert(sparseChain != NULL);
    HelixRef_t *scSlots = (HelixRef_t *)(sparseChain + 1);
    for (uint32_t s = 0U; s < 12U; s++) {
        TestNode *sn = allocNode(119200ULL + s);
        assert(sn != NULL);
        HelixSlot_Store(&scSlots[s], false, (uintptr_t)sn,
                        memory_order_release);
        ArrayHeader *pad = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 520, sizeof(int8_t));
        assert(pad != NULL);
    }
    HelixSlot_Store(&hSlots[3], false, (uintptr_t)sparseChain,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)hSlots,
                                8U * sizeof(HelixRef_t));
    *outPinnedObf = (uintptr_t)pinnedNode ^ kTest119ObfMask;
    return pinR;
}

static NOINLINE void test119AttachFreshYoungEdge(void) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test119Roots[0], memory_order_acquire);
    assert(holder != NULL);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);
    TestNode *freshY = allocNode(119999ULL);
    assert(freshY != NULL);
    HelixSlot_Store(&hSlots[6], false, (uintptr_t)freshY, memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&hSlots[6],
                                sizeof(HelixRef_t));
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test119VerifyGraph(uintptr_t expectedPinnedObf,
                                        bool checkPinnedOldBitmap,
                                        bool checkFreshYoung) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &test119Roots[0], memory_order_acquire);
    assert(holder != NULL);
    HelixRef_t *hSlots = (HelixRef_t *)(holder + 1);

    TestNode *pinnedNode =
        (TestNode *)HelixSlot_Load(&hSlots[0], false, memory_order_acquire);
    verifyNode(pinnedNode, 1190001ULL);
    assert(((uintptr_t)pinnedNode ^ kTest119ObfMask) == expectedPinnedObf);

    if (checkPinnedOldBitmap) {
        uint32_t pinR =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedNode);
        HelixRegionState pinSt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[pinR].state, memory_order_acquire);
        assert(pinSt == HELIX_REGION_OLD);
        assert(((atomic_load_explicit(&helixHeap.oldRegionBitmap[pinR >> 6],
                                      memory_order_acquire) >>
                 (pinR & 63U)) &
                1ULL) == 1ULL);
        assert(((atomic_load_explicit(&helixHeap.youngRegionBitmap[pinR >> 6],
                                      memory_order_acquire) >>
                 (pinR & 63U)) &
                1ULL) == 0ULL);
    }

    ArrayHeader *hubs =
        (ArrayHeader *)HelixSlot_Load(&hSlots[2], false, memory_order_acquire);
    assert(hubs != NULL && hubs->length == 24);
    HelixRef_t *hubSlots = (HelixRef_t *)(hubs + 1);
    for (uint32_t h = 0U; h < 24U; h++) {
        ArrayHeader *fan = (ArrayHeader *)HelixSlot_Load(&hubSlots[h], false,
                                                         memory_order_acquire);
        assert(fan != NULL && fan->length == 16);
        HelixRef_t *fSlots = (HelixRef_t *)(fan + 1);
        for (uint32_t t = 0U; t < 16U; t++) {
            TestNode *tn = (TestNode *)HelixSlot_Load(&fSlots[t], false,
                                                      memory_order_acquire);
            verifyNode(tn, 119100ULL + ((h + t) & 15U));
        }
    }

    ArrayHeader *sparseChain =
        (ArrayHeader *)HelixSlot_Load(&hSlots[3], false, memory_order_acquire);
    assert(sparseChain != NULL && sparseChain->length == 12);
    HelixRef_t *scSlots = (HelixRef_t *)(sparseChain + 1);
    for (uint32_t s = 0U; s < 12U; s++) {
        TestNode *sn = (TestNode *)HelixSlot_Load(&scSlots[s], false,
                                                  memory_order_acquire);
        verifyNode(sn, 119200ULL + s);
    }

    if (checkFreshYoung) {
        TestNode *freshY =
            (TestNode *)HelixSlot_Load(&hSlots[6], false, memory_order_acquire);
        verifyNode(freshY, 119999ULL);
    }
}

NOINLINE void
test_old_region_bitmap_fastpath_sparse_lookahead_and_range_simd(void) {
    printf("[Test 119] Cache-isolated oldRegionBitmap liveBitmap fast path, "
           "cross-word sparse lookahead & 64-bit range SIMD...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    quiesceBgGcEnd();

#ifdef USES_COMPACT_CLASS_REF
    extern char __scalanative_class_base[];
    Rtti *quintRtti = (Rtti *)(__scalanative_class_base + 12288);
#else
    static Rtti sQuint119Rtti;
    Rtti *quintRtti = &sQuint119Rtti;
#endif
    memset(quintRtti, 0, sizeof(Rtti));
    quintRtti->size = (int32_t)sizeof(Test117QuintObj);
    quintRtti->refFieldOffsets = NULL;
    quintRtti->rt.flags = (int32_t)(0x1195U << RTTI_CLASS_KEY_SHIFT) |
                          RTTI_FLAG_HAS_INLINE_REF_MAP |
                          (int32_t)(0x1FU << RTTI_INLINE_REF_SLOT_SHIFT);

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test119Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test119Roots[0], &test119Roots[8]);

    uintptr_t pinnedObf = 0U;
    uint32_t pinR = test119SeedGraphAndPinOne(&pinnedObf);
    test119VerifyRangeSimdAndInlineBoundaries(quintRtti);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

    bool prevVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    bool prevCheckmark =
        atomic_load_explicit(&helixHeap.checkmarkEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                          memory_order_release);

    // Promote unpinned hubs/sparseChain via Young evac and tenure
    // pinnedNode in-place to HELIX_REGION_OLD (testing HelixYoungGC.c
    // bitmap-before-state publication and HelixVerify oldRegionBitmap
    // parity across every cycle).
    for (int cyc = 0; cyc < HELIX_PROMOTION_AGE + 6; cyc++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Seed fresh Young cross-gen edge from an Old hub into Young before Old
    // GC so Old Phase 1 Mark simultaneously exercises `oldRegionBitmap`
    // duplicate short-circuiting, non-Old Young fallback, and sparse
    // cross-word spans.
    test119AttachFreshYoungEdge();
    scrubStackFrame();

    assert(HelixCollector_CollectOld(&helixHeap, true));
    test119VerifyGraph(pinnedObf, true, true);
    scrubStackFrame();

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    test119VerifyGraph(pinnedObf, true, true);
    scrubStackFrame();

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test119Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test119Roots[0], &test119Roots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert((HelixRegionState)atomic_load_explicit(
               &helixHeap.regions[pinR].state, memory_order_acquire) ==
           HELIX_REGION_FREE);
    assert(((atomic_load_explicit(&helixHeap.oldRegionBitmap[pinR >> 6],
                                  memory_order_acquire) >>
             (pinR & 63U)) &
            1ULL) == 0ULL);

    atomic_store_explicit(&helixHeap.checkmarkEnabled, prevCheckmark,
                          memory_order_release);
    HelixVerify_SetEnabled(&helixHeap, prevVerify);

    printf("  [Test 119] PASS (oldRegionBitmap 1:1 parity, duplicate-edge "
           "liveBitmap short-circuit, sparse cross-word 2-ahead lookahead & "
           "64-bit/inline-RTTI range SIMD OK)\n");
}

// =============================================================================
// Test 120: SoftReference, PhantomReference / Cleaner Lifecycle & 32-Bit
//           scalanative_GC_get_free_heapsize Wraparound Clamp
// =============================================================================
static _Atomic(uintptr_t) test120Roots[8];
static atomic_uint_fast32_t test120CleanerFired[3];
static atomic_bool test120CleanerDoneMask[3];

static NOINLINE void test120SetupSoftRefs(void) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Place softOnlyTarget in its own dedicated region so no co-resident
    // root object can conservatively pin its region.
    TestNode *softOnlyTarget = allocNode(118001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    TestNode *softPayload0 = allocNode(118011ULL);
    TestQueuedRef *sr0 = (TestQueuedRef *)scalanative_GC_alloc(
        softRefRtti, sizeof(TestQueuedRef));
    assert(sr0 != NULL);
    helixStoreRef(&sr0->referent, softOnlyTarget);
    helixStoreRef(&sr0->nextReference, NULL);
    helixStoreRef(&sr0->payloadNode, softPayload0);
    sr0->cleanId = 0ULL;

    TestNode *strongSoftTarget = allocNode(118002ULL);
    TestNode *softPayload1 = allocNode(118012ULL);
    TestQueuedRef *sr1 = (TestQueuedRef *)scalanative_GC_alloc(
        softRefRtti, sizeof(TestQueuedRef));
    assert(sr1 != NULL);
    helixStoreRef(&sr1->referent, strongSoftTarget);
    helixStoreRef(&sr1->nextReference, sr0);
    helixStoreRef(&sr1->payloadNode, softPayload1);
    sr1->cleanId = 1ULL;

    helixStoreRef(&test120Roots[0], sr0);
    helixStoreRef(&test120Roots[1], sr1);
    helixStoreRef(&test120Roots[2], strongSoftTarget);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test120VerifySoftSurvivedPreClear(void) {
    TestQueuedRef *sr0 = (TestQueuedRef *)helixLoadRef(&test120Roots[0]);
    TestQueuedRef *sr1 = (TestQueuedRef *)helixLoadRef(&test120Roots[1]);
    assert(sr0 != NULL && sr1 != NULL);
    TestNode *t0 =
        (TestNode *)scalanative_GC_helix_weak_ref_get(&sr0->referent);
    assert(t0 != NULL);
    verifyNode(t0, 118001ULL);
    assert(scalanative_GC_helix_weak_ref_refers_to(&sr0->referent, t0));
    assert(!scalanative_GC_helix_weak_ref_refers_to(&sr0->referent, NULL));
    verifyNode((TestNode *)helixLoadRef(&sr0->payloadNode), 118011ULL);
}

static NOINLINE void test120SetupPhantomCleanerRefs(void) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *cleanAction0 = allocNode(118200ULL);
    TestQueuedRef *pr0 = (TestQueuedRef *)scalanative_GC_alloc(
        phantomRefRtti, sizeof(TestQueuedRef));
    assert(pr0 != NULL);
    helixStoreRef(&pr0->nextReference, NULL);
    helixStoreRef(&pr0->payloadNode, cleanAction0);
    pr0->cleanId = 0ULL;

    TestNode *cleanAction1 = allocNode(118201ULL);
    TestQueuedRef *pr1 = (TestQueuedRef *)scalanative_GC_alloc(
        phantomRefRtti, sizeof(TestQueuedRef));
    assert(pr1 != NULL);
    helixStoreRef(&pr1->nextReference, pr0);
    helixStoreRef(&pr1->payloadNode, cleanAction1);
    pr1->cleanId = 1ULL;

    TestNode *strongPhantomTarget = allocNode(118102ULL);
    TestNode *cleanAction2 = allocNode(118202ULL);
    TestQueuedRef *pr2 = (TestQueuedRef *)scalanative_GC_alloc(
        phantomRefRtti, sizeof(TestQueuedRef));
    assert(pr2 != NULL);
    helixStoreRef(&pr2->referent, strongPhantomTarget);
    helixStoreRef(&pr2->nextReference, pr1);
    helixStoreRef(&pr2->payloadNode, cleanAction2);
    pr2->cleanId = 2ULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Place youngDyingTarget and oldDyingTarget in dedicated unpinned Young
    // regions (plus ephemeral Young regions) so background Young GC always
    // forms a non-empty Young CSet without conservative co-resident pins.
    TestNode *youngDyingTarget = allocNode(118100ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    helixRawStoreField(&pr0->referent, youngDyingTarget);
    assert(scalanative_GC_helix_weak_ref_refers_to(&pr0->referent,
                                                   youngDyingTarget));
    assert(!scalanative_GC_helix_weak_ref_refers_to(&pr0->referent, NULL));

    TestNode *oldDyingTarget = allocNode(118101ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    helixStoreRef(&pr1->referent, oldDyingTarget);

    for (int i = 0; i < 3; i++) {
        (void)allocNode((uint64_t)(118300 + i));
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }

    helixStoreRef(&test120Roots[3], pr2);
    helixStoreRef(&test120Roots[4], oldDyingTarget);
    helixStoreRef(&test120Roots[5], strongPhantomTarget);
}

static NOINLINE void test120ScanPhantomCleanerRegistry(void) {
    TestQueuedRef *cur = (TestQueuedRef *)helixLoadRef(&test120Roots[3]);
    while (cur != NULL) {
        uint64_t cid = cur->cleanId;
        assert(cid < 3ULL);
        TestNode *actionNode = (TestNode *)helixLoadRef(&cur->payloadNode);
        verifyNode(actionNode, 118200ULL + cid);
        if (scalanative_GC_helix_weak_ref_refers_to(&cur->referent, NULL)) {
            bool expected = false;
            if (atomic_compare_exchange_strong_explicit(
                    &test120CleanerDoneMask[cid], &expected, true,
                    memory_order_acq_rel, memory_order_relaxed)) {
                atomic_fetch_add_explicit(&test120CleanerFired[cid], 1U,
                                          memory_order_acq_rel);
            }
        }
        cur = (TestQueuedRef *)helixLoadRef(&cur->nextReference);
    }
}

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
typedef struct Test120CleanerDaemonCtx {
    uint64_t startEpoch;
    atomic_bool parked;
    atomic_bool stop;
} Test120CleanerDaemonCtx;

static void *test120CleanerDaemonEntry(void *arg) {
    Test120CleanerDaemonCtx *ctx = (Test120CleanerDaemonCtx *)arg;
    word_t *stackMarker = NULL;
    assert(HelixMutatorThread_Init(&stackMarker));
    uint64_t epoch = ctx->startEpoch;
    for (;;) {
        test120ScanPhantomCleanerRegistry();
        scrubStackFrame();
        if (atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
            break;
        }
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        atomic_store_explicit(&ctx->parked, true, memory_order_release);
        uint64_t nextEpoch = scalanative_GC_wait_weak_refs_collected(epoch);
        HelixMutatorThread_Admit(currentMutatorThread);
        if (nextEpoch != 0ULL) {
            epoch = nextEpoch;
        }
        if (atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
            test120ScanPhantomCleanerRegistry();
            break;
        }
    }
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

NOINLINE void
test_soft_phantom_cleaner_references_and_free_heapsize_clamp(void) {
    printf("[Test 120] SoftReference survival/OOM-clear, PhantomReference/"
           "Cleaner wakeup & 32-bit get_free_heapsize clamp...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Verify `scalanative_GC_get_free_heapsize()` clamps
    // `freeRegionCount *
    //    regionSize` in 64-bit arithmetic BEFORE casting to `size_t`.
    {
        size_t realTotal = scalanative_GC_get_total_heapsize();
        size_t realFree = scalanative_GC_get_free_heapsize();
        assert(realTotal > 0U && realFree <= realTotal);
        assert(helixHeap.regionSize > 0U &&
               ((1ULL << 32) % (uint64_t)helixHeap.regionSize) == 0ULL);
        uint64_t savedFreeRegions = atomic_load_explicit(
            &helixHeap.freeRegionCount, memory_order_relaxed);
        uint64_t wrapRegions = (1ULL << 32) / (uint64_t)helixHeap.regionSize;
        atomic_store_explicit(&helixHeap.freeRegionCount, wrapRegions,
                              memory_order_relaxed);
        size_t clampedFree = scalanative_GC_get_free_heapsize();
        atomic_store_explicit(&helixHeap.freeRegionCount, savedFreeRegions,
                              memory_order_relaxed);
        assert(clampedFree == realTotal);
    }
    quiesceBgGcEnd();

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test120Roots[i], 0U, memory_order_relaxed);
    }
    for (int i = 0; i < 3; i++) {
        atomic_store_explicit(&test120CleanerFired[i], 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&test120CleanerDoneMask[i], false,
                              memory_order_relaxed);
    }
    scalanative_GC_add_roots(&test120Roots[0], &test120Roots[8]);

    // 2. SoftReference (`RTTI_REFERENCE_KIND_SOFT`) contract:
    test120SetupSoftRefs();
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

    uint32_t maxAge = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                           memory_order_relaxed);
    for (uint32_t c = 0U; c <= maxAge; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true,
                                  /*clearSoftRefs=*/false);

    test120VerifySoftSurvivedPreClear();
    scrubStackFrame();

    uint64_t epochBeforeSoftClear =
        atomic_load_explicit(&helixHeap.weakRefWakeEpoch, memory_order_acquire);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);
    HelixCollector_CollectFullSTW(&helixHeap, true, /*clearSoftRefs=*/true);

    {
        TestQueuedRef *sr0 = (TestQueuedRef *)helixLoadRef(&test120Roots[0]);
        TestQueuedRef *sr1 = (TestQueuedRef *)helixLoadRef(&test120Roots[1]);
        TestNode *strong1 = (TestNode *)helixLoadRef(&test120Roots[2]);
        assert(sr0 != NULL && sr1 != NULL && strong1 != NULL);
        verifyNode(strong1, 118002ULL);
        assert(helixRawLoadField(&sr0->referent) == NULL);
        assert(scalanative_GC_helix_weak_ref_get(&sr0->referent) == NULL);
        assert(scalanative_GC_helix_weak_ref_refers_to(&sr0->referent, NULL));
        verifyNode((TestNode *)helixLoadRef(&sr0->payloadNode), 118011ULL);
        assert(scalanative_GC_helix_weak_ref_get(&sr1->referent) == strong1);
        assert(
            scalanative_GC_helix_weak_ref_refers_to(&sr1->referent, strong1));
        verifyNode((TestNode *)helixLoadRef(&sr1->payloadNode), 118012ULL);
        assert(atomic_load_explicit(&helixHeap.weakRefWakeEpoch,
                                    memory_order_acquire) >
                   epochBeforeSoftClear ||
               atomic_load_explicit(&helixHeap.weakRefsCollectedPending,
                                    memory_order_acquire));
    }

    // 3. PhantomReference (`RTTI_REFERENCE_KIND_PHANTOM`) + Cleaner daemon
    //    registry across background Young GC and Concurrent Old GC:
    test120SetupPhantomCleanerRefs();
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    scrubStackFrame();

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    quiesceBgGcBegin();
    Test120CleanerDaemonCtx cleanerCtx = {
        .startEpoch = atomic_load_explicit(&helixHeap.weakRefWakeEpoch,
                                           memory_order_acquire),
        .parked = false,
        .stop = false,
    };
    pthread_t cleanerThread;
    assert(pthread_create(&cleanerThread, NULL, test120CleanerDaemonEntry,
                          &cleanerCtx) == 0);
    uint64_t waitNs = Time_current_nanos();
    while (!atomic_load_explicit(&cleanerCtx.parked, memory_order_acquire) ||
           atomic_load_explicit(&helixHeap.weakRefWaiters,
                                memory_order_acquire) == 0U) {
        assert(Time_current_nanos() - waitNs < 5000000000ULL);
        Helix_MicroYield();
    }
    quiesceBgGcEnd();

    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    bool ranYoung =
        HelixCollector_CollectYoung(&helixHeap, /*callerIsMutator=*/false);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(ranYoung);

    waitNs = Time_current_nanos();
    while (atomic_load_explicit(&test120CleanerFired[0],
                                memory_order_acquire) == 0U) {
        assert(Time_current_nanos() - waitNs < 5000000000ULL);
        Helix_MicroYield();
    }
    assert(atomic_load_explicit(&test120CleanerFired[0],
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&test120CleanerFired[1],
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&test120CleanerFired[2],
                                memory_order_acquire) == 0U);

    for (uint32_t c = 0U; c <= maxAge; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    atomic_store_explicit(&test120Roots[4], 0U, memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);

    waitNs = Time_current_nanos();
    while (atomic_load_explicit(&test120CleanerFired[1],
                                memory_order_acquire) == 0U) {
        assert(Time_current_nanos() - waitNs < 5000000000ULL);
        Helix_MicroYield();
    }
    assert(atomic_load_explicit(&test120CleanerFired[0],
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&test120CleanerFired[1],
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&test120CleanerFired[2],
                                memory_order_acquire) == 0U);

    atomic_store_explicit(&cleanerCtx.stop, true, memory_order_release);
    scalanative_GC_notify_weak_refs_collected();
    assert(pthread_join(cleanerThread, NULL) == 0);
#else
    HelixCollector_CollectYoung(&helixHeap, true);
    test120ScanPhantomCleanerRegistry();
    assert(atomic_load_explicit(&test120CleanerFired[0],
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&test120CleanerFired[1],
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&test120CleanerFired[2],
                                memory_order_acquire) == 0U);
    for (uint32_t c = 0U; c <= maxAge; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    atomic_store_explicit(&test120Roots[4], 0U, memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    test120ScanPhantomCleanerRegistry();
    assert(atomic_load_explicit(&test120CleanerFired[0],
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&test120CleanerFired[1],
                                memory_order_acquire) == 1U);
    assert(atomic_load_explicit(&test120CleanerFired[2],
                                memory_order_acquire) == 0U);
#endif

    {
        TestQueuedRef *pr2 = (TestQueuedRef *)helixLoadRef(&test120Roots[3]);
        TestNode *strong2 = (TestNode *)helixLoadRef(&test120Roots[5]);
        assert(pr2 != NULL && strong2 != NULL);
        verifyNode(strong2, 118102ULL);
        assert(
            scalanative_GC_helix_weak_ref_refers_to(&pr2->referent, strong2));
        assert(atomic_load_explicit(&test120CleanerFired[2],
                                    memory_order_acquire) == 0U);
    }

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test120Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test120Roots[0], &test120Roots[8]);
    scalanative_GC_set_weak_references_collected_callback(NULL);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 120] PASS (SoftReference survival/OOM-clear, "
           "PhantomReference/Cleaner Young+Old wakeup & 32-bit "
           "get_free_heapsize clamp OK)\n");
}

// =============================================================================
// Test 121: STW LPT Dynamic-Root Overlap, Adaptive Prefix/Suffix Special Batch
// & Old-Dominated Proactive Tiny-Young Anti-Thrash Policy
// =============================================================================
static _Atomic(uintptr_t) test121Roots[160];

void test_stw_lpt_special_batch_and_proactive_tiny_young_guard(void) {
    printf("[Test 121] STW LPT dynamic-root overlap, adaptive special batch & "
           "Old-dominated proactive tiny-Young guard...\n");

    // 1. Pure `HelixPolicy_ComputeStwSpecialBatch` exact partition invariants:
    //    - 64-entry prefix batches snap cleanly at `specialOldPrefix`
    //    - 16-entry suffix batches partition `[specialOldPrefix..specialCount)`
    //    - Zero boundary crossing, zero gaps, zero overflow.
    {
        static const struct {
            size_t pref;
            size_t cnt;
        } kCases[] = {
            {0U, 0U},    {0U, 1U},     {0U, 15U},      {0U, 16U},
            {0U, 17U},   {0U, 100U},   {10U, 10U},     {10U, 45U},
            {64U, 100U}, {100U, 200U}, {3744U, 4363U}, {999U, 100U},
        };
        for (size_t c = 0U; c < sizeof(kCases) / sizeof(kCases[0]); c++) {
            size_t pref = kCases[c].pref;
            size_t cnt = kCases[c].cnt;
            size_t cur = 0U;
            size_t iters = 0U;
            while (cur < cnt) {
                size_t step =
                    HelixPolicy_ComputeStwSpecialBatch(cur, pref, cnt);
                assert(step >= 1U && step <= (cnt - cur));
                if (pref <= cnt && cur < pref) {
                    assert(step <= HELIX_STW_SPECIAL_PREFIX_BATCH);
                    assert(cur + step <= pref);
                } else {
                    assert(step <= HELIX_STW_SPECIAL_SUFFIX_BATCH);
                }
                cur += step;
                iters++;
                assert(iters <= cnt);
            }
            assert(cur == cnt);
            assert(HelixPolicy_ComputeStwSpecialBatch(cnt, pref, cnt) == 0U);
            assert(HelixPolicy_ComputeStwSpecialBatch(cnt + 7U, pref, cnt) ==
                   0U);
        }
    }

    // 2. Pure `HelixPolicy_ShouldSuppressProactiveTinyYoung` contracts:
    {
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(NULL));
        // 256M fixed-cap Medium-super active Old-dominated heap
        // (`old=950/1024`, `reserve=64`, `critFloor=32`): suppress tiny
        // `evacY=4..15` right at `free=64..65`, allow `16`, and never suppress
        // at `free<=32`.
        HelixProactiveYoungGuardInput medIn = {
            .committed = 1024U,
            .maxRegions = 1024U,
            .oldR = 950U,
            .evacY = 4U,
            .freeR = 64U,
            .reserveR = 64U,
            .oldGcActive = 0U,
            .mediumSuperActive = 1U,
            .youngTriggerExplicit = 0U,
            .stressEvacEnabled = 0U,
            .hasYoungGcCompleted = 1U,
            .pad = {0U, 0U, 0U},
        };
        assert(HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        medIn.evacY = 15U;
        assert(HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        medIn.evacY = 16U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        // Critical-floor safety (`freeR <= reserveR >> 1 = 32`): NEVER
        // suppress!
        medIn.evacY = 4U;
        medIn.freeR = 32U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        medIn.freeR = 64U;
        // Explicit trigger, stress mode, cold start (`hasYoungGcCompleted==0`),
        // and non-Old-dominated heaps must NEVER suppress!
        medIn.youngTriggerExplicit = 1U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        medIn.youngTriggerExplicit = 0U;
        medIn.stressEvacEnabled = 1U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        medIn.stressEvacEnabled = 0U;
        medIn.hasYoungGcCompleted = 0U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));
        medIn.hasYoungGcCompleted = 1U;
        medIn.oldR = 400U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&medIn));

        // 128M non-medium Old-dominated heap (`old=450/512`, `free=32 > 16+4`):
        // suppress tiny `evacY=4..11`, allow `12`, never suppress at
        // `free<=20`.
        HelixProactiveYoungGuardInput nmIn = {
            .committed = 512U,
            .maxRegions = 512U,
            .oldR = 450U,
            .evacY = 8U,
            .freeR = 32U,
            .reserveR = 16U,
            .oldGcActive = 0U,
            .mediumSuperActive = 0U,
            .youngTriggerExplicit = 0U,
            .stressEvacEnabled = 0U,
            .hasYoungGcCompleted = 1U,
            .pad = {0U, 0U, 0U},
        };
        assert(HelixPolicy_ShouldSuppressProactiveTinyYoung(&nmIn));
        nmIn.evacY = 12U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&nmIn));
        nmIn.evacY = 8U;
        nmIn.freeR = 20U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&nmIn));
        // Moderately Old-dominated (60% Old) with Old GC idle: do NOT suppress.
        nmIn.freeR = 60U;
        nmIn.oldR = 307U;
        nmIn.oldGcActive = 0U;
        assert(!HelixPolicy_ShouldSuppressProactiveTinyYoung(&nmIn));
        // Same 60% Old while Old GC is actively running: suppress tiny Young.
        nmIn.oldGcActive = 1U;
        assert(HelixPolicy_ShouldSuppressProactiveTinyYoung(&nmIn));

        // Multi-run idle-stall Young skip persists even after
        // `triedFreshOldThisStall == 1U` at fixed-cap `freeR == reserveR (64)`
        // (`> critFloor=32`) while `evacY < stormMin`, but still allows Young
        // GC at `freeR <= critFloor`.
        HelixStallOldPreferenceInput mrIn = {
            .committed = 1024U,
            .maxRegions = 1024U,
            .oldR = 951U,
            .evacYoungR = 5U,
            .freeR = 64U,
            .baseReserveR = 64U,
            .activeStripes = 4U,
            .minRegionsNeeded = 4U,
            .forceOld = 0U,
            .triedFreshOldThisStall = 1U,
            .repeatedZeroReclaimOld = 0U,
            .pad = 0U,
        };
        assert(!HelixPolicy_ShouldPreferOldForMultiRunStall(&mrIn));
        assert(HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(&mrIn));
        mrIn.freeR = 32U;
        assert(!HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(&mrIn));
        mrIn.freeR = 64U;
        mrIn.evacYoungR = 16U;
        assert(!HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(&mrIn));
    }

    // 3. Live parallel STW root-scan verification across > 128 mixed Old-prefix
    //    + Young-suffix special objects (`specialOldPrefix` boundary split)
    //    under online `HelixVerify`: zero missed roots, zero corruption.
    {
        for (int i = 0; i < 160; i++) {
            atomic_store_explicit(&test121Roots[i], 0U, memory_order_release);
        }
        scalanative_GC_add_roots(&test121Roots[0], &test121Roots[160]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        bool prevVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                               memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);

        // Allocate 90 raw-ptr special objects & promote to Old prefix (> 64 so
        // prefix spans multiple 64-entry batches and a partial tail < 64).
        // Separate payload allocations from holder allocations across retired
        // TLAB/pool boundaries so conservative pinning of payload regions does
        // not pin the holder region and prevent Old promotion.
        TestNode *prefixPayloads[90];
        for (int i = 0; i < 90; i++) {
            prefixPayloads[i] = allocNode(121000ULL + (uint64_t)i);
            assert(prefixPayloads[i] != NULL);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        for (int i = 0; i < 90; i++) {
            TestRawPtrHolder *box =
                (TestRawPtrHolder *)scalanative_GC_alloc_small(
                    rawPtrHolderRtti, sizeof(TestRawPtrHolder));
            assert(box != NULL);
            box->rawPtr = (void *)prefixPayloads[i];
            box->tag = 121000ULL + (uint64_t)i;
            atomic_store_explicit(&test121Roots[i], (uintptr_t)box,
                                  memory_order_release);
        }
        memset(prefixPayloads, 0, sizeof(prefixPayloads));
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();
        for (int c = 0; c < 4; c++) {
            (void)allocNode(121900ULL + (uint64_t)c);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
            scrubStackFrame();
            HelixCollector_CollectYoung(&helixHeap, true);
        }

        // Add 50 Young-suffix raw-ptr special objects (> 3 x 16 suffix chunks).
        for (int i = 90; i < 140; i++) {
            TestNode *payload = allocNode(121000ULL + (uint64_t)i);
            assert(payload != NULL);
            TestRawPtrHolder *box =
                (TestRawPtrHolder *)scalanative_GC_alloc_small(
                    rawPtrHolderRtti, sizeof(TestRawPtrHolder));
            assert(box != NULL);
            box->rawPtr = (void *)payload;
            box->tag = 121000ULL + (uint64_t)i;
            atomic_store_explicit(&test121Roots[i], (uintptr_t)box,
                                  memory_order_release);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();

        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);

        for (int i = 0; i < 140; i++) {
            TestRawPtrHolder *box = (TestRawPtrHolder *)atomic_load_explicit(
                &test121Roots[i], memory_order_acquire);
            assert(box != NULL);
            assert(box->tag == 121000ULL + (uint64_t)i);
            verifyNode((TestNode *)box->rawPtr, 121000ULL + (uint64_t)i);
        }

        HelixVerify_SetEnabled(&helixHeap, prevVerify);
        for (int i = 0; i < 160; i++) {
            atomic_store_explicit(&test121Roots[i], 0U, memory_order_release);
        }
        scalanative_GC_remove_roots(&test121Roots[0], &test121Roots[160]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  [Test 121] PASS (STW LPT dynamic-root overlap, adaptive 64/16 "
           "prefix/suffix specialObjects batching & Old-dominated proactive "
           "tiny-Young guard OK)\n");
}

// =============================================================================
// Test 123: Persistent Unmanaged Stall Wait / Core-Aware Copy-Assist Cap &
//           STW Incremental/Deferred `specialObjectHash` Rebuild
// =============================================================================
static _Atomic(uintptr_t) test123Roots[640];
static MockCapturedStack test123Stacks[600];

NOINLINE void
test_stall_unmanaged_assist_cap_and_deferred_special_hash_rebuild(void) {
    printf("[Test 123] Core-aware copy-assist cap, incremental "
           "specialObjectHash pre-check & post-STW deferred rebuild...\n");

    // 1. Pure `HelixPolicy_MaxConcurrentCopyAssist` contracts across 0-worker,
    //    1..2-core normal/chasing, and >2-core hosts.
    {
        assert(HelixPolicy_MaxConcurrentCopyAssist(0, 0U, false) == 1U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(1, 0U, true) == 1U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(2, 0U, true) == 1U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(8, 0U, false) == 1U);

        // <=2-core hosts throttle copy-assist only during chasing mode (0 when
        // chasing workers saturate all effective cores, 1 if spare core), while
        // non-chasing steady state keeps full 2-slot assist.
        assert(HelixPolicy_MaxConcurrentCopyAssist(0, 1U, true) == 0U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(1, 1U, true) == 0U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(1, 1U, false) ==
               HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);
        assert(HelixPolicy_MaxConcurrentCopyAssist(2, 2U, true) == 0U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(2, 1U, true) == 1U);
        assert(HelixPolicy_MaxConcurrentCopyAssist(2, 2U, false) ==
               HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);

        // >2-core hosts preserve full 2-slot copy assist.
        assert(HelixPolicy_MaxConcurrentCopyAssist(3, 3U, true) ==
               HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);
        assert(HelixPolicy_MaxConcurrentCopyAssist(4, 4U, true) ==
               HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);
        assert(HelixPolicy_MaxConcurrentCopyAssist(64, 16U, false) ==
               HELIX_ASSIST_MAX_CONCURRENT_COPY_MUTATORS);

        // Promoting age-1 survivor tier under high survival (edenW >= 450).
        assert(!HelixPolicy_IsAgedOrPromotingSurvivor(0U, 2U, 700U));
        assert(!HelixPolicy_IsAgedOrPromotingSurvivor(1U, 2U, 350U));
        assert(!HelixPolicy_IsAgedOrPromotingSurvivor(1U, 2U, 449U));
        assert(HelixPolicy_IsAgedOrPromotingSurvivor(1U, 2U, 450U));
        assert(HelixPolicy_IsAgedOrPromotingSurvivor(1U, 2U, 588U));
        assert(!HelixPolicy_IsAgedOrPromotingSurvivor(1U, 3U, 700U));
        assert(HelixPolicy_IsAgedOrPromotingSurvivor(2U, 5U, 150U));
    }

    // 2. Pure `HelixPolicy_CanUseIncrementalSpecialHash` contracts (bounds,
    //    power-of-2 guard, 512-entry suffix cap, exact halfCap - 1 boundary,
    //    and SIZE_MAX overflow rejection).
    {
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(10U, 20U, 0U, 0U));
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(10U, 20U, 0U, 2U));
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(10U, 20U, 0U, 6U));
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(0U, 20U, 0U, 1024U));
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(20U, 20U, 0U, 1024U));
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(25U, 20U, 0U, 1024U));

        // Suffix cap boundary: 512 allowed, 513 rejected.
        assert(
            HelixPolicy_CanUseIncrementalSpecialHash(1000U, 1512U, 0U, 8192U));
        assert(
            !HelixPolicy_CanUseIncrementalSpecialHash(1000U, 1513U, 0U, 8192U));

        // Exact load-factor boundary: hashCap=2048 -> halfCap=1024 ->
        // limit=1023; startIdx=500, oldCount=700 (oldSuffix=200) ->
        // 700 + 123 + 200 = 1023 (pass), +1 tombstone -> 1024 (reject).
        assert(
            HelixPolicy_CanUseIncrementalSpecialHash(500U, 700U, 123U, 2048U));
        assert(
            !HelixPolicy_CanUseIncrementalSpecialHash(500U, 700U, 124U, 2048U));

        // Overflow safety near SIZE_MAX.
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(
            SIZE_MAX - 10U, SIZE_MAX, 0U, ((size_t)1U << 16)));
        assert(!HelixPolicy_CanUseIncrementalSpecialHash(
            100U, 110U, SIZE_MAX - 5U, ((size_t)1U << 16)));
    }

    // 3. Read-only `HelixAssist_CanAcceptMutatorAssist` & stalled-mutator
    //    leaky-bucket bypass checks (unblocked mutators stay capped at 50%,
    //    hard-stalled mutators bypass only the leaky bucket while still
    //    obeying `stopThreads` / `ttspActive`).
    {
        assert(!HelixAssist_CanAcceptMutatorAssist(NULL));
        assert(!HelixAssist_CanAcceptStalledMutatorAssist(NULL));
        quiesceBgGcBegin();
        assert(!HelixAssist_CanAcceptMutatorAssist(&helixHeap));
        assert(!HelixAssist_CanAcceptStalledMutatorAssist(&helixHeap));

        // Open Old Mark assist with a single queued SATB item and saturate
        // the current 10 ms leaky-bucket epoch to UINT32_MAX ticks.
        TestNode *satbNode = allocNode(123555ULL);
        assert(satbNode != NULL);
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        HelixLocalStack satbPush;
        HelixLocalStack_Init(&satbPush, &helixHeap.satbQueue);
        HelixLocalStack_Push(&satbPush, satbNode);
        HelixLocalStack_Flush(&satbPush);

        uint64_t savedWin = atomic_load_explicit(&helixHeap.assistWindowState,
                                                 memory_order_acquire);
        bool savedResolved = atomic_load_explicit(
            &helixHeap.threadCountsResolved, memory_order_acquire);
        // Set `threadCountsResolved = false` temporarily so
        // `assistMaxCopyMutators` deterministically returns 1 slot independent
        // of host core count.
        atomic_store_explicit(&helixHeap.threadCountsResolved, false,
                              memory_order_release);
        HelixAssist_OpenOldMark(&helixHeap);

        uint64_t nowNs = Time_current_nanos();
        uint32_t curEp = (uint32_t)(nowNs / 10000000ULL);
        if (curEp == 0U) {
            curEp = 1U;
        }
        uint64_t fullWin = ((uint64_t)curEp << 32) | 0xFFFFFFFFULL;
        atomic_store_explicit(&helixHeap.assistWindowState, fullWin,
                              memory_order_release);

        // Unblocked assist must reject while the 50% leaky bucket is full,
        // whereas hard-stalled assist must accept and drain the SATB work.
        // Re-arm `fullWin` if the 10ms epoch rolled over mid-check.
        uint64_t checkNs = Time_current_nanos();
        uint32_t checkEp = (uint32_t)(checkNs / 10000000ULL);
        if (checkEp == 0U) {
            checkEp = 1U;
        }
        if (checkEp != curEp) {
            fullWin = ((uint64_t)checkEp << 32) | 0xFFFFFFFFULL;
            atomic_store_explicit(&helixHeap.assistWindowState, fullWin,
                                  memory_order_release);
        }
        assert(!HelixAssist_CanAcceptMutatorAssist(&helixHeap));
        assert(HelixAssist_CanAcceptStalledMutatorAssist(&helixHeap));
        assert(!HelixAssist_TryHelpActiveGC(&helixHeap));
        assert(!HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));

        // TTSP handshake active must still immediately block stalled assist.
        atomic_store_explicit(&HelixSynchronizer_ttspActive, true,
                              memory_order_release);
        assert(!HelixAssist_CanAcceptStalledMutatorAssist(&helixHeap));
        assert(!HelixAssist_TryHelpStalledGC(&helixHeap));
        atomic_store_explicit(&HelixSynchronizer_ttspActive, false,
                              memory_order_release);

        // With TTSP clear, stalled assist drains the SATB chunk despite the
        // exhausted leaky bucket.
        assert(HelixAssist_TryHelpStalledGC(&helixHeap));
        assert(HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));

        HelixAssist_CloseOldMark(&helixHeap);
        atomic_store_explicit(&helixHeap.threadCountsResolved, savedResolved,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.assistWindowState, savedWin,
                              memory_order_release);
        HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
        HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
        HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
        HelixWorkQueue_Clear(&helixHeap.satbQueue);
        if (helixHeap.oldSpanRing != NULL) {
            HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
        }
        quiesceBgGcEnd();
    }

    // 4. Live STW deferred `specialObjectHash` rebuild (>512 suffix) and
    //    incremental suffix path (<=512 suffix) under online `HelixVerify`.
    {
        for (int i = 0; i < 640; i++) {
            atomic_store_explicit(&test123Roots[i], 0U, memory_order_release);
        }
        scalanative_GC_add_roots(&test123Roots[0], &test123Roots[640]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        bool prevVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                               memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);

        // 4a. Allocate 560 VT tracer-owner special objects (> 512 incremental
        //     cap) and promote them to Old prefix so STW defers full hash
        //     rebuild to post-STW `HelixHeap_RebuildSpecialHashIfNeeded`.
        for (int i = 0; i < 560; i++) {
            memset(&test123Stacks[i], 0, sizeof(test123Stacks[i]));
            TestNode *payload = allocNode(123000ULL + (uint64_t)i);
            assert(payload != NULL);
            test123Stacks[i].words[0] = (uintptr_t)payload;
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        for (int i = 0; i < 560; i++) {
            MockSuspendedStacks *owner =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            assert(owner != NULL);
            owner->capturedStackBuf = (void *)&test123Stacks[i];
            scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            helixStoreRef(&test123Roots[i], owner);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();

        for (int c = 0; c < 4; c++) {
            (void)allocNode(123900ULL + (uint64_t)c);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
            scrubStackFrame();
            HelixCollector_CollectYoung(&helixHeap, true);
            assert(
                !atomic_load_explicit(&helixHeap.specialObjectHashNeedsRebuild,
                                      memory_order_acquire));
            helix_mutex_lock(&helixHeap.specialObjectsLock);
            assert(helixHeap.specialObjectCount >= 560U);
            assert(helixHeap.specialObjectHash != NULL);
            assert(helixHeap.specialObjectHashSynced ==
                   helixHeap.specialObjectCount);
            helix_mutex_unlock(&helixHeap.specialObjectsLock);
        }
        helix_mutex_lock(&helixHeap.specialObjectsLock);
        assert(helixHeap.specialOldPrefix >= 560U);
        helix_mutex_unlock(&helixHeap.specialObjectsLock);

        // 4b. Add 40 Young-suffix VT tracer owners (<= 512) on top of the
        //     >= 560 Old prefix -> exercises the incremental STW suffix hash
        //     update path with the fixed non-double-counting capacity check.
        for (int i = 560; i < 600; i++) {
            memset(&test123Stacks[i], 0, sizeof(test123Stacks[i]));
            TestNode *p = allocNode(123000ULL + (uint64_t)i);
            assert(p != NULL);
            test123Stacks[i].words[0] = (uintptr_t)p;
            MockSuspendedStacks *owner =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            assert(owner != NULL);
            owner->capturedStackBuf = (void *)&test123Stacks[i];
            scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            helixStoreRef(&test123Roots[i], owner);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();

        HelixCollector_CollectYoung(&helixHeap, true);
        assert(!atomic_load_explicit(&helixHeap.specialObjectHashNeedsRebuild,
                                     memory_order_acquire));
        helix_mutex_lock(&helixHeap.specialObjectsLock);
        assert(helixHeap.specialObjectCount >= 600U);
        assert(helixHeap.specialObjectHashSynced ==
               helixHeap.specialObjectCount);
        helix_mutex_unlock(&helixHeap.specialObjectsLock);

        // 4c. Run Old GC (Final-Mark + Finish-Group deferred rebuild) and
        //     verify every live VT owner + payload survived intact.
        HelixCollector_CollectOld(&helixHeap, true);
        assert(!atomic_load_explicit(&helixHeap.specialObjectHashNeedsRebuild,
                                     memory_order_acquire));
        helix_mutex_lock(&helixHeap.specialObjectsLock);
        assert(helixHeap.specialObjectHashSynced ==
               helixHeap.specialObjectCount);
        helix_mutex_unlock(&helixHeap.specialObjectsLock);

        for (int i = 0; i < 600; i++) {
            MockSuspendedStacks *owner =
                (MockSuspendedStacks *)helixLoadRef(&test123Roots[i]);
            assert(owner != NULL);
            assert(owner->capturedStackBuf == (void *)&test123Stacks[i]);
            verifyNode((TestNode *)test123Stacks[i].words[0],
                       123000ULL + (uint64_t)i);
        }

        HelixVerify_SetEnabled(&helixHeap, prevVerify);
        for (int i = 0; i < 640; i++) {
            atomic_store_explicit(&test123Roots[i], 0U, memory_order_release);
        }
        memset(test123Stacks, 0, sizeof(test123Stacks));
        scalanative_GC_remove_roots(&test123Roots[0], &test123Roots[640]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        assert(!atomic_load_explicit(&helixHeap.specialObjectHashNeedsRebuild,
                                     memory_order_acquire));
    }

    printf("  [Test 123] PASS (core-aware copy-assist cap, incremental "
           "specialObjectHash pre-check & post-STW deferred rebuild OK)\n");
}

// =============================================================================
// Test 124: HelixSpanOverflowChunk O(1) head/tail Pop & Takeover Paths,
// STW (!isConcurrent) Relaxed Header/Slot Marking, and Exhaustive SIMD Masks
// =============================================================================
typedef struct Test124QuadObj {
    ObjectHeader header;
    HelixRef_t r0;
    HelixRef_t r1;
    HelixRef_t r2;
    HelixRef_t r3;
    uint64_t tag;
} Test124QuadObj;

typedef struct Test124QuintObj {
    ObjectHeader header;
    HelixRef_t r0;
    HelixRef_t r1;
    HelixRef_t r2;
    HelixRef_t r3;
    HelixRef_t r4;
    uint64_t tag;
} Test124QuintObj;

typedef struct Test124SixRefObj {
    ObjectHeader header;
    HelixRef_t r[6];
    uint64_t tag;
} Test124SixRefObj;

typedef struct Test124OverflowStressCtx {
    HelixSpanRingPool *pool;
    _Atomic(uint32_t) *seen;
    atomic_uint_fast32_t totalConsumed;
    atomic_bool producersDone;
    uint32_t totalSpans;
} Test124OverflowStressCtx;

typedef struct Test124OverflowProducerArg {
    Test124OverflowStressCtx *shared;
    uint32_t prodStart;
    uint32_t prodEnd;
} Test124OverflowProducerArg;

typedef struct Test124OverflowConsumerArg {
    Test124OverflowStressCtx *shared;
    int workerId;
} Test124OverflowConsumerArg;

static void *test124OverflowProducerFn(void *raw) {
    Test124OverflowProducerArg *arg = (Test124OverflowProducerArg *)raw;
    for (uint32_t id = arg->prodStart; id < arg->prodEnd;) {
        if ((id & 7U) == 0U && id + 3U <= arg->prodEnd) {
            uint32_t batch[3] = {id, id + 1U, id + 2U};
            helixSpanOverflowPushArray(arg->shared->pool, batch, 3U);
            id += 3U;
        } else {
            HelixSpanRingPool_PushOne(arg->shared->pool, id);
            id++;
        }
    }
    return NULL;
}

static void *test124OverflowTryPopFn(void *raw) {
    Test124OverflowStressCtx *ctx = (Test124OverflowStressCtx *)raw;
    uint32_t span = 0U;
    for (;;) {
        if (HelixSpanRingPool_TryPopOne(ctx->pool, &span)) {
            if (span < 1U || span > ctx->totalSpans) {
                fprintf(stderr,
                        "FAIL [Test 124]: TryPopOne out-of-range span=%u\n",
                        span);
                abort();
            }
            atomic_fetch_add_explicit(&ctx->seen[span], 1U,
                                      memory_order_relaxed);
            atomic_fetch_add_explicit(&ctx->totalConsumed, 1U,
                                      memory_order_release);
            continue;
        }
        if (atomic_load_explicit(&ctx->producersDone, memory_order_acquire) &&
            atomic_load_explicit(&ctx->totalConsumed, memory_order_acquire) >=
                ctx->totalSpans) {
            break;
        }
        Helix_CpuPause();
    }
    return NULL;
}

static void *test124OverflowChunkPopFn(void *raw) {
    Test124OverflowConsumerArg *arg = (Test124OverflowConsumerArg *)raw;
    Test124OverflowStressCtx *ctx = arg->shared;
    HelixSpanLocal local;
    HelixSpanLocal_InitAttached(&local, ctx->pool, arg->workerId);
    uint32_t span = 0U;
    for (;;) {
        if (HelixSpanLocal_Pop(&local, &span)) {
            if (span < 1U || span > ctx->totalSpans) {
                fprintf(stderr,
                        "FAIL [Test 124]: Local_Pop out-of-range span=%u\n",
                        span);
                abort();
            }
            atomic_fetch_add_explicit(&ctx->seen[span], 1U,
                                      memory_order_relaxed);
            atomic_fetch_add_explicit(&ctx->totalConsumed, 1U,
                                      memory_order_release);
            continue;
        }
        if (atomic_load_explicit(&ctx->producersDone, memory_order_acquire) &&
            atomic_load_explicit(&ctx->totalConsumed, memory_order_acquire) >=
                ctx->totalSpans) {
            break;
        }
        Helix_CpuPause();
    }
    // Loop only exits after `producersDone && totalConsumed >= totalSpans`,
    // which guarantees `local` is empty (Flush is a cleanup no-op).
    HelixSpanLocal_Flush(&local);
    return NULL;
}

static _Atomic(uintptr_t) test124Roots[8];
static const size_t kTest124BigArrIdx[] = {
    0U,
    1U,
    7U,
    15U,
    16U,
    31U,
    1024U,
    (size_t)HELIX_ARRAY_SLICE_THRESHOLD - 1U,
    (size_t)HELIX_ARRAY_SLICE_THRESHOLD,
    (size_t)HELIX_ARRAY_SLICE_THRESHOLD + 32U,
    (size_t)HELIX_ARRAY_SLICE_THRESHOLD + 36U,
};

NOINLINE static void test124BuildStwMarkGraph(Rtti *quadRtti, Rtti *quintRtti,
                                              Rtti *sparseRtti, Rtti *sixRtti) {
    Test124QuadObj *quad = (Test124QuadObj *)scalanative_GC_alloc_small(
        quadRtti, sizeof(Test124QuadObj));
    Test124QuintObj *quint = (Test124QuintObj *)scalanative_GC_alloc_small(
        quintRtti, sizeof(Test124QuintObj));
    Test124QuintObj *sparse = (Test124QuintObj *)scalanative_GC_alloc_small(
        sparseRtti, sizeof(Test124QuintObj));
    Test124SixRefObj *six = (Test124SixRefObj *)scalanative_GC_alloc_small(
        sixRtti, sizeof(Test124SixRefObj));
    TestQueuedRef *soft = (TestQueuedRef *)scalanative_GC_alloc_small(
        softRefRtti, sizeof(TestQueuedRef));
    assert(quad != NULL && quint != NULL && sparse != NULL && six != NULL &&
           soft != NULL);

    quad->tag = 12401ULL;
    quint->tag = 12402ULL;
    sparse->tag = 12405ULL;
    six->tag = 12403ULL;
    soft->cleanId = 12404ULL;
    helixRawStoreField(&soft->nextReference, NULL);
    helixRawStoreField(&soft->payloadNode, NULL);

    TestNode *q0 = allocNode(12410ULL);
    TestNode *q1 = allocNode(12411ULL);
    TestNode *q2 = allocNode(12412ULL);
    TestNode *q3 = allocNode(12413ULL);
    helixStoreRef(&quad->r0, q0);
    helixStoreRef(&quad->r1, q1);
    helixStoreRef(&quad->r2, q2);
    helixStoreRef(&quad->r3, q3);

    TestNode *p0 = allocNode(12420ULL);
    TestNode *p1 = allocNode(12421ULL);
    TestNode *p2 = allocNode(12422ULL);
    TestNode *p3 = allocNode(12423ULL);
    TestNode *p4 = allocNode(12424ULL);
    helixStoreRef(&quint->r0, p0);
    helixStoreRef(&quint->r1, p1);
    helixStoreRef(&quint->r2, p2);
    helixStoreRef(&quint->r3, p3);
    helixStoreRef(&quint->r4, p4);

    // Sparse inline bitmap (mask 0x15 = slots 0, 2, 4; slots 1, 3 hold
    // non-reference sentinel bits).
    TestNode *sp0 = allocNode(12470ULL);
    TestNode *sp2 = allocNode(12472ULL);
    TestNode *sp4 = allocNode(12474ULL);
    helixStoreRef(&sparse->r0, sp0);
    sparse->r1 = (HelixRef_t)0xCAFEBABEU;
    helixStoreRef(&sparse->r2, sp2);
    sparse->r3 = (HelixRef_t)0xDEADBEEFU;
    helixStoreRef(&sparse->r4, sp4);

    for (uint32_t k = 0U; k < 6U; k++) {
        TestNode *sn = allocNode(12430ULL + k);
        helixStoreRef(&six->r[k], sn);
    }

    TestNode *softTarget = allocNode(12440ULL);
    helixStoreRef(&soft->referent, softTarget);

    // Large Object[] (`HELIX_ARRAY_SLICE_THRESHOLD + 37`): `[0, 4096)` runs
    // inline SIMD; `[4096, 4133)` exercises bisected array-slice queue with
    // SIMD head `[4096, 4128)`, 4-wide tail `[4128, 4132)`, and scalar tail
    // `[4132]` under STW `!isConcurrent` mark.
    const size_t bigLen = (size_t)HELIX_ARRAY_SLICE_THRESHOLD + 37U;
    ArrayHeader *bigArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, bigLen, sizeof(HelixRef_t));
    assert(bigArr != NULL);
    HelixRef_t *elems = (HelixRef_t *)(bigArr + 1);
    for (size_t k = 0U; k < bigLen; k++) {
        helixRawStoreField(&elems[k], NULL);
    }
    for (size_t j = 0U;
         j < sizeof(kTest124BigArrIdx) / sizeof(kTest124BigArrIdx[0]); j++) {
        assert(kTest124BigArrIdx[j] < bigLen);
        TestNode *en = allocNode(12450ULL + (uint64_t)j);
        helixStoreRef(&elems[kTest124BigArrIdx[j]], en);
    }

    atomic_store_explicit(&test124Roots[0], (uintptr_t)quad,
                          memory_order_release);
    atomic_store_explicit(&test124Roots[1], (uintptr_t)quint,
                          memory_order_release);
    atomic_store_explicit(&test124Roots[2], (uintptr_t)six,
                          memory_order_release);
    atomic_store_explicit(&test124Roots[3], (uintptr_t)soft,
                          memory_order_release);
    atomic_store_explicit(&test124Roots[4], (uintptr_t)bigArr,
                          memory_order_release);
    atomic_store_explicit(&test124Roots[5], (uintptr_t)sparse,
                          memory_order_release);
}

NOINLINE static void test124VerifyStwMarkGraph(void) {
    Test124QuadObj *quad = (Test124QuadObj *)atomic_load_explicit(
        &test124Roots[0], memory_order_acquire);
    Test124QuintObj *quint = (Test124QuintObj *)atomic_load_explicit(
        &test124Roots[1], memory_order_acquire);
    Test124SixRefObj *six = (Test124SixRefObj *)atomic_load_explicit(
        &test124Roots[2], memory_order_acquire);
    TestQueuedRef *soft = (TestQueuedRef *)atomic_load_explicit(
        &test124Roots[3], memory_order_acquire);
    ArrayHeader *bigArr = (ArrayHeader *)atomic_load_explicit(
        &test124Roots[4], memory_order_acquire);
    Test124QuintObj *sparse = (Test124QuintObj *)atomic_load_explicit(
        &test124Roots[5], memory_order_acquire);
    assert(quad != NULL && quad->tag == 12401ULL);
    assert(quint != NULL && quint->tag == 12402ULL);
    assert(sparse != NULL && sparse->tag == 12405ULL);
    assert(six != NULL && six->tag == 12403ULL);
    assert(soft != NULL && soft->cleanId == 12404ULL);
    assert(bigArr != NULL &&
           (size_t)bigArr->length == (size_t)HELIX_ARRAY_SLICE_THRESHOLD + 37U);

    verifyNode((TestNode *)helixRawLoadField(&quad->r0), 12410ULL);
    verifyNode((TestNode *)helixRawLoadField(&quad->r1), 12411ULL);
    verifyNode((TestNode *)helixRawLoadField(&quad->r2), 12412ULL);
    verifyNode((TestNode *)helixRawLoadField(&quad->r3), 12413ULL);

    verifyNode((TestNode *)helixRawLoadField(&quint->r0), 12420ULL);
    verifyNode((TestNode *)helixRawLoadField(&quint->r1), 12421ULL);
    verifyNode((TestNode *)helixRawLoadField(&quint->r2), 12422ULL);
    verifyNode((TestNode *)helixRawLoadField(&quint->r3), 12423ULL);
    verifyNode((TestNode *)helixRawLoadField(&quint->r4), 12424ULL);

    verifyNode((TestNode *)helixRawLoadField(&sparse->r0), 12470ULL);
    assert(sparse->r1 == (HelixRef_t)0xCAFEBABEU);
    verifyNode((TestNode *)helixRawLoadField(&sparse->r2), 12472ULL);
    assert(sparse->r3 == (HelixRef_t)0xDEADBEEFU);
    verifyNode((TestNode *)helixRawLoadField(&sparse->r4), 12474ULL);

    for (uint32_t k = 0U; k < 6U; k++) {
        verifyNode((TestNode *)helixRawLoadField(&six->r[k]), 12430ULL + k);
    }
    verifyNode((TestNode *)helixRawLoadField(&soft->referent), 12440ULL);

    HelixRef_t *elems = (HelixRef_t *)(bigArr + 1);
    for (size_t j = 0U;
         j < sizeof(kTest124BigArrIdx) / sizeof(kTest124BigArrIdx[0]); j++) {
        verifyNode((TestNode *)helixRawLoadField(&elems[kTest124BigArrIdx[j]]),
                   12450ULL + (uint64_t)j);
    }
}

NOINLINE void test_span_overflow_o1_pop_stw_relaxed_mark_and_neon_masks(void) {
    printf("[Test 124] HelixSpanOverflowChunk O(1) head/tail pop & takeover, "
           "STW relaxed mark & exhaustive SIMD masks...\n");

    // -------------------------------------------------------------------------
    // 1. HelixSpanOverflowChunk O(1) head/tail cursors (exact 256B size class,
    //    partial TryPopOne + open-tail append + primary/mayHaveOwnOverflow
    //    takeovers in 1b/1c + concurrent post-steal takeover stress in 1e +
    //    Clear)
    // -------------------------------------------------------------------------
    assert(sizeof(HelixSpanOverflowChunk) == 256U);
    {
        HelixSpanRingPool *pool = HelixSpanRingPool_Create();
        assert(pool != NULL);

        // 1a. Fill 1 full chunk, pop 3 in O(1) (head advances to 3 without
        //     shifting), then push 2 more (must spill to a 2nd chunk because
        //     tail == CHUNK_SIZE).
        for (uint32_t s = 0U; s < HELIX_SPAN_OVERFLOW_CHUNK_SIZE; s++) {
            HelixSpanRingPool_PushOne(pool, 1000U + s);
        }
        assert(pool->overflowHead != NULL &&
               pool->overflowHead == pool->overflowTail);
        assert(pool->overflowHead->head == 0U &&
               pool->overflowHead->tail == HELIX_SPAN_OVERFLOW_CHUNK_SIZE);

        uint32_t got = 0U;
        for (uint32_t k = 0U; k < 3U; k++) {
            assert(HelixSpanRingPool_TryPopOne(pool, &got));
            assert(got == 1000U + k);
        }
        assert(pool->overflowHead->head == 3U);
        assert(pool->overflowHead->tail == HELIX_SPAN_OVERFLOW_CHUNK_SIZE);
        assert(HelixSpanOverflowChunk_Count(pool->overflowHead) ==
               HELIX_SPAN_OVERFLOW_CHUNK_SIZE - 3U);
        assert(
            atomic_load_explicit(&pool->overflowCount, memory_order_acquire) ==
            (size_t)(HELIX_SPAN_OVERFLOW_CHUNK_SIZE - 3U));

        HelixSpanRingPool_PushOne(pool, 2000U);
        HelixSpanRingPool_PushOne(pool, 2001U);
        assert(pool->overflowHead != pool->overflowTail);
        assert(pool->overflowTail->head == 0U &&
               pool->overflowTail->tail == 2U);
        assert(
            atomic_load_explicit(&pool->overflowCount, memory_order_acquire) ==
            (size_t)(HELIX_SPAN_OVERFLOW_CHUNK_SIZE - 1U));

        // 1b. Primary empty-ring HelixSpanLocal_Pop takeover from partially-
        //     popped overflowHead (head == 3) + 2nd chunk.
        HelixSpanLocal worker;
        HelixSpanLocal_InitAttached(&worker, pool, 0);
        for (uint32_t exp = 1003U; exp < 1000U + HELIX_SPAN_OVERFLOW_CHUNK_SIZE;
             exp++) {
            assert(HelixSpanLocal_Pop(&worker, &got));
            assert(got == exp);
        }
        assert(HelixSpanLocal_Pop(&worker, &got) && got == 2000U);
        assert(HelixSpanLocal_Pop(&worker, &got) && got == 2001U);
        assert(!HelixSpanLocal_Pop(&worker, &got));
        assert(atomic_load_explicit(&pool->overflowCount,
                                    memory_order_acquire) == 0U);
        assert(HelixSpanRingPool_IsEmpty(pool));

        // 1c. Partially-popped open-tail append (`head > 0 && tail < CAP`)
        //     followed by `mayHaveOwnOverflow` takeover into `frontBuf`.
        HelixSpanLocal unattached;
        HelixSpanLocal_Init(&unattached, pool);
        // Trigger `mayHaveOwnOverflow = true` via 64 pushes (spills oldest 16).
        for (uint32_t s = 0U; s < HELIX_SPAN_SPILL_PERIOD; s++) {
            HelixSpanLocal_Push(&unattached, 3000U + s);
        }
        assert(unattached.mayHaveOwnOverflow);
        assert(pool->overflowHead != NULL &&
               pool->overflowHead == pool->overflowTail);
        // Pop 5 oldest spilled items [3000..3004] via TryPopOne (head = 5).
        for (uint32_t k = 0U; k < 5U; k++) {
            assert(HelixSpanRingPool_TryPopOne(pool, &got));
            assert(got == 3000U + k);
        }
        assert(pool->overflowHead->head == 5U);
        // Append 2 more into the same partially-popped tail chunk (in-place!).
        HelixSpanRingPool_PushOne(pool, 3900U);
        HelixSpanRingPool_PushOne(pool, 3901U);
        assert(pool->overflowHead == pool->overflowTail);
        assert(pool->overflowHead->head == 5U);
        assert(pool->overflowHead->tail == HELIX_SPAN_SPILL_MAX + 2U);
        // Drain unattached via `mayHaveOwnOverflow` path: must deliver
        // [3005..3015], [3900, 3901], then local ring [3016..3063].
        for (uint32_t exp = 3005U; exp < 3000U + HELIX_SPAN_SPILL_MAX; exp++) {
            assert(HelixSpanLocal_Pop(&unattached, &got));
            assert(got == exp);
        }
        assert(HelixSpanLocal_Pop(&unattached, &got) && got == 3900U);
        assert(HelixSpanLocal_Pop(&unattached, &got) && got == 3901U);
        for (uint32_t exp = 3000U + HELIX_SPAN_SPILL_MAX;
             exp < 3000U + HELIX_SPAN_SPILL_PERIOD; exp++) {
            assert(HelixSpanLocal_Pop(&unattached, &got));
            assert(got == exp);
        }
        assert(!HelixSpanLocal_Pop(&unattached, &got));
        assert(atomic_load_explicit(&pool->overflowCount,
                                    memory_order_acquire) == 0U);
        assert(HelixSpanRingPool_IsEmpty(pool));

        // 1d. `HelixSpanRingPool_Clear` on partially-popped chunk resets
        //     `overflowCount` to 0 and recycles cleanly with `head == tail ==
        //     0`.
        for (uint32_t s = 0U; s < 10U; s++) {
            HelixSpanRingPool_PushOne(pool, 4000U + s);
        }
        for (uint32_t k = 0U; k < 4U; k++) {
            assert(HelixSpanRingPool_TryPopOne(pool, &got));
            assert(got == 4000U + k);
        }
        assert(pool->overflowHead->head == 4U &&
               pool->overflowHead->tail == 10U);
        HelixSpanRingPool_Clear(pool);
        assert(atomic_load_explicit(&pool->overflowCount,
                                    memory_order_acquire) == 0U);
        assert(HelixSpanRingPool_IsEmpty(pool));
        // Reuse recycled chunk and verify `head == 0, tail == 1`.
        HelixSpanRingPool_PushOne(pool, 4999U);
        assert(pool->overflowHead != NULL && pool->overflowHead->head == 0U &&
               pool->overflowHead->tail == 1U);
        assert(HelixSpanRingPool_TryPopOne(pool, &got) && got == 4999U);
        assert(HelixSpanRingPool_IsEmpty(pool));

        // 1e. Concurrent multi-thread stress: 2 producers racing 2 TryPopOne
        //     consumers + 2 HelixSpanLocal_Pop chunk-takeover consumers.
        const uint32_t totalSpans = 2048U;
        _Atomic(uint32_t) *seen = (_Atomic(uint32_t) *)calloc(
            (size_t)totalSpans + 1U, sizeof(_Atomic(uint32_t)));
        assert(seen != NULL);
        for (uint32_t s = 0U; s <= totalSpans; s++) {
            atomic_init(&seen[s], 0U);
        }
        Test124OverflowStressCtx shared;
        memset(&shared, 0, sizeof(shared));
        shared.pool = pool;
        shared.seen = seen;
        atomic_init(&shared.totalConsumed, 0U);
        atomic_init(&shared.producersDone, false);
        shared.totalSpans = totalSpans;

        Test124OverflowProducerArg p0 = {&shared, 1U, totalSpans / 2U + 1U};
        Test124OverflowProducerArg p1 = {&shared, totalSpans / 2U + 1U,
                                         totalSpans + 1U};
        Test124OverflowConsumerArg c0 = {&shared, 0};
        Test124OverflowConsumerArg c1 = {&shared, 1};
        pthread_t threads[6];
        int rc = 0;
        rc |=
            pthread_create(&threads[0], NULL, test124OverflowTryPopFn, &shared);
        rc |=
            pthread_create(&threads[1], NULL, test124OverflowTryPopFn, &shared);
        rc |= pthread_create(&threads[2], NULL, test124OverflowChunkPopFn, &c0);
        rc |= pthread_create(&threads[3], NULL, test124OverflowChunkPopFn, &c1);
        rc |= pthread_create(&threads[4], NULL, test124OverflowProducerFn, &p0);
        rc |= pthread_create(&threads[5], NULL, test124OverflowProducerFn, &p1);
        if (rc != 0) {
            fprintf(stderr, "FAIL [Test 124]: pthread_create failed (rc=%d)\n",
                    rc);
            abort();
        }
        int jrc = 0;
        jrc |= pthread_join(threads[4], NULL);
        jrc |= pthread_join(threads[5], NULL);
        atomic_store_explicit(&shared.producersDone, true,
                              memory_order_release);
        jrc |= pthread_join(threads[0], NULL);
        jrc |= pthread_join(threads[1], NULL);
        jrc |= pthread_join(threads[2], NULL);
        jrc |= pthread_join(threads[3], NULL);
        if (jrc != 0) {
            fprintf(stderr, "FAIL [Test 124]: pthread_join failed (rc=%d)\n",
                    jrc);
            abort();
        }

        assert(atomic_load_explicit(&shared.totalConsumed,
                                    memory_order_acquire) == totalSpans);
        assert(HelixSpanRingPool_IsEmpty(pool));
        for (uint32_t s = 1U; s <= totalSpans; s++) {
            assert(atomic_load_explicit(&seen[s], memory_order_relaxed) == 1U);
        }
        free(seen);
        HelixSpanRingPool_Destroy(pool);
    }

    // -------------------------------------------------------------------------
    // 2. STW (!isConcurrent) relaxed header/slot marking under online Verify +
    //    Checkmark across 0x0F quad, 0x1F quint, 0x15 sparse, >5-ref
    //    refFieldOffsets, SoftReference, and >HELIX_ARRAY_SLICE_THRESHOLD
    //    sliced Object[] (including 4-wide and scalar tails)
    // -------------------------------------------------------------------------
    {
#ifdef USES_COMPACT_CLASS_REF
        extern char __scalanative_class_base[];
        Rtti *quadRtti = (Rtti *)(__scalanative_class_base + 8192);
        Rtti *quintRtti = (Rtti *)(__scalanative_class_base + 8704);
        Rtti *sparseRtti = (Rtti *)(__scalanative_class_base + 7168);
        Rtti *sixRtti = (Rtti *)(__scalanative_class_base + 9216);
        assert(quadRtti != nodeRtti && quadRtti != objArrayRtti &&
               quadRtti != softRefRtti && quintRtti != softRefRtti &&
               sparseRtti != softRefRtti && sixRtti != softRefRtti);
#else
        static Rtti sQuadRtti, sQuintRtti, sSparseRtti, sSixRtti;
        Rtti *quadRtti = &sQuadRtti;
        Rtti *quintRtti = &sQuintRtti;
        Rtti *sparseRtti = &sSparseRtti;
        Rtti *sixRtti = &sSixRtti;
#endif
        memset(quadRtti, 0, sizeof(Rtti));
        memset(quintRtti, 0, sizeof(Rtti));
        memset(sparseRtti, 0, sizeof(Rtti));
        memset(sixRtti, 0, sizeof(Rtti));

        quadRtti->size = (int32_t)sizeof(Test124QuadObj);
        quadRtti->refFieldOffsets = NULL;
        quadRtti->rt.flags = (int32_t)(0x1244U << RTTI_CLASS_KEY_SHIFT) |
                             RTTI_FLAG_HAS_INLINE_REF_MAP |
                             (int32_t)(0x0FU << RTTI_INLINE_REF_SLOT_SHIFT);

        quintRtti->size = (int32_t)sizeof(Test124QuintObj);
        quintRtti->refFieldOffsets = NULL;
        quintRtti->rt.flags = (int32_t)(0x1245U << RTTI_CLASS_KEY_SHIFT) |
                              RTTI_FLAG_HAS_INLINE_REF_MAP |
                              (int32_t)(0x1FU << RTTI_INLINE_REF_SLOT_SHIFT);

        sparseRtti->size = (int32_t)sizeof(Test124QuintObj);
        sparseRtti->refFieldOffsets = NULL;
        sparseRtti->rt.flags = (int32_t)(0x124AU << RTTI_CLASS_KEY_SHIFT) |
                               RTTI_FLAG_HAS_INLINE_REF_MAP |
                               (int32_t)(0x15U << RTTI_INLINE_REF_SLOT_SHIFT);

        static int32_t sixOffsets[8];
        for (int k = 0; k < 6; k++) {
            sixOffsets[k] = (int32_t)(offsetof(Test124SixRefObj, r) +
                                      (size_t)k * sizeof(HelixRef_t));
        }
        sixOffsets[6] = LAST_FIELD_OFFSET;
        sixOffsets[7] = LAST_FIELD_OFFSET;
        sixRtti->size = (int32_t)sizeof(Test124SixRefObj);
        sixRtti->refFieldOffsets = sixOffsets;
        sixRtti->rt.flags = (int32_t)(0x1246U << RTTI_CLASS_KEY_SHIFT);

        for (int i = 0; i < 8; i++) {
            atomic_store_explicit(&test124Roots[i], 0U, memory_order_release);
        }
        scalanative_GC_add_roots(&test124Roots[0], &test124Roots[8]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);

        test124BuildStwMarkGraph(quadRtti, quintRtti, sparseRtti, sixRtti);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();
        for (int cyc = 0; cyc < HELIX_PROMOTION_AGE + 2; cyc++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scrubStackFrame();

        bool prevVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                               memory_order_acquire);
        bool prevCheckmark = atomic_load_explicit(&helixHeap.checkmarkEnabled,
                                                  memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);
        atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                              memory_order_release);

        // Concurrent Old GC (Final-Mark STW runs !isConcurrent) + Full STW
        // (HELIX_TASK_FULL_MARK runs !isConcurrent across all regions).
        assert(HelixCollector_CollectOld(&helixHeap, true));
        test124VerifyStwMarkGraph();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        test124VerifyStwMarkGraph();

        HelixVerify_SetEnabled(&helixHeap, prevVerify);
        atomic_store_explicit(&helixHeap.checkmarkEnabled, prevCheckmark,
                              memory_order_release);
        for (int i = 0; i < 8; i++) {
            atomic_store_explicit(&test124Roots[i], 0U, memory_order_release);
        }
        scalanative_GC_remove_roots(&test124Roots[0], &test124Roots[8]);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // -------------------------------------------------------------------------
    // 3. Exhaustive 4/8-wide + comprehensive 16-wide SIMD/NEON pure-register
    //    bitmask parity across all 6 mask kernels
    // -------------------------------------------------------------------------
    {
        _Static_assert(HELIX_COMPRESSED_HEAP_MIN_ENC > 0U,
                       "Compressed heap min encoding must leave room for "
                       "underflow boundary test");
        const uintptr_t base = (uintptr_t)0x20000000ULL;
        const size_t span = (size_t)0x10000000ULL;
        const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;

        for (uint32_t m4 = 0U; m4 < 16U; m4++) {
            uintptr_t w4[4];
            uint32_t c4[4];
            for (uint32_t k = 0U; k < 4U; k++) {
                bool bit = ((m4 >> k) & 1U) != 0U;
                w4[k] = bit ? (base + (size_t)k * 64U)
                            : ((k & 1U) ? (uintptr_t)0U
                                        : (base + span + (size_t)k * 8U));
                c4[k] = bit ? (minEnc + k * 3U)
                            : ((k == 0U)   ? 0U
                               : (k == 1U) ? (minEnc - 1U)
                               : (k == 2U) ? HELIX_COMPRESSED_STATIC_TAG
                                           : HELIX_COMPRESSED_OFFHEAP_TAG);
            }
            assert(HelixSimd_InHeapMask4(w4, base, span) == m4);
            assert(HelixSimd_InHeapMask4Compressed(c4) == m4);
        }

        for (uint32_t m8 = 0U; m8 < 256U; m8++) {
            uintptr_t w8[8];
            _Atomic(uint64_t) deadA[8];
            _Atomic(uint64_t) deadL[8];
            for (uint32_t k = 0U; k < 8U; k++) {
                bool bit = ((m8 >> k) & 1U) != 0U;
                w8[k] = bit ? (base + (size_t)k * 64U)
                            : ((k & 1U) ? (uintptr_t)0U
                                        : (base + span + (size_t)k * 8U));
                uint64_t lv = 0x0F0F0F0F0F0F0F0FULL;
                uint64_t hiBit = 1ULL << ((k & 1U) ? 63U : (k * 7U));
                uint64_t av = bit ? (lv | hiBit) : (lv & ~(1ULL << k));
                if (bit) {
                    lv &= ~hiBit;
                }
                atomic_init(&deadA[k], av);
                atomic_init(&deadL[k], lv);
            }
            assert(HelixSimd_InHeapMask8(w8, base, span) == m8);
            assert(HelixSimd_DeadAllocMask8(deadA, deadL) == m8);
        }

        static const uint32_t kMasks16[] = {
            0x0000U, 0xFFFFU, 0x5555U, 0xAAAAU, 0x00FFU, 0xFF00U,
            0x0F0FU, 0xF0F0U, 0x1244U, 0x8001U, 0x0180U, 0x7FFEU,
        };
        uint64_t rng16 = 0x51A7F3C9B2E1D407ULL;
        const uint32_t nMasks16 =
            16U + (uint32_t)(sizeof(kMasks16) / sizeof(kMasks16[0])) + 256U;
        for (uint32_t i = 0U; i < nMasks16; i++) {
            uint32_t expM;
            if (i < 16U) {
                expM = 1U << i;
            } else if (i < 16U + (uint32_t)(sizeof(kMasks16) /
                                            sizeof(kMasks16[0]))) {
                expM = kMasks16[i - 16U];
            } else {
                rng16 ^= rng16 << 13;
                rng16 ^= rng16 >> 7;
                rng16 ^= rng16 << 17;
                expM = (uint32_t)(rng16 & 0xFFFFU);
            }
            uint32_t c16[16];
            _Atomic(uint32_t) crdt16[16];
            for (uint32_t k = 0U; k < 16U; k++) {
                bool bit = ((expM >> k) & 1U) != 0U;
                c16[k] = bit ? (minEnc + k * 5U)
                             : ((k & 1U) ? 0U : HELIX_COMPRESSED_STATIC_TAG);
                atomic_init(&crdt16[k], bit ? (1U + k) : 0U);
            }
            assert(HelixSimd_InHeapMask16Compressed(c16) == expM);
            assert(HelixSimd_CrdtNonZeroMask16(crdt16) == expM);
        }
    }

    printf("  [Test 124] PASS (HelixSpanOverflowChunk O(1) head/tail pop & "
           "takeover, STW relaxed mark & 4/8/16-wide SIMD masks OK)\n");
}

void test_continuous_cpu_capacity_and_oversubscription_scaling(void) {
    printf("  [Test 125] Continuous CPU-capacity, container-quota & "
           "oversubscription scaling laws...\n");

    // 1. Pure container quota, CFS throttling & hypervisor steal parsers.
    {
        uint64_t qUs = 0ULL, pUs = 0ULL, thrNs = 0ULL, stealT = 0ULL,
                 totT = 0ULL;
        uint32_t milli = 0U;

        const char *v2Quarter = "25000 100000\n";
        assert(HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
            v2Quarter, strlen(v2Quarter), &qUs, &pUs, &milli));
        assert(qUs == 25000ULL && pUs == 100000ULL && milli == 250U);

        const char *v2Half = "50000 100000\n";
        assert(HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
            v2Half, strlen(v2Half), &qUs, &pUs, &milli));
        assert(milli == 500U);

        const char *v2One = "100000 100000\n";
        assert(HelixMemoryControl_ParseCgroupV2CpuMaxMilli(v2One, strlen(v2One),
                                                           &qUs, &pUs, &milli));
        assert(milli == 1000U);

        const char *v2TwoHalf = "250000 100000\n";
        assert(HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
            v2TwoHalf, strlen(v2TwoHalf), &qUs, &pUs, &milli));
        assert(milli == 2500U);

        const char *v2Tiny = "1000 100000\n";
        assert(HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
            v2Tiny, strlen(v2Tiny), &qUs, &pUs, &milli));
        assert(milli == HELIX_CPU_MILLI_MIN);

        const char *v2Max = "max 100000\n";
        assert(!HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
            v2Max, strlen(v2Max), &qUs, &pUs, &milli));

        const char *v1Q = "25000\n";
        const char *v1P = "100000\n";
        assert(HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
            v1Q, strlen(v1Q), v1P, strlen(v1P), &qUs, &pUs, &milli));
        assert(milli == 250U);

        const char *v1Unl = "-1\n";
        assert(!HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
            v1Unl, strlen(v1Unl), v1P, strlen(v1P), &qUs, &pUs, &milli));

        const char *statV2 =
            "usage_usec 120000\nnr_throttled 3\nthrottled_usec 4200\n";
        assert(HelixMemoryControl_ParseCgroupCpuStatThrottledNs(
            statV2, strlen(statV2), true, &thrNs));
        assert(thrNs == 4200000ULL);

        const char *statV1 = "nr_periods 10\nthrottled_time 7500000\n";
        assert(HelixMemoryControl_ParseCgroupCpuStatThrottledNs(
            statV1, strlen(statV1), false, &thrNs));
        assert(thrNs == 7500000ULL);

        const char *procQuiet = "cpu  500 0 100 1400 0 0 0 0 0 0\n";
        assert(HelixMemoryControl_ParseLinuxProcStatSteal(
            procQuiet, strlen(procQuiet), &stealT, &totT));
        assert(stealT == 0ULL && totT == 2000ULL);

        const char *procCloud = "cpu  200 0 50 500 0 0 0 250 0 0\n";
        assert(HelixMemoryControl_ParseLinuxProcStatSteal(
            procCloud, strlen(procCloud), &stealT, &totT));
        assert(stealT == 250ULL && totT == 1000ULL);
        assert(HelixMemoryControl_ComputeDeltaPermille(stealT, totT, 750U) ==
               250U);

        assert(HelixMemoryControl_ComputeQuotaCpuMilli(4, 250U, true) == 250U);
        assert(HelixMemoryControl_ComputeQuotaCpuMilli(1, 4000U, true) ==
               1000U);
        assert(HelixMemoryControl_ComputeQuotaCpuMilli(4, 250U, false) ==
               4000U);
    }

    // 2. Laws 0-8 continuous mathematical sweeps across [50..64000] mCPU.
    {
        // Law 0: personal-device zero-penalty exact identity & attenuation.
        assert(HelixPolicy_ComputeOversubPenaltyPermille(0U, 0U, 0U) == 0U);
        assert(HelixPolicy_ComputeEffectiveCpuMilli(250U, 0U) == 250U);
        assert(HelixPolicy_ComputeEffectiveCpuMilli(1000U, 0U) == 1000U);
        assert(HelixPolicy_ComputeEffectiveCpuMilli(8000U, 0U) == 8000U);
        assert(HelixPolicy_ComputeEffectiveCpuMilli(2000U, 500U) == 1000U);
        assert(HelixPolicy_ComputeEffectiveCpuMilli(1000U, 999U) == 250U);
        assert(HelixPolicy_ComputeEffectiveCpuMilli(100U, 750U) ==
               HELIX_CPU_MILLI_MIN);

        // Law 0b: 200 permille quiet-device deadband + 500 us noise floor.
        assert(HelixPolicy_ComputeExecutionStarvePermille(400000ULL, 0ULL) ==
               0U);
        assert(HelixPolicy_ComputeExecutionStarvePermille(1000000ULL,
                                                          950000ULL) == 0U);
        assert(HelixPolicy_ComputeExecutionStarvePermille(1000000ULL,
                                                          800000ULL) == 0U);
        assert(HelixPolicy_ComputeExecutionStarvePermille(10000000ULL,
                                                          3000000ULL) == 500U);

        // Law 1: strict 0 busy-spin on <= 1.0c, linear ramp (1.0c..4.0c].
        assert(HelixPolicy_ComputeSpinBudgetNs(50U, 10000ULL, 35000ULL) ==
               0ULL);
        assert(HelixPolicy_ComputeSpinBudgetNs(250U, 10000ULL, 35000ULL) ==
               0ULL);
        assert(HelixPolicy_ComputeSpinBudgetNs(1000U, 10000ULL, 35000ULL) ==
               0ULL);
        assert(HelixPolicy_ComputeSpinBudgetNs(1500U, 10000ULL, 35000ULL) ==
               5000ULL);
        assert(HelixPolicy_ComputeSpinBudgetNs(2000U, 10000ULL, 35000ULL) ==
               10000ULL);
        assert(HelixPolicy_ComputeSpinBudgetNs(3000U, 10000ULL, 35000ULL) ==
               22500ULL);
        assert(HelixPolicy_ComputeSpinBudgetNs(4000U, 10000ULL, 35000ULL) ==
               35000ULL);

        // Law 2: continuous TTSP wait timeout monotonic in yields,
        // anti-monotonic in effectiveCpuMilli.
        static const uint32_t kScales[] = {50U,   250U,  500U,  1000U,  1500U,
                                           2000U, 3000U, 4000U, 16000U, 64000U};
        uint64_t prevT0 = UINT64_MAX;
        uint64_t prevSpin = 0ULL;
        uint64_t prevAssist = 0ULL;
        uint32_t prevStripe = 0U;
        for (size_t i = 0U; i < sizeof(kScales) / sizeof(kScales[0]); i++) {
            uint32_t m = kScales[i];
            uint64_t t0 =
                HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(0U, m);
            uint64_t t2 =
                HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(2U, m);
            assert(t0 >= 50000ULL && t0 <= t2 && t2 <= 160000ULL);
            assert(t0 <= prevT0);
            prevT0 = t0;

            uint64_t sp =
                HelixPolicy_ComputeSpinBudgetNs(m, 10000ULL, 35000ULL);
            assert(sp >= prevSpin);
            prevSpin = sp;

            uint64_t ast = HelixPolicy_ComputeAssistWindowBudgetTicks(
                m, 50000ULL, 12500ULL);
            assert(ast >= prevAssist);
            prevAssist = ast;

            uint32_t sc = HelixPolicy_ComputeCpuStripeCap(m, false);
            assert(sc >= prevStripe && sc >= 1U &&
                   sc <= HELIX_ACTIVE_REGION_STRIPES);
            assert((sc & (sc - 1U)) == 0U);
            prevStripe = sc;
        }

        // Law 3: fractional 0.25c exact 4x GC intensity (no ceil(0.25)=1 bug).
        assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL,
                                                      1U, 250U) == 400U);
        assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL,
                                                      1U, 500U) == 200U);
        assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL,
                                                      1U, 1000U) == 100U);
        assert(HelixPolicy_ComputeGcIntensityPermille(10000000ULL, 100000000ULL,
                                                      2U, 2000U) == 50U);

        // Law 4 & Law 5: assist leaky-bucket window & copy-assist cap.
        assert(HelixPolicy_ComputeAssistWindowBudgetTicks(
                   250U, 50000ULL, 12500ULL) == 12500ULL);
        assert(HelixPolicy_ComputeAssistWindowBudgetTicks(
                   1000U, 50000ULL, 12500ULL) == 50000ULL);
        assert(HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
                   250U, 0U, true) == 1U);
        assert(HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
                   250U, 1U, false) == 0U);
        assert(HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
                   1000U, 1U, false) == 0U);
        assert(HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
                   1250U, 1U, false) == 1U);
        assert(HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
                   2000U, 2U, true) == 0U);
        assert(HelixPolicy_ComputeMaxConcurrentCopyAssistForCpuMilli(
                   2000U, 1U, true) == 1U);

        // Law 6, Law 7 & Law 8.
        assert(HelixPolicy_ComputeCpuStripeCap(250U, false) == 1U);
        assert(HelixPolicy_ComputeCpuStripeCap(1000U, false) == 1U);
        assert(HelixPolicy_ComputeCpuStripeCap(2000U, false) == 2U);
        assert(HelixPolicy_ComputeCpuStripeCap(4000U, false) == 4U);
        assert(!HelixPolicy_ShouldRunStwParallelHelpers(250U, 2, 0, true));
        assert(!HelixPolicy_ShouldRunStwParallelHelpers(1000U, 2, 0, true));
        assert(HelixPolicy_ShouldRunStwParallelHelpers(250U, 1, 2, false));
        assert(!HelixPolicy_ShouldRunStwParallelHelpers(2000U, 1, 0, false));
        assert(HelixPolicy_ShouldRunStwParallelHelpers(2000U, 1, 0, true));
        assert(HelixPolicy_ShouldRunStwParallelHelpers(4000U, 2, 0, false));
        assert(!HelixPolicy_ShouldDeferBackgroundOverhead(0U, 0U, 800U, 350U));
        assert(HelixPolicy_ShouldDeferBackgroundOverhead(10U, 0U, 800U, 350U));
        assert(
            !HelixPolicy_ShouldDeferBackgroundOverhead(10U, 500U, 200U, 350U));
        assert(HelixPolicy_ShouldDeferBackgroundOverhead(0U, 350U, 800U, 350U));

        // Platform continuous millicore thread & spin budgets across all 6
        // OSes.
        for (int k = 0; k < (int)HELIX_PLATFORM_COUNT; k++) {
            const HelixPlatformStrategy *st =
                HelixPlatform_StrategyForKind((HelixPlatformKind)k);
            int n250 = 0, c250 = 0, n1000 = 0, c1000 = 0;
            HelixPlatform_ComputeThreadBudgetForCpuMilli(st, 250U, 1, false, 0,
                                                         0, &n250, &c250);
            HelixPlatform_ComputeThreadBudgetForCpuMilli(st, 1000U, 1, false, 0,
                                                         0, &n1000, &c1000);
            assert(n250 == 1 && c250 == 1);
            assert(n1000 == 1 && c1000 == 1);
            assert(HelixPlatform_WorkerSpinParkNsForCpuMilli(
                       st, false, false, 0, 2, 4, 2000U) == 0ULL);
            assert(HelixPlatform_StwJoinSpinNsForCpuMilli(st, false, false,
                                                          1000U) == 0ULL);
        }
    }

    // 3. Live runtime integration: 0.25 vCPU stripe cap, single-thread STW,
    //    CFS-throttled pretouch deferral, and cross-OS starvation deadband.
    {
        HelixHeap_EnsureThreadCountsResolved(&helixHeap);
        uint32_t savedQuota =
            HelixMemoryControl_QuotaCpuMilli(&helixHeap.memCtrl);
        uint32_t savedPen =
            HelixMemoryControl_OversubPenaltyPermille(&helixHeap.memCtrl);
        uint32_t savedCfs =
            HelixMemoryControl_CfsThrottlePermille(&helixHeap.memCtrl);

        // 3a. Simulate 0.25 vCPU AWS container.
        HelixMemoryControl_SetSyntheticCpuCapacity(&helixHeap, 250U, 0U, 0U);
        assert(HelixMemoryControl_EffectiveCpuMilli(&helixHeap.memCtrl) ==
               250U);
        if (helixHeap.numaNodeCount <= 1U) {
            assert(HelixActivePool_MaxStripesFor(
                       &helixHeap, &helixHeap.activeYoungPool, 1024U) == 1U);
        }
        (void)allocNode(124001ULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(atomic_load_explicit(&helixHeap.lastStwRootWorkers,
                                    memory_order_acquire) == 1U);

        // 3b. Simulate 2.0 vCPU container under 50% oversub + 30% CFS throttle
        //     -> effective 1000 mCPU + Law 8 pretouch deferral across the
        //     entire [120, 1000] permille RAM band (including [120, 349] where
        //     memory-releasing decay bypasses throttling, while speculative
        //     pretouch MUST still defer!).
        HelixMemoryControl_SetSyntheticCpuCapacity(&helixHeap, 2000U, 500U,
                                                   300U);
        assert(HelixMemoryControl_EffectiveCpuMilli(&helixHeap.memCtrl) ==
               1000U);
        assert(HelixPolicy_ShouldDeferBackgroundOverhead(
            300U, 500U, 200U, HELIX_GOOD_NEIGHBOR_FREE_PERMILLE));
        assert(HelixPolicy_ShouldDeferBackgroundOverhead(
            300U, 500U, 349U, HELIX_GOOD_NEIGHBOR_FREE_PERMILLE));
        if (HelixMemoryControl_QueryFreeHostMemPermille(&helixHeap) >=
            HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
            assert(HelixMemoryControl_PretouchStep(&helixHeap, 2U) == 0U);
        }

        // 3c. Cross-OS execution-starvation EWMA: quiet personal device (10%
        //     jitter < 200 permille deadband) keeps penalty at 0; severe 80%
        //     starvation raises penalty and attenuates effectiveCpuMilli.
        HelixMemoryControl_SetSyntheticCpuCapacity(&helixHeap, 4000U, 0U, 0U);
        HelixMemoryControl_ObservePhaseEfficiency(&helixHeap, 10000000ULL,
                                                  9000000ULL, 1);
        assert(HelixMemoryControl_OversubPenaltyPermille(&helixHeap.memCtrl) ==
               0U);
        assert(HelixMemoryControl_EffectiveCpuMilli(&helixHeap.memCtrl) ==
               4000U);

        HelixMemoryControl_ObservePhaseEfficiency(&helixHeap, 10000000ULL,
                                                  2000000ULL, 1);
        assert(HelixMemoryControl_OversubPenaltyPermille(&helixHeap.memCtrl) >
               0U);
        assert(HelixMemoryControl_EffectiveCpuMilli(&helixHeap.memCtrl) <
               4000U);

        // Restore live host capacity cleanly for subsequent tests.
        HelixMemoryControl_SetSyntheticCpuCapacity(&helixHeap, savedQuota,
                                                   savedPen, savedCfs);
    }

    printf("  [Test 125] PASS (continuous 50m..64000m CPU capacity, container "
           "quota, oversubscription & quiet-host deadband OK)\n");
}

void test_elastic_square_wave_pacing_membalancer_pi_and_redline_snapback(void) {
    printf("  [Test 127] Elastic square-wave pulse pacing, MemBalancer PI, "
           "Redline 1:1 backpressure & <=99%% snap-back...\n");

    // 1. Exact 64-bit integer square root & square-root MemBalancer scaling.
    {
        assert(HelixPolicy_Isqrt64(0ULL) == 0ULL);
        assert(HelixPolicy_Isqrt64(1ULL) == 1ULL);
        assert(HelixPolicy_Isqrt64(15ULL) == 3ULL);
        assert(HelixPolicy_Isqrt64(16ULL) == 4ULL);
        assert(HelixPolicy_Isqrt64(UINT64_MAX) == 0xFFFFFFFFULL);

        uint32_t mb1 = HelixPolicy_ComputeMemBalancerBaseRegions(
            64U, (uint64_t)16ULL << 20, (uint64_t)1024ULL << 20, 100U, 8U, 16U);
        uint32_t mb4 = HelixPolicy_ComputeMemBalancerBaseRegions(
            64U, (uint64_t)64ULL << 20, (uint64_t)1024ULL << 20, 100U, 8U, 16U);
        uint32_t mb16 = HelixPolicy_ComputeMemBalancerBaseRegions(
            64U, (uint64_t)256ULL << 20, (uint64_t)1024ULL << 20, 100U, 8U,
            16U);
        assert(mb1 < mb4 && mb4 < mb16);
        uint32_t h1 = mb1 - (64U + 8U + 16U);
        uint32_t h4 = mb4 - (64U + 8U + 16U);
        uint32_t h16 = mb16 - (64U + 8U + 16U);
        assert(h1 == 25U && h4 == 50U && h16 == 101U);

        // Large-heap 64x64->128 exact mul-div monotonicity witness: when
        // `liveSq * r > UINT64_MAX`, `sqrtHeadroom` must rise cleanly from
        // `4096` to `5792` instead of collapsing to `0`.
        uint32_t mbBig256 = HelixPolicy_ComputeMemBalancerBaseRegions(
            8192U, (uint64_t)256ULL << 20, (uint64_t)10ULL << 30, 100U, 8U,
            16U);
        uint32_t mbBig512 = HelixPolicy_ComputeMemBalancerBaseRegions(
            8192U, (uint64_t)512ULL << 20, (uint64_t)10ULL << 30, 100U, 8U,
            16U);
        assert(mbBig256 == (8192U + 4096U + 8U + 16U));
        assert(mbBig512 == (8192U + 5792U + 8U + 16U));

        // Exact ceil(diff / 8) decay parity across non-multiples of 8 and
        // `UINT64_MAX` (matches `HelixElasticPacing.{lean,tla}` with zero
        // kink).
        HelixPulseEnvelope ceilEnv = {19ULL, 0U, 0U};
        HelixPolicy_UpdatePulseEnvelope(&ceilEnv, 10ULL, 3U, 800U, 240U);
        assert(ceilEnv.envRateBps == 17ULL && ceilEnv.holdTicks == 0U);
        HelixPulseEnvelope maxDecayEnv = {UINT64_MAX, 0U, 0U};
        HelixPolicy_UpdatePulseEnvelope(&maxDecayEnv, 0ULL, 3U, 800U, 240U);
        assert(maxDecayEnv.envRateBps == (UINT64_MAX - (1ULL << 61)));
    }

    // 2. Post-idle active burst window (zero 300x idle dilution) + fast-attack
    // /
    //    peak-hold / host-pressure-collapse pulse envelope.
    {
        uint64_t actNs = HelixPolicy_ActiveBurstElapsedNs(
            30100000000ULL, 1000000ULL, 30000000000ULL, 100000ULL);
        assert(actNs == 100000000ULL);

        HelixPulseEnvelope env = {0ULL, 0U, 0U};
        const uint64_t pulse200 = (uint64_t)2000ULL << 20;
        HelixPolicy_UpdatePulseEnvelope(&env, pulse200,
                                        HELIX_PULSE_DEFAULT_HOLD_TICKS, 600U,
                                        HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
        assert(env.envRateBps == ((pulse200 * 3ULL) >> 2));
        assert(env.holdTicks == 3U);

        HelixPolicy_UpdatePulseEnvelope(&env, pulse200,
                                        HELIX_PULSE_DEFAULT_HOLD_TICKS, 600U,
                                        HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
        assert(env.envRateBps >= ((pulse200 * 15ULL) >> 4));
        uint64_t heldPeak = env.envRateBps;

        // Inter-pulse valley holds envelope across 3 ticks when host RAM >=
        // 24%.
        HelixPolicy_UpdatePulseEnvelope(&env, 0ULL,
                                        HELIX_PULSE_DEFAULT_HOLD_TICKS, 600U,
                                        HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
        assert(env.envRateBps == heldPeak && env.holdTicks == 2U);

        // Host RAM pressure (< 24%) collapses holdTicks to 0 immediately.
        HelixPolicy_UpdatePulseEnvelope(&env, 0ULL,
                                        HELIX_PULSE_DEFAULT_HOLD_TICKS, 120U,
                                        HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
        assert(env.holdTicks == 0U && env.envRateBps < heldPeak);
    }

    // 3. Anti-windup PI saturation freeze, Redline 1000-permille micro-CSet,
    //    global reclaimProgressEpoch Full-STW suppression & 2-cycle scar
    //    healing.
    {
        int32_t piInt = 0;
        for (int k = 0; k < 12; k++) {
            uint32_t sm = HelixPolicy_StepElasticSoftMaxPi(&piInt, 220U, 32U,
                                                           256U, 400U, 50U);
            assert(sm == 256U);
        }
        assert(piInt == 0); // zero positive windup overhang at ceiling

        HelixPressureZone zGreen =
            HelixPolicy_ClassifyPressureZone(80U, 8U, 24U, 64U);
        HelixPressureZone zYellow =
            HelixPolicy_ClassifyPressureZone(20U, 8U, 24U, 0U);
        HelixPressureZone zRed =
            HelixPolicy_ClassifyPressureZone(14U, 8U, 24U, 0U);
        assert(zGreen == HELIX_PRESSURE_GREEN);
        assert(zYellow == HELIX_PRESSURE_YELLOW);
        assert(zRed == HELIX_PRESSURE_REDLINE);
        assert(HelixPolicy_ComputeElasticYoungCSetCap(zRed, 14U, 8U, 150U) ==
               6U);
        assert(HelixPolicy_ComputeMemoryPressurePermille(256U, 256U, 8U, 8U) ==
               1000U);

        HelixAllocEscalationInput escIn = {
            .entryOldTarget = 4ULL,
            .curOldGcCount = 5ULL,
            .stalls = 32U,
            .activeStripes = 4U,
            .oldR = 128U,
            .gcActiveOrPending = 1U,
            .forcedOldThisAlloc = 1U,
            .hasUsableRecycledGaps = 0U,
            .repeatedZeroReclaimOld = 2U,
        };
        assert(HelixPolicy_ChooseElasticAllocEscalation(&escIn, 10ULL, 12ULL) ==
               HELIX_ESCALATE_STALL_NORMAL);
        assert(HelixPolicy_ChooseElasticAllocEscalation(&escIn, 10ULL, 10ULL) ==
               HELIX_ESCALATE_FULL_STW);

        uint32_t streak = 0U;
        uint32_t instPm = 0U;
        uint64_t ewma = 450ULL;
        uint64_t peak = 900ULL;
        const size_t regSz = (size_t)256U << 10;
        for (int cyc = 0; cyc < 4; cyc++) {
            HelixPolicy_UpdateYoungSurvivalMetricsElastic(
                8ULL + (uint64_t)cyc, ewma, peak, &streak, 0U, 16U, regSz,
                (16ULL * (uint64_t)regSz * 40ULL) / 1000ULL, 0U, 0ULL, &instPm,
                &ewma, &peak);
        }
        assert(streak == 4U && peak <= 135ULL);
    }

    // 4. Live runtime multi-pulse allocation -> reclaimProgressEpoch monotonic
    //    advance, 1-ns memory pressure gauge & clean sub-ms STW recovery.
    {
        uint64_t epBefore = atomic_load_explicit(
            &helixHeap.reclaimProgressEpoch, memory_order_acquire);
        uint64_t fullBefore =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        for (int wave = 0; wave < 2; wave++) {
            for (int i = 0; i < 512; i++) {
                assert(allocNode(127000ULL + (uint64_t)(wave * 1024 + i)) !=
                       NULL);
            }
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
            scrubStackFrame();
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        uint64_t epAfter = atomic_load_explicit(&helixHeap.reclaimProgressEpoch,
                                                memory_order_acquire);
        uint64_t fullAfter =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        uint32_t livePressPm = scalanative_GC_get_memory_pressure_permille();
        assert(epAfter > epBefore);
        assert(fullAfter == fullBefore);
        assert(livePressPm <= 1000U);

        // Single-thread fallback Young evac path (`HELIX_WORKER_ID_FALLBACK`
        // when `taskDispatchLock` is held by Old Phase 1/3) must publish fresh
        // `lastYoungCycleCardsScanned` for `[HELIX_DIAG_YC]` while leaving
        // parallel-dispatch `lastYoungCardTotalScanned` untouched.
        atomic_store_explicit(&helixHeap.lastYoungCardTotalScanned,
                              (size_t)999999U, memory_order_release);
        atomic_store_explicit(&helixHeap.lastYoungCycleCardsScanned,
                              (size_t)888888U, memory_order_release);
        helixHeap.youngCardLimit = 0U;
        atomic_store_explicit(&helixHeap.youngCardCursor, 0U,
                              memory_order_release);
        HelixCollector_ExecuteWorkerTask(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                                         HELIX_TASK_YOUNG_EVAC);
        assert(atomic_load_explicit(&helixHeap.lastYoungCycleCardsScanned,
                                    memory_order_acquire) == 0U);
        assert(atomic_load_explicit(&helixHeap.lastYoungCardTotalScanned,
                                    memory_order_acquire) == (size_t)999999U);
    }

    printf("  [Test 127] PASS (elastic square-wave pulse pacing, MemBalancer "
           "PI, Redline zero-abort CSet, reclaimProgressEpoch & <=99%% "
           "snap-back OK)\n");
}

static NOINLINE void t128AllocHolderAndLeaves(_Atomic(uintptr_t) *holdRoot,
                                              uint32_t nSlots, size_t elemSz) {
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nSlots, sizeof(HelixRef_t));
    assert(holder != NULL);
    helixStoreRef(holdRoot, holder);
    for (uint32_t i = 0U; i < nSlots; i++) {
        ArrayHeader *leaf = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, elemSz, 1U);
        assert(leaf != NULL);
        ((uint8_t *)(leaf + 1))[0] = (uint8_t)(i & 0xFFU);
        ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holdRoot);
        helixStoreRef(&((HelixAtomicRef_t *)(hCur + 1))[i], leaf);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungLeafPool);
}

static NOINLINE void t128DropHalfPerRegion(_Atomic(uintptr_t) *holdRoot,
                                           uint32_t nSlots) {
    uint32_t seenInRegion[512];
    memset(seenInRegion, 0, sizeof(seenInRegion));
    ArrayHeader *hOld = (ArrayHeader *)helixLoadRef(holdRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hOld + 1);
    for (uint32_t i = 0U; i < nSlots; i++) {
        void *elem = helixLoadRef(&slots[i]);
        if (elem == NULL) {
            continue;
        }
        uint32_t rid = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)elem);
        if (rid < 512U && (seenInRegion[rid]++ & 1U) == 1U) {
            helixStoreRef(&slots[i], NULL);
        }
    }
}

void test_elastic_pulse_cross_review_container_and_proportional_redline(void) {
    printf("  [Test 128] Elastic cross-review fixes, container-unified hold "
           "floor, scale-invariant burst growth & proportional Redline...\n");

    // 1. Strict-rise pulse envelope: zero-promotion steady state (`0 == 0`)
    //    must NEVER re-arm `holdTicks` (fixes permanent shrink lockout), and
    //    valley ticks decrement strictly once per step.
    {
        HelixPulseEnvelope zeroEnv = {0ULL, 0U, 0U};
        HelixPolicy_UpdatePulseEnvelope(&zeroEnv, 0ULL,
                                        HELIX_PULSE_DEFAULT_HOLD_TICKS, 800U,
                                        HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
        assert(zeroEnv.envRateBps == 0ULL && zeroEnv.holdTicks == 0U);

        // Flat equal rate (`peak == peak`) decrements holdTicks cleanly rather
        // than pinning holdTicks at 3 forever.
        HelixPulseEnvelope flatEnv = {(uint64_t)500ULL << 20, 3U, 0U};
        HelixPolicy_UpdatePulseEnvelope(&flatEnv, (uint64_t)500ULL << 20, 3U,
                                        800U,
                                        HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE);
        assert(flatEnv.envRateBps == ((uint64_t)500ULL << 20));
        assert(flatEnv.holdTicks == 2U);

        // Decoupled container cgroup pulse-hold floor (120 permille < 150
        // permille default container reserve): preserves peak hold at 250
        // permille free container RAM (75% occupancy) and collapses immediately
        // below 120 permille (e.g. 100 permille genuine cgroup OOM pressure).
        HelixPulseEnvelope cgHoldEnv = {(uint64_t)1000ULL << 20, 3U, 0U};
        HelixPolicy_UpdatePulseEnvelope(&cgHoldEnv, 0ULL, 3U, 250U,
                                        HELIX_PULSE_HOLD_CGROUP_FREE_PERMILLE);
        assert(cgHoldEnv.holdTicks == 2U &&
               cgHoldEnv.envRateBps == ((uint64_t)1000ULL << 20));
        HelixPolicy_UpdatePulseEnvelope(&cgHoldEnv, 0ULL, 3U, 100U,
                                        HELIX_PULSE_HOLD_CGROUP_FREE_PERMILLE);
        assert(cgHoldEnv.holdTicks == 0U &&
               cgHoldEnv.envRateBps < ((uint64_t)1000ULL << 20));

        // 100-tick steady plateau + step-up convergence from 0: exact ceiling
        // step (`inst - (diff >> 2)`) reaches `env == inst` and expires
        // `holdTicks` to 0 instead of stalling at `inst - 1`.
        HelixPulseEnvelope steady100 = {0ULL, 0U, 0U};
        for (int t = 0; t < 100; t++) {
            HelixPolicy_UpdatePulseEnvelope(
                &steady100, 100000000ULL, 3U, 800U,
                HELIX_PULSE_HOLD_HOST_FREE_PERMILLE);
        }
        assert(steady100.envRateBps == 100000000ULL &&
               steady100.holdTicks == 0U);
        for (int t = 0; t < 100; t++) {
            HelixPolicy_UpdatePulseEnvelope(
                &steady100, 200000000ULL, 3U, 800U,
                HELIX_PULSE_HOLD_HOST_FREE_PERMILLE);
        }
        assert(steady100.envRateBps == 200000000ULL &&
               steady100.holdTicks == 0U);
        HelixPulseEnvelope tiny1 = {0ULL, 0U, 0U};
        for (int t = 0; t < 10; t++) {
            HelixPolicy_UpdatePulseEnvelope(
                &tiny1, 1ULL, 3U, 800U, HELIX_PULSE_HOLD_HOST_FREE_PERMILLE);
        }
        assert(tiny1.envRateBps == 1ULL && tiny1.holdTicks == 0U);
    }

    // 2. Dimensionally exact multi-core & fractional-vCPU Stall-Inclusive TCP:
    //    100% stall across all mutators registers as exact 1000 permille across
    //    0.25c, 1c, 8c, 32c, and oversubscribed 32t-on-4c (no double-divide).
    {
        const uint64_t wall10ms = 10000000ULL;
        const struct {
            size_t muts;
            uint32_t cpuMilli;
        } cases[] = {
            {1U, 250U},  {4U, 250U},    {1U, 1000U},  {4U, 4000U},
            {8U, 8000U}, {32U, 32000U}, {32U, 4000U}, {64U, 4000U},
        };
        for (size_t i = 0U; i < sizeof(cases) / sizeof(cases[0]); i++) {
            uint64_t fullStall = wall10ms * (uint64_t)cases[i].muts;
            uint64_t halfStall = (wall10ms / 2ULL) * (uint64_t)cases[i].muts;
            uint64_t tcpFull = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
                0ULL, fullStall, cases[i].muts, cases[i].cpuMilli);
            uint64_t tcpHalf = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
                0ULL, halfStall, cases[i].muts, cases[i].cpuMilli);
            uint32_t pmFull = HelixPolicy_ComputeGcIntensityPermille(
                tcpFull, wall10ms, cases[i].muts, cases[i].cpuMilli);
            uint32_t pmHalf = HelixPolicy_ComputeGcIntensityPermille(
                tcpHalf, wall10ms, cases[i].muts, cases[i].cpuMilli);
            assert(pmFull == 1000U);
            assert(pmHalf >= 499U && pmHalf <= 501U);
        }
    }

    // 3. MemBalancer UINT64_MAX promo saturation (zero wraparound), tightened
    //    ceiling memory pressure gauge, tiny-heap 2-region micro-CSet scar
    //    healing, and byte/consMark-proportional Redline slice sizing.
    {
        uint32_t satMb = HelixPolicy_ComputeMemBalancerBaseRegions(
            64U, UINT64_MAX, (uint64_t)256ULL << 20, 100U, 8U, 16U);
        assert(satMb > 64U + 8U + 16U);

        // Tightened ceiling (maxEff < committed): 60 used / 80 cap = 750pm,
        // 83 used / 80 cap = 1000pm.
        assert(HelixPolicy_ComputeMemoryPressurePermille(100U, 80U, 40U, 8U) ==
               750U);
        assert(HelixPolicy_ComputeMemoryPressurePermille(100U, 80U, 17U, 8U) ==
               1000U);

        // Tight 2-region micro-CSet heals peak survival scar in 2 clean cycles.
        uint32_t streak = 0U;
        uint32_t instPm = 0U;
        uint64_t ewma = 400ULL;
        uint64_t peak = 900ULL;
        const size_t regSz = (size_t)256U << 10;
        for (int c = 0; c < 2; c++) {
            HelixPolicy_UpdateYoungSurvivalMetricsElastic(
                6ULL + (uint64_t)c, ewma, peak, &streak, 0U, 2U, regSz,
                (2ULL * (uint64_t)regSz * 50ULL) / 1000ULL, 0U, 0ULL, &instPm,
                &ewma, &peak);
        }
        assert(streak == 2U && peak < 500ULL);

        // Proportional Redline slices: scales with allocBytes, deep Redline,
        // and high consMark.
        assert(HelixPolicy_ComputeRedlinePaceSlices(16384U, 16U, 8U, 250U) ==
               1U);
        assert(HelixPolicy_ComputeRedlinePaceSlices(65536U, 16U, 8U, 250U) ==
               2U);
        assert(HelixPolicy_ComputeRedlinePaceSlices(131072U, 16U, 8U, 250U) ==
               4U);
        assert(HelixPolicy_ComputeRedlinePaceSlices(131072U, 10U, 8U, 250U) ==
               8U);
        assert(HelixPolicy_ComputeRedlinePaceSlices(524288U, 16U, 8U, 250U) ==
               16U);
        assert(HelixPolicy_ComputeRedlinePaceSlices(524288U, 10U, 8U, 250U) ==
               32U);
        assert(HelixPolicy_ComputeRedlinePaceSlices(32768U, 16U, 8U, 800U) ==
               2U);
    }

    // 4. Scale-invariant relative burst growth (<=500ms heap turnover):
    //    - 64M heap @ 160 MiB/s (> 128 MiB/s floor) fast-attacks +50%;
    //    - 16G heap @ 1.2 GiB/s (< 2 GiB/s ceil) stays steady +25%;
    //    - 16G heap @ 2.5 GiB/s adds bounded 256 MiB bonus over steady +25%;
    //    - Steady +25% clamps cleanly to softMaxCeiling when cur < ceiling.
    {
        HelixGrowInput g64 = {
            .curCommitted = 256U,
            .softMaxRegions = 256U,
            .softMaxCeiling = 1024U,
            .maxRegions = 1024U,
            .regionSize = (size_t)256U << 10,
            .youngGcCount = 10ULL,
            .youngAllocRateBps = (uint64_t)160ULL << 20,
            .freeHostMemPermille = 700U,
            .epsilonMode = 0U,
        };
        assert(HelixMemoryControl_ComputeGrowRegions(&g64) == 128U); // +50%

        HelixGrowInput gClamp = g64;
        gClamp.curCommitted = 250U;
        gClamp.softMaxRegions = 250U;
        gClamp.softMaxCeiling = 260U;
        gClamp.youngAllocRateBps = (uint64_t)1ULL << 20; // steady branch
        assert(HelixMemoryControl_ComputeGrowRegions(&gClamp) == 10U);

        HelixGrowInput g16g = {
            .curCommitted = 2048U,
            .softMaxRegions = 2048U,
            .softMaxCeiling = 4096U,
            .maxRegions = 4096U,
            .regionSize = (size_t)8U << 20,
            .youngGcCount = 10ULL,
            .youngAllocRateBps = (uint64_t)1200ULL << 20,
            .freeHostMemPermille = 700U,
            .epsilonMode = 0U,
        };
        assert(HelixMemoryControl_ComputeGrowRegions(&g16g) == 512U); // +25%
        g16g.youngAllocRateBps = (uint64_t)2560ULL << 20;
        assert(HelixMemoryControl_ComputeGrowRegions(&g16g) ==
               544U); // +25% + 256 MiB cap bonus (strictly > steady +25%)
    }

    // 5. Live runtime mixed small + Humongous pulse: directOldBurstStartNs,
    //    independent hold-tick release on idle ticks, EffectiveMaxRegions, and
    //    decoupled PulseHoldFloorPermille.
    {
        uint32_t floorPm =
            HelixMemoryControl_PulseHoldFloorPermille(&helixHeap);
        assert(floorPm == HELIX_PULSE_HOLD_HOST_FREE_PERMILLE ||
               floorPm == HELIX_PULSE_HOLD_CGROUP_FREE_PERMILLE);
        assert(HELIX_PULSE_HOLD_CGROUP_FREE_PERMILLE ==
               HELIX_GOOD_NEIGHBOR_FREE_PERMILLE);
        assert(HelixHeap_EffectiveMaxRegions(&helixHeap) <=
               helixHeap.maxRegions);
        assert(HelixHeap_EffectiveMaxRegions(&helixHeap) > 0U);

        // Verify independent promo/alloc hold counters decay cleanly to 0 on
        // idle ticks with zero permanent lockout.
        atomic_store_explicit(&helixHeap.memCtrl.promoHoldTicks, 2U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.memCtrl.allocHoldTicks, 2U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.memCtrl.pulseHoldTicks, 2U,
                              memory_order_relaxed);
        HelixMemoryControl_OnIdleTick(&helixHeap);
        HelixMemoryControl_OnIdleTick(&helixHeap);
        assert(HelixMemoryControl_PulseHoldTicks(&helixHeap.memCtrl) == 0U);
        assert(atomic_load_explicit(&helixHeap.memCtrl.promoHoldTicks,
                                    memory_order_relaxed) == 0U);
        assert(atomic_load_explicit(&helixHeap.memCtrl.allocHoldTicks,
                                    memory_order_relaxed) == 0U);

        // Exercise Humongous + small mixed wave and verify
        // directOldBurstStartNs gets stamped and cleared cleanly across Young
        // GC without Full STW.
        uint64_t fullBefore =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        size_t humLen = (helixHeap.regionSize * 3U) / 2U;
        void *humArr = scalanative_GC_alloc_array(byteArrayRtti, humLen, 1U);
        assert(humArr != NULL);
        for (int i = 0; i < 256; i++) {
            assert(allocNode(128000ULL + (uint64_t)i) != NULL);
        }
        humArr = NULL;
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(atomic_load_explicit(&helixHeap.directOldBurstStartNs,
                                    memory_order_acquire) == 0ULL);
        assert(atomic_load_explicit(&helixHeap.fullGcCount,
                                    memory_order_acquire) == fullBefore);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 6. Redline Quiescent Relief: if mutators stop allocating at >= 900
    //    permille (e.g. `GCDiagnostics.isMemoryRedline(900)` admission
    //    shedding) while dead garbage holds the heap in Redline, `oldBgThread`
    //    must perform one bounded quiescent relief sweep (~250 ms) and latch so
    //    the service un-sheds automatically without idle spinning.
    {
        // Ensure `oldBgThread` is running and quiescent before arming Redline.
        HelixHeap_RequestAsyncGC(&helixHeap, false, true);
        for (int w = 0; w < 2000; w++) {
            scalanative_GC_yield();
            bool active = atomic_load_explicit(&helixHeap.bgOldRunning,
                                               memory_order_acquire) ||
                          atomic_load_explicit(&helixHeap.bgRequestOld,
                                               memory_order_acquire) ||
                          atomic_load_explicit(&helixHeap.oldGcActive,
                                               memory_order_acquire) ||
                          atomic_load_explicit(&helixHeap.youngGcActive,
                                               memory_order_acquire);
            if (!active && atomic_load_explicit(&helixHeap.oldBgInitState,
                                                memory_order_acquire) ==
                               HELIX_BG_RUNNING) {
                break;
            }
            struct timespec ts = {0, 2000000};
            nanosleep(&ts, NULL);
        }
        assert(atomic_load_explicit(&helixHeap.oldBgInitState,
                                    memory_order_acquire) == HELIX_BG_RUNNING);

        // Allocate 3 dead Young regions without triggering Young GC.
        size_t chunkSz = helixHeap.regionSize / 4U;
        if (chunkSz < 16384U) {
            chunkSz = 16384U;
        }
        for (int i = 0; i < 3; i++) {
            (void)scalanative_GC_alloc_array(byteArrayRtti, chunkSz, 1U);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        }
        scrubStackFrame();

        uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t freeNow = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                memory_order_acquire);
        uint32_t usedNow = (commNow > freeNow) ? (commNow - freeNow) : 0U;
        uint32_t tightCeil = usedNow;
        if (tightCeil >= 2U && tightCeil < helixHeap.maxRegions) {
            uint32_t prevSoftCeil = atomic_load_explicit(
                &helixHeap.memCtrl.softMaxCeilingRegions, memory_order_acquire);
            atomic_store_explicit(&helixHeap.redlineReliefLatched, false,
                                  memory_order_release);
            atomic_store_explicit(&helixHeap.memCtrl.softMaxCeilingRegions,
                                  tightCeil, memory_order_release);
            assert(scalanative_GC_get_memory_pressure_permille() >= 900U);

            uint64_t gcBefore = atomic_load_explicit(&helixHeap.youngGcCount,
                                                     memory_order_acquire) +
                                atomic_load_explicit(&helixHeap.oldGcCount,
                                                     memory_order_acquire);
            // Wake `oldBgThread` once from idle sleep so it observes Redline
            // and arms its 250 ms quiescent debounce timer.
            helix_mutex_lock(&helixHeap.bgLock);
            helix_cond_signal(&helixHeap.oldBgWakeCond);
            helix_mutex_unlock(&helixHeap.bgLock);

            bool relieved = false;
            for (int w = 0; w < 300; w++) {
                scalanative_GC_yield();
                uint64_t gcNow = atomic_load_explicit(&helixHeap.youngGcCount,
                                                      memory_order_acquire) +
                                 atomic_load_explicit(&helixHeap.oldGcCount,
                                                      memory_order_acquire);
                bool latched = atomic_load_explicit(
                    &helixHeap.redlineReliefLatched, memory_order_acquire);
                uint32_t pressNow =
                    scalanative_GC_get_memory_pressure_permille();
                if (gcNow > gcBefore && (latched || pressNow < 900U)) {
                    relieved = true;
                    break;
                }
                struct timespec ts = {0, 10000000};
                nanosleep(&ts, NULL);
            }
            assert(relieved);

            // Restore ceiling and wait for any active bg GC to settle cleanly.
            atomic_store_explicit(&helixHeap.memCtrl.softMaxCeilingRegions,
                                  prevSoftCeil, memory_order_release);
            atomic_store_explicit(&helixHeap.redlineReliefLatched, false,
                                  memory_order_release);
            for (int w = 0; w < 1000; w++) {
                scalanative_GC_yield();
                if (!atomic_load_explicit(&helixHeap.youngGcActive,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&helixHeap.oldGcActive,
                                          memory_order_acquire)) {
                    break;
                }
                struct timespec ts = {0, 2000000};
                nanosleep(&ts, NULL);
            }
        }

        // Fixed-cap `free + grow < 2` partially-live Old Redline escape test:
        // when `freeRegionCount == 1` and `grow == 0` with every Old region
        // partially live (~25% live + ~75% dead, zero 0%-live empty regions),
        // concurrent Old Phase 4 early-exits (`preCheckFree + preCheckGrow <
        // 2`). Quiescent Redline relief must execute one last-resort Full STW
        // compaction before latching, freeing sparse Old regions and breaking
        // out of Redline (`pressure < 900`) instead of permanently latching
        // admission shedding.
        if (helixHeap.maxRegions >= 64U && helixHeap.maxRegions <= 512U &&
            helixHeap.regionSize >= 65536U) {
            static _Atomic(uintptr_t) t128HoldRoot = 0;
            scalanative_GC_add_roots(&t128HoldRoot, &t128HoldRoot + 1);
            (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

            const uint32_t nSlots = 320U;
            size_t elemSz = (helixHeap.regionSize / 8U) - 512U;
            if (elemSz > 30720U) {
                elemSz = 30720U;
            }
            if (elemSz < 4096U) {
                elemSz = 4096U;
            }
            t128AllocHolderAndLeaves(&t128HoldRoot, nSlots, elemSz);
            scrubStackFrame();
            // Promote all alternating `(keep, drop)` cohorts into Old regions.
            uint32_t promoRounds = (uint32_t)helixHeap.maxPromotionAge + 2U;
            if (promoRounds < 4U) {
                promoRounds = 4U;
            }
            for (uint32_t r = 0U; r < promoRounds; r++) {
                (void)HelixCollector_CollectYoung(&helixHeap, true);
            }
            // Drop every second object inside each promoted Old region so
            // every Old region stays ~50% live + ~50% dead (and any single-
            // object tail region stays live) with zero 0%-live empty regions.
            t128DropHalfPerRegion(&t128HoldRoot, nSlots);
            scrubStackFrame();
            (void)HelixCollector_CollectYoung(&helixHeap, true);

            // Commit to `maxRegions` (grow == 0) and reserve free regions down
            // to `free == 1` so `preCheckFree + preCheckGrow == 1 < 2`.
            uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
            if (commNow < helixHeap.maxRegions) {
                (void)HelixHeap_TryGrow(&helixHeap,
                                        helixHeap.maxRegions - commNow);
            }
            uint32_t heldIds[512];
            uint32_t heldCount = 0U;
            while (atomic_load_explicit(&helixHeap.freeRegionCount,
                                        memory_order_acquire) > 1U &&
                   heldCount < 512U) {
                HelixRegion *resR = HelixHeap_AllocRegion(
                    &helixHeap, HELIX_REGION_RESERVED, 0U, true);
                if (resR == NULL) {
                    break;
                }
                heldIds[heldCount++] = resR->id;
            }
            uint32_t oldCnt = atomic_load_explicit(&helixHeap.oldRegionCount,
                                                   memory_order_acquire);
            assert(HelixHeap_CommittedRegions(&helixHeap) ==
                   helixHeap.maxRegions);
            assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                        memory_order_acquire) <= 1U);
            assert(oldCnt >= 24U);
            {
                // Concurrent Old alone cannot enter Phase 4 at `free+grow < 2`.
                (void)HelixCollector_CollectOld(&helixHeap, true);
                assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                            memory_order_acquire) <= 1U);
                assert(scalanative_GC_get_memory_pressure_permille() >= 900U);

                atomic_store_explicit(&helixHeap.redlineReliefLatched, false,
                                      memory_order_release);
                uint64_t fullBefore = atomic_load_explicit(
                    &helixHeap.fullGcCount, memory_order_acquire);
                helix_mutex_lock(&helixHeap.bgLock);
                helix_cond_signal(&helixHeap.oldBgWakeCond);
                helix_mutex_unlock(&helixHeap.bgLock);

                bool escaped = false;
                for (int w = 0; w < 1000; w++) {
                    scalanative_GC_yield();
                    uint64_t fullNow = atomic_load_explicit(
                        &helixHeap.fullGcCount, memory_order_acquire);
                    uint32_t freeAfter = atomic_load_explicit(
                        &helixHeap.freeRegionCount, memory_order_acquire);
                    uint32_t pressAfter =
                        scalanative_GC_get_memory_pressure_permille();
                    if (fullNow > fullBefore && freeAfter > 1U &&
                        pressAfter < 900U) {
                        escaped = true;
                        break;
                    }
                    struct timespec ts = {0, 10000000};
                    nanosleep(&ts, NULL);
                }
                assert(escaped);
                assert(!atomic_load_explicit(&helixHeap.redlineReliefLatched,
                                             memory_order_acquire));
            }

            // Release all reserved test regions and restore clean heap state.
            for (uint32_t k = 0U; k < heldCount; k++) {
                HelixHeap_FreeRegion(&helixHeap, heldIds[k]);
            }
            helixStoreRef(&t128HoldRoot, NULL);
            scalanative_GC_remove_roots(&t128HoldRoot, &t128HoldRoot + 1);
            scrubStackFrame();
            (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
            for (int w = 0; w < 1000; w++) {
                scalanative_GC_yield();
                if (!atomic_load_explicit(&helixHeap.youngGcActive,
                                          memory_order_acquire) &&
                    !atomic_load_explicit(&helixHeap.oldGcActive,
                                          memory_order_acquire)) {
                    break;
                }
                struct timespec ts = {0, 2000000};
                nanosleep(&ts, NULL);
            }
        }
    }
#endif

    printf(
        "  [Test 128] PASS (zero-promo non-lockout, exact multi-core/0.25c "
        "stall TCP, cgroup hold floor, scale-invariant burst, proportional "
        "Redline & quiescent Redline relief + Full-STW deadlock escape OK)\n");
}

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static void test129WriteTextFile(const char *path, const char *text) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    assert(fd >= 0);
    size_t len = strlen(text);
    size_t off = 0U;
    while (off < len) {
        ssize_t w = write(fd, text + off, len - off);
        assert(w > 0);
        off += (size_t)w;
    }
    close(fd);
}

static int test129CountOpenFds(void) {
    DIR *d = opendir("/proc/self/fd");
    if (d == NULL) {
        return -1;
    }
    int count = 0;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (ent->d_name[0] != '.') {
            count++;
        }
    }
    closedir(d);
    return count;
}
#endif

typedef struct Test129ConcurrentCtx {
    HelixHeap *heap;
    int role;
    int iters;
} Test129ConcurrentCtx;

static void *test129ConcurrentWorker(void *arg) {
    Test129ConcurrentCtx *ctx = (Test129ConcurrentCtx *)arg;
    HelixHeap *h = ctx->heap;
    for (int i = 0; i < ctx->iters; i++) {
        if (ctx->role == 0 || ctx->role == 1) {
            int p =
                HelixMemoryControl_ResolveEffectiveProcsLocked(h, 4 + (i & 3));
            assert(p >= 1 && p <= HELIX_MAX_GC_THREADS);
        } else if (ctx->role == 2) {
            HelixMemoryControl_ApplyNprocsCapLocked(h, 2 + (i & 1));
        } else if (ctx->role == 3 || ctx->role == 4) {
            if ((i & 7) == 0) {
                atomic_store_explicit(&h->memCtrl.lastCpuQuotaProbeNs, 0ULL,
                                      memory_order_relaxed);
                atomic_store_explicit(&h->memCtrl.lastOversubProbeNs, 0ULL,
                                      memory_order_relaxed);
            }
            HelixMemoryControl_RefreshCpuCapacity(h, (i & 1) != 0);
            uint32_t qm = HelixMemoryControl_QuotaCpuMilli(&h->memCtrl);
            uint32_t em = HelixMemoryControl_EffectiveCpuMilli(&h->memCtrl);
            assert(qm >= HELIX_CPU_MILLI_MIN && qm <= HELIX_CPU_MILLI_MAX);
            assert(em >= HELIX_CPU_MILLI_MIN && em <= HELIX_CPU_MILLI_MAX);
        } else if (ctx->role == 5) {
            if ((i & 7) == 0) {
                atomic_store_explicit(&h->memCtrl.lastHostMemProbeNs, 0ULL,
                                      memory_order_relaxed);
                atomic_store_explicit(&h->memCtrl.lastMemLimitProbeNs, 0ULL,
                                      memory_order_relaxed);
            }
            uint32_t pm = HelixMemoryControl_QueryFreeHostMemPermille(h);
            assert(pm <= 1000U);
            (void)HelixMemoryControl_HasActiveCgroupMemLimit(h);
        } else {
            HelixMemoryControl_SetSyntheticCpuCapacity(
                h, 1500U + (uint32_t)((i & 3) * 500), (uint32_t)((i & 3) * 50),
                (uint32_t)((i & 3) * 25));
        }
    }
    return NULL;
}

void test_container_awareness_dynamic_quota_ilp32_v1_and_concurrency(void) {
    printf("  [Test 129] Container awareness: dynamic max->quota, ILP32 "
           ">=4GiB clamp, v1 nested + cpu,cpuacct, memory.high, >4KB "
           "memory.stat & concurrent TSan stress...\n");

    // 1. Blocker 2: 64-bit containerMemLimitBytes & ILP32 >= 4 GiB clamp
    //    (zero 32-bit truncation wraparound).
    {
        _Static_assert(sizeof(helixHeap.memCtrl.containerMemLimitBytes) ==
                           sizeof(uint64_t),
                       "containerMemLimitBytes must remain 64-bit on ILP32");

        // Host memory = 2 GiB, cgroup limit = 5 GiB (would wrap to 1 GiB if
        // truncated to 32-bit size_t): must clamp cleanly to hostMem (2 GiB).
        size_t host2g = (size_t)2U << 30;
        uint64_t cg5g = (uint64_t)5ULL << 30;
        uint64_t cg4g = (uint64_t)4ULL << 30;
        uint64_t cg8g = (uint64_t)8ULL << 30;
        assert(HelixMemoryControl_ComputeContainerHeapLimit(host2g, cg5g,
                                                            true) == host2g);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(host2g, cg4g,
                                                            true) == host2g);

        // Even when hostMemBytes == 0 (probe failure), >= 4 GiB cgroup limit
        // must never wrap to 0 or a small remainder.
        size_t limZeroHost =
            HelixMemoryControl_ComputeContainerHeapLimit(0U, cg8g, true);
        assert(limZeroHost >= ((size_t)1U << 30));
        assert((uint64_t)limZeroHost <= cg8g);

        // Explicit 32-bit ILP32 address-space checks via
        // ComputeContainerHeapLimit32:
        // - Host RAM saturated to UINT32_MAX (e.g. 64 GiB host on ILP32) with a
        //   4.0 GiB container limit MUST still deduct the 15% container reserve
        //   (~3.4 GiB < UINT32_MAX) instead of returning 4 GiB - 1.
        uint32_t ilp32_4g = HelixMemoryControl_ComputeContainerHeapLimit32(
            UINT32_MAX, cg4g, true);
        assert(ilp32_4g < UINT32_MAX);
        assert((uint64_t)ilp32_4g <= (cg4g - (256ULL << 20)));
        assert(ilp32_4g >= (uint32_t)3U << 30);
        // - >= 5 GiB & 8 GiB container limits on ILP32 (with saturated host or
        //   zero host) must clamp to UINT32_MAX without 32-bit wraparound.
        assert(HelixMemoryControl_ComputeContainerHeapLimit32(
                   UINT32_MAX, cg5g, true) == UINT32_MAX);
        assert(HelixMemoryControl_ComputeContainerHeapLimit32(
                   UINT32_MAX, cg8g, true) == UINT32_MAX);
        assert(HelixMemoryControl_ComputeContainerHeapLimit32(0U, cg8g, true) ==
               UINT32_MAX);

        // SelectTightestMemLimit covers memory.max vs memory.high combinations.
        assert(HelixMemoryControl_SelectTightestMemLimit(
                   512ULL << 20, true, 256ULL << 20, true) == (256ULL << 20));
        assert(HelixMemoryControl_SelectTightestMemLimit(
                   256ULL << 20, true, 512ULL << 20, true) == (256ULL << 20));
        assert(HelixMemoryControl_SelectTightestMemLimit(
                   0ULL, false, 384ULL << 20, true) == (384ULL << 20));
        assert(HelixMemoryControl_SelectTightestMemLimit(0ULL, false, 0ULL,
                                                         false) == 0ULL);

        // Major 7: Windows Job Object multi-group (>64 logical CPUs) CpuRate +
        // affinity upper-bound clamp.
        assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(250U, 128ULL, 8) ==
               3200U); // 2.5% of 128 logical CPUs = 3.2 cores <= 8 affinity
        assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(5000U, 128ULL, 4) ==
               4000U); // 50% of 128 = 64 cores, clamped to affinity=4
        assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(100U, 128ULL, 1) ==
               1000U); // 1% of 128 = 1.28 cores, clamped to affinity=1
        assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(2500U, 1ULL, 1) ==
               250U); // 0.25c fractional container
        assert(HelixMemoryControl_ComputeWindowsJobCpuMilli(0U, 128ULL, 6) ==
               6000U); // disabled/zero rate -> affinity
    }

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // 2. Blocker 1 + Major 4 + Major 5 + Major 6: Real temp cgroup v2/v1
    //    hierarchies testing dynamic `"max" -> finite` CPU switching, ancestor
    //    tightening, v1 nested inheritance + `/cpu,cpuacct` fallback,
    //    `memory.high < memory.max`, and > 4096B streaming `memory.stat`.
    {
        int fdBefore = test129CountOpenFds();
        char baseDir[128];
        snprintf(baseDir, sizeof(baseDir), "/tmp/helix_cg129_%ld_%llu",
                 (long)getpid(), (unsigned long long)Time_current_nanos());
        assert(mkdir(baseDir, 0700) == 0);

        char v2Root[256], v2Slice[256], v2Pod[256];
        char p1[320], p2[320], p3[320], p4[320];
        snprintf(v2Root, sizeof(v2Root), "%s/v2", baseDir);
        snprintf(v2Slice, sizeof(v2Slice), "%s/v2/slice", baseDir);
        snprintf(v2Pod, sizeof(v2Pod), "%s/v2/slice/pod", baseDir);
        assert(mkdir(v2Root, 0700) == 0);
        assert(mkdir(v2Slice, 0700) == 0);
        assert(mkdir(v2Pod, 0700) == 0);

        HelixHeap *iso = helixTestAllocZeroedHeap();
        iso->regionShift = 18U;
        iso->regionSize = (size_t)1U << 18;
        iso->maxRegions = 128U;
        iso->minHeapSize = (size_t)16U << 20;
        iso->maxHeapSize = (size_t)32U << 20;
        atomic_init(&iso->committedRegions, 64U);
        HelixMemoryControl_InitFromEnv(iso);

        // 2a. Initially missing `cpu.max` must NOT permanently lock out
        //     re-probing (`cgroupCpuProbed` stays false, fd == -1).
        bool hasCap = true;
        uint32_t qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/slice/pod", NULL, 0U, NULL, 8, &hasCap);
        assert(qm == 8000U && !hasCap);
        assert(iso->memCtrl.cgroupCpuMaxFd < 0);
        assert(!iso->memCtrl.cgroupCpuProbed);

        // 2b. Initial `"max 100000"` retains leaf `cpu.max` + `cpu.stat` fds
        //     and later detects dynamic `"max" -> "50000 100000"` + parent
        //     tightening `"25000 100000"` + lift back to `"max"`.
        snprintf(p1, sizeof(p1), "%s/cpu.max", v2Slice);
        snprintf(p2, sizeof(p2), "%s/cpu.max", v2Pod);
        snprintf(p3, sizeof(p3), "%s/cpu.stat", v2Pod);
        snprintf(p4, sizeof(p4), "%s/cpu.stat", v2Slice);
        test129WriteTextFile(p1, "max 100000\n");
        test129WriteTextFile(p2, "max 100000\n");
        test129WriteTextFile(p3, "usage_usec 100\nthrottled_usec 50\n");
        test129WriteTextFile(p4, "usage_usec 200\nthrottled_usec 75\n");

        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/slice/pod", NULL, 0U, NULL, 8, &hasCap);
        assert(qm == 8000U && !hasCap);
        assert(iso->memCtrl.cgroupCpuMaxFd >= 0);
        assert(iso->memCtrl.cgroupCpuStatFd >= 0);
        int leafMaxFd = iso->memCtrl.cgroupCpuMaxFd;

        // Dynamic K8s in-place resize: leaf `"max"` -> 0.5c (`50000 100000`).
        test129WriteTextFile(p2, "50000 100000\n");
        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/slice/pod", NULL, 0U, NULL, 8, &hasCap);
        assert(qm == 500U && hasCap);
        assert(iso->memCtrl.cgroupCpuMaxFd == leafMaxFd); // same inode kept!

        // Parent slice tightened to 0.25c (`25000 100000`): ancestor wins!
        test129WriteTextFile(p1, "25000 100000\n");
        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/slice/pod", NULL, 0U, NULL, 8, &hasCap);
        assert(qm == 250U && hasCap);

        // Lift both back to `"max"`: returns to 8000m and retains leaf fd.
        test129WriteTextFile(p1, "max 100000\n");
        test129WriteTextFile(p2, "max 100000\n");
        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/slice/pod", NULL, 0U, NULL, 8, &hasCap);
        assert(qm == 8000U && !hasCap);
        assert(iso->memCtrl.cgroupCpuMaxFd >= 0);

        // 2c. Cgroup v2 `memory.high` < `memory.max` (`min(max, high)`) and
        //     parent `memory.max` inheritance when child `memory.high` lifted.
        snprintf(p1, sizeof(p1), "%s/memory.max", v2Slice);
        snprintf(p2, sizeof(p2), "%s/memory.max", v2Pod);
        snprintf(p3, sizeof(p3), "%s/memory.high", v2Pod);
        test129WriteTextFile(p1, "402653184\n"); // 384 MiB on parent
        test129WriteTextFile(p2, "536870912\n"); // 512 MiB on pod
        test129WriteTextFile(p3, "268435456\n"); // 256 MiB high on pod
        uint64_t memLim = 0ULL;
        char memDir[256];
        bool isV2 = false;
        assert(HelixMemoryControl_ProbeLinuxCgroupMemAtRoots(
            v2Root, "/slice/pod", NULL, NULL, &memLim, memDir, sizeof(memDir),
            &isV2));
        assert(isV2 && memLim == (256ULL << 20));
        assert(strcmp(memDir, v2Pod) == 0);

        // Lift pod memory.high to "max": parent slice 384 MiB wins over pod 512
        // MiB.
        test129WriteTextFile(p3, "max\n");
        assert(HelixMemoryControl_ProbeLinuxCgroupMemAtRoots(
            v2Root, "/slice/pod", NULL, NULL, &memLim, memDir, sizeof(memDir),
            &isV2));
        assert(isV2 && memLim == (384ULL << 20));
        assert(strcmp(memDir, v2Slice) == 0);

        // 2d. Streaming `memory.stat` > 4096B (and line crossing 2048B chunk
        //     boundary) finds `inactive_file` with zero truncation.
        snprintf(p4, sizeof(p4), "%s/memory.stat", v2Pod);
        {
            int sfd = open(p4, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
            assert(sfd >= 0);
            const char *padLine = "anon_thp_dummy_counter_line_padding 12345\n";
            size_t padLen = strlen(padLine);
            for (int r = 0; r < 130; r++) { // ~5.5 KiB > 4096B
                assert(write(sfd, padLine, padLen) == (ssize_t)padLen);
            }
            const char *target = "inactive_file 134217728\nactive_file 4096\n";
            assert(write(sfd, target, strlen(target)) ==
                   (ssize_t)strlen(target));
            close(sfd);

            int rfd = open(p4, O_RDONLY | O_CLOEXEC);
            assert(rfd >= 0);
            uint64_t inact = 0ULL;
            assert(HelixMemoryControl_ReadCgroupV2InactiveFileFd(rfd, &inact));
            assert(inact == 134217728ULL);
            close(rfd);
        }
        // Also split "inactive_file 67108864\n" directly across the 2048B chunk
        // boundary.
        {
            int sfd = open(p4, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
            assert(sfd >= 0);
            char fill[2040];
            memset(fill, 'a', sizeof(fill));
            fill[sizeof(fill) - 1U] = '\n';
            assert(write(sfd, fill, sizeof(fill)) == (ssize_t)sizeof(fill));
            const char *target = "inactive_file 67108864\n";
            assert(write(sfd, target, strlen(target)) ==
                   (ssize_t)strlen(target));
            close(sfd);

            int rfd = open(p4, O_RDONLY | O_CLOEXEC);
            assert(rfd >= 0);
            uint64_t inact = 0ULL;
            assert(HelixMemoryControl_ReadCgroupV2InactiveFileFd(rfd, &inact));
            assert(inact == 67108864ULL);
            close(rfd);
        }
        // Guard against 64 KiB (65536B) mid-line scan cap truncation: if
        // "inactive_file 134217728\n" straddles byte 65536 without hitting EOF,
        // ReadCgroupV2InactiveFileFd must reject the partial line (false)
        // rather than returning a truncated prefix like 134.
        {
            int sfd = open(p4, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
            assert(sfd >= 0);
            char padChunk[1024];
            memset(padChunk, 'x', sizeof(padChunk));
            padChunk[sizeof(padChunk) - 1U] = '\n';
            for (int r = 0; r < 63; r++) { // 64512 bytes
                assert(write(sfd, padChunk, sizeof(padChunk)) ==
                       (ssize_t)sizeof(padChunk));
            }
            char tailPad[1007]; // 64512 + 1007 = 65519 bytes
            memset(tailPad, 'y', sizeof(tailPad));
            tailPad[sizeof(tailPad) - 1U] = '\n';
            assert(write(sfd, tailPad, sizeof(tailPad)) ==
                   (ssize_t)sizeof(tailPad));
            // 65519 + 17 ("inactive_file 134") = 65536 (cuts right inside
            // digits!)
            const char *straddle = "inactive_file 134217728\n";
            assert(write(sfd, straddle, strlen(straddle)) ==
                   (ssize_t)strlen(straddle));
            close(sfd);

            int rfd = open(p4, O_RDONLY | O_CLOEXEC);
            assert(rfd >= 0);
            uint64_t inact = 999ULL;
            assert(!HelixMemoryControl_ReadCgroupV2InactiveFileFd(rfd, &inact));
            assert(inact == 999ULL);
            close(rfd);
        }

        // 2d-bis. Live in-place container memory shrink (`"max" -> 16 MiB`
        //         `memory.high` -> `12 MiB` ancestor `memory.max` -> `"max"`)
        //         dynamically contracts and restores `SoftMaxCeiling` /
        //         `SoftMaxRegions` and computes `inactive_file`-adjusted free
        //         permille via cached fds.
        {
            char curPod[320], curSlice[320], statSlice[320];
            snprintf(curPod, sizeof(curPod), "%s/memory.current", v2Pod);
            snprintf(curSlice, sizeof(curSlice), "%s/memory.current", v2Slice);
            snprintf(statSlice, sizeof(statSlice), "%s/memory.stat", v2Slice);
            test129WriteTextFile(p1, "max\n");          // v2Slice/memory.max
            test129WriteTextFile(p2, "max\n");          // v2Pod/memory.max
            test129WriteTextFile(p3, "max\n");          // v2Pod/memory.high
            test129WriteTextFile(curPod, "12582912\n"); // 12 MiB current
            test129WriteTextFile(p4, "anon 8388608\ninactive_file 4194304\n");
            test129WriteTextFile(curSlice, "10485760\n"); // 10 MiB current
            test129WriteTextFile(statSlice,
                                 "anon 6291456\ninactive_file 4194304\n");

            HelixHeap *mIso = helixTestAllocZeroedHeap();
            mIso->regionShift = 18U;
            mIso->regionSize = (size_t)1U << 18;  // 256 KiB
            mIso->maxRegions = 128U;              // 32 MiB
            mIso->minHeapSize = (size_t)4U << 20; // 4 MiB (16 regions)
            mIso->maxHeapSize = (size_t)32U << 20;
            atomic_init(&mIso->committedRegions, 32U);
            HelixMemoryControl_InitFromEnv(mIso);
            // Ensure auto soft-max mode regardless of ambient test env.
            atomic_store_explicit(&mIso->memCtrl.softMaxExplicit, false,
                                  memory_order_relaxed);
            atomic_store_explicit(&mIso->memCtrl.softMaxCeilingRegions, 128U,
                                  memory_order_relaxed);
            atomic_store_explicit(&mIso->memCtrl.softMaxRegions, 128U,
                                  memory_order_relaxed);

            uint64_t t0 = Time_current_nanos();
            assert(HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
                mIso, v2Root, "/slice/pod", NULL, NULL, t0));
            assert(atomic_load_explicit(&mIso->memCtrl.containerMemLimitBytes,
                                        memory_order_acquire) == 0ULL);
            assert(mIso->memCtrl.cgroupMemCurFd >= 0);
            assert(HelixMemoryControl_SoftMaxCeiling(&mIso->memCtrl) == 128U);
            assert(atomic_load_explicit(&mIso->memCtrl.softMaxRegions,
                                        memory_order_acquire) == 128U);

            // Pod memory.high tightened in-place to 16 MiB (`16777216`):
            // fast cached-fd pread in QueryFreeHostMemPermille sees 16 MiB
            // limit, subtracts 4 MiB inactive_file from 12 MiB current (= 8 MiB
            // used -> 500 permille free), and contracts SoftMaxCeiling &
            // SoftMaxRegions to 12 MiB (75% of 16 MiB = 48 regions)!
            test129WriteTextFile(p3, "16777216\n");
            atomic_store_explicit(&mIso->memCtrl.lastHostMemProbeNs, 0ULL,
                                  memory_order_relaxed);
            atomic_store_explicit(&mIso->memCtrl.lastMemLimitProbeNs,
                                  Time_current_nanos(), memory_order_relaxed);
            uint32_t freePm = HelixMemoryControl_QueryFreeHostMemPermille(mIso);
            assert(freePm == 500U);
            assert(atomic_load_explicit(&mIso->memCtrl.containerMemLimitBytes,
                                        memory_order_acquire) == (16ULL << 20));
            assert(HelixMemoryControl_SoftMaxCeiling(&mIso->memCtrl) == 48U);
            assert(atomic_load_explicit(&mIso->memCtrl.softMaxRegions,
                                        memory_order_acquire) == 48U);

            // Ancestor v2Slice/memory.max tightened to 12 MiB (`12582912`):
            // 2s hierarchy re-probe switches cached fds to v2Slice and
            // contracts SoftMaxCeiling & SoftMaxRegions to 9 MiB (36 regions).
            test129WriteTextFile(p1, "12582912\n");
            assert(HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
                mIso, v2Root, "/slice/pod", NULL, NULL,
                Time_current_nanos() + 3000000000ULL));
            assert(atomic_load_explicit(&mIso->memCtrl.containerMemLimitBytes,
                                        memory_order_acquire) == (12ULL << 20));
            assert(HelixMemoryControl_SoftMaxCeiling(&mIso->memCtrl) == 36U);
            assert(atomic_load_explicit(&mIso->memCtrl.softMaxRegions,
                                        memory_order_acquire) == 36U);

            // Lift both back to "max": ceiling restores to 128 regions.
            test129WriteTextFile(p1, "max\n");
            test129WriteTextFile(p3, "max\n");
            assert(HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
                mIso, v2Root, "/slice/pod", NULL, NULL,
                Time_current_nanos() + 6000000000ULL));
            assert(atomic_load_explicit(&mIso->memCtrl.containerMemLimitBytes,
                                        memory_order_acquire) == 0ULL);
            assert(HelixMemoryControl_SoftMaxCeiling(&mIso->memCtrl) == 128U);

            HelixMemoryControl_Shutdown(mIso);
            free(mIso);
            unlink(curPod);
            unlink(curSlice);
            unlink(statSlice);
        }

        // 2e. Cgroup v1 nested directory limit inheritance (memory + CPU) and
        //     `/cpu,cpuacct` mount fallback + dynamic `-1 -> finite` CPU
        //     switch.
        char v1MemRoot[256], v1MemParent[256], v1MemPod[256];
        char v1CpuMissing[256], v1CpuAcctRoot[256], v1CpuParent[256],
            v1CpuPod[256];
        snprintf(v1MemRoot, sizeof(v1MemRoot), "%s/v1_mem", baseDir);
        snprintf(v1MemParent, sizeof(v1MemParent), "%s/v1_mem/kubepods",
                 baseDir);
        snprintf(v1MemPod, sizeof(v1MemPod), "%s/v1_mem/kubepods/pod1",
                 baseDir);
        assert(mkdir(v1MemRoot, 0700) == 0);
        assert(mkdir(v1MemParent, 0700) == 0);
        assert(mkdir(v1MemPod, 0700) == 0);
        snprintf(p1, sizeof(p1), "%s/memory.limit_in_bytes", v1MemParent);
        snprintf(p2, sizeof(p2), "%s/memory.limit_in_bytes", v1MemPod);
        test129WriteTextFile(p1, "268435456\n"); // 256 MiB on ancestor
        test129WriteTextFile(p2, "9223372036854771712\n"); // unlimited on leaf
        assert(HelixMemoryControl_ProbeLinuxCgroupMemAtRoots(
            NULL, NULL, v1MemRoot, "/kubepods/pod1", &memLim, memDir,
            sizeof(memDir), &isV2));
        assert(!isV2 && memLim == (256ULL << 20));
        assert(strcmp(memDir, v1MemParent) == 0);

        snprintf(v1CpuMissing, sizeof(v1CpuMissing), "%s/v1_cpu_absent",
                 baseDir);
        snprintf(v1CpuAcctRoot, sizeof(v1CpuAcctRoot), "%s/v1_cpu_cpuacct",
                 baseDir);
        snprintf(v1CpuParent, sizeof(v1CpuParent), "%s/v1_cpu_cpuacct/kubepods",
                 baseDir);
        snprintf(v1CpuPod, sizeof(v1CpuPod), "%s/v1_cpu_cpuacct/kubepods/pod1",
                 baseDir);
        assert(mkdir(v1CpuAcctRoot, 0700) == 0);
        assert(mkdir(v1CpuParent, 0700) == 0);
        assert(mkdir(v1CpuPod, 0700) == 0);
        snprintf(p1, sizeof(p1), "%s/cpu.cfs_quota_us", v1CpuParent);
        snprintf(p2, sizeof(p2), "%s/cpu.cfs_period_us", v1CpuParent);
        snprintf(p3, sizeof(p3), "%s/cpu.cfs_quota_us", v1CpuPod);
        snprintf(p4, sizeof(p4), "%s/cpu.cfs_period_us", v1CpuPod);
        test129WriteTextFile(p1, "-1\n");
        test129WriteTextFile(p2, "100000\n");
        test129WriteTextFile(p3, "-1\n");
        test129WriteTextFile(p4, "100000\n");

        const char *v1Roots[2] = {v1CpuMissing, v1CpuAcctRoot};
        // Initial v1 `-1` unlimited keeps leaf fds open and reports affinity.
        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, NULL, NULL, v1Roots, 2U, "/kubepods/pod1", 8,
            &hasCap);
        assert(qm == 8000U && !hasCap);
        assert(!iso->memCtrl.cgroupCpuIsV2);
        assert(iso->memCtrl.cgroupCpuQuotaFd >= 0);
        assert(iso->memCtrl.cgroupCpuPeriodFd >= 0);

        // Parent ancestor switches `-1 -> 75000` (0.75c): inherited via
        // `/cpu,cpuacct` fallback + parent walk!
        test129WriteTextFile(p1, "75000\n");
        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, NULL, NULL, v1Roots, 2U, "/kubepods/pod1", 8,
            &hasCap);
        assert(qm == 750U && hasCap);
        assert(!iso->memCtrl.cgroupCpuIsV2);

        HelixMemoryControl_Shutdown(iso);
        free(iso);

        // Remove temp files & dirs and verify zero open fd leaks.
        char cmd[512];
        snprintf(cmd, sizeof(cmd), "%s/cpu.max", v2Slice);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/cpu.max", v2Pod);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/cpu.stat", v2Slice);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/cpu.stat", v2Pod);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/memory.max", v2Slice);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/memory.max", v2Pod);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/memory.high", v2Pod);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/memory.stat", v2Pod);
        unlink(cmd);
        rmdir(v2Pod);
        rmdir(v2Slice);
        rmdir(v2Root);
        snprintf(cmd, sizeof(cmd), "%s/memory.limit_in_bytes", v1MemParent);
        unlink(cmd);
        snprintf(cmd, sizeof(cmd), "%s/memory.limit_in_bytes", v1MemPod);
        unlink(cmd);
        rmdir(v1MemPod);
        rmdir(v1MemParent);
        rmdir(v1MemRoot);
        unlink(p1);
        unlink(p2);
        unlink(p3);
        unlink(p4);
        rmdir(v1CpuPod);
        rmdir(v1CpuParent);
        rmdir(v1CpuAcctRoot);
        rmdir(baseDir);

        int fdAfter = test129CountOpenFds();
        if (fdBefore >= 0 && fdAfter >= 0) {
            assert(fdAfter == fdBefore);
        }
    }
#endif

    // 3. Blocker 3: Multi-threaded concurrent stress hammering
    //    ResolveEffectiveProcsLocked, ApplyNprocsCapLocked,
    //    RefreshCpuCapacity, QueryFreeHostMemPermille &
    //    HasActiveCgroupMemLimit simultaneously (TSan + zero-fd-leak verified).
    {
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        int fdBefore = test129CountOpenFds();
#endif
        HelixHeap *iso = helixTestAllocZeroedHeap();
        iso->regionShift = 18U;
        iso->regionSize = (size_t)1U << 18;
        iso->maxRegions = 128U;
        iso->minHeapSize = (size_t)16U << 20;
        iso->maxHeapSize = (size_t)32U << 20;
        atomic_init(&iso->committedRegions, 64U);
        HelixMemoryControl_InitFromEnv(iso);
        atomic_store_explicit(&iso->threadCountsResolved, true,
                              memory_order_release);

        pthread_t threads[7];
        Test129ConcurrentCtx ctxs[7];
        for (int t = 0; t < 7; t++) {
            ctxs[t].heap = iso;
            ctxs[t].role = t;
            ctxs[t].iters = 160;
            assert(pthread_create(&threads[t], NULL, test129ConcurrentWorker,
                                  &ctxs[t]) == 0);
        }
        for (int t = 0; t < 7; t++) {
            assert(pthread_join(threads[t], NULL) == 0);
        }
        assert(HelixMemoryControl_EffectiveCpuMilli(&iso->memCtrl) <=
               HelixMemoryControl_QuotaCpuMilli(&iso->memCtrl));
        HelixMemoryControl_Shutdown(iso);
        free(iso);
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        int fdAfter = test129CountOpenFds();
        if (fdBefore >= 0 && fdAfter >= 0) {
            assert(fdAfter == fdBefore);
        }
#endif
    }

    printf("  [Test 129] PASS (dynamic max->quota & ancestor switch, ILP32 "
           ">=4GiB clamp, v1 nested + cpu,cpuacct, memory.high, >4KB "
           "memory.stat, WinJob multi-group & 6T concurrent TSan/0-leak OK)\n");
}

// =============================================================================
// [Test 130] Destructive-Stress Fixes: SIMD Card/StreamZero Kernels, Tight-Heap
//            Old GC Policy, Idle Warm Pre-Zeroing & Monotonic Clock Alignment
// =============================================================================
void test_destructive_stress_simd_idle_prezero_and_clock_align(void) {
    printf("  [Test 130] Running SIMD card/stream-zero, tight-heap Old GC "
           "policy, idle warm pre-zeroing & monotonic clock-alignment...\n");

    // 1. SIMD 256-mask rotation parity & clean-page zero-write safety for
    //    `HelixSimd_MergeCardLine64`, `HelixSimd_ClearSnapAndExtractDirty64`,
    //    and `HelixSimd_StreamZero64B`.
    {
        _Alignas(64) uint8_t dLine[64], sLine[64], dtLine[64], sCopy[64];
        memset(dLine, 0, sizeof(dLine));
        memset(sLine, 0, sizeof(sLine));
        memset(dtLine, 0, sizeof(dtLine));
        uint64_t mDrain = 0xDEADBEEFULL, mYoung = 0xCAFEBABEULL,
                 mSnap = 0x12345678ULL;
        assert(
            !HelixSimd_MergeCardLine64(dLine, sLine, dtLine, &mDrain, &mYoung));
        assert(mDrain == 0ULL && mYoung == 0ULL);
        assert(!HelixSimd_ClearSnapAndExtractDirty64(sLine, &mSnap));
        assert(mSnap == 0ULL);

        for (uint32_t m = 0U; m < 256U; m++) {
            uint64_t expDrain = 0ULL;
            uint64_t expYoung = 0ULL;
            uint64_t expSnap = 0ULL;
            bool expAny = false;
            bool expSnapAny = false;
            bool withDelta = ((m & 1U) != 0U);
            for (uint32_t k = 0U; k < 64U; k++) {
                uint8_t dv = (uint8_t)(((m + k * 7U) % 5U) == 0U
                                           ? HELIX_CARD_DIRTY
                                           : (((m + k * 11U) % 7U) == 0U
                                                  ? HELIX_CARD_YOUNG_ONLY
                                                  : HELIX_CARD_CLEAN));
                uint8_t sv = (uint8_t)(((m + k * 13U) % 6U) == 0U
                                           ? HELIX_CARD_DIRTY
                                           : (((m + k * 5U) % 9U) == 0U
                                                  ? HELIX_CARD_YOUNG_ONLY
                                                  : HELIX_CARD_CLEAN));
                uint8_t dtv = (withDelta && ((m + k * 3U) % 11U) == 0U)
                                  ? HELIX_CARD_DIRTY
                                  : HELIX_CARD_CLEAN;
                dLine[k] = dv;
                sLine[k] = sv;
                dtLine[k] = dtv;
                if (dv == HELIX_CARD_DIRTY) {
                    expDrain |= (1ULL << k);
                }
                if (dv != HELIX_CARD_CLEAN || sv != HELIX_CARD_CLEAN) {
                    expYoung |= (1ULL << k);
                    expAny = true;
                }
                if (withDelta && dtv != HELIX_CARD_CLEAN) {
                    expAny = true;
                }
                if (sv == HELIX_CARD_DIRTY) {
                    expSnap |= (1ULL << k);
                }
                if (sv != HELIX_CARD_CLEAN) {
                    expSnapAny = true;
                }
            }
            memcpy(sCopy, sLine, sizeof(sCopy));
            bool gotAny = HelixSimd_MergeCardLine64(
                dLine, sLine, withDelta ? dtLine : NULL, &mDrain, &mYoung);
            assert(gotAny == expAny);
            assert(mDrain == expDrain);
            assert(mYoung == expYoung);
            for (uint32_t k = 0U; k < 64U; k++) {
                assert(dLine[k] == 0U && sLine[k] == 0U);
                if (withDelta) {
                    assert(dtLine[k] == 0U);
                }
            }

            bool gotSnap = HelixSimd_ClearSnapAndExtractDirty64(sCopy, &mSnap);
            assert(gotSnap == expSnapAny);
            assert(mSnap == expSnap);
            for (uint32_t k = 0U; k < 64U; k++) {
                assert(sCopy[k] == 0U);
            }
        }

        // Streaming zeroer: aligned 4 KiB, unaligned subrange, and len==0.
        _Alignas(64) uint8_t zBuf[4096];
        memset(zBuf, 0xA5, sizeof(zBuf));
        HelixSimd_StreamZero64B(zBuf, 0U);
        assert(zBuf[0] == 0xA5 && zBuf[4095] == 0xA5);
        HelixSimd_StreamZero64B(zBuf, sizeof(zBuf));
        for (size_t i = 0U; i < sizeof(zBuf); i++) {
            assert(zBuf[i] == 0U);
        }
        memset(zBuf, 0x5C, 256U);
        HelixSimd_StreamZero64B(zBuf + 7U, 193U);
        assert(zBuf[6] == 0x5C && zBuf[200] == 0x5C);
        for (size_t i = 7U; i < 200U; i++) {
            assert(zBuf[i] == 0U);
        }
    }

    // 2. Tight fixed-cap Old GC policy & power-of-2 monotonic clock alignment.
    {
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(850U, 10U, 16U, 4U,
                                                           3U, true) == 850U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(850U, 40U, 16U, 0U,
                                                           3U, true) == 850U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(850U, 16U, 16U, 0U,
                                                           0U, false) == 850U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(850U, 16U, 16U, 0U,
                                                           1U, false) == 940U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(850U, 16U, 16U, 0U,
                                                           2U, false) == 960U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(850U, 16U, 16U, 0U,
                                                           0U, true) == 960U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(980U, 16U, 16U, 0U,
                                                           2U, true) == 980U);
        assert(HelixPolicy_ComputeEffectiveOldLivePermille(0U, 16U, 16U, 0U, 0U,
                                                           false) == 850U);

        assert(!HelixPolicy_ShouldSkipZeroGainOldPlan(10U, 16U, 1U, 2U, 0ULL,
                                                      262144U));
        assert(!HelixPolicy_ShouldSkipZeroGainOldPlan(10U, 16U, 0U, 0U, 0ULL,
                                                      262144U));
        assert(!HelixPolicy_ShouldSkipZeroGainOldPlan(40U, 16U, 0U, 2U, 0ULL,
                                                      262144U));
        assert(HelixPolicy_ShouldSkipZeroGainOldPlan(16U, 16U, 0U, 1U,
                                                     262143ULL, 262144U));
        assert(!HelixPolicy_ShouldSkipZeroGainOldPlan(16U, 16U, 0U, 1U,
                                                      262144ULL, 262144U));

        // Urgent waits (< 10 ms) and shift==0 bypass alignment verbatim.
        uint64_t now0 = 100000012345ULL;
        assert(HelixPolicy_AlignMonotonicDeadlineNs(
                   now0, 2000000ULL, HELIX_CLOCK_ALIGN_PERF_SHIFT) ==
               now0 + 2000000ULL);
        assert(HelixPolicy_AlignMonotonicDeadlineNs(now0, 1500000000ULL, 0U) ==
               now0 + 1500000000ULL);

        // Perf (shift 26 ~= 67.1 ms) & Eco (shift 28 ~= 268.4 ms) on 1.5s wait.
        uint64_t dlPerf = HelixPolicy_AlignMonotonicDeadlineNs(
            now0, 1500000000ULL, HELIX_CLOCK_ALIGN_PERF_SHIFT);
        assert(dlPerf >= now0 + 1500000000ULL);
        assert((dlPerf & ((1ULL << HELIX_CLOCK_ALIGN_PERF_SHIFT) - 1ULL)) ==
               0ULL);
        assert((dlPerf - (now0 + 1500000000ULL)) <
               (1ULL << HELIX_CLOCK_ALIGN_PERF_SHIFT));

        uint64_t dlEco = HelixPolicy_AlignMonotonicDeadlineNs(
            now0, 1500000000ULL, HELIX_CLOCK_ALIGN_ECO_SHIFT);
        assert(dlEco >= now0 + 1500000000ULL);
        assert((dlEco & ((1ULL << HELIX_CLOCK_ALIGN_ECO_SHIFT) - 1ULL)) ==
               0ULL);
        assert((dlEco - (now0 + 1500000000ULL)) <= (1500000000ULL >> 2));

        // 250 ms Redline wait: 25% leeway = 62.5 ms < 67.1 ms -> steps down to
        // shift 25 (33.5 ms) so leeway stays strictly <= 25%.
        uint64_t dlRl = HelixPolicy_AlignMonotonicDeadlineNs(
            now0, 250000000ULL, HELIX_CLOCK_ALIGN_PERF_SHIFT);
        assert(dlRl >= now0 + 250000000ULL);
        assert((dlRl & ((1ULL << 25U) - 1ULL)) == 0ULL);
        assert((dlRl - (now0 + 250000000ULL)) <= (250000000ULL >> 2));

        // Overflow safety at UINT64_MAX.
        assert(HelixPolicy_AlignMonotonicDeadlineNs(
                   UINT64_MAX - 1000ULL, 50000000ULL,
                   HELIX_CLOCK_ALIGN_PERF_SHIFT) == UINT64_MAX);

        // Live monotonic condvar + aligned timedwait smoke check.
        helix_mutex_t mu;
        helix_cond_t cv;
        helix_mutex_init(&mu);
        helix_cond_init(&cv);
        helix_mutex_lock(&mu);
        helix_cond_timedwait_ns(&cv, &mu, 1000000ULL);
        uint64_t tStart = (uint64_t)Time_current_nanos();
        helix_cond_timedwait_aligned_ns(&cv, &mu, 15000000ULL,
                                        HELIX_CLOCK_ALIGN_PERF_SHIFT);
        uint64_t tEnd = (uint64_t)Time_current_nanos();
        helix_mutex_unlock(&mu);
        helix_cond_destroy(&cv);
        helix_mutex_destroy(&mu);
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
        assert(tEnd >= tStart + 10000000ULL);
#else
        (void)tStart;
        (void)tEnd;
#endif
    }

    // 3. Opportunistic idle warm-region pre-zeroing & PRETOUCHED decay parity.
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    {
        // 3a. Verify unboosted Eco-mode suppression on an isolated heap
        //     (never mutating startup-immutable `helixHeap.powerMode` while
        //     `oldBgThread` is live under TSan).
        HelixHeap *ecoIso = helixTestAllocZeroedHeap();
        ecoIso->initialized = true;
        ecoIso->regionShift = 18U;
        ecoIso->regionSize = (size_t)1U << 18;
        ecoIso->powerMode = HELIX_POWER_MODE_ECO;
        atomic_init(&ecoIso->ecoInteractiveUntilNs, 0ULL);
        atomic_init(&ecoIso->freeRegionCount, 32U);
        assert(!HelixHeap_HasWarmDirtyPrezeroWork(ecoIso));
        assert(HelixHeap_IdlePrezeroWarmStep(ecoIso, 1U) == 0U);
        free(ecoIso);

        // 3b. End-to-end live-heap warm pre-zeroing + PRETOUCHED decay parity.
        quiesceBgGcBegin();

        // Start from a clean free pool, then allocate and dirty 12 distinct
        // regions so `warmFloor` (>= 4) retains the lowest-ID pre-zeroed
        // regions while higher-ID pre-zeroed regions exceed `warmCutoffId`.
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        uint32_t warmIds[12];
        size_t dirtyLen = 65560U; // Intentionally > 64 KiB and non-64B-aligned
        if (dirtyLen > helixHeap.regionSize) {
            dirtyLen = helixHeap.regionSize;
        }
        for (uint32_t k = 0U; k < 12U; k++) {
            HelixRegion *wr =
                HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, false);
            assert(wr != NULL);
            warmIds[k] = wr->id;
            uintptr_t b = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, wr->id);
            memset((void *)b, 0x5A, dirtyLen);
            // Never lower the limit: what an earlier test left above it would
            // then be handed out as zeroed memory.
            if (atomic_load_explicit(&wr->dirtyLimit, memory_order_acquire) <
                b + dirtyLen) {
                atomic_store_explicit(&wr->dirtyLimit, b + dirtyLen,
                                      memory_order_release);
            }
        }
        // Sort ascending so `warmIds[0]` is lowest-address (warm frontier) and
        // `warmIds[11]` is highest-address (excess decay candidate).
        for (uint32_t i = 1U; i < 12U; i++) {
            uint32_t key = warmIds[i];
            uint32_t j = i;
            while (j > 0U && warmIds[j - 1U] > key) {
                warmIds[j] = warmIds[j - 1U];
                j--;
            }
            warmIds[j] = key;
        }
        for (uint32_t k = 0U; k < 12U; k++) {
            HelixHeap_FreeRegion(&helixHeap, warmIds[k]);
            assert(helixHeap.regions[warmIds[k]].decayState ==
                   HELIX_REGION_DECAY_DIRTY);
        }
        HelixRegion *warmLow = &helixHeap.regions[warmIds[0]];
        HelixRegion *warmHigh = &helixHeap.regions[warmIds[11]];
        uintptr_t baseLow = HelixRegion_Base(helixHeap.heapBase,
                                             helixHeap.regionShift, warmIds[0]);
        uintptr_t baseHigh = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, warmIds[11]);

        if (helixHeap.powerMode != HELIX_POWER_MODE_ECO) {
            // Regression: speculative idle warm pre-zeroing must suppress
            // under low host/cgroup RAM (< 120‰ Good-Neighbor), under CFS
            // throttling or oversubscription even when free RAM is in the
            // 120..349‰ band (where passing the 350‰ muzzy bypass floor used
            // to invert deferral), and under Linux Memory PSI thrashing.
            uint32_t savedFreePm = atomic_load_explicit(
                &helixHeap.memCtrl.freeHostMemPermille, memory_order_relaxed);
            uint32_t savedCfsPm = atomic_load_explicit(
                &helixHeap.memCtrl.cfsThrottlePermille, memory_order_relaxed);
            uint32_t savedOversubPm =
                atomic_load_explicit(&helixHeap.memCtrl.oversubPenaltyPermille,
                                     memory_order_relaxed);
            uint32_t savedPsiSomePm = atomic_load_explicit(
                &helixHeap.memCtrl.memPsiSomePermille, memory_order_relaxed);
            uint32_t savedPsiFullPm = atomic_load_explicit(
                &helixHeap.memCtrl.memPsiFullPermille, memory_order_relaxed);

            // (a) Low RAM (< 120‰ Good-Neighbor) suppresses pre-zeroing.
            atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 80U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.cfsThrottlePermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.oversubPenaltyPermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.memPsiSomePermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.memPsiFullPermille, 0U,
                                  memory_order_relaxed);
            assert(!HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            assert(HelixHeap_IdlePrezeroWarmStep(&helixHeap, 4U) == 0U);

            // (b) 250‰ free (< 350‰ muzzy bypass) + CFS throttling suppresses.
            atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 250U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.cfsThrottlePermille, 100U,
                                  memory_order_relaxed);
            assert(!HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            assert(HelixHeap_IdlePrezeroWarmStep(&helixHeap, 4U) == 0U);

            // (c) 250‰ free + oversubscription >= 350‰ suppresses.
            atomic_store_explicit(&helixHeap.memCtrl.cfsThrottlePermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.oversubPenaltyPermille,
                                  400U, memory_order_relaxed);
            assert(!HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            assert(HelixHeap_IdlePrezeroWarmStep(&helixHeap, 4U) == 0U);

            // (d) Healthy RAM (600‰) + Linux Memory PSI some/full suppresses.
            atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 600U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.oversubPenaltyPermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.memPsiSomePermille,
                                  HELIX_MEM_PSI_THP_SUPPRESS_SOME_PERMILLE,
                                  memory_order_relaxed);
            assert(!HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            assert(HelixHeap_IdlePrezeroWarmStep(&helixHeap, 4U) == 0U);

            atomic_store_explicit(&helixHeap.memCtrl.memPsiSomePermille, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.memPsiFullPermille,
                                  HELIX_MEM_PSI_THP_SUPPRESS_FULL_PERMILLE,
                                  memory_order_relaxed);
            assert(!HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            assert(HelixHeap_IdlePrezeroWarmStep(&helixHeap, 4U) == 0U);

            // (e) Healthy RAM + quiet CPU/PSI runs pre-zeroing normally.
            atomic_store_explicit(&helixHeap.memCtrl.memPsiFullPermille, 0U,
                                  memory_order_relaxed);
            assert(HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            uint64_t pzBefore = atomic_load_explicit(
                &helixHeap.idlePrezeroedRegions, memory_order_relaxed);
            uint32_t didPz = HelixHeap_IdlePrezeroWarmStep(&helixHeap, 16U);
            atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille,
                                  savedFreePm, memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.cfsThrottlePermille,
                                  savedCfsPm, memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.oversubPenaltyPermille,
                                  savedOversubPm, memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.memPsiSomePermille,
                                  savedPsiSomePm, memory_order_relaxed);
            atomic_store_explicit(&helixHeap.memCtrl.memPsiFullPermille,
                                  savedPsiFullPm, memory_order_relaxed);
            assert(didPz >= 12U);
            assert(atomic_load_explicit(&helixHeap.idlePrezeroedRegions,
                                        memory_order_relaxed) >=
                   pzBefore + didPz);
            assert(atomic_load_explicit(&warmLow->dirtyLimit,
                                        memory_order_acquire) == baseLow);
            assert(atomic_load_explicit(&warmHigh->dirtyLimit,
                                        memory_order_acquire) == baseHigh);
            assert(HelixRegion_HasFlag(warmLow, HELIX_REGION_FLAG_PRETOUCHED));
            assert(HelixRegion_HasFlag(warmHigh, HELIX_REGION_FLAG_PRETOUCHED));
            assert(warmLow->decayState == HELIX_REGION_DECAY_DIRTY);
            assert(warmHigh->decayState == HELIX_REGION_DECAY_DIRTY);
            assert(!HelixHeap_HasWarmDirtyPrezeroWork(&helixHeap));
            const uint8_t *checkLow = (const uint8_t *)baseLow;
            const uint8_t *checkHigh = (const uint8_t *)baseHigh;
            for (size_t i = 0U; i < dirtyLen; i++) {
                assert(checkLow[i] == 0U && checkHigh[i] == 0U);
            }

            // Aggressive decay must retain lowest warm-floor pre-zeroed regions
            // while releasing resident pages on excess high-ID PRETOUCHED hot
            // regions (`warmHigh`), clearing PRETOUCHED and leaving DIRTY.
            HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
            if (helixHeap.backingStore == NULL ||
                helixHeap.backingStore->supportsPageRelease) {
                assert(warmLow->decayState == HELIX_REGION_DECAY_DIRTY);
                assert(
                    HelixRegion_HasFlag(warmLow, HELIX_REGION_FLAG_PRETOUCHED));
                assert(!HelixRegion_HasFlag(warmHigh,
                                            HELIX_REGION_FLAG_PRETOUCHED));
                assert(warmHigh->decayState != HELIX_REGION_DECAY_DIRTY);
            }
        }
        quiesceBgGcEnd();
    }
#endif

    // 4. Overflow CRDT sparse-set multi-group RSet completeness under Old GC
    //    with `HelixVerify_SetEnabled(true)` active across >= 3 Old regions.
    {
        quiesceBgGcBegin();
        quiesceBgGcEnd();
        bool savedVerify = atomic_load_explicit(&helixHeap.verifyEnabled,
                                                memory_order_acquire);
        HelixVerify_SetEnabled(&helixHeap, true);
        static _Atomic(uintptr_t) root130 = 0;
        scalanative_GC_add_roots(&root130, &root130 + 1);
        const size_t nTargets = 192U;
        ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nTargets, sizeof(HelixRef_t));
        assert(holder != NULL);
        helixStoreRef(&root130, holder);
        for (size_t i = 0U; i < nTargets; i++) {
            TestNode *n = allocNode(0x130000ULL + (uint64_t)i);
            assert(n != NULL);
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&root130);
            HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(hCur + 1);
            helixStoreRef(&elems[i], n);
            if ((i & 31U) == 31U) {
                HelixMutatorThread_RetireBuffers(currentMutatorThread);
                HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
                HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
                for (int c = 0; c < 3; c++) {
                    (void)HelixCollector_CollectYoung(&helixHeap, true);
                }
            }
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        for (int c = 0; c < 3; c++) {
            (void)HelixCollector_CollectYoung(&helixHeap, true);
        }
        // Re-write all 192 slots inside `holder`'s Old cards to force
        // `HELIX_CRDT_OVERFLOW` referencing targets spanning >= 3 Old regions.
        {
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&root130);
            assert(hCur != NULL);
            HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(hCur + 1);
            for (size_t i = 0U; i < nTargets; i++) {
                TestNode *t = (TestNode *)helixLoadRef(&elems[i]);
                assert(t != NULL);
                helixStoreRef(&elems[i], t);
            }
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        assert(HelixCollector_CollectOld(&helixHeap, true));
        {
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&root130);
            assert(hCur != NULL);
            HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(hCur + 1);
            for (size_t i = 0U; i < nTargets; i++) {
                TestNode *n = (TestNode *)helixLoadRef(&elems[i]);
                assert(n != NULL);
                verifyNode(n, 0x130000ULL + (uint64_t)i);
            }
        }
        helixStoreRef(&root130, NULL);
        HelixHeap_RemoveCustomRoots(&helixHeap, &root130, &root130 + 1);
        HelixVerify_SetEnabled(&helixHeap, savedVerify);
    }

    // 7. F1 steady-state pulse envelope convergence: rising-edge ceiling
    //    3/4 step (`instRateBps - (diff >> 2)`) never stalls at `inst - 1` or
    //    permanently re-arms `holdTicks` under flat steady traffic.
    {
        HelixPulseEnvelope env8 = {0ULL, 0U, 0U};
        for (int i = 0; i < 20; i++) {
            HelixPolicy_UpdatePulseEnvelope(&env8, 8ULL, 3U, 600U, 240U);
        }
        assert(env8.envRateBps == 8ULL);
        assert(env8.holdTicks == 0U);

        HelixPulseEnvelope envBig = {0ULL, 0U, 0U};
        for (int i = 0; i < 32; i++) {
            HelixPolicy_UpdatePulseEnvelope(&envBig, 123456789ULL, 3U, 600U,
                                            240U);
        }
        assert(envBig.envRateBps == 123456789ULL);
        assert(envBig.holdTicks == 0U);

        HelixPulseEnvelope envMax = {UINT64_MAX - 1ULL, 0U, 0U};
        HelixPolicy_UpdatePulseEnvelope(&envMax, UINT64_MAX, 3U, 600U, 240U);
        assert(envMax.envRateBps == UINT64_MAX);
        assert(envMax.holdTicks == 3U);
    }

    printf("  [Test 130] PASS (SIMD MergeCardLine64/ClearSnap/StreamZero64B "
           "256-mask, tight Old policy, monotonic aligned condvar, idle "
           "prezero+PRETOUCHED decay, steady envelope convergence & overflow "
           "CRDT RSet OK)\n");
}

// [Test 131] Cloud-Universal Engine: Single-NUMA Multi-LLC Cache-Domain
// Grouping (mbind=off), THP_COLLAPSED Lifecycle Flag & Background OLD Collapse.
void test_cloud_llc_domains_and_idle_old_thp_collapse(void) {
    printf("  [Test 131] Cloud-universal LLC cache-domain grouping, "
           "THP_COLLAPSED lifecycle & background OLD MADV_COLLAPSE...\n");

    // 1. Pure LLC domain grouping: single unified L3 must return 1 and leave
    //    all slots unset (-1) so single-LLC hosts incur zero domain overhead.
    {
        uint16_t reps[16];
        uint8_t allowed[16];
        int8_t slots[16];
        uint8_t ranks[16];
        for (uint32_t c = 0U; c < 16U; c++) {
            reps[c] = 0U;
            allowed[c] = 1U;
        }
        uint32_t doms =
            HelixPolicy_AssignLlcDomains(reps, allowed, 16U, 16U, slots, ranks);
        assert(doms == 1U);
        for (uint32_t c = 0U; c < 16U; c++) {
            assert(slots[c] == -1);
            assert(ranks[c] == 0U);
        }
    }

    // 2. 4-CCD SMT topology (32 logical CPUs: CCD k owns [4k..4k+3] and SMT
    //    siblings [16+4k..16+4k+3], canonical rep = 4k): must yield 4 compact
    //    domains with matching sibling slots and sequential local ranks 0..7.
    {
        uint16_t reps[32];
        uint8_t allowed[32];
        int8_t slots[32];
        uint8_t ranks[32];
        for (uint32_t c = 0U; c < 32U; c++) {
            uint32_t ccd = (c % 16U) / 4U;
            reps[c] = (uint16_t)(ccd * 4U);
            allowed[c] = 1U;
        }
        uint32_t doms =
            HelixPolicy_AssignLlcDomains(reps, allowed, 32U, 16U, slots, ranks);
        assert(doms == 4U);
        for (uint32_t c = 0U; c < 16U; c++) {
            int8_t expectSlot = (int8_t)(c / 4U);
            assert(slots[c] == expectSlot);
            assert(slots[c + 16U] == expectSlot);
            assert(ranks[c] == (uint8_t)(c % 4U));
            assert(ranks[c + 16U] == (uint8_t)(4U + (c % 4U)));
        }

        // Partial affinity mask (only CCD 1 and CCD 3 allowed): must compact
        // to exactly 2 domains [0..1] and leave disallowed CPUs at -1.
        for (uint32_t c = 0U; c < 32U; c++) {
            uint32_t ccd = (c % 16U) / 4U;
            allowed[c] = (ccd == 1U || ccd == 3U) ? 1U : 0U;
        }
        uint32_t subDoms =
            HelixPolicy_AssignLlcDomains(reps, allowed, 32U, 16U, slots, ranks);
        assert(subDoms == 2U);
        assert(slots[0] == -1);
        assert(slots[4] == 0);
        assert(slots[20] == 0);
        assert(slots[8] == -1);
        assert(slots[12] == 1);
        assert(slots[28] == 1);

        // Overflow folding when distinct CCDs > maxDomains (cap = 2):
        for (uint32_t c = 0U; c < 32U; c++) {
            allowed[c] = 1U;
        }
        uint32_t capDoms =
            HelixPolicy_AssignLlcDomains(reps, allowed, 32U, 2U, slots, ranks);
        assert(capDoms == 2U);
        for (uint32_t c = 0U; c < 32U; c++) {
            assert(slots[c] >= 0 && slots[c] < 2);
        }
    }

    // 3. `HELIX_REGION_FLAG_THP_COLLAPSED` ABI & lifecycle preservation:
    //    `sizeof(HelixRegion)` remains 64 bytes; `ResetLifecycleFlags`
    //    preserves `THP_COLLAPSED` while clearing ephemeral flags; explicit
    //    `ClearFlag` clears it on OS page release.
    {
        assert(sizeof(HelixRegion) == 64U);
        HelixRegion r;
        memset(&r, 0, sizeof(r));
        atomic_init(&r.regionFlags, HELIX_REGION_FLAG_LEAF |
                                        HELIX_REGION_FLAG_THP_COLLAPSED |
                                        HELIX_REGION_FLAG_PRETOUCHED);
        HelixRegion_ResetLifecycleFlags(&r, HELIX_REGION_FLAG_NONE,
                                        memory_order_release);
        uint32_t afterReset =
            atomic_load_explicit(&r.regionFlags, memory_order_acquire);
        assert((afterReset & HELIX_REGION_FLAG_LEAF) == 0U);
        assert((afterReset & HELIX_REGION_FLAG_THP_COLLAPSED) != 0U);
        assert((afterReset & HELIX_REGION_FLAG_PRETOUCHED) != 0U);
        HelixRegion_ClearFlag(&r, HELIX_REGION_FLAG_PRETOUCHED |
                                      HELIX_REGION_FLAG_THP_COLLAPSED);
        assert(atomic_load_explicit(&r.regionFlags, memory_order_acquire) ==
               0U);
    }

    // 4. `HelixMemoryControl_IdleCollapseOldStep` gating & safety on a
    //    64 MiB standalone heap:
    //    - Must return 0 immediately when `thpExplicitOff == true` (honoring
    //      `GC_HELIX_THP=0`), even with dense settled OLD regions.
    //    - Must run safely when `thpExplicitOff == false` and `thpEnabled ==
    //      false` (simulating Linux sync-defrag auto-disable), advancing the
    //      cursor, stamping `THP_COLLAPSED` if the host kernel supports
    //      `MADV_COLLAPSE`, and returning 0 on a second pass over the same
    //      already-collapsed block.
    {
        HelixHeap h;
        memset(&h, 0, sizeof(h));
        HelixHeap_Init(&h, 8ULL * 1024ULL * 1024ULL, 64ULL * 1024ULL * 1024ULL);
        assert(h.initialized);
        // Single-NUMA LLC discovery must never enable SYS_mbind on single-node
        // hosts.
        if (h.numaNodeCount > 1U &&
            h.numaPolicyMode == HELIX_NUMA_MODE_PREFERRED) {
            assert(atomic_load_explicit(&h.numaMbindCalls,
                                        memory_order_relaxed) == 0ULL ||
                   atomic_load_explicit(&h.numaMbindSupported,
                                        memory_order_relaxed));
        }

        // Synthesize one aligned 2 MiB block of dense settled OLD regions.
        uint32_t stride =
            (h.regionSize >= HELIX_THP_PAGE_SIZE)
                ? 1U
                : (uint32_t)(HELIX_THP_PAGE_SIZE >> h.regionShift);
        uint32_t committed =
            atomic_load_explicit(&h.committedRegions, memory_order_acquire);
        assert(stride >= 1U && committed >= stride);
        uint32_t startId = 0U;
        for (uint32_t cand = 0U; cand + stride <= committed; cand += stride) {
            uintptr_t b = HelixRegion_Base(h.heapBase, h.regionShift, cand);
            if ((b & (HELIX_THP_PAGE_SIZE - 1U)) == 0U) {
                startId = cand;
                break;
            }
        }
        HelixRegionState savedSt[16];
        uintptr_t savedTop[16];
        uint32_t savedFlags[16];
        assert(stride <= 16U);
        for (uint32_t j = 0U; j < stride; j++) {
            HelixRegion *rj = &h.regions[startId + j];
            uintptr_t rb =
                HelixRegion_Base(h.heapBase, h.regionShift, startId + j);
            savedSt[j] = (HelixRegionState)atomic_load_explicit(
                &rj->state, memory_order_relaxed);
            savedTop[j] = atomic_load_explicit(&rj->top, memory_order_relaxed);
            savedFlags[j] =
                atomic_load_explicit(&rj->regionFlags, memory_order_relaxed);
            // Fault pages so the block is populated before testing collapse.
            memset((void *)rb, 0, h.regionSize);
            atomic_store_explicit(&rj->state, HELIX_REGION_OLD,
                                  memory_order_release);
            atomic_store_explicit(&rj->top, rb + h.regionSize,
                                  memory_order_release);
            HelixRegion_ClearFlag(rj, HELIX_REGION_FLAG_THP_COLLAPSED);
        }

        // 4a. Explicit opt-out (`thpExplicitOff = true`) must collapse 0.
        bool savedExplicitOff = h.thpExplicitOff;
        bool savedThpEnabled = h.thpEnabled;
        h.thpExplicitOff = true;
        h.thpEnabled = false;
        assert(HelixMemoryControl_IdleCollapseOldStep(&h, 2U) == 0U);

        // 4b. Auto mode with `thpEnabled = false` (sync-defrag auto-disable):
        h.thpExplicitOff = false;
        h.thpEnabled = false;
        atomic_store_explicit(&h.memCtrl.oldThpCollapseCursor, startId / stride,
                              memory_order_relaxed);
        uint32_t collapsed1 = HelixMemoryControl_IdleCollapseOldStep(&h, 2U);
        if (collapsed1 > 0U) {
            assert(collapsed1 == 1U);
            assert(atomic_load_explicit(&h.memCtrl.oldThpCollapsedBlocks,
                                        memory_order_relaxed) >= 1ULL);
            for (uint32_t j = 0U; j < stride; j++) {
                assert(HelixRegion_HasFlag(&h.regions[startId + j],
                                           HELIX_REGION_FLAG_THP_COLLAPSED));
            }
            // Second pass over the exact same already-collapsed block must skip
            // it cleanly (0 redundant syscalls).
            atomic_store_explicit(&h.memCtrl.oldThpCollapseCursor,
                                  startId / stride, memory_order_relaxed);
            assert(HelixMemoryControl_IdleCollapseOldStep(&h, 2U) == 0U);
        }

        // Restore region descriptors cleanly before shutdown.
        h.thpExplicitOff = savedExplicitOff;
        h.thpEnabled = savedThpEnabled;
        for (uint32_t j = 0U; j < stride; j++) {
            HelixRegion *rj = &h.regions[startId + j];
            atomic_store_explicit(&rj->state, savedSt[j], memory_order_release);
            atomic_store_explicit(&rj->top, savedTop[j], memory_order_release);
            atomic_store_explicit(&rj->regionFlags, savedFlags[j],
                                  memory_order_release);
        }
        HelixHeap_Shutdown(&h);
    }

    printf("  [Test 131] PASS (pure LLC multi-CCD/SMT/partial-affinity/cap "
           "grouping, THP_COLLAPSED CAS lifecycle & background OLD "
           "MADV_COLLAPSE gating OK)\n");
}

// =============================================================================
// Test 132: Conservative 2-Region Parked-VT Young Pin-Cache + Overflow/RawPtr
//           Fallback + Batch Handle Prefetcher + Exact To-Space Reserve
//           Conservation (`HELIX_RESERVE_GC_YOUNG` / `HELIX_RESERVE_GC_OLD`)
// =============================================================================
static _Atomic(uintptr_t) test132Roots[4];
static _Atomic(uint64_t) test132PrefetchBatches;
static _Atomic(uint64_t) test132PrefetchHandles;

static void test132HandlePrefetcher(void *const *handles, size_t count) {
    assert(handles != NULL && count > 0U);
    for (size_t i = 0U; i < count; i++) {
        assert(handles[i] != NULL);
    }
    atomic_fetch_add_explicit(&test132PrefetchBatches, 1ULL,
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&test132PrefetchHandles, (uint64_t)count,
                              memory_order_relaxed);
}

static NOINLINE void test132AllocMultiPinnedOwner(_Atomic(uintptr_t) *ownerRoot,
                                                  MockCapturedStack *stackBuf,
                                                  uint32_t regCount,
                                                  uint64_t baseNodeId,
                                                  uint32_t *outRegs) {
    assert(regCount >= 1U && regCount <= 3U);
    for (uint32_t k = 0U; k < regCount; k++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *t = allocNode(baseNodeId + k);
        assert(t != NULL);
        uint32_t rid = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t);
        assert(atomic_load_explicit(&helixHeap.regions[rid].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG);
        for (uint32_t j = 0U; j < k; j++) {
            assert(outRegs[j] != rid);
        }
        outRegs[k] = rid;
        stackBuf->words[k] = (uintptr_t)t;
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(owner != NULL);
    uint32_t ownerReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner);
    for (uint32_t k = 0U; k < regCount; k++) {
        assert(ownerReg != outRegs[k]);
    }
    owner->capturedStackBuf = (void *)stackBuf;
    scalanative_GC_trace_owned(owner, test109ObjectTracer, test109ObjectTracer);
    helixStoreRef(ownerRoot, owner);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void
test132AllocRawPtrPinnedOwner(_Atomic(uintptr_t) *ownerRoot,
                              MockCapturedStack *stackBuf,
                              uint64_t targetNodeId, uint32_t *outTargetReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *target = allocNode(targetNodeId);
    assert(target != NULL);
    uint32_t targetReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    assert(atomic_load_explicit(&helixHeap.regions[targetReg].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    *outTargetReg = targetReg;

    TestRawPtrHolder *bp = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
        &helixHeap, rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(bp != NULL);
    bp->rawPtr = (void *)target;
    bp->tag = 132777ULL;
    stackBuf->words[0] = (uintptr_t)bp;

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(owner != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner) != targetReg);
    owner->capturedStackBuf = (void *)stackBuf;
    scalanative_GC_trace_owned(owner, test109ObjectTracer, test109ObjectTracer);
    helixStoreRef(ownerRoot, owner);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

NOINLINE void
test_vt_pin_cache_prefetcher_and_tospace_reserve_conservation(void) {
    printf(
        "[Test 132] 2-region VT pin-cache, 3-region & RawPtr fallback, "
        "batch handle prefetcher & exact To-Space reserve conservation...\n");

    // -------------------------------------------------------------------------
    // 1. 2-region O(1) pin-cache hit + 3-region overflow fallback + RawPtr
    //    box fallback + batch handle prefetcher exclusion of cached entries.
    // -------------------------------------------------------------------------
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint8_t savedMaxPromo = helixHeap.maxPromotionAge;
    uint32_t savedOldTrig = atomic_load_explicit(
        &helixHeap.oldTriggerMinRegions, memory_order_acquire);
    GC_ObjectTracerFn *savedTracer =
        atomic_load_explicit(&helixHeap.objectTracer, memory_order_acquire);
    HelixPrefetchHandlesFn *savedPrefetcher =
        atomic_load_explicit(&helixHeap.handlePrefetcher, memory_order_acquire);
    atomic_store_explicit(&helixHeap.objectTracer, NULL, memory_order_release);
    scalanative_helix_set_handle_prefetcher(test132HandlePrefetcher);
    helixHeap.maxPromotionAge = 8U;
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    for (int i = 0; i < 4; i++) {
        atomic_store_explicit(&test132Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test132Roots[0], &test132Roots[4]);
    atomic_store_explicit(&test109TraceCalls, 0ULL, memory_order_release);
    atomic_store_explicit(&test132PrefetchBatches, 0ULL, memory_order_release);
    atomic_store_explicit(&test132PrefetchHandles, 0ULL, memory_order_release);

    MockCapturedStack *stack2 =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    MockCapturedStack *stack3 =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    MockCapturedStack *stackRaw =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    assert(stack2 != NULL && stack3 != NULL && stackRaw != NULL);

    uint32_t regs2[2] = {UINT32_MAX, UINT32_MAX};
    uint32_t regs3[3] = {UINT32_MAX, UINT32_MAX, UINT32_MAX};
    uint32_t regRawTarget = UINT32_MAX;
    test132AllocMultiPinnedOwner(&test132Roots[0], stack2, 2U, 132100ULL,
                                 regs2);
    test132AllocMultiPinnedOwner(&test132Roots[1], stack3, 3U, 132200ULL,
                                 regs3);
    test132AllocRawPtrPinnedOwner(&test132Roots[2], stackRaw, 132300ULL,
                                  &regRawTarget);

    // Cycle 1: All 3 owners are uncached, so the batch prefetcher receives all
    // 3 handles and all 3 stacks are traced once. `stack2` caches both
    // `(regs2[0], regs2[1])`; `stack3` overflows (>2 Young regions) and
    // `stackRaw` hits a RAW_PTR box, so neither caches `youngCleanHandle`.
    test109AllocFreshDummyYoung(132901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&test109TraceCalls, memory_order_acquire) ==
           3ULL);
    assert(atomic_load_explicit(&test132PrefetchBatches,
                                memory_order_acquire) >= 1ULL);
    assert(atomic_load_explicit(&test132PrefetchHandles,
                                memory_order_acquire) == 3ULL);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) == 0ULL);
    for (uint32_t k = 0U; k < 2U; k++) {
        assert(atomic_load_explicit(&helixHeap.regions[regs2[k]].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);
        assert(atomic_load_explicit(&helixHeap.regions[regs2[k]].age,
                                    memory_order_acquire) == 1U);
    }
    for (uint32_t k = 0U; k < 3U; k++) {
        assert(atomic_load_explicit(&helixHeap.regions[regs3[k]].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);
    }
    assert(atomic_load_explicit(&helixHeap.regions[regRawTarget].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);

    // Cycle 2 (`age 1 -> 2`):
    // - `stack2` MUST replay BOTH `regs2[0]` and `regs2[1]` in O(1) without
    //   tracing or prefetching (`lastStwSpecialYoungSkipped == 1`).
    // - `stack3` (overflow) and `stackRaw` (RawPtr indirection) MUST be
    //   prefetched and re-traced (`+2` trace calls, `+2` prefetched handles),
    //   keeping all 4 of their target Young regions pinned at age 2!
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    quiesceBgGcEnd();
    test109AllocFreshDummyYoung(132902ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&test109TraceCalls, memory_order_acquire) ==
           5ULL);
    assert(atomic_load_explicit(&test132PrefetchHandles,
                                memory_order_acquire) == 5ULL);
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) == 1ULL);
    for (uint32_t k = 0U; k < 2U; k++) {
        assert(atomic_load_explicit(&helixHeap.regions[regs2[k]].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);
        assert(atomic_load_explicit(&helixHeap.regions[regs2[k]].age,
                                    memory_order_acquire) == 2U);
    }
    for (uint32_t k = 0U; k < 3U; k++) {
        assert(atomic_load_explicit(&helixHeap.regions[regs3[k]].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);
        assert(atomic_load_explicit(&helixHeap.regions[regs3[k]].age,
                                    memory_order_acquire) == 2U);
    }
    assert(atomic_load_explicit(&helixHeap.regions[regRawTarget].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[regRawTarget].age,
                                memory_order_acquire) == 2U);

    // Cycle 3 (`age 2 -> 3 == vtPinnedPromoAge`):
    // - `stack2` tenures BOTH `regs2[0]` and `regs2[1]` to OLD in O(1) (`+0`
    //   trace calls!) and clears both cached pin slots.
    // - `stack3` tenures all 3 regions to OLD on its scan and now caches clean
    //   `youngCleanHandle` (0 non-tenuring Young regions remain!).
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    quiesceBgGcEnd();
    test109AllocFreshDummyYoung(132903ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    for (uint32_t k = 0U; k < 2U; k++) {
        assert(atomic_load_explicit(&helixHeap.regions[regs2[k]].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
    }
    for (uint32_t k = 0U; k < 3U; k++) {
        assert(atomic_load_explicit(&helixHeap.regions[regs3[k]].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
    }
    // Cycle 4: both `stack2` and `stack3` now skip in O(1); only `stackRaw`
    // (whose target is pinned via BoxedPtr, not VT-pin-tenured at age 3) scans.
    uint64_t callsBefore4 =
        atomic_load_explicit(&test109TraceCalls, memory_order_acquire);
    uint64_t prefBefore4 =
        atomic_load_explicit(&test132PrefetchHandles, memory_order_acquire);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 8U,
                          memory_order_release);
    quiesceBgGcEnd();
    test109AllocFreshDummyYoung(132904ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.lastStwSpecialYoungSkipped,
                                memory_order_acquire) == 2ULL);
    assert(atomic_load_explicit(&test109TraceCalls, memory_order_acquire) ==
           callsBefore4 + 1ULL);
    assert(atomic_load_explicit(&test132PrefetchHandles,
                                memory_order_acquire) == prefBefore4 + 1ULL);

    // Release all Test 132 owners and restore tracer/prefetcher cleanly.
    test109ResumeOwner(&test132Roots[0], stack2);
    test109ResumeOwner(&test132Roots[1], stack3);
    test109ResumeOwner(&test132Roots[2], stackRaw);
    free(stack2);
    free(stack3);
    free(stackRaw);
    scalanative_GC_remove_roots(&test132Roots[0], &test132Roots[4]);

    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.objectTracer, savedTracer,
                          memory_order_release);
    scalanative_helix_set_handle_prefetcher(savedPrefetcher);
    helixHeap.maxPromotionAge = savedMaxPromo;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldTrig,
                          memory_order_release);
    quiesceBgGcEnd();

    // -------------------------------------------------------------------------
    // 2. Exact To-Space Reserve Conservation (`HELIX_RESERVE_GC_YOUNG` and
    //    `HELIX_RESERVE_GC_OLD`) on regionLock, hotFreeMag, and 4x Medium copy.
    // -------------------------------------------------------------------------
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 2a. Pure saturating conservation helper unit assertions.
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 5U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.activeOldGroupToSpaceReserve, 7U,
                          memory_order_release);
    helixConsumeGcToSpaceReserve(&helixHeap, HELIX_RESERVE_GC, 3U);
    assert(atomic_load_explicit(&helixHeap.activeYoungToSpaceReserve,
                                memory_order_acquire) == 5U);
    assert(atomic_load_explicit(&helixHeap.activeOldGroupToSpaceReserve,
                                memory_order_acquire) == 7U);
    helixConsumeGcToSpaceReserve(&helixHeap, HELIX_RESERVE_GC_YOUNG, 2U);
    assert(atomic_load_explicit(&helixHeap.activeYoungToSpaceReserve,
                                memory_order_acquire) == 3U);
    helixConsumeGcToSpaceReserve(&helixHeap, HELIX_RESERVE_GC_YOUNG, 10U);
    assert(atomic_load_explicit(&helixHeap.activeYoungToSpaceReserve,
                                memory_order_acquire) == 0U);
    helixConsumeGcToSpaceReserve(&helixHeap, HELIX_RESERVE_GC_OLD, 4U);
    assert(atomic_load_explicit(&helixHeap.activeOldGroupToSpaceReserve,
                                memory_order_acquire) == 3U);
    helixConsumeGcToSpaceReserve(&helixHeap, HELIX_RESERVE_GC_OLD, 9U);
    assert(atomic_load_explicit(&helixHeap.activeOldGroupToSpaceReserve,
                                memory_order_acquire) == 0U);

    // 2b. Live-heap single-region copy (both drained regionLock path and
    //     hotFreeMag fast path) decrements `activeYoungToSpaceReserve` 1-for-1.
    HelixAllocBuffer testPlab;
    memset(&testPlab, 0, sizeof(testPlab));
    testPlab.regionId = UINT32_MAX;
    HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
    mutex_lock(&helixHeap.regionLock);
    HelixHeap_DrainHotFreeMagLocked(&helixHeap);
    mutex_unlock(&helixHeap.regionLock);
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 10U,
                          memory_order_release);
    uint32_t freeBefore1 =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    void *copyY1 =
        helix_allocCopyMode(&helixHeap, &testPlab, HELIX_REGION_YOUNG_SURVIVOR,
                            1U, 64U, HELIX_RESERVE_GC_YOUNG, false);
    assert(copyY1 != NULL);
    HelixHeap_UndoCopy(&helixHeap, &testPlab, copyY1, 64U);
    HelixHeap_RetirePlab(&helixHeap, &testPlab);
    assert(atomic_load_explicit(&helixHeap.activeYoungToSpaceReserve,
                                memory_order_acquire) == 9U);
    assert(
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire) +
            1U ==
        freeBefore1);

    // Second fresh region allocation hits `hotFreeMag` (refilled by step 1)
    // and MUST also decrement `activeYoungToSpaceReserve` 9 -> 8.
    HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
    testPlab.regionId = UINT32_MAX;
    void *copyY2 =
        helix_allocCopyMode(&helixHeap, &testPlab, HELIX_REGION_YOUNG_SURVIVOR,
                            1U, 64U, HELIX_RESERVE_GC_YOUNG, false);
    assert(copyY2 != NULL);
    HelixHeap_UndoCopy(&helixHeap, &testPlab, copyY2, 64U);
    HelixHeap_RetirePlab(&helixHeap, &testPlab);
    assert(atomic_load_explicit(&helixHeap.activeYoungToSpaceReserve,
                                memory_order_acquire) == 8U);

    // 2c. Old single-region copy (`HELIX_RESERVE_GC_OLD`) decrements
    //     `activeOldGroupToSpaceReserve` by 1; 4x Medium copy decrements by 4.
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    testPlab.regionId = UINT32_MAX;
    atomic_store_explicit(&helixHeap.activeOldGroupToSpaceReserve, 10U,
                          memory_order_release);
    void *copyO1 = helix_allocCopyMode(&helixHeap, &testPlab, HELIX_REGION_OLD,
                                       0U, 64U, HELIX_RESERVE_GC_OLD, false);
    assert(copyO1 != NULL);
    HelixHeap_UndoCopy(&helixHeap, &testPlab, copyO1, 64U);
    HelixHeap_RetirePlab(&helixHeap, &testPlab);
    assert(atomic_load_explicit(&helixHeap.activeOldGroupToSpaceReserve,
                                memory_order_acquire) == 9U);

    if (helixHeap.maxRegions >= HELIX_MEDIUM_SUPER_SPAN * 4U) {
        HelixMediumPool_Reset(&helixHeap.activeMediumPool);
        size_t medSz = (helixHeap.regionSize >> 1) + 64U;
        void *copyMed = helix_allocMediumCopyMode(&helixHeap, medSz, false,
                                                  HELIX_RESERVE_GC_OLD);
        assert(copyMed != NULL);
        assert(atomic_load_explicit(&helixHeap.activeOldGroupToSpaceReserve,
                                    memory_order_acquire) ==
               (9U - HELIX_MEDIUM_SUPER_SPAN));
    }

    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.activeOldGroupToSpaceReserve, 0U,
                          memory_order_release);
    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 132] PASS (2-region VT pin-cache, 3-region & RawPtr "
           "fallback, batch handle prefetcher & exact To-Space reserve "
           "conservation OK)\n");
}

// =============================================================================
// Test 135: Raw Deferred Old Words (Init-Old-Mark), O(1) Init-Group-g
//           `oldPinHandle`/`oldPinR[6]` Cache Replay & Fallback, Skipped-
//           Special STW Burst Discounting, and Final-Mark Slot Prefetcher
// =============================================================================
typedef struct Test135VisitCtx {
    Object *seen[16];
    uint32_t count;
} Test135VisitCtx;

static void test135CollectVisited(HelixHeap *heap, Object *obj, void *rawCtx) {
    (void)heap;
    Test135VisitCtx *c = (Test135VisitCtx *)rawCtx;
    if (c->count < 16U) {
        c->seen[c->count++] = obj;
    }
}

static bool test135SawObj(const Test135VisitCtx *c, const Object *target) {
    for (uint32_t i = 0U; i < c->count; i++) {
        if (c->seen[i] == target) {
            return true;
        }
    }
    return false;
}

static _Atomic(uint64_t) test135SlotPrefetchHits;
static void test135MockSlotPrefetch(void *const *handles, size_t count) {
    (void)handles;
    atomic_fetch_add_explicit(&test135SlotPrefetchHits, (uint64_t)count,
                              memory_order_relaxed);
}

static _Atomic(uintptr_t) test135Roots[12];

NOINLINE void
test_vt_raw_deferred_old_roots_old_pin_cache_and_skipped_burst(void) {
    printf("[Test 135] Raw deferred Old words, O(1) Init-Group-g oldPinR[6] "
           "replay, skipped-special STW burst & slot prefetcher...\n");

    // 1. Skipped-special STW burst & work-unit discounting policy.
    assert(HelixPolicy_ComputeEffectiveStwSpecialCount(20481U, 19744U, 600U,
                                                       true) < 1024U);
    assert(HelixPolicy_ComputeEffectiveStwSpecialCount(20481U, 19744U, 600U,
                                                       false) == 20481U);
    assert(HelixPolicy_ComputeEffectiveStwSpecialCount(20481U, 18000U, 0U,
                                                       true) >= 2481U);
    assert(HelixPolicy_ComputeEffectiveStwSpecialCount(
               100U, UINT64_MAX - 5ULL, 100ULL, true) == (100U >> 6));
    assert(HelixPolicy_ComputeEffectiveStwSpecialCount(0U, 50U, 50U, true) ==
           0U);

    // 2. Slot prefetcher hook registration round-trip.
    HelixPrefetchHandlesFn *savedSlotPref =
        atomic_load_explicit(&helixHeap.slotPrefetcher, memory_order_acquire);
    atomic_store_explicit(&test135SlotPrefetchHits, 0ULL, memory_order_relaxed);
    scalanative_helix_set_slot_prefetcher(test135MockSlotPrefetch);
    assert(
        atomic_load_explicit(&helixHeap.slotPrefetcher, memory_order_acquire) ==
        test135MockSlotPrefetch);
    scalanative_helix_set_slot_prefetcher(savedSlotPref);

    // 3. Raw pre-TAMS Old deferred roots (`HelixDeferredRoots_NoteRawOldWord`)
    //    + concurrent `VisitSlow` resolution (exact + interior pointers,
    //    dead-owner non-marking) AND `Init-Old-Mark` -> `Init-Group-g` O(1)
    //    `oldPinHandle` / `oldPinR[6]` replay + overflow + RAW_PTR fallback.
    for (int i = 0; i < 12; i++) {
        atomic_store_explicit(&test135Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test135Roots[0], &test135Roots[12]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixCollector_CollectOld(&helixHeap, true);

    // Allocate 7 Old nodes in 7 distinct Old regions (forcing a fresh Old
    // region between each by resetting activeOldCopyPool & allocating in Young
    // + promoting, or directly allocating into distinct Old regions via PLAB).
    quiesceBgGcBegin();
    TestNode *oldNodes[7];
    uint32_t oldRegIds[7];
    for (uint32_t k = 0U; k < 7U; k++) {
        HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
        HelixAllocBuffer plab = {.regionId = UINT32_MAX,
                                 .nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES};
        void *mem = helix_allocCopyMode(
            &helixHeap, &plab, HELIX_REGION_OLD, 0U,
            Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT),
            HELIX_RESERVE_GC_OLD, false);
        assert(mem != NULL);
        HelixHeap_RetirePlab(&helixHeap, &plab);
        memset(mem, 0, sizeof(TestNode));
        TestNode *n = (TestNode *)mem;
        Object_SetRtti((Object *)n, nodeRtti);
        n->magic = 0xCAFEBABE12345678ULL ^ (135000ULL + k);
        n->id = 135000ULL + k;
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)n));
        oldNodes[k] = n;
        oldRegIds[k] = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
        atomic_store_explicit(&test135Roots[k], (uintptr_t)n,
                              memory_order_release);
        for (uint32_t j = 0U; j < k; j++) {
            assert(oldRegIds[j] != oldRegIds[k]);
        }
    }

    // Allocate 3 Old `MockSuspendedStacks` owners (`ownerA`, `ownerB` sharing
    // `oldNodes[0]`, and `ownerOverflow` pointing to all 7 distinct Old
    // regions).
    MockSuspendedStacks *owners[3];
    for (uint32_t k = 0U; k < 3U; k++) {
        HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
        HelixAllocBuffer plab = {.regionId = UINT32_MAX,
                                 .nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES};
        size_t oSz =
            Helix_AlignUp(sizeof(MockSuspendedStacks), HELIX_ALLOC_ALIGNMENT);
        void *mem = helix_allocCopyMode(&helixHeap, &plab, HELIX_REGION_OLD, 0U,
                                        oSz, HELIX_RESERVE_GC_OLD, false);
        assert(mem != NULL);
        HelixHeap_RetirePlab(&helixHeap, &plab);
        memset(mem, 0, oSz);
        Object_SetRtti((Object *)mem, suspendedStacksRtti);
        HelixBitmap_SetAtomic(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)mem));
        owners[k] = (MockSuspendedStacks *)mem;
        atomic_store_explicit(&test135Roots[7U + k], (uintptr_t)mem,
                              memory_order_release);
    }

    // Update `tams = top` on all committed regions to mirror Init-Old-Mark STW.
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t r = 0U; r < comm; r++) {
        uintptr_t top = atomic_load_explicit(&helixHeap.regions[r].top,
                                             memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[r].tams, top,
                              memory_order_release);
    }

    MockCapturedStack *stkA =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    MockCapturedStack *stkB =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    MockCapturedStack *stkOv =
        (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
    assert(stkA != NULL && stkB != NULL && stkOv != NULL);
    // `stkA`: exact ptr to `oldNodes[0]` + interior ptr into `oldNodes[1]`.
    stkA->words[0] = (uintptr_t)oldNodes[0];
    stkA->words[1] = (uintptr_t)oldNodes[1] + sizeof(ObjectHeader);
    // `stkB`: shares `oldNodes[0]` (proves `oldPinR` recording happens BEFORE
    // worker-wide `seenWords` dedup!) + `oldNodes[2]`.
    stkB->words[0] = (uintptr_t)oldNodes[0];
    stkB->words[1] = (uintptr_t)oldNodes[2];
    // `stkOv`: touches all 7 distinct Old regions (> 6 cap -> must overflow!).
    for (uint32_t k = 0U; k < 7U; k++) {
        stkOv->words[k] = (uintptr_t)oldNodes[k];
    }
    owners[0]->capturedStackBuf = stkA;
    owners[1]->capturedStackBuf = stkB;
    owners[2]->capturedStackBuf = stkOv;

    GC_ObjectTracerFn *savedTracer =
        atomic_load_explicit(&helixHeap.objectTracer, memory_order_acquire);
    atomic_store_explicit(&helixHeap.objectTracer, test109ObjectTracer,
                          memory_order_release);
    atomic_store_explicit(&test109TraceCalls, 0ULL, memory_order_relaxed);

    // 3a. Simulate Init-Old-Mark STW scan with `HelixDeferredRoots_Prepare`:
    //     both `ownerA` and `ownerB` should capture raw Old words via
    //     `NoteRawOldWord` AND populate `oldPinHandle` + `oldPinR[0..5]`;
    //     `ownerOverflow` should capture raw words but clear `oldPinHandle`.
    HelixDeferredRoots_Prepare(&helixHeap);
    assert(helixHeap.deferredRoots.owners != NULL);

    Test135VisitCtx plainRoots = {0};
    HelixDeferredRootsWriter writer;
    HelixDeferredRootsWriter_Init(&writer, test135CollectVisited, &plainRoots);
    HelixLocalStack rawYoung;
    HelixWorkQueue_Clear(&helixHeap.oldMarkRawYoungRoots);
    HelixLocalStack_Init(&rawYoung, &helixHeap.oldMarkRawYoungRoots);
    uintptr_t seenWords[HELIX_STW_OLD_MARK_SEEN_SLOTS];
    memset(seenWords, 0, sizeof(seenWords));

    HelixSpecialEntry entries[3];
    for (uint32_t k = 0U; k < 3U; k++) {
        entries[k].obj = (Object *)owners[k];
        HelixSpecialEntry_ClearAllCaches(&entries[k]);
    }
    uint64_t popCount = 0ULL;
    for (uint32_t k = 0U; k < 3U; k++) {
        helix_scanSpecialEntrySTW(
            &helixHeap, &entries[k], true, comm, false, true, true,
            HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG, -1, 0U, NULL, seenWords,
            test135CollectVisited, &plainRoots, &rawYoung, NULL, &popCount,
            NULL, NULL, &writer);
    }
    HelixLocalStack_Flush(&rawYoung);
    HelixWorkQueue_Clear(&helixHeap.oldMarkRawYoungRoots);

    // Zero plain-root fallbacks (all Old referents stayed deferred in raw
    // runs!), 2 of 3 owners populated `oldPinHandle` (`stkOv` overflowed > 6).
    assert(plainRoots.count == 0U);
    assert(popCount == 2ULL);
    assert(entries[0].oldPinHandle == (void *)stkA);
    assert(entries[1].oldPinHandle == (void *)stkB);
    assert(entries[2].oldPinHandle == NULL);
    // Verify BOTH `entries[0]` and `entries[1]` recorded `oldRegIds[0]`!
    assert((entries[0].oldPinR[0] == oldRegIds[0] &&
            entries[0].oldPinR[1] == oldRegIds[1]) ||
           (entries[0].oldPinR[0] == oldRegIds[1] &&
            entries[0].oldPinR[1] == oldRegIds[0]));
    assert(entries[0].oldPinR[2] == UINT32_MAX);
    assert((entries[1].oldPinR[0] == oldRegIds[0] &&
            entries[1].oldPinR[1] == oldRegIds[2]) ||
           (entries[1].oldPinR[0] == oldRegIds[2] &&
            entries[1].oldPinR[1] == oldRegIds[0]));
    assert(entries[1].oldPinR[2] == UINT32_MAX);

    // Verify `HelixDeferredRoots_VisitSlow` resolves raw exact & interior
    // Old words on `owners[0]` while NOT visiting `owners[1]` leaves
    // `oldNodes[2]` unvisited (dead-owner non-marking preserved).
    Test135VisitCtx visitedA = {0};
    HelixDeferredRoots_Visit(&helixHeap, (Object *)owners[0],
                             test135CollectVisited, &visitedA);
    assert(test135SawObj(&visitedA, (const Object *)oldNodes[0]));
    assert(test135SawObj(&visitedA, (const Object *)oldNodes[1]));
    assert(!test135SawObj(&visitedA, (const Object *)oldNodes[2]));

    HelixDeferredRoots_Release(&helixHeap);

    // 3b. Simulate Init-Group-g STW targeting `oldRegIds[0]` (groupId = 0):
    //     `entries[0]` and `entries[1]` MUST pin `oldRegIds[0]` in O(1) with
    //     ZERO tracer calls and `skipped == 2`, while `entries[2]` (overflowed)
    //     falls back to full tracer scan!
    atomic_store_explicit(&helixHeap.regions[oldRegIds[0]].groupId, 0,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRegIds[0]].cyclePinned, 0U,
                          memory_order_release);
    uint64_t groupBits[HELIX_YOUNG_BITSET_WORDS];
    memset(groupBits, 0, sizeof(groupBits));
    assert(oldRegIds[0] < HELIX_YOUNG_BITSET_MAX_REGIONS);
    groupBits[oldRegIds[0] >> 6] |= (1ULL << (oldRegIds[0] & 63U));

    uint64_t callsBeforeGrp =
        atomic_load_explicit(&test109TraceCalls, memory_order_acquire);
    uint64_t grpSkipped = 0ULL;
    helix_scanSpecialEntrySTW(&helixHeap, &entries[0], true, comm, true, false,
                              false, HELIX_ROOT_FILTER_OLD_GROUP, 0, 0U,
                              groupBits, NULL, NULL, NULL, NULL, &grpSkipped,
                              NULL, NULL, NULL, NULL);
    assert(grpSkipped == 1ULL);
    assert(atomic_load_explicit(&test109TraceCalls, memory_order_acquire) ==
           callsBeforeGrp);
    assert((atomic_load_explicit(&helixHeap.regions[oldRegIds[0]].cyclePinned,
                                 memory_order_acquire) &
            HELIX_CYCLE_PIN_OLD_GROUP) != 0U);

    // 3c. Positive-control RAW_PTR fallback: if `oldRegIds[2]` acquires
    //     `HELIX_REGION_FLAG_RAW_PTR` between Init-Old-Mark and Init-Group-g,
    //     `entries[1]` MUST reject cached replay, clear `oldPinHandle`, and
    //     invoke the tracer for full stack scan!
    HelixRegion_SetFlag(&helixHeap.regions[oldRegIds[2]],
                        HELIX_REGION_FLAG_RAW_PTR);
    if (helixHeap.rawPtrRegionBitmap != NULL) {
        atomic_fetch_or_explicit(
            &helixHeap.rawPtrRegionBitmap[oldRegIds[2] >> 6],
            1ULL << (oldRegIds[2] & 63U), memory_order_release);
    }
    uint64_t callsBeforeRaw =
        atomic_load_explicit(&test109TraceCalls, memory_order_acquire);
    uint64_t rawSkipped = 0ULL;
    helix_scanSpecialEntrySTW(&helixHeap, &entries[1], true, comm, true, false,
                              false, HELIX_ROOT_FILTER_OLD_GROUP, 0, 0U,
                              groupBits, NULL, NULL, NULL, NULL, &rawSkipped,
                              NULL, NULL, NULL, NULL);
    assert(rawSkipped == 0ULL);
    assert(entries[1].oldPinHandle == NULL);
    assert(atomic_load_explicit(&test109TraceCalls, memory_order_acquire) ==
           callsBeforeRaw + 1ULL);

    // Clean up flags, roots, tracer, and synthetic allocations.
    HelixRegion_ClearFlag(&helixHeap.regions[oldRegIds[2]],
                          HELIX_REGION_FLAG_RAW_PTR);
    if (helixHeap.rawPtrRegionBitmap != NULL) {
        atomic_fetch_and_explicit(
            &helixHeap.rawPtrRegionBitmap[oldRegIds[2] >> 6],
            ~(1ULL << (oldRegIds[2] & 63U)), memory_order_release);
    }
    atomic_store_explicit(&helixHeap.regions[oldRegIds[0]].groupId, -1,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRegIds[0]].cyclePinned, 0U,
                          memory_order_release);
    owners[0]->capturedStackBuf = NULL;
    owners[1]->capturedStackBuf = NULL;
    owners[2]->capturedStackBuf = NULL;
    free(stkA);
    free(stkB);
    free(stkOv);
    atomic_store_explicit(&helixHeap.objectTracer, savedTracer,
                          memory_order_release);
    for (int i = 0; i < 12; i++) {
        atomic_store_explicit(&test135Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test135Roots[0], &test135Roots[12]);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 135] PASS (NoteRawOldWord concurrent resolve + dead-owner "
           "isolation, oldPinR[6] O(1) Init-Group-g replay + >6/RAW_PTR "
           "fallback, skipped-special STW burst & slot prefetcher OK)\n");
}

// =============================================================================
// Test 136: Early Concurrent Old-Mark Trigger on Newly Pinned Old Regions &
//           Anti-Thrash Backoff / Watermark Invariants
// =============================================================================
static _Atomic(uintptr_t) test136Roots[64];

static NOINLINE void test136AllocateDeadPinnedYoungRegions(uint32_t count) {
    for (uint32_t k = 0U; k < count; k++) {
        HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *n = allocNode(136000ULL + k);
        assert(n != NULL);
        scalanative_GC_helix_pin((void *)n);
    }
    // Allocate one unpinned Young region so Init-Young has csetCount >= 1.
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *unpinned = allocNode(136999ULL);
    assert(unpinned != NULL);
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
}

static NOINLINE void test136AllocateLivePinnedYoungRegions(uint32_t count) {
    assert(count <= 64U);
    for (uint32_t k = 0U; k < count; k++) {
        HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *n = allocNode(136500ULL + k);
        assert(n != NULL);
        scalanative_GC_helix_pin((void *)n);
        atomic_store_explicit(&test136Roots[k], (uintptr_t)n,
                              memory_order_release);
    }
    // Allocate one unpinned Young region so Init-Young has csetCount >= 1.
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *unpinned = allocNode(136998ULL);
    assert(unpinned != NULL);
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
}

// Waits for the Old GC after the `before`-th one. The request may be the first
// one, so on a busy host the thread that serves it may take a while to start.
static void test136WaitForOldGc(uint64_t before) {
    const uint64_t deadline = Time_current_nanos() + 30ULL * 1000000000ULL;
    while (atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire) <=
               before ||
           atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire)) {
        if (Time_current_nanos() > deadline) {
            break;
        }
        helix_waitBgProgressSlice(&helixHeap, 2000000ULL);
        HelixMutator_SafeYieldBackoff(true);
    }
}

NOINLINE void test_perm_pin_old_early_trigger_and_anti_thrash(void) {
    printf("[Test 136] Early permPinOld Old-Mark trigger, reclamation & "
           "live-pin anti-thrash...\n");

    // 1. Pure policy assertions across heap geometries, zero-reclaim backoff,
    //    suppression, and clamping.
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(15U, 10U, 0U) ==
           UINT32_MAX);
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(128U, 0U, 0U) ==
           UINT32_MAX);
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(128U, 83U, 0U) == 25U);
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(128U, 83U, 1U) == 50U);
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(128U, 83U, 2U) ==
           UINT32_MAX);
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(256U, 166U, 0U) == 51U);
    assert(HelixPolicy_ComputePermPinOldTriggerRegions(512U, 332U, 0U) == 103U);
    // Immortal singleton stripe safety: 1..7 pinned regions never
    // false-trigger.
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 7U, 7U, 83U, 0U,
                                                  0U, false));
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 24U, 24U, 83U, 0U,
                                                  0U, false));
    assert(HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 25U, 25U, 83U, 0U,
                                                 0U, false));
    // Active Old GC, oldMinR suppression, and >=2 zero-reclaim cycles suppress.
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 40U, 40U, 83U, 0U,
                                                  0U, true));
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 40U, 40U, 83U,
                                                  128U, 0U, false));
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 256U, 40U, 40U, 83U,
                                                  256U, 0U, false));
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 40U, 40U, 83U, 0U,
                                                  2U, false));
    // Clamp permPinOldNew to oldR so freed Old regions cannot false-trigger.
    assert(!HelixPolicy_ShouldTriggerPermPinOldGC(128U, 128U, 10U, 40U, 83U, 0U,
                                                  0U, false));

    // 2. Live-heap end-to-end verification: dead permPinOld triggers early Old
    //    Mark well below normal `baseDyn`, resets `permPinOldNewSinceMajorGc`,
    //    and reclaims the dead pinned Old regions.
    for (uint32_t i = 0U; i < 64U; i++) {
        atomic_store_explicit(&test136Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test136Roots[0], &test136Roots[64]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) == 0U);

    // Ensure committed >= 32 so `thresh < baseDyn` has clear separation.
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    if (comm < 48U && helixHeap.maxRegions >= 48U) {
        HelixHeap_TryGrow(&helixHeap, 48U - comm);
        comm = HelixHeap_CommittedRegions(&helixHeap);
    }
    uint32_t baseDyn =
        HelixCollector_ComputeBaseOldTriggerRegions(&helixHeap, comm);
    uint32_t thresh =
        HelixPolicy_ComputePermPinOldTriggerRegions(comm, baseDyn, 0U);
    assert(thresh < UINT32_MAX && thresh >= 8U && thresh <= 48U);

    // Suppress background Old GC temporarily while creating `thresh` dead
    // pinned Young regions, then release and verify CheckTriggers fires early.
    uint32_t savedOldMin = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                                memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.consecutiveZeroReclaimOldGcs, 0U,
                          memory_order_release);
    test136AllocateDeadPinnedYoungRegions(thresh);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    uint32_t newPermPin = atomic_load_explicit(
        &helixHeap.permPinOldNewSinceMajorGc, memory_order_acquire);
    uint32_t oldBefore =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t baseDynNow =
        HelixCollector_ComputeBaseOldTriggerRegions(&helixHeap, commNow);
    uint32_t threshNow =
        HelixPolicy_ComputePermPinOldTriggerRegions(commNow, baseDynNow, 0U);
    assert(newPermPin >= thresh);
    if (newPermPin < threshNow) {
        test136AllocateDeadPinnedYoungRegions(threshNow - newPermPin);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        newPermPin = atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                          memory_order_acquire);
        oldBefore = atomic_load_explicit(&helixHeap.oldRegionCount,
                                         memory_order_acquire);
        commNow = HelixHeap_CommittedRegions(&helixHeap);
        baseDynNow =
            HelixCollector_ComputeBaseOldTriggerRegions(&helixHeap, commNow);
    }
    assert(oldBefore < baseDynNow);

    // Re-enable proactive Old trigger and confirm early Old GC fires and
    // reclaims the dead permanently-pinned Old regions.
    uint64_t oldGcBefore =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, 0U,
                          memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    test136WaitForOldGc(oldGcBefore);
    assert(atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire) >
           oldGcBefore);
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) == 0U);
    uint32_t oldAfterDead =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    assert(oldAfterDead < oldBefore);

    // 3. Anti-thrash on genuinely LIVE permPinOld regions + 0->1-only tracking
    //    when pinning multiple objects inside an already-OLD region.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    comm = HelixHeap_CommittedRegions(&helixHeap);
    baseDyn = HelixCollector_ComputeBaseOldTriggerRegions(&helixHeap, comm);
    thresh = HelixPolicy_ComputePermPinOldTriggerRegions(comm, baseDyn, 0U);
    assert(thresh < UINT32_MAX && thresh <= 48U);

    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.consecutiveZeroReclaimOldGcs, 0U,
                          memory_order_release);
    test136AllocateLivePinnedYoungRegions(thresh);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) >= thresh);

    uint64_t oldGcBeforeLive =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, 0U,
                          memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    test136WaitForOldGc(oldGcBeforeLive);
    uint64_t oldGcAfterLive =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    assert(oldGcAfterLive == oldGcBeforeLive + 1ULL);
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) == 0U);

    // Calling CheckTriggers repeatedly while live pinned Old regions stay
    // resident MUST NOT schedule another Old GC (0 thrashing).
    for (int probe = 0; probe < 5; probe++) {
        HelixCollector_CheckTriggers(&helixHeap);
    }
    assert(
        !atomic_load_explicit(&helixHeap.bgRequestOld, memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire) ==
           oldGcAfterLive);

    // 4. Pinning two distinct objects inside the SAME already-OLD region must
    //    increment `permPinOldNewSinceMajorGc` by exactly 1 (0 -> 1 only).
    quiesceBgGcBegin();
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    HelixAllocBuffer oldPlab = {.regionId = UINT32_MAX,
                                .nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES};
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *o1 = (TestNode *)helix_allocCopyMode(&helixHeap, &oldPlab,
                                                   HELIX_REGION_OLD, 0U, nodeSz,
                                                   HELIX_RESERVE_GC_OLD, false);
    TestNode *o2 = (TestNode *)helix_allocCopyMode(&helixHeap, &oldPlab,
                                                   HELIX_REGION_OLD, 0U, nodeSz,
                                                   HELIX_RESERVE_GC_OLD, false);
    assert(o1 != NULL && o2 != NULL);
    HelixHeap_RetirePlab(&helixHeap, &oldPlab);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)o1) ==
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)o2));
    memset(o1, 0, sizeof(TestNode));
    memset(o2, 0, sizeof(TestNode));
    Object_SetRtti((Object *)o1, nodeRtti);
    Object_SetRtti((Object *)o2, nodeRtti);
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)o1));
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)o2));
    atomic_store_explicit(&helixHeap.permPinOldNewSinceMajorGc, 0U,
                          memory_order_release);
    scalanative_GC_helix_pin((void *)o1);
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) == 1U);
    scalanative_GC_helix_pin((void *)o2);
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) == 1U);
    quiesceBgGcEnd();

    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldMin,
                          memory_order_release);
    for (uint32_t i = 0U; i < 64U; i++) {
        atomic_store_explicit(&test136Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test136Roots[0], &test136Roots[64]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.permPinOldNewSinceMajorGc,
                                memory_order_acquire) == 0U);

    printf("  [Test 136] PASS (early permPinOld Old-Mark trigger, dead-pin "
           "reclamation, live-pin zero-thrash & 0->1 Old pin dedup OK)\n");
}

// =============================================================================
// Test 137: Opt B — Newly In-Place-Tenured OLD + YOUNG_FULL_SCAN Linear-Walk
//           Fast Path, Lazy Sparse Materialization & Pre-TAMS Safety Guard
// =============================================================================
static _Atomic(uintptr_t) test137Roots[16];
#define TEST137_ADDR_MASK ((uintptr_t)0x5A5A5A5A5A5A5A5AULL)

static NOINLINE uint32_t test137LinkFreshYoungChildren(uint32_t holderCount,
                                                       uint32_t forbiddenRegion,
                                                       uintptr_t *oldMaskedOut,
                                                       uint64_t idBase) {
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    uint32_t childRegion = UINT32_MAX;
    for (uint32_t k = 0U; k < holderCount; k++) {
        TestNode *child = allocNode(idBase + k);
        assert(child != NULL);
        uint32_t cr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
        assert(cr != forbiddenRegion);
        if (childRegion == UINT32_MAX) {
            childRegion = cr;
        }
        TestNode *holder = (TestNode *)atomic_load_explicit(
            &test137Roots[k], memory_order_acquire);
        assert(holder != NULL);
        helixStoreRef(&holder->next, child);
        oldMaskedOut[k] = ((uintptr_t)child) ^ TEST137_ADDR_MASK;
    }
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    return childRegion;
}

static NOINLINE uintptr_t test137StoreSingleAuxChild(uint32_t rootIdx,
                                                     uint32_t forbiddenRegion,
                                                     uint64_t idVal) {
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *child = allocNode(idVal);
    assert(child != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child) !=
           forbiddenRegion);
    TestNode *holder = (TestNode *)atomic_load_explicit(&test137Roots[rootIdx],
                                                        memory_order_acquire);
    assert(holder != NULL);
    helixStoreRef(&holder->aux, child);
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    return ((uintptr_t)child) ^ TEST137_ADDR_MASK;
}

NOINLINE void test_young_full_scan_tenured_old_linear_walk_fastpath(void) {
    printf("[Test 137] Newly-tenured OLD YOUNG_FULL_SCAN linear-walk fast path "
           "& guards...\n");

    for (uint32_t i = 0U; i < 16U; i++) {
        atomic_store_explicit(&test137Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test137Roots[0], &test137Roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    uint32_t savedSurvPm = atomic_load_explicit(
        &helixHeap.youngSurvivalPermille, memory_order_acquire);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    // Force `lowSurvival == false` so the linear-walk fast path MUST rely on
    // `linearFullScanOld` rather than the low-survival Young heuristic.
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, 500U,
                          memory_order_release);

    // 1. Allocate 12 holders spanning multiple 512B cards in one pinned Young
    //    region (`HELIX_BM_ANCHORS_ONLY`), pointing to unpinned Young children.
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    uint32_t rPin = UINT32_MAX;
    for (uint32_t k = 0U; k < 12U; k++) {
        TestNode *h = allocNode(137000ULL + k);
        assert(h != NULL);
        uint32_t ri = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)h);
        if (rPin == UINT32_MAX) {
            rPin = ri;
            scalanative_GC_helix_pin((void *)h);
        }
        assert(ri == rPin);
        atomic_store_explicit(&test137Roots[k], (uintptr_t)h,
                              memory_order_release);
    }
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    uintptr_t rPinBase =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rPin);
    assert(atomic_load_explicit(&helixHeap.regions[rPin].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.regions[rPin].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    assert(atomic_load_explicit(&helixHeap.regions[rPin].tams,
                                memory_order_acquire) <= rPinBase);

    uintptr_t oldChildMasked[12];
    uint32_t rYoung =
        test137LinkFreshYoungChildren(12U, rPin, oldChildMasked, 137100ULL);
    assert(rYoung != UINT32_MAX && rYoung != rPin);

    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    // Must be tenured in-place to OLD while staying HELIX_BM_ANCHORS_ONLY!
    assert(atomic_load_explicit(&helixHeap.regions[rPin].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[rPin].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    for (uint32_t k = 0U; k < 12U; k++) {
        TestNode *h = (TestNode *)atomic_load_explicit(&test137Roots[k],
                                                       memory_order_acquire);
        TestNode *c = (TestNode *)helixLoadRef(&h->next);
        assert(c != NULL);
        assert((((uintptr_t)c) ^ TEST137_ADDR_MASK) != oldChildMasked[k]);
        assert(c->id == 137100ULL + k);
        assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c) != rYoung);
        uint32_t cReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c);
        HelixRegionState cSt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[cReg].state, memory_order_acquire);
        if (cSt == HELIX_REGION_YOUNG || cSt == HELIX_REGION_YOUNG_SURVIVOR) {
            size_t slotCard =
                HelixHeap_CardIndex(&helixHeap, (uintptr_t)&h->next);
            assert(atomic_load_explicit(
                       (_Atomic(uint8_t) *)&helixHeap.cardTable[slotCard],
                       memory_order_acquire) != HELIX_CARD_CLEAN);
        }
    }

    // 2. Subsequent sparse dirty-card Young GC (`fullYoungScan == false`) MUST
    //    lazily materialize `rPin` to `HELIX_BM_FULL` and evacuate the new
    //    child cleanly.
    uintptr_t oldAuxMasked = test137StoreSingleAuxChild(0U, rPin, 137900ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[rPin].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    TestNode *h0 = (TestNode *)atomic_load_explicit(&test137Roots[0],
                                                    memory_order_acquire);
    TestNode *cAux = (TestNode *)helixLoadRef(&h0->aux);
    assert(cAux != NULL);
    assert((((uintptr_t)cAux) ^ TEST137_ADDR_MASK) != oldAuxMasked);
    assert(cAux->id == 137900ULL);

    // 3. Pre-TAMS safety guard: a newly-tenured OLD region with `tams > base`
    //    MUST NOT bypass materialization.
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *preHolder = allocNode(137940ULL);
    assert(preHolder != NULL);
    uint32_t rPre = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)preHolder);
    assert(rPre != rPin);
    scalanative_GC_helix_pin((void *)preHolder);
    atomic_store_explicit(&test137Roots[12], (uintptr_t)preHolder,
                          memory_order_release);
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    uintptr_t oldPreChildMasked =
        test137StoreSingleAuxChild(12U, rPre, 137950ULL);
    assert(atomic_load_explicit(&helixHeap.regions[rPre].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    quiesceBgGcBegin();
    uintptr_t rPreBase =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rPre);
    atomic_store_explicit(&helixHeap.regions[rPre].tams,
                          rPreBase + HELIX_CARD_SIZE, memory_order_release);
    if (HelixHeap_HasOldMetadata(&helixHeap) &&
        helixHeap.liveBitmap.words != NULL) {
        HelixBitmap_SetAtomic(
            &helixHeap.liveBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)preHolder));
    }
    quiesceBgGcEnd();

    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[rPre].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[rPre].tams,
                                memory_order_acquire) > rPreBase);
    assert(atomic_load_explicit(&helixHeap.regions[rPre].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    TestNode *preChildAfter = (TestNode *)helixLoadRef(&preHolder->aux);
    assert(preChildAfter != NULL);
    assert((((uintptr_t)preChildAfter) ^ TEST137_ADDR_MASK) !=
           oldPreChildMasked);
    assert(preChildAfter->id == 137950ULL);

    atomic_store_explicit(&helixHeap.youngSurvivalPermille, savedSurvPm,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.verifyEnabled, savedVerify,
                          memory_order_release);
    for (uint32_t i = 0U; i < 16U; i++) {
        atomic_store_explicit(&test137Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test137Roots[0], &test137Roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 137] PASS (newly-tenured OLD linear-walk stays "
           "ANCHORS_ONLY, lazy sparse materialization & tams>base guard OK)\n");
}

// =============================================================================
// Test 138: Opt C — Zero-Duplicate Header Slot Scanning & Pointer-Free Fast
//           Skip Across All 6 Mixed RTTI Kinds in an ANCHORS_ONLY Region
// =============================================================================
typedef struct Test138PureInlineObj {
    ObjectHeader header;
    uint64_t magic;
    uint64_t tag;
} Test138PureInlineObj;

typedef struct Test138RefInlineObj {
    ObjectHeader header;
    HelixRef_t ref0;
    HelixRef_t ref1;
    uint64_t magic;
} Test138RefInlineObj;

static _Atomic(uintptr_t) test138Roots[16];
#define TEST138_ADDR_MASK ((uintptr_t)0xA5A5A5A5A5A5A5A5ULL)

static NOINLINE uint32_t test138LinkYoungTargets(uint32_t forbiddenRegion,
                                                 uintptr_t *oldMaskedOut) {
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    uint32_t yReg = UINT32_MAX;

    // 0, 1: inline-ref-map ref-bearing object's 2 slots
    Test138RefInlineObj *inlineHolder =
        (Test138RefInlineObj *)atomic_load_explicit(&test138Roots[2],
                                                    memory_order_acquire);
    TestNode *t0 = allocNode(138100ULL);
    TestNode *t1 = allocNode(138101ULL);
    assert(t0 != NULL && t1 != NULL);
    yReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t0);
    assert(yReg != forbiddenRegion);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t1) == yReg);
    helixStoreRef(&inlineHolder->ref0, t0);
    helixStoreRef(&inlineHolder->ref1, t1);
    oldMaskedOut[0] = ((uintptr_t)t0) ^ TEST138_ADDR_MASK;
    oldMaskedOut[1] = ((uintptr_t)t1) ^ TEST138_ADDR_MASK;

    // 2: non-inline TestNode holder
    TestNode *nodeHolder = (TestNode *)atomic_load_explicit(
        &test138Roots[3], memory_order_acquire);
    TestNode *t2 = allocNode(138102ULL);
    assert(t2 != NULL &&
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t2) == yReg);
    helixStoreRef(&nodeHolder->next, t2);
    oldMaskedOut[2] = ((uintptr_t)t2) ^ TEST138_ADDR_MASK;

    // 3..7: Object[] crossing 512B card boundaries (indices 0, 31, 63, 64, 127)
    static const size_t arrIndices[5] = {0U, 31U, 63U, 64U, 127U};
    ArrayHeader *objArr = (ArrayHeader *)atomic_load_explicit(
        &test138Roots[4], memory_order_acquire);
    HelixRef_t *elems = (HelixRef_t *)(objArr + 1);
    for (size_t k = 0U; k < 5U; k++) {
        TestNode *tk = allocNode(138110ULL + k);
        assert(tk != NULL &&
               HelixHeap_RegionIndex(&helixHeap, (uintptr_t)tk) == yReg);
        helixStoreRef(&elems[arrIndices[k]], tk);
        oldMaskedOut[3U + k] = ((uintptr_t)tk) ^ TEST138_ADDR_MASK;
    }

    // 8: live WeakReference target (kept strongly reachable via
    // `nodeHolder->aux`
    //    so `weakLive` must update its referent to the evacuated address).
    TestWeakRef *weakLive = (TestWeakRef *)atomic_load_explicit(
        &test138Roots[5], memory_order_acquire);
    TestNode *tWeakLive = allocNode(138120ULL);
    assert(tWeakLive != NULL &&
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)tWeakLive) == yReg);
    helixStoreRef(&nodeHolder->aux, tWeakLive);
    helixStoreRef(&weakLive->referent, tWeakLive);
    oldMaskedOut[8] = ((uintptr_t)tWeakLive) ^ TEST138_ADDR_MASK;

    // 9: dead WeakReference target (no strong root -> MUST be cleared to NULL).
    TestWeakRef *weakDead = (TestWeakRef *)atomic_load_explicit(
        &test138Roots[6], memory_order_acquire);
    TestNode *tWeakDead = allocNode(138121ULL);
    assert(tWeakDead != NULL &&
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)tWeakDead) == yReg);
    helixStoreRef(&weakDead->referent, tWeakDead);
    oldMaskedOut[9] = ((uintptr_t)tWeakDead) ^ TEST138_ADDR_MASK;

    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    return yReg;
}

NOINLINE void test_precise_range_scan_pointer_free_skip_and_mixed_rtti(void) {
    printf("[Test 138] Zero-duplicate header slot scan & pointer-free fast "
           "skip across mixed RTTIs...\n");

    static Rtti pureInlineRtti;
    memset(&pureInlineRtti, 0, sizeof(pureInlineRtti));
    pureInlineRtti.size = (int32_t)sizeof(Test138PureInlineObj);
    pureInlineRtti.refFieldOffsets = NULL;
    pureInlineRtti.rt.flags = (int32_t)(0x1380U << RTTI_CLASS_KEY_SHIFT) |
                              RTTI_FLAG_HAS_INLINE_REF_MAP;
    assert(HelixRtti_HasInlineRefMap(pureInlineRtti.rt.flags));
    assert(HelixRtti_InlineRefSlotMask(pureInlineRtti.rt.flags) == 0U);
    assert(HelixObject_IsPointerFree(&pureInlineRtti));

    static Rtti refInlineRtti;
    memset(&refInlineRtti, 0, sizeof(refInlineRtti));
    refInlineRtti.size = (int32_t)sizeof(Test138RefInlineObj);
    refInlineRtti.refFieldOffsets = NULL;
    refInlineRtti.rt.flags = (int32_t)(0x1381U << RTTI_CLASS_KEY_SHIFT) |
                             RTTI_FLAG_HAS_INLINE_REF_MAP |
                             (int32_t)(0x03U << RTTI_INLINE_REF_SLOT_SHIFT);
    assert(HelixRtti_HasInlineRefMap(refInlineRtti.rt.flags));
    assert(HelixRtti_InlineRefSlotMask(refInlineRtti.rt.flags) == 0x03U);

    // Inline-ref-map WeakReference with strong `slotMask == 0` and
    // `RTTI_REFERENCE_KIND_WEAK`: MUST NOT be skipped by the pointer-free
    // fast path in `helix_scanYoungRangePreciseSlotsEx`.
    static Rtti weakInlineRtti;
    memset(&weakInlineRtti, 0, sizeof(weakInlineRtti));
    weakInlineRtti.size = (int32_t)sizeof(TestWeakRef);
    weakInlineRtti.refFieldOffsets = NULL;
    weakInlineRtti.rt.flags = (int32_t)(0x1382U << RTTI_CLASS_KEY_SHIFT) |
                              RTTI_FLAG_HAS_INLINE_REF_MAP |
                              RTTI_REFERENCE_KIND_WEAK;
    assert(HelixRtti_HasInlineRefMap(weakInlineRtti.rt.flags));
    assert(HelixRtti_InlineRefSlotMask(weakInlineRtti.rt.flags) == 0U);
    assert(!HelixObject_IsPointerFree(&weakInlineRtti));

    for (uint32_t i = 0U; i < 16U; i++) {
        atomic_store_explicit(&test138Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_add_roots(&test138Roots[0], &test138Roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    uint32_t savedSurvPm = atomic_load_explicit(
        &helixHeap.youngSurvivalPermille, memory_order_acquire);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, 500U,
                          memory_order_release);

    // Pack all 6 RTTI kinds into ONE pinned ANCHORS_ONLY Young region (`rMix`)
    // via normal TLAB bump allocation (`alloc_small_*` / `alloc_array_1` keep
    // small primitive arrays and pure-value objects inside the normal TLAB).
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    TestNode *pinAnchor = allocNode(138000ULL);
    assert(pinAnchor != NULL);
    uint32_t rMix = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinAnchor);
    scalanative_GC_helix_pin((void *)pinAnchor);

    // Type A: pointer-free byte[] inside `rMix`
    ArrayHeader *byteArr =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 192U);
    assert(byteArr != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)byteArr) == rMix);
    memset((uint8_t *)(byteArr + 1), 0xA5, 192U);

    // Type B: pointer-free inline-ref-map pure-value class inside `rMix`.
    // PITFALL: `alloc_small_N` MUST match `Helix_AlignUp(rtti->size, align)`
    // exactly (24B under `--compact-header`, 32B under default/compressed) so
    // the linear TLAB walker never lands on zero padding between objects.
    size_t pureAlignedSz =
        Helix_AlignUp(sizeof(Test138PureInlineObj), HELIX_ALLOC_ALIGNMENT);
    Test138PureInlineObj *pureObj =
        (Test138PureInlineObj
             *)(pureAlignedSz == 24U
                    ? scalanative_GC_helix_alloc_small_24(&pureInlineRtti)
                    : (pureAlignedSz == 32U
                           ? scalanative_GC_helix_alloc_small_32(
                                 &pureInlineRtti)
                           : scalanative_GC_helix_alloc_small_40(
                                 &pureInlineRtti)));
    assert(pureObj != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pureObj) == rMix);
    pureObj->magic = 0xCAFE1380ULL;
    pureObj->tag = 138001ULL;

    // Type C: inline-ref-map ref-bearing class inside `rMix`
    Test138RefInlineObj *inlineHolder =
        (Test138RefInlineObj *)scalanative_GC_alloc(
            &refInlineRtti, sizeof(Test138RefInlineObj));
    assert(inlineHolder != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)inlineHolder) == rMix);
    inlineHolder->magic = 0xBEEF1381ULL;

    // Type D: non-inline refFieldOffsets class (`TestNode`) inside `rMix`
    TestNode *nodeHolder = allocNode(138002ULL);
    assert(nodeHolder != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nodeHolder) == rMix);

    // Type E: cross-card Object[] (128 refs) inside `rMix`
    ArrayHeader *objArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 128, sizeof(HelixRef_t));
    assert(objArr != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objArr) == rMix);

    // Type F1: inline-ref-map WeakReference (`slotMask == 0` + WEAK!)
    TestWeakRef *weakLive = (TestWeakRef *)scalanative_GC_alloc(
        &weakInlineRtti, sizeof(TestWeakRef));
    assert(weakLive != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)weakLive) == rMix);
    weakLive->tag = 138003ULL;

    // Type F2: standard non-inline WeakReference (`weakRefRtti`)
    TestWeakRef *weakDead =
        (TestWeakRef *)scalanative_GC_alloc(weakRefRtti, sizeof(TestWeakRef));
    assert(weakDead != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)weakDead) == rMix);
    weakDead->tag = 138004ULL;

    atomic_store_explicit(&test138Roots[0], (uintptr_t)byteArr,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[1], (uintptr_t)pureObj,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[2], (uintptr_t)inlineHolder,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[3], (uintptr_t)nodeHolder,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[4], (uintptr_t)objArr,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[5], (uintptr_t)weakLive,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[6], (uintptr_t)weakDead,
                          memory_order_release);
    atomic_store_explicit(&test138Roots[7], (uintptr_t)pinAnchor,
                          memory_order_release);
    HelixMutatorThread_RetireBuffersEx(currentMutatorThread, false);

    assert(atomic_load_explicit(&helixHeap.regions[rMix].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    uintptr_t oldMasked[10];
    uint32_t rYoung = test138LinkYoungTargets(rMix, oldMasked);
    assert(rYoung != UINT32_MAX && rYoung != rMix);

    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    // `rMix` must have been swept linearly by
    // `helix_scanYoungRangePreciseSlotsEx` without materializing
    // (`HELIX_BM_ANCHORS_ONLY`).
    assert(atomic_load_explicit(&helixHeap.regions[rMix].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[rMix].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    // Verify Type A & B payloads untouched
    const uint8_t *bData = (const uint8_t *)(byteArr + 1);
    for (size_t i = 0U; i < 192U; i++) {
        assert(bData[i] == 0xA5);
    }
    assert(pureObj->magic == 0xCAFE1380ULL && pureObj->tag == 138001ULL);

    // Verify Type C inline-ref-map slots evacuated
    assert(inlineHolder->magic == 0xBEEF1381ULL);
    TestNode *c0 = (TestNode *)helixLoadRef(&inlineHolder->ref0);
    TestNode *c1 = (TestNode *)helixLoadRef(&inlineHolder->ref1);
    assert(c0 != NULL && c1 != NULL);
    assert((((uintptr_t)c0) ^ TEST138_ADDR_MASK) != oldMasked[0]);
    assert((((uintptr_t)c1) ^ TEST138_ADDR_MASK) != oldMasked[1]);
    assert(c0->id == 138100ULL && c1->id == 138101ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c0) != rYoung);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c1) != rYoung);

    // Verify Type D non-inline TestNode slot evacuated
    TestNode *c2 = (TestNode *)helixLoadRef(&nodeHolder->next);
    assert(c2 != NULL);
    assert((((uintptr_t)c2) ^ TEST138_ADDR_MASK) != oldMasked[2]);
    assert(c2->id == 138102ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c2) != rYoung);

    // Verify Type E cross-card Object[] elements evacuated
    static const size_t arrIndices[5] = {0U, 31U, 63U, 64U, 127U};
    HelixRef_t *elems = (HelixRef_t *)(objArr + 1);
    for (size_t k = 0U; k < 5U; k++) {
        TestNode *ek = (TestNode *)helixLoadRef(&elems[arrIndices[k]]);
        assert(ek != NULL);
        assert((((uintptr_t)ek) ^ TEST138_ADDR_MASK) != oldMasked[3U + k]);
        assert(ek->id == 138110ULL + k);
        assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ek) != rYoung);
    }

    // Verify Type F1 (inline-ref-map slotMask==0 + WEAK) updated to live copy
    TestNode *strongLive = (TestNode *)helixLoadRef(&nodeHolder->aux);
    TestNode *weakLiveRef = (TestNode *)helixLoadRef(&weakLive->referent);
    assert(strongLive != NULL && weakLiveRef == strongLive);
    assert((((uintptr_t)weakLiveRef) ^ TEST138_ADDR_MASK) != oldMasked[8]);
    assert(weakLiveRef->id == 138120ULL);

    // Verify Type F2 (dead WeakReference) cleared to NULL
    assert(helixLoadRef(&weakDead->referent) == NULL);

    atomic_store_explicit(&helixHeap.youngSurvivalPermille, savedSurvPm,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.verifyEnabled, savedVerify,
                          memory_order_release);
    for (uint32_t i = 0U; i < 16U; i++) {
        atomic_store_explicit(&test138Roots[i], 0U, memory_order_release);
    }
    scalanative_GC_remove_roots(&test138Roots[0], &test138Roots[16]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  [Test 138] PASS (mixed byte[] + pure-inline + ref-inline + "
           "TestNode + cross-card Object[] + inline-WeakRef ANCHORS_ONLY "
           "linear scan OK)\n");
}

// =============================================================================
// Test 139: Linux PSI Cloud Pressure Sensing (`/proc/pressure/{memory,cpu}` &
// cgroup v2 `{memory,cpu}.pressure`), Policy Thresholds, THP Suppression &
// Zero-FD-Leak Lifecycle
// =============================================================================
NOINLINE void test_linux_psi_cloud_pressure_sensing_and_thp_gating(void) {
    printf(
        "  [Test 139] Linux PSI cloud pressure sensing, CPU/memory policy "
        "thresholds, EWMA dynamics, THP gating & cgroup v2 FD lifecycle...\n");

    // 139a. Pure integer PSI parser: standard memory & CPU payloads, edge
    //       formatting, clamping, and adversarial malformed rejections.
    {
        HelixLinuxPsiSample s;
        static const char memNormal[] =
            "some avg10=12.34 avg60=5.67 avg300=1.23 total=987654321\n"
            "full avg10=2.50 avg60=0.10 avg300=0.00 total=12345\n";
        assert(HelixMemoryControl_ParseLinuxPsi(memNormal,
                                                sizeof(memNormal) - 1U, &s));
        assert(s.hasSome && s.hasFull);
        assert(s.someAvg10Permille == 123U && s.someTotalUs == 987654321ULL);
        assert(s.fullAvg10Permille == 25U && s.fullTotalUs == 12345ULL);

        // `/proc/pressure/cpu` emits only `some` (no `full` line).
        static const char cpuOnly[] =
            "some avg10=0.09 avg60=0.00 avg300=0.00 total=42";
        assert(HelixMemoryControl_ParseLinuxPsi(cpuOnly, sizeof(cpuOnly) - 1U,
                                                &s));
        assert(s.hasSome && !s.hasFull);
        assert(s.someAvg10Permille == 0U && s.someTotalUs == 42ULL);
        assert(s.fullAvg10Permille == 0U && s.fullTotalUs == 0ULL);

        // Future extra fields, integer avg10, 100.00% & >100% saturation, CRLF.
        static const char edgeFmt[] =
            "some future=1 avg10=5 total=100\r\n"
            "full avg10=100.00 avg60=50.0 total=999999\r\n";
        assert(HelixMemoryControl_ParseLinuxPsi(edgeFmt, sizeof(edgeFmt) - 1U,
                                                &s));
        assert(s.hasSome && s.hasFull);
        assert(s.someAvg10Permille == 50U && s.someTotalUs == 100ULL);
        assert(s.fullAvg10Permille == 1000U && s.fullTotalUs == 999999ULL);

        static const char clampHigh[] = "some avg10=250.75 total=7\n";
        assert(HelixMemoryControl_ParseLinuxPsi(clampHigh,
                                                sizeof(clampHigh) - 1U, &s));
        assert(s.hasSome && s.someAvg10Permille == 1000U &&
               s.someTotalUs == 7U);

        // Malformed / truncated / missing-field rejections.
        assert(!HelixMemoryControl_ParseLinuxPsi(NULL, 10U, &s));
        assert(!HelixMemoryControl_ParseLinuxPsi("", 0U, &s));
        static const char badNeg[] = "some avg10=-1.00 total=0\n";
        assert(
            !HelixMemoryControl_ParseLinuxPsi(badNeg, sizeof(badNeg) - 1U, &s));
        static const char badDot[] = "some avg10=1. total=0\n";
        assert(
            !HelixMemoryControl_ParseLinuxPsi(badDot, sizeof(badDot) - 1U, &s));
        static const char badSuffix[] = "some avg10=12.3x total=0\n";
        assert(!HelixMemoryControl_ParseLinuxPsi(badSuffix,
                                                 sizeof(badSuffix) - 1U, &s));
        static const char missingTotal[] = "some avg10=12.34 avg60=1.00\n";
        assert(!HelixMemoryControl_ParseLinuxPsi(
            missingTotal, sizeof(missingTotal) - 1U, &s));
        static const char missingAvg[] = "some avg60=1.00 total=50\n";
        assert(!HelixMemoryControl_ParseLinuxPsi(missingAvg,
                                                 sizeof(missingAvg) - 1U, &s));
        static const char fullOnly[] = "full avg10=5.00 total=100\n";
        assert(!HelixMemoryControl_ParseLinuxPsi(fullOnly,
                                                 sizeof(fullOnly) - 1U, &s));
    }

    // 139b. Pure CPU PSI deadband, memory PSI free-RAM cap & THP suppression.
    {
        assert(HelixMemoryControl_ComputeCpuPsiPenaltyPermille(0U) == 0U);
        assert(HelixMemoryControl_ComputeCpuPsiPenaltyPermille(
                   HELIX_CPU_PSI_DEADBAND_PERMILLE) == 0U);
        assert(HelixMemoryControl_ComputeCpuPsiPenaltyPermille(
                   HELIX_CPU_PSI_DEADBAND_PERMILLE + 1U) == 1U);
        assert(HelixMemoryControl_ComputeCpuPsiPenaltyPermille(400U) ==
               (400U - HELIX_CPU_PSI_DEADBAND_PERMILLE));
        assert(HelixMemoryControl_ComputeCpuPsiPenaltyPermille(1000U) ==
               HELIX_OVERSUB_MAX_PENALTY_PERMILLE);

        // Quiet memory PSI preserves raw free RAM verbatim.
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(750U, 0U, 0U) ==
               750U);
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(750U, 99U,
                                                               19U) == 750U);
        // Moderate `some >= 100` caps high free RAM to 200 (never inflates
        // low).
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(
                   750U, 100U, 0U) == HELIX_MEM_PSI_WARN_FREE_CAP_PERMILLE);
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(150U, 100U,
                                                               0U) == 150U);
        // High `some >= 250` or `full >= 20` caps below Good-Neighbor (80 <
        // 120).
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(
                   750U, 250U, 0U) == HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE);
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(
                   750U, 40U, 20U) == HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE);
        assert(HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE <
               HELIX_GOOD_NEIGHBOR_FREE_PERMILLE);
        // Critical `full >= 100` drops effective free RAM to 0.
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(750U, 100U,
                                                               100U) == 0U);

        // Early THP collapse / pretouch suppression thresholds.
        assert(!HelixMemoryControl_ShouldSuppressThpCollapseForPsi(49U, 9U));
        assert(HelixMemoryControl_ShouldSuppressThpCollapseForPsi(50U, 0U));
        assert(HelixMemoryControl_ShouldSuppressThpCollapseForPsi(0U, 10U));
    }

    // 139c. EWMA attack/recovery dynamics for both CPU & memory PSI updaters.
    {
        HelixHeap *iso = helixTestAllocZeroedHeap();
        iso->regionShift = 18U;
        iso->regionSize = (size_t)1U << 18;
        iso->maxRegions = 64U;
        iso->minHeapSize = (size_t)8U << 20;
        iso->maxHeapSize = (size_t)16U << 20;
        atomic_init(&iso->committedRegions, 32U);
        HelixMemoryControl_InitFromEnv(iso);

        // CPU PSI: cold-start seeds from avg10, 500ms burst spikes rapidly,
        // quiet 500ms ticks decay smoothly back to 0.
        HelixLinuxPsiSample s0 = {250U, 0U, 1000000ULL, 0ULL, true, false};
        HelixMemoryControl_UpdateCpuPsiSampleLocked(&iso->memCtrl, &s0,
                                                    1000000000ULL);
        assert(HelixMemoryControl_CpuPsiSomePermille(&iso->memCtrl) == 250U);

        // +300 ms CPU stall over 500 ms wall = 600 permille instant burst.
        HelixLinuxPsiSample s1 = {250U, 0U, 1300000ULL, 0ULL, true, false};
        HelixMemoryControl_UpdateCpuPsiSampleLocked(&iso->memCtrl, &s1,
                                                    1500000000ULL);
        uint32_t afterBurst =
            HelixMemoryControl_CpuPsiSomePermille(&iso->memCtrl);
        assert(afterBurst >= 420U && afterBurst <= 600U);

        // Quiet recovery: 0 stall delta over 20 x 500 ms ticks decays to 0.
        uint64_t tNs = 1500000000ULL;
        for (int i = 0; i < 24; i++) {
            tNs += 500000000ULL;
            HelixLinuxPsiSample sq = {0U, 0U, 1300000ULL, 0ULL, true, false};
            HelixMemoryControl_UpdateCpuPsiSampleLocked(&iso->memCtrl, &sq,
                                                        tNs);
        }
        assert(HelixMemoryControl_CpuPsiSomePermille(&iso->memCtrl) == 0U);

        // Memory PSI: catches sudden 500ms full-stall burst even while kernel
        // avg10 still reads 0.00, then recovers cleanly once quiet.
        HelixLinuxPsiSample m0 = {0U, 0U, 500000ULL, 10000ULL, true, true};
        HelixMemoryControl_UpdateMemPsiSampleLocked(&iso->memCtrl, &m0,
                                                    2000000000ULL);
        assert(HelixMemoryControl_MemPsiSomePermille(&iso->memCtrl) == 0U);
        assert(HelixMemoryControl_MemPsiFullPermille(&iso->memCtrl) == 0U);

        // +150ms some & +60ms full over 500ms wall (300 some / 120 full).
        HelixLinuxPsiSample m1 = {0U, 0U, 650000ULL, 70000ULL, true, true};
        HelixMemoryControl_UpdateMemPsiSampleLocked(&iso->memCtrl, &m1,
                                                    2500000000ULL);
        assert(HelixMemoryControl_MemPsiSomePermille(&iso->memCtrl) >= 150U);
        assert(HelixMemoryControl_MemPsiFullPermille(&iso->memCtrl) >= 60U);
        assert(HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
            HelixMemoryControl_MemPsiSomePermille(&iso->memCtrl),
            HelixMemoryControl_MemPsiFullPermille(&iso->memCtrl)));

        // Recovery back to quiet -> 0.
        uint64_t mtNs = 2500000000ULL;
        for (int i = 0; i < 24; i++) {
            mtNs += 500000000ULL;
            HelixLinuxPsiSample mq = {0U, 0U, 650000ULL, 70000ULL, true, true};
            HelixMemoryControl_UpdateMemPsiSampleLocked(&iso->memCtrl, &mq,
                                                        mtNs);
        }
        assert(HelixMemoryControl_MemPsiSomePermille(&iso->memCtrl) == 0U);
        assert(HelixMemoryControl_MemPsiFullPermille(&iso->memCtrl) == 0U);

        HelixMemoryControl_Shutdown(iso);
        free(iso);
    }

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // 139d. End-to-end Linux cgroup v2 `cpu.pressure` & `memory.pressure` FD
    //       opening, inode-preserving refresh, `ReadLinuxPsiFd`,
    //       `AfterForkChild` and `Shutdown` zero-FD-leak guarantee.
    {
        int fdBefore = test129CountOpenFds();
        char baseDir[128];
        snprintf(baseDir, sizeof(baseDir), "/tmp/helix_psi139_%ld_%llu",
                 (long)getpid(), (unsigned long long)Time_current_nanos());
        assert(mkdir(baseDir, 0700) == 0);
        char v2Root[256], v2Pod[256];
        char pCpuMax[320], pCpuStat[320], pCpuPsi[320];
        char pMemCur[320], pMemMax[320], pMemStat[320], pMemPsi[320];
        snprintf(v2Root, sizeof(v2Root), "%s/v2", baseDir);
        snprintf(v2Pod, sizeof(v2Pod), "%s/v2/pod", baseDir);
        assert(mkdir(v2Root, 0700) == 0);
        assert(mkdir(v2Pod, 0700) == 0);
        snprintf(pCpuMax, sizeof(pCpuMax), "%s/cpu.max", v2Pod);
        snprintf(pCpuStat, sizeof(pCpuStat), "%s/cpu.stat", v2Pod);
        snprintf(pCpuPsi, sizeof(pCpuPsi), "%s/cpu.pressure", v2Pod);
        snprintf(pMemCur, sizeof(pMemCur), "%s/memory.current", v2Pod);
        snprintf(pMemMax, sizeof(pMemMax), "%s/memory.max", v2Pod);
        snprintf(pMemStat, sizeof(pMemStat), "%s/memory.stat", v2Pod);
        snprintf(pMemPsi, sizeof(pMemPsi), "%s/memory.pressure", v2Pod);

        test129WriteTextFile(pCpuMax, "200000 100000\n");
        test129WriteTextFile(pCpuStat, "usage_usec 100\nthrottled_usec 0\n");
        test129WriteTextFile(
            pCpuPsi, "some avg10=35.00 avg60=10.00 avg300=2.00 total=450000\n");
        test129WriteTextFile(pMemCur, "134217728\n"); // 128 MiB
        test129WriteTextFile(pMemMax, "536870912\n"); // 512 MiB
        test129WriteTextFile(pMemStat, "anon 134217728\ninactive_file 0\n");
        test129WriteTextFile(
            pMemPsi, "some avg10=18.50 avg60=4.00 avg300=1.00 total=120000\n"
                     "full avg10=3.20 avg60=0.50 avg300=0.00 total=22000\n");

        HelixHeap *iso = helixTestAllocZeroedHeap();
        iso->regionShift = 18U;
        iso->regionSize = (size_t)1U << 18;
        iso->maxRegions = 256U;
        iso->minHeapSize = (size_t)16U << 20;
        iso->maxHeapSize = (size_t)64U << 20;
        atomic_init(&iso->committedRegions, 64U);
        HelixMemoryControl_InitFromEnv(iso);

        bool hasCap = false;
        uint32_t qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/pod", NULL, 0U, NULL, 4, &hasCap);
        assert(qm == 2000U && hasCap);
        assert(iso->memCtrl.cgroupCpuPressureFd >= 0);
        int savedCpuPsiFd = iso->memCtrl.cgroupCpuPressureFd;

        assert(HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
            iso, v2Root, "/pod", NULL, NULL, 1000000000ULL));
        assert(iso->memCtrl.cgroupMemPressureFd >= 0);
        int savedMemPsiFd = iso->memCtrl.cgroupMemPressureFd;

        // Re-probing same inode must preserve cached pressure FDs with 0 churn.
        qm = HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
            &iso->memCtrl, v2Root, "/pod", NULL, 0U, NULL, 4, &hasCap);
        assert(qm == 2000U &&
               iso->memCtrl.cgroupCpuPressureFd == savedCpuPsiFd);
        assert(HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
            iso, v2Root, "/pod", NULL, NULL, 3500000000ULL));
        assert(iso->memCtrl.cgroupMemPressureFd == savedMemPsiFd);

        // Read both real FDs via zero-alloc `pread` and verify parsed metrics.
        HelixLinuxPsiSample cSample, mSample;
        assert(HelixMemoryControl_ReadLinuxPsiFd(
            iso->memCtrl.cgroupCpuPressureFd, &cSample));
        assert(cSample.hasSome && cSample.someAvg10Permille == 350U &&
               cSample.someTotalUs == 450000ULL);
        assert(HelixMemoryControl_ReadLinuxPsiFd(
            iso->memCtrl.cgroupMemPressureFd, &mSample));
        assert(mSample.hasSome && mSample.hasFull);
        assert(mSample.someAvg10Permille == 185U &&
               mSample.fullAvg10Permille == 32U);

        HelixMemoryControl_UpdateCpuPsiSampleLocked(&iso->memCtrl, &cSample,
                                                    1000000000ULL);
        HelixMemoryControl_UpdateMemPsiSampleLocked(&iso->memCtrl, &mSample,
                                                    1000000000ULL);
        assert(HelixMemoryControl_ComputeCpuPsiPenaltyPermille(
                   HelixMemoryControl_CpuPsiSomePermille(&iso->memCtrl)) ==
               (350U - HELIX_CPU_PSI_DEADBAND_PERMILLE));
        // Raw cgroup free is 750‰ (384/512 MiB), but memory full PSI=32‰ >= 20‰
        // must clamp effective free memory below Good-Neighbor (80‰ < 120‰).
        assert(HelixMemoryControl_ApplyMemoryPsiToFreePermille(
                   750U, HelixMemoryControl_MemPsiSomePermille(&iso->memCtrl),
                   HelixMemoryControl_MemPsiFullPermille(&iso->memCtrl)) ==
               HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE);

        // `AfterForkChild` closes all cached PSI FDs and zeroes PSI metrics.
        HelixMemoryControl_AfterForkChild(iso);
        assert(iso->memCtrl.cgroupCpuPressureFd < 0);
        assert(iso->memCtrl.cgroupMemPressureFd < 0);
        assert(HelixMemoryControl_CpuPsiSomePermille(&iso->memCtrl) == 0U);
        assert(HelixMemoryControl_MemPsiSomePermille(&iso->memCtrl) == 0U);
        assert(HelixMemoryControl_MemPsiFullPermille(&iso->memCtrl) == 0U);

        HelixMemoryControl_Shutdown(iso);
        free(iso);
        unlink(pCpuMax);
        unlink(pCpuStat);
        unlink(pCpuPsi);
        unlink(pMemCur);
        unlink(pMemMax);
        unlink(pMemStat);
        unlink(pMemPsi);
        rmdir(v2Pod);
        rmdir(v2Root);
        rmdir(baseDir);

        int fdAfter = test129CountOpenFds();
        assert(fdAfter == fdBefore);
    }
#endif

    printf("  [Test 139] PASS (Linux PSI parser, CPU deadband, memory free-RAM "
           "capping, THP suppression, EWMA dynamics & cgroup v2 FD zero-leak "
           "OK)\n");
}

// Test 140: Regime-5 Live Container CPU Bidirectional Scaling (`0.25c <-> 8c`)
// Verifies 2-sample upward hysteresis, single-sample glitch rejection,
// immediate downward attenuation, unclamped `hostPerfCoreCount` recovery,
// transient `workerSpawnFailed` cooldown reset on scale-up, `EnterChasingMode`
// scale-down helper capping, and `GC_NPROCS` / `GC_HELIX_THREADS` overrides.
NOINLINE void test_live_container_cpu_bidirectional_scaling(void) {
    printf("  [Test 140] Live container CPU bidirectional scaling (0.25c <-> "
           "8c), hysteresis, spawn cooldown recovery & chasing scale-down "
           "cap...\n");

    // 1. Live affinity probe bounds across all platforms.
    int probedAff = HelixWorkers_ProbeLiveAffinityProcs();
    assert(probedAff >= 1 && probedAff <= HELIX_MAX_GC_THREADS);

    // 2. Pure policy hysteresis + immediate scale-down verification.
    HelixLiveThreadBudget lowB = {1, 1, 1, 1};
    HelixLiveThreadBudget highB = {8, 4, 6, 8};
    HelixLiveThreadBudget curB = lowB;
    uint32_t streak = 0U;
    assert(!HelixPolicy_StepLiveThreadBudget(&curB, &highB, &streak, &curB));
    assert(streak == 1U && curB.normalGcThreads == 1 &&
           curB.chasingGcThreads == 1);
    assert(!HelixPolicy_StepLiveThreadBudget(&curB, &lowB, &streak, &curB));
    assert(streak == 0U && curB.normalGcThreads == 1);
    assert(!HelixPolicy_StepLiveThreadBudget(&curB, &highB, &streak, &curB));
    assert(streak == 1U && curB.chasingGcThreads == 1);
    assert(HelixPolicy_StepLiveThreadBudget(&curB, &highB, &streak, &curB));
    assert(streak == 0U && curB.resolvedNprocs == 8 &&
           curB.normalGcThreads == 4 && curB.chasingGcThreads == 6 &&
           curB.perfCoreCount == 8);
    assert(!HelixPolicy_StepLiveThreadBudget(&curB, &lowB, &streak, &curB));
    assert(streak == 0U && curB.resolvedNprocs == 1 &&
           curB.normalGcThreads == 1 && curB.chasingGcThreads == 1 &&
           curB.perfCoreCount == 1);

    // 3. Live isolated scratch HelixHeap: 0.25c startup -> glitch -> 8c scale-
    //    up (recovering hostPerfCoreCount=8 & clearing spawn cooldown) -> 0.5c
    //    immediate scale-down -> EnterChasingMode cap -> override preservation.
    HelixHeap *sim = helixTestAllocZeroedHeap();
    HelixMemoryControl_InitFromEnv(sim);
    mutex_init(&sim->workerSpawnLock);
    helix_mutex_init(&sim->workerLock);
    helix_cond_init(&sim->workerWakeCond);
    sim->platform = HelixPlatform_StrategyForKind(HELIX_PLATFORM_LINUX_SERVER);
    sim->powerMode = HELIX_POWER_MODE_PERFORMANCE;
    sim->envGcThreads = 0;
    sim->envNprocsCap = 0;
    sim->hostPerfCoreCount = 8;
    atomic_init(&sim->resolvedNprocs, 1);
    atomic_init(&sim->normalGcThreads, 1);
    atomic_init(&sim->chasingGcThreads, 1);
    atomic_init(&sim->perfCoreCount, 1);
    atomic_init(&sim->threadCountsResolved, true);
    atomic_init(&sim->workerSpawnFailed, true);
    atomic_init(&sim->workerSpawnRetryAfterNs, UINT64_MAX);
    atomic_init(&sim->totalWorkerCount, 7);
    atomic_init(&sim->chasingMode, false);
    atomic_store_explicit(&sim->memCtrl.rawAffinityProcs, 8,
                          memory_order_release);
    atomic_store_explicit(&sim->memCtrl.nprocsCapProcs, 0,
                          memory_order_relaxed);
    atomic_store_explicit(&sim->memCtrl.quotaCpuMilli, 250U,
                          memory_order_relaxed);
    atomic_store_explicit(&sim->memCtrl.effectiveCpuMilli, 250U,
                          memory_order_release);

    // 3a. Single 8c spike does not scale up; glitch back to 0.25c resets.
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U));
    assert(HelixHeap_LiveNormalGcThreads(sim) == 1);
    assert(HelixHeap_LiveChasingGcThreads(sim) == 1);
    assert(atomic_load_explicit(&sim->workerSpawnFailed, memory_order_acquire));

    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 250U));
    assert(sim->memCtrl.cpuScaleUpStreak == 0U);
    assert(HelixHeap_LiveChasingGcThreads(sim) == 1);

    // 3b. Sustained 8c (2 consecutive samples) scales up live budgets,
    //     recovers hostPerfCoreCount=8, and clears transient spawn cooldown.
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U));
    assert(sim->memCtrl.cpuScaleUpStreak == 1U);
    assert(HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U));
    assert(sim->memCtrl.cpuScaleUpStreak == 0U);
    assert(HelixHeap_LiveResolvedNprocs(sim) == 8);
    assert(HelixHeap_LivePerfCoreCount(sim) == 8);
    assert(HelixHeap_LiveNormalGcThreads(sim) == 4);
    assert(HelixHeap_LiveChasingGcThreads(sim) >= 6);
    assert(
        !atomic_load_explicit(&sim->workerSpawnFailed, memory_order_acquire));
    assert(atomic_load_explicit(&sim->workerSpawnRetryAfterNs,
                                memory_order_acquire) == 0ULL);

    // 3c. Immediate scale-down to 0.5c (500 mCPU) drops live ceilings on sample
    //     1 AND prevents `EnterChasingMode` from waking 7 previously-spawned
    //     helpers.
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 500U));
    assert(HelixHeap_LiveResolvedNprocs(sim) == 1);
    assert(HelixHeap_LivePerfCoreCount(sim) == 1);
    assert(HelixHeap_LiveNormalGcThreads(sim) == 1);
    assert(HelixHeap_LiveChasingGcThreads(sim) == 1);

    sim->activeTask = HELIX_TASK_OLD_MARK;
    sim->maxTargetWorkersForTask = 7;
    sim->targetWorkersForTask = 0;
    HelixHeap_EnterChasingMode(sim);
    assert(sim->targetWorkersForTask == 0);
    HelixHeap_LeaveChasingMode(sim);

    // 3d. Scaling back up to 4c allows `EnterChasingMode` to wake exactly
    //     `chasingGcThreads - 1` helpers (bounded by
    //     `maxTargetWorkersForTask`).
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 4000U));
    assert(HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 4000U));
    int liveChase4 = HelixHeap_LiveChasingGcThreads(sim);
    assert(liveChase4 >= 2 && liveChase4 <= 4);
    sim->targetWorkersForTask = 0;
    HelixHeap_EnterChasingMode(sim);
    assert(sim->targetWorkersForTask == liveChase4 - 1);
    HelixHeap_LeaveChasingMode(sim);
    sim->activeTask = HELIX_TASK_NONE;

    // 3e. Explicit `GC_NPROCS` cap (`envNprocsCap = 2`) bounds upward scaling.
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 250U));
    sim->envNprocsCap = 2;
    atomic_store_explicit(&sim->memCtrl.nprocsCapProcs, 2,
                          memory_order_relaxed);
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U));
    (void)HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U);
    assert(HelixHeap_LiveResolvedNprocs(sim) <= 2);
    assert(HelixHeap_LiveChasingGcThreads(sim) <= 2);

    // 3f. Explicit `GC_HELIX_THREADS` (`envGcThreads = 3`) is preserved on
    //     scale-up without overshooting the user override.
    sim->envNprocsCap = 0;
    atomic_store_explicit(&sim->memCtrl.nprocsCapProcs, 0,
                          memory_order_relaxed);
    sim->envGcThreads = 3;
    assert(!HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U));
    assert(HelixMemoryControl_ApplySyntheticCpuQuotaForTest(sim, 8000U));
    assert(HelixHeap_LiveNormalGcThreads(sim) == 3);
    assert(HelixHeap_LiveChasingGcThreads(sim) == 3);

    HelixMemoryControl_Shutdown(sim);
    helix_cond_destroy(&sim->workerWakeCond);
    helix_mutex_destroy(&sim->workerLock);
#ifdef _WIN32
    DeleteCriticalSection(&sim->workerSpawnLock);
#else
    pthread_mutex_destroy(&sim->workerSpawnLock);
#endif
    free(sim);

    printf("  [Test 140] PASS (0.25c <-> 8c hysteresis, glitch rejection, "
           "hostPerfCoreCount recovery, spawn cooldown reset, EnterChasingMode "
           "scale-down cap & env overrides OK)\n");
}

static HelixAtomicRef_t test141HolderRoot = 0U;
static HelixAtomicRef_t test141KeepRoots[12] = {0U};

// Test 141: CRDT Post-Resolve Non-OLD Filtering & Overflow-Weighted
// `OLD_BUILD_RSET` Parallelism + Honest Skew Metrics (Proposal 3).
NOINLINE void test_crdt_non_old_filter_and_overflow_build_rset(void) {
    printf("  [Test 141] CRDT non-OLD filter, single-transition overflow "
           "counting, smooth BuildRSet scaling & RSet equivalence...\n");

    // 1. Direct `HelixCRDT_Record` single-transition exactness (no double-
    //    counting on already-overflowed or >= 65534-region cards).
    {
        _Atomic(uint32_t) rawEntries[8];
        for (int i = 0; i < 8; i++) {
            atomic_init(&rawEntries[i], 0U);
        }
        HelixCRDT crdt;
        HelixCRDT_Init(&crdt, rawEntries, 8U);
        assert(!HelixCRDT_Record(&crdt, 0U, 10U));
        assert(!HelixCRDT_Record(&crdt, 0U, 10U)); // dedup lane0
        assert(!HelixCRDT_Record(&crdt, 0U, 20U));
        assert(!HelixCRDT_Record(&crdt, 0U, 20U)); // dedup lane1
        assert(HelixCRDT_Record(&crdt, 0U, 30U));  // unique transition -> OVF
        assert(HelixCRDT_Load(&crdt, 0U) == HELIX_CRDT_OVERFLOW);
        assert(!HelixCRDT_Record(&crdt, 0U, 40U)); // already overflowed
        assert(!HelixCRDT_Record(&crdt, 0U, 50U));

        assert(HelixCRDT_Record(&crdt, 1U, HELIX_CRDT_MAX_REGIONS));
        assert(HelixCRDT_Load(&crdt, 1U) == HELIX_CRDT_OVERFLOW);
        assert(!HelixCRDT_Record(&crdt, 1U, HELIX_CRDT_MAX_REGIONS + 7U));
    }

    // 2. Smooth `OLD_BUILD_RSET` `1 -> 2 -> 3` ramp (zero 1->3 jump at 524,289)
    //    + clean 524,288 floor preservation + overflow-weighted scaling.
    {
        HelixHeap *sim = helixTestAllocZeroedHeap();
        sim->regionShift = 20U; // 1 MiB regions
        sim->regionSize = (size_t)1U << 20;
        sim->numaNodeCount = 1U;
        atomic_init(&sim->committedRegions, 1024U); // 1 GiB
        atomic_init(&sim->crdtOverflowCards, 0ULL);

        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 524288U) ==
               1);
        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 524289U) ==
               2);
        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 786432U) ==
               2);
        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 786433U) ==
               3);
        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 1048576U) ==
               3);

        // 131,072 scannable cards with 16,384 overflow cards:
        // weighted = 131,072 + 16,384 * 63 = 1,163,264 -> 4 workers!
        atomic_store_explicit(&sim->crdtOverflowCards, 16384ULL,
                              memory_order_relaxed);
        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 131072U) ==
               4);

        // Clamping: overflowCards > effCards never exceeds effCards * 64.
        atomic_store_explicit(&sim->crdtOverflowCards, 999999ULL,
                              memory_order_relaxed);
        assert(HelixWorkers_ComputeOldBuildRSetThreadsForTest(sim, 1000U) == 1);
        free(sim);
    }

    // 3. End-to-end live Old GC verification on `helixHeap`:
    //    (a) 1 Old card holding 2 Old refs + 3 Humongous refs + 1 Young ref
    //        MUST NOT overflow CRDT (`crdtOverflowCards == 0`).
    //    (b) 1 Old card holding 4 distinct Old region targets MUST record
    //        `crdtOverflowCards >= 1`, preserve all targets across evacuation,
    //        and keep `OLD_BUILD_RSET` skew metrics within bounds.
    quiesceBgGcBegin();
    atomic_store_explicit(&test141HolderRoot, 0U, memory_order_release);
    for (int i = 0; i < 12; i++) {
        atomic_store_explicit(&test141KeepRoots[i], 0U, memory_order_release);
    }
    HelixHeap_AddCustomRoots(&helixHeap, &test141HolderRoot,
                             &test141HolderRoot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test141KeepRoots[0],
                             &test141KeepRoots[12]);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Allocate holder ref array `A` (12 slots = 48..96B) so at least one
    // 6-slot window (`[0..5]` or `[6..11]`) lies strictly inside a single 512B
    // card even after Old evacuation.
    ArrayHeader *holder = NULL;
    for (int tries = 0; tries < 8; tries++) {
        ArrayHeader *cand = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 12U, sizeof(HelixRef_t));
        assert(cand != NULL);
        HelixAtomicRef_t *cs = (HelixAtomicRef_t *)(cand + 1);
        if (HelixHeap_CardIndex(&helixHeap, (uintptr_t)&cs[0]) ==
            HelixHeap_CardIndex(&helixHeap, (uintptr_t)&cs[5])) {
            holder = cand;
            break;
        }
    }
    assert(holder != NULL);
    helixStoreRef(&test141HolderRoot, holder);

    // Promote holder + 4 separated Old targets into distinct `HELIX_REGION_OLD`
    // regions by resetting `activeOldCopyPool` between each promotion.
    for (int yc = 0; yc < 3; yc++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    for (int k = 0; k < 4; k++) {
        HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
        TestNode *tn = allocNode(141000ULL + (uint64_t)k);
        assert(tn != NULL);
        helixStoreRef(&test141KeepRoots[k], tn);
        for (int yc = 0; yc < 3; yc++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        TestNode *promoted = (TestNode *)helixLoadRef(&test141KeepRoots[k]);
        assert(promoted != NULL);
        uint32_t rId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promoted);
        assert(atomic_load_explicit(&helixHeap.regions[rId].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
    }

    // Confirm holder is also in OLD; record distinct region IDs.
    holder = (ArrayHeader *)helixLoadRef(&test141HolderRoot);
    assert(holder != NULL);
    uint32_t holderR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder);
    assert(atomic_load_explicit(&helixHeap.regions[holderR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);

    // Subtest 3a: Store 2 distinct Old targets + 2 true Humongous byte arrays
    // (> 4x medium super-region threshold -> `HELIX_REGION_HUMONGOUS_START`) +
    // 2 fresh Young nodes in distinct `HELIX_REGION_YOUNG` regions into
    // `holder[0..5]` on the SAME 512B card.
    const size_t humLen = (helixHeap.regionSize * 4U) + (size_t)1024U;
    for (int h = 0; h < 2; h++) {
        ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, humLen, sizeof(uint8_t));
        assert(hum != NULL);
        uint32_t hR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hum);
        assert(atomic_load_explicit(&helixHeap.regions[hR].state,
                                    memory_order_acquire) ==
               HELIX_REGION_HUMONGOUS_START);
        ((uint8_t *)(hum + 1))[0] = (uint8_t)(0xA0U + (uint8_t)h);
        helixStoreRef(&test141KeepRoots[4 + h], hum);
    }
    for (int y = 0; y < 2; y++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *freshYoung = allocNode(141990ULL + (uint64_t)y);
        assert(freshYoung != NULL);
        uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)freshYoung);
        assert(atomic_load_explicit(&helixHeap.regions[yR].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG);
        helixStoreRef(&test141KeepRoots[6 + y], freshYoung);
    }

    holder = (ArrayHeader *)helixLoadRef(&test141HolderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&hSlots[0], helixLoadRef(&test141KeepRoots[0]));
    helixStoreRef(&hSlots[1], helixLoadRef(&test141KeepRoots[1]));
    helixStoreRef(&hSlots[2], helixLoadRef(&test141KeepRoots[4]));
    helixStoreRef(&hSlots[3], helixLoadRef(&test141KeepRoots[5]));
    helixStoreRef(&hSlots[4], helixLoadRef(&test141KeepRoots[6]));
    helixStoreRef(&hSlots[5], helixLoadRef(&test141KeepRoots[7]));

    // Targets 2 & 3 live only in customRoots (off-heap), so only `holder`'s
    // 6-edge card touches CRDT during 3a. Because the 2 Humongous + 2 Young
    // edges are filtered out, CRDT MUST see <= 2 Old targets -> 0 overflows!
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.crdtOverflowCards,
                                memory_order_acquire) == 0ULL);

    holder = (ArrayHeader *)helixLoadRef(&test141HolderRoot);
    hSlots = (HelixAtomicRef_t *)(holder + 1);
    verifyNode((TestNode *)helixLoadRef(&hSlots[0]), 141000ULL);
    verifyNode((TestNode *)helixLoadRef(&hSlots[1]), 141001ULL);
    for (int h = 0; h < 2; h++) {
        ArrayHeader *hum = (ArrayHeader *)helixLoadRef(&hSlots[2 + h]);
        assert(hum != NULL &&
               ((uint8_t *)(hum + 1))[0] == (uint8_t)(0xA0U + (uint8_t)h));
    }
    verifyNode((TestNode *)helixLoadRef(&hSlots[4]), 141990ULL);
    verifyNode((TestNode *)helixLoadRef(&hSlots[5]), 141991ULL);

    // Subtest 3b: Now ensure 4 targets sit in 4 pairwise-distinct Old regions
    // (all != holder's region) and point holder[baseSlot..baseSlot+3] (same
    // 512B card!) at them.
    uint32_t distinctOldRegions[4];
    uint32_t distinctCnt = 0U;
    for (int k = 0; k < 4; k++) {
        TestNode *t = (TestNode *)helixLoadRef(&test141KeepRoots[k]);
        uint32_t rId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t);
        bool seen =
            (rId == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder));
        for (uint32_t j = 0U; j < distinctCnt; j++) {
            if (distinctOldRegions[j] == rId) {
                seen = true;
                break;
            }
        }
        if (seen) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
            HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
            TestNode *fresh = allocNode(141000ULL + (uint64_t)k);
            assert(fresh != NULL);
            helixStoreRef(&test141KeepRoots[k], fresh);
            for (int yc = 0; yc < 3; yc++) {
                HelixCollector_CollectYoung(&helixHeap, true);
            }
            t = (TestNode *)helixLoadRef(&test141KeepRoots[k]);
            rId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t);
        }
        assert(atomic_load_explicit(&helixHeap.regions[rId].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        assert(rId != HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holder));
        for (uint32_t j = 0U; j < distinctCnt; j++) {
            assert(distinctOldRegions[j] != rId);
        }
        distinctOldRegions[distinctCnt++] = rId;
    }

    holder = (ArrayHeader *)helixLoadRef(&test141HolderRoot);
    hSlots = (HelixAtomicRef_t *)(holder + 1);
    size_t baseSlot = (HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[0]) ==
                       HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[3]))
                          ? 0U
                          : 6U;
    assert(HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[baseSlot]) ==
           HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[baseSlot + 3U]));
    for (size_t i = 0U; i < 12U; i++) {
        helixStoreRef(&hSlots[i], NULL);
    }
    for (int k = 0; k < 4; k++) {
        helixStoreRef(&hSlots[baseSlot + (size_t)k],
                      helixLoadRef(&test141KeepRoots[k]));
    }

    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.crdtOverflowCards,
                                memory_order_acquire) >= 1ULL);
    uint32_t rsetWorkIF = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_BUILD_RSET]
             .lastWorkImbalancePermille,
        memory_order_acquire);
    uint32_t rsetBytesIF = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_BUILD_RSET]
             .lastBytesImbalancePermille,
        memory_order_acquire);
    assert(rsetWorkIF <= 2500U && rsetBytesIF <= 2500U);

    holder = (ArrayHeader *)helixLoadRef(&test141HolderRoot);
    hSlots = (HelixAtomicRef_t *)(holder + 1);
    for (int k = 0; k < 4; k++) {
        verifyNode((TestNode *)helixLoadRef(&hSlots[baseSlot + (size_t)k]),
                   141000ULL + (uint64_t)k);
    }

    atomic_store_explicit(&test141HolderRoot, 0U, memory_order_release);
    for (int i = 0; i < 12; i++) {
        atomic_store_explicit(&test141KeepRoots[i], 0U, memory_order_release);
    }
    HelixHeap_RemoveCustomRoots(&helixHeap, &test141HolderRoot,
                                &test141HolderRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test141KeepRoots[0],
                                &test141KeepRoots[12]);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcEnd();

    printf(
        "  [Test 141] PASS (CRDT non-OLD filter 0-overflow, single-transition "
        "count, smooth 1->2->3 BuildRSet ramp, overflow weighting & RSet "
        "equivalence OK)\n");
}

// =============================================================================
// [Test 142] Pure 3-State 1C+ `oldGroupCardSnapshot` Anti-Snowball Protocol:
//   1. Phase 4.3 dead-card pruning (`!oldGroupSnapYoungConsumed`): pure-Old
//      dirty cards (`!sawYoungTarget`) are cleared from `oldGroupCardSnapshot`
//      and produce `cardTable == CLEAN` after `workerOldMergeCards`, while
//      cards with real Old->Young pointers remain preserved as `YOUNG_ONLY`.
//   2. Consumed snapshot (`oldGroupSnapYoungConsumed == true`): preemptive
//      Young GC #2 skips `oldGroupCardSnapshot` completely and
//      `workerOldMergeCards` zeroes `oldGroupCardSnapshot` without merging
//      dead cards into `cardTable`.
//   3. Post-YGC Phase 4.2 dual-mark (`oldGroupSnapYoungConsumed == true &&
//      !oldGroupPhase43Started`) marks BOTH `oldGroupCardSnapshot = DIRTY`
//      and `cardTable = YOUNG_ONLY`; Phase 4.3 late copy
//      (`oldGroupPhase43Started == true`) marks ONLY `cardTable = YOUNG_ONLY`
//      and never touches `oldGroupCardSnapshot`.
//   4. End-to-end live Old GC + concurrent Young preemption under tightened
//      `HelixVerify` (`GC_HELIX_VERIFY=1`) passes with zero lost edges.
// =============================================================================
static _Atomic(uintptr_t) test142Roots[8];
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static _Atomic(bool) test142AllocStop;

static void *test142YoungAllocThread(void *arg) {
    (void)arg;
    word_t *stackBottom = NULL;
    assert(HelixMutatorThread_Init(&stackBottom));
    currentThreadInfo.isInitialized = true;
    uint64_t iter = 0ULL;
    while (!atomic_load_explicit(&test142AllocStop, memory_order_acquire)) {
        for (int i = 0; i < 64; i++) {
            TestNode *tmp = allocNode(1429000ULL + (uint64_t)i);
            (void)tmp;
        }
        iter++;
        if ((iter & 7ULL) == 0ULL) {
            HelixCollector_CheckTriggers(&helixHeap);
        }
        HelixSynchronizer_YieldIfStopPending();
    }
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

static NOINLINE void test142AllocSingleNode(int slotIdx, uint64_t id) {
    TestNode *n = allocNode(id);
    assert(n != NULL);
    atomic_store_explicit(&test142Roots[slotIdx], (uintptr_t)n,
                          memory_order_release);
}

NOINLINE void test_old_group_snap_1c_anti_snowball(void) {
    printf(
        "[Test 142] Pure 3-state 1C+ oldGroupCardSnapshot anti-snowball...\n");
    quiesceBgGcBegin();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_EnsureYoungMetadata(&helixHeap);
    HelixHeap_EnsureOldMetadata(&helixHeap);
    HelixHeap_EnsureGroupRSet(&helixHeap, 0U);

    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test142Roots[i], 0U, memory_order_release);
    }
    HelixHeap_AddCustomRoots(&helixHeap, &test142Roots[0], &test142Roots[8]);

    // Allocate & promote 5 distinct Old nodes in separate `HELIX_REGION_OLD`
    // regions (guaranteed distinct 512B cards across all pointer/cache modes).
    for (int k = 0; k < 5; k++) {
        HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
        test142AllocSingleNode(k, 142000ULL + (uint64_t)k);
        for (int yc = 0; yc < 3; yc++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
    }
    // Keep one fresh Young node (`test142Roots[5]`) on a Young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    test142AllocSingleNode(5, 142050ULL);

    TestNode *oldPure = (TestNode *)helixLoadWideRef(&test142Roots[0]);
    TestNode *oldWithYoung = (TestNode *)helixLoadWideRef(&test142Roots[1]);
    TestNode *oldTarget = (TestNode *)helixLoadWideRef(&test142Roots[2]);
    TestNode *g0Src1 = (TestNode *)helixLoadWideRef(&test142Roots[3]);
    TestNode *g0Src2 = (TestNode *)helixLoadWideRef(&test142Roots[4]);
    TestNode *yNode = (TestNode *)helixLoadWideRef(&test142Roots[5]);

    uint32_t rPure = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldPure);
    uint32_t rWithY =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldWithYoung);
    uint32_t rY = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yNode);
    assert(atomic_load_explicit(&helixHeap.regions[rPure].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[rWithY].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[rY].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    size_t cardPure =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&oldPure->next);
    size_t cardWithY =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&oldWithYoung->next);
    assert(cardPure != cardWithY);

    helixRawStoreField(&oldPure->next, oldTarget);
    helixRawStoreField(&oldWithYoung->next, yNode);
    helixRawStoreField(&g0Src1->next, yNode);
    helixRawStoreField(&g0Src2->next, yNode);

    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rPure);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rWithY);
    HelixBitmap_SetAtomic(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldPure));
    HelixBitmap_SetAtomic(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldWithYoung));

    size_t cardsPerR = helixHeap.regionSize >> HELIX_CARD_SHIFT;
    size_t totalCards = HelixHeap_CommittedCards(&helixHeap);
    size_t sliceStart = 0U;
    size_t sliceEnd = totalCards;

    // -------------------------------------------------------------------------
    // 1. Phase 4.3 pruning (`!oldGroupSnapYoungConsumed`) + MergeCards:
    //    `cardPure` is pruned to CLEAN -> `cardTable[cardPure] == CLEAN`
    //    (zero YOUNG_ONLY snowball!), while `cardWithY` is preserved as
    //    `YOUNG_ONLY`!
    // -------------------------------------------------------------------------
    uint32_t savedGroupCount = helixHeap.groupPlan.groupCount;
    helixHeap.groupPlan.groupCount = 1U;
    atomic_store_explicit(&helixHeap.currentOldGroup, 0, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupSnapYoungConsumed, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupPhase43Started, true,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.taskHasHelpers, false,
                          memory_order_release);

    for (size_t c = sliceStart; c < sliceEnd; c++) {
        helixHeap.cardTable[c] = HELIX_CARD_CLEAN;
        helixHeap.oldGroupDrainCards[c] = HELIX_CARD_CLEAN;
        helixHeap.oldGroupCardSnapshot[c] = HELIX_CARD_CLEAN;
        helixHeap.oldGroupDeltaSnap[c] = HELIX_CARD_CLEAN;
    }
    helixHeap.oldGroupCardSnapshot[cardPure] = HELIX_CARD_DIRTY;
    helixHeap.oldGroupCardSnapshot[cardWithY] = HELIX_CARD_DIRTY;

    uint64_t prunedBefore = atomic_load_explicit(
        &helixHeap.oldGroupSnapPrunedCards, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldPhase4Cursor, sliceStart,
                          memory_order_release);
    helixHeap.taskLimit = sliceEnd;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_OLD_UPDATE_REFS);

    assert(helixHeap.oldGroupCardSnapshot[cardPure] == HELIX_CARD_CLEAN);
    assert(helixHeap.oldGroupCardSnapshot[cardWithY] == HELIX_CARD_DIRTY);
    assert(atomic_load_explicit(&helixHeap.oldGroupSnapPrunedCards,
                                memory_order_acquire) >= prunedBefore + 1ULL);

    atomic_store_explicit(&helixHeap.taskCursor, sliceStart,
                          memory_order_release);
    helixHeap.taskLimit = sliceEnd;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_OLD_MERGE_CARDS);

    assert(helixHeap.oldGroupCardSnapshot[cardPure] == HELIX_CARD_CLEAN);
    assert(helixHeap.oldGroupCardSnapshot[cardWithY] == HELIX_CARD_CLEAN);
    assert(helixHeap.cardTable[cardPure] == HELIX_CARD_CLEAN);
    assert(helixHeap.cardTable[cardWithY] == HELIX_CARD_YOUNG_ONLY);

    // -------------------------------------------------------------------------
    // 2. Consumed snapshot (`oldGroupSnapYoungConsumed == true`):
    //    - Preemptive Young GC #2 skips `oldGroupCardSnapshot` completely.
    //    - `workerOldMergeCards` clears `oldGroupCardSnapshot` WITHOUT
    //      promoting dead entries into `cardTable`.
    // -------------------------------------------------------------------------
    atomic_store_explicit(&helixHeap.oldGroupSnapYoungConsumed, true,
                          memory_order_release);
    for (size_t c = sliceStart; c < sliceEnd; c++) {
        helixHeap.cardTable[c] = HELIX_CARD_CLEAN;
        helixHeap.cardSnapshot[c] = HELIX_CARD_CLEAN;
        helixHeap.oldGroupDrainCards[c] = HELIX_CARD_CLEAN;
        helixHeap.oldGroupCardSnapshot[c] = HELIX_CARD_CLEAN;
    }
    helixHeap.oldGroupCardSnapshot[cardPure] = HELIX_CARD_DIRTY;
    helixHeap.oldGroupCardSnapshot[cardWithY] = HELIX_CARD_DIRTY;

    atomic_store_explicit(&helixHeap.youngCardCursor, sliceStart,
                          memory_order_release);
    helixHeap.youngCardLimit = sliceEnd;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_YOUNG_EVAC);
    assert(helixHeap.cardTable[cardWithY] == HELIX_CARD_CLEAN);
    assert(helixHeap.oldGroupCardSnapshot[cardWithY] == HELIX_CARD_DIRTY);

    atomic_store_explicit(&helixHeap.taskCursor, sliceStart,
                          memory_order_release);
    helixHeap.taskLimit = sliceEnd;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_OLD_MERGE_CARDS);
    assert(helixHeap.oldGroupCardSnapshot[cardPure] == HELIX_CARD_CLEAN);
    assert(helixHeap.oldGroupCardSnapshot[cardWithY] == HELIX_CARD_CLEAN);
    assert(helixHeap.cardTable[cardPure] == HELIX_CARD_CLEAN);
    assert(helixHeap.cardTable[cardWithY] == HELIX_CARD_CLEAN);

    // -------------------------------------------------------------------------
    // 3. Phase 4.2 post-YGC dual-mark vs Phase 4.3 late copy:
    //    - Case 3a (`snapYoungConsumed=true, phase43Started=false`): marks
    //      BOTH `oldGroupCardSnapshot = DIRTY` AND `cardTable = YOUNG_ONLY`.
    //    - Case 3b (`snapYoungConsumed=false, phase43Started=true`): marks
    //      ONLY `cardTable = YOUNG_ONLY`, leaving `oldGroupCardSnapshot` CLEAN.
    // -------------------------------------------------------------------------
    uint32_t rSrc1 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)g0Src1);
    uint32_t rSrc2 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)g0Src2);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rSrc1],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rSrc2],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_release);

    HelixAllocBuffer testOldPlab = {0U, 0U, 0U, UINT32_MAX, 0U};
    HelixAllocBuffer testLeafPlab = {0U, 0U, 0U, UINT32_MAX, 0U};
    bool won1 = false;
    atomic_store_explicit(&helixHeap.oldGroupSnapYoungConsumed, true,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupPhase43Started, false,
                          memory_order_release);
    Object *copy1 = helix_evacuateObjectImpl(
        &helixHeap, (Object *)g0Src1, NULL, &testOldPlab, &testLeafPlab, NULL,
        /*inOldPhase4EvacWorker=*/true, /*verifiedObjectStart=*/true, &won1);
    assert(won1 && copy1 != NULL && copy1 != (Object *)g0Src1);
    size_t copy1Card = HelixHeap_CardIndex(&helixHeap, (uintptr_t)copy1);
    assert(helixHeap.oldGroupCardSnapshot[copy1Card] == HELIX_CARD_DIRTY);
    assert(helixHeap.cardTable[copy1Card] == HELIX_CARD_YOUNG_ONLY);

    // Clear copy1's region card tables before Case 3b so even if copy2 lands
    // in the same card, we strictly observe Case 3b's exact writes.
    uint32_t rCopy1 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)copy1);
    size_t rCopy1BaseC = (size_t)rCopy1 * cardsPerR;
    memset(&helixHeap.oldGroupCardSnapshot[rCopy1BaseC], HELIX_CARD_CLEAN,
           cardsPerR);
    memset(&helixHeap.cardTable[rCopy1BaseC], HELIX_CARD_CLEAN, cardsPerR);

    bool won2 = false;
    atomic_store_explicit(&helixHeap.oldGroupSnapYoungConsumed, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupPhase43Started, true,
                          memory_order_release);
    Object *copy2 = helix_evacuateObjectImpl(
        &helixHeap, (Object *)g0Src2, NULL, &testOldPlab, &testLeafPlab, NULL,
        /*inOldPhase4EvacWorker=*/true, /*verifiedObjectStart=*/true, &won2);
    assert(won2 && copy2 != NULL && copy2 != (Object *)g0Src2);
    size_t copy2Card = HelixHeap_CardIndex(&helixHeap, (uintptr_t)copy2);
    assert(helixHeap.oldGroupCardSnapshot[copy2Card] == HELIX_CARD_CLEAN);
    assert(helixHeap.cardTable[copy2Card] == HELIX_CARD_YOUNG_ONLY);

    HelixHeap_RetirePlab(&helixHeap, &testOldPlab);
    HelixHeap_RetirePlab(&helixHeap, &testLeafPlab);

    // Clean up synthetic state and redirect roots to canonical To-Space copies.
    atomic_store_explicit(&test142Roots[3], (uintptr_t)copy1,
                          memory_order_release);
    atomic_store_explicit(&test142Roots[4], (uintptr_t)copy2,
                          memory_order_release);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)g0Src1));
    HelixObject_StoreHeaderRelaxed((Object *)g0Src1, 0U);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)g0Src2));
    HelixObject_StoreHeaderRelaxed((Object *)g0Src2, 0U);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rSrc1],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rSrc2],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.currentOldGroup, -1, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupSnapYoungConsumed, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupPhase43Started, false,
                          memory_order_release);
    helixHeap.groupPlan.groupCount = savedGroupCount;
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // -------------------------------------------------------------------------
    // 4. End-to-end live Old GC + concurrent Young preemption under tightened
    //    `HelixVerify` (`GC_HELIX_VERIFY=1` checks
    //    `!oldGroupSnapYoungConsumed`).
    // -------------------------------------------------------------------------
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);

    ArrayHeader *oldHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 256U, sizeof(HelixRef_t));
    atomic_store_explicit(&test142Roots[6], (uintptr_t)oldHolder,
                          memory_order_release);
    HelixAtomicRef_t *oElems = (HelixAtomicRef_t *)(oldHolder + 1);
    for (int i = 0; i < 256; i++) {
        TestNode *n = allocNode(142500ULL + (uint64_t)i);
        helixStoreRef(&oElems[i], n);
    }
    // Create garbage Old regions so Phase 2 selects evacuable groups.
    for (int i = 0; i < 400; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, 2048U, 1U);
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Keep fresh Young references inside Old holder + pure Old->Old writes.
    oldHolder = (ArrayHeader *)helixLoadWideRef(&test142Roots[6]);
    oElems = (HelixAtomicRef_t *)(oldHolder + 1);
    for (int i = 0; i < 64; i++) {
        TestNode *yn = allocNode(142800ULL + (uint64_t)i);
        helixStoreRef(&oElems[i], yn);
    }
    // Round A: quiet Old GC (exercises Phase 4.3 pruning under HelixVerify).
    HelixCollector_CollectOld(&helixHeap, true);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Round B: Old GC with concurrent Young mutator driving preemptive YGCs.
    atomic_store_explicit(&test142AllocStop, false, memory_order_release);
    pthread_t allocTid;
    assert(pthread_create(&allocTid, NULL, test142YoungAllocThread, NULL) == 0);
    HelixCollector_CollectOld(&helixHeap, true);
    atomic_store_explicit(&test142AllocStop, true, memory_order_release);
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    assert(pthread_join(allocTid, NULL) == 0);
    HelixMutatorThread_Admit(currentMutatorThread);
#endif

    oldHolder = (ArrayHeader *)helixLoadWideRef(&test142Roots[6]);
    oElems = (HelixAtomicRef_t *)(oldHolder + 1);
    for (int i = 0; i < 64; i++) {
        verifyNode((TestNode *)helixLoadRef(&oElems[i]),
                   142800ULL + (uint64_t)i);
    }
    for (int i = 64; i < 256; i++) {
        verifyNode((TestNode *)helixLoadRef(&oElems[i]),
                   142500ULL + (uint64_t)i);
    }

    HelixVerify_SetEnabled(&helixHeap, savedVerify);
    for (int i = 0; i < 8; i++) {
        atomic_store_explicit(&test142Roots[i], 0U, memory_order_release);
    }
    HelixHeap_RemoveCustomRoots(&helixHeap, &test142Roots[0], &test142Roots[8]);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcEnd();

    printf("  [Test 142] PASS (1C+ Phase 4.3 pruning, consumed-snap YGC/merge "
           "skip, post-YGC dual-mark, Phase 4.3 late-copy isolation & live "
           "HelixVerify OK)\n");
}

// =============================================================================
// [Test 143] 1000% (10x) Square-Wave Impulse Hardening:
//   - TB-scale post-Young proactive growth
//   (`HelixPolicy_ComputeProactiveYoungGrowStep`)
//   - Humongous Redline pacing separation
//   (`HelixPolicy_ComputeRedlinePaceSlices`
//     + `HelixAssist_PaceRedlineSlowPath` 128-slice cap under 200 us TTSP
//     budget)
//   - 256-core `reclaimProgressEpoch` stall budget
//   (`HelixPolicy_ComputeProgressBudget`)
//   - Live 10x mixed small + Humongous allocation burst under `HelixVerify`
// =============================================================================
void test_1000pct_pulse_tb_grow_humongous_redline_and_256c_budget(void) {
    printf("[Test 143] 1000%% square-wave impulse: TB proactive grow, "
           "Humongous Redline pacing & 256-core progress budget...\n");

    // 1. TB-scale post-Young proactive growth step.
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(100U, 100U,
                                                     (size_t)1U << 20) == 0U);
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(200U, 100U,
                                                     (size_t)1U << 20) == 0U);
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(100U, 200U, 0U) == 0U);
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(100U, 103U,
                                                     (size_t)128U << 20) == 3U);
    // Small/medium heap preserves exact 256 MiB burst floor (clamped <= 1024).
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(
               64U, 4096U, (size_t)64U << 10) == 1024U);
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(
               128U, 4096U, (size_t)256U << 10) == 1024U);
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(256U, 1024U,
                                                     (size_t)1U << 20) == 256U);
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(256U, 1024U,
                                                     (size_t)2U << 20) == 128U);
    // 1 TiB heap (128 MiB regions): 512 GiB (4096) -> 1 TiB (8192) converges
    // in 6 YGCs (first step = 512 regions = 64 GiB) vs legacy 4 regions/YGC.
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(
               4096U, 8192U, (size_t)128U << 20) == 512U);
    uint32_t tbComm = 4096U;
    for (int step = 0; step < 6; step++) {
        uint32_t add = HelixPolicy_ComputeProactiveYoungGrowStep(
            tbComm, 8192U, (size_t)128U << 20);
        assert(add >= 1U && add <= 1024U);
        tbComm += add;
    }
    assert(tbComm == 8192U);
    // 2 TiB -> 4 TiB strictly respects 1024-region lock-hold ceiling.
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(
               16384U, 32768U, (size_t)128U << 20) == 1024U);
    // Near-UINT32_MAX overflow safety.
    assert(HelixPolicy_ComputeProactiveYoungGrowStep(
               UINT32_MAX - 10U, UINT32_MAX, (size_t)128U << 20) == 10U);

    // 2. Humongous Redline pacing curve: exact <= 512 KiB parity + > 512 KiB
    //    Humongous scaling up to 64 base / 128 deep slices.
    assert(HelixPolicy_ComputeRedlinePaceSlices(0U, 16U, 8U, 250U) == 1U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(0U, 10U, 8U, 250U) == 2U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(16384U, 16U, 8U, 250U) == 1U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(32768U, 16U, 8U, 800U) == 2U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(131072U, 16U, 8U, 250U) == 4U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(131072U, 10U, 8U, 250U) == 8U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(524288U, 16U, 8U, 250U) == 16U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(524288U, 10U, 8U, 250U) == 32U);
    // Exact continuity across 512 KiB boundary.
    assert(HelixPolicy_ComputeRedlinePaceSlices(524289U, 16U, 8U, 250U) == 17U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(524289U, 10U, 8U, 250U) == 34U);
    // Multi-MiB Humongous separation (1M / 4M / 16M / 24.5M / 32M / SIZE_MAX).
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)1U << 20, 16U, 8U,
                                                250U) == 17U);
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)1U << 20, 10U, 8U,
                                                250U) == 34U);
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)4U << 20, 16U, 8U,
                                                250U) == 23U);
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)4U << 20, 10U, 8U,
                                                250U) == 46U);
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)16U << 20, 16U, 8U,
                                                250U) == 47U);
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)16U << 20, 10U, 8U,
                                                250U) == 94U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(25690112U, 16U, 8U, 250U) ==
           64U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(25690112U, 10U, 8U, 250U) ==
           128U);
    assert(HelixPolicy_ComputeRedlinePaceSlices((size_t)32U << 20, 10U, 8U,
                                                250U) == 128U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(SIZE_MAX, 16U, 8U, 250U) ==
           64U);
    assert(HelixPolicy_ComputeRedlinePaceSlices(SIZE_MAX, 10U, 8U, 250U) ==
           128U);

    // Monotonicity sweep across full allocation size range.
    static const size_t kSizes[] = {
        0U,
        1U,
        16384U,
        32768U,
        65536U,
        131072U,
        262144U,
        524288U,
        524289U,
        (size_t)1U << 20,
        (size_t)2U << 20,
        (size_t)4U << 20,
        (size_t)8U << 20,
        (size_t)16U << 20,
        25690112U,
        (size_t)32U << 20,
        (size_t)128U << 20,
        SIZE_MAX,
    };
    uint32_t prevOuter = 0U;
    uint32_t prevDeep = 0U;
    for (size_t i = 0U; i < sizeof(kSizes) / sizeof(kSizes[0]); i++) {
        uint32_t curOuter =
            HelixPolicy_ComputeRedlinePaceSlices(kSizes[i], 16U, 8U, 250U);
        uint32_t curDeep =
            HelixPolicy_ComputeRedlinePaceSlices(kSizes[i], 10U, 8U, 250U);
        assert(curOuter >= 1U && curOuter <= 64U);
        assert(curDeep >= 2U && curDeep <= 128U);
        assert(curDeep >= curOuter);
        assert(curOuter >= prevOuter);
        assert(curDeep >= prevDeep);
        prevOuter = curOuter;
        prevDeep = curDeep;
    }

    // Exercise live `HelixAssist_PaceRedlineSlowPath` with 128-slice cap.
    (void)HelixAssist_PaceRedlineSlowPath(&helixHeap, 128U);

    // 3. 256-core `reclaimProgressEpoch` stall budget scaling.
    assert(HelixPolicy_ComputeProgressBudget(0U, 0U) == 64U);
    assert(HelixPolicy_ComputeProgressBudget(1U, 1U) == 64U);
    assert(HelixPolicy_ComputeProgressBudget(2U, 4U) == 64U);
    assert(HelixPolicy_ComputeProgressBudget(4U, 10U) == 64U);
    assert(HelixPolicy_ComputeProgressBudget(8U, 32U) == 64U);
    assert(HelixPolicy_ComputeProgressBudget(16U, 64U) == 128U);
    assert(HelixPolicy_ComputeProgressBudget(16U, 128U) == 256U);
    assert(HelixPolicy_ComputeProgressBudget(16U, 256U) == 512U);
    assert(HelixPolicy_ComputeProgressBudget(16U, 512U) == 512U);
    assert(HelixPolicy_ComputeProgressBudget(16U, 1U) == 128U);
    assert(HelixPolicy_ComputeProgressBudget(64U, 1U) == 512U);
    assert(HelixPolicy_ComputeProgressBudget(UINT32_MAX, UINT32_MAX) == 512U);

    // 4. Live mixed small + Humongous burst under HelixVerify (exercises live
    //    `helix_computeProgressBudget` and post-Young proactive growth path).
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(&helixHeap, true);

    static _Atomic(uintptr_t) test143Roots[4];
    for (int i = 0; i < 4; i++) {
        atomic_store_explicit(&test143Roots[i], 0U, memory_order_release);
    }
    HelixHeap_AddCustomRoots(&helixHeap, &test143Roots[0], &test143Roots[4]);

    ArrayHeader *keepArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 64U, sizeof(HelixRef_t));
    assert(keepArr != NULL);
    atomic_store_explicit(&test143Roots[0], (uintptr_t)keepArr,
                          memory_order_release);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(keepArr + 1);
    for (int i = 0; i < 64; i++) {
        TestNode *n = allocNode(143000ULL + (uint64_t)i);
        helixStoreRef(&elems[i], n);
    }

    size_t humLen = helixHeap.regionSize + (helixHeap.regionSize >> 1);
    if (humLen > ((size_t)4U << 20)) {
        humLen = (size_t)4U << 20;
    }
    for (int round = 0; round < 6; round++) {
        ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, humLen, 1U);
        assert(hum != NULL);
        uint8_t *bytes = (uint8_t *)(hum + 1);
        bytes[0] = (uint8_t)(0xA0U + (uint32_t)round);
        bytes[humLen - 1U] = (uint8_t)(0x50U + (uint32_t)round);
        atomic_store_explicit(&test143Roots[1], (uintptr_t)hum,
                              memory_order_release);
        for (int j = 0; j < 256; j++) {
            (void)allocNode(143500ULL + (uint64_t)j);
        }
        HelixCollector_CollectYoung(&helixHeap, true);
        ArrayHeader *humAfter =
            (ArrayHeader *)helixLoadWideRef(&test143Roots[1]);
        assert(humAfter != NULL);
        uint8_t *bytesAfter = (uint8_t *)(humAfter + 1);
        assert(bytesAfter[0] == (uint8_t)(0xA0U + (uint32_t)round));
        assert(bytesAfter[humLen - 1U] == (uint8_t)(0x50U + (uint32_t)round));
    }

    HelixCollector_CollectOld(&helixHeap, true);
    keepArr = (ArrayHeader *)helixLoadWideRef(&test143Roots[0]);
    elems = (HelixAtomicRef_t *)(keepArr + 1);
    for (int i = 0; i < 64; i++) {
        verifyNode((TestNode *)helixLoadRef(&elems[i]),
                   143000ULL + (uint64_t)i);
    }

    HelixVerify_SetEnabled(&helixHeap, savedVerify);
    for (int i = 0; i < 4; i++) {
        atomic_store_explicit(&test143Roots[i], 0U, memory_order_release);
    }
    HelixHeap_RemoveCustomRoots(&helixHeap, &test143Roots[0], &test143Roots[4]);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf(
        "  [Test 143] PASS (TB proactive grow, Humongous Redline 1..128 "
        "slices, 256-core progress budget 64..512 & live burst verify OK)\n");
}

static NOINLINE void t144AllocAnchor(_Atomic(uintptr_t) *slot) {
    TestNode *anchor = allocNode(1449999ULL);
    atomic_store_explicit(slot, (uintptr_t)anchor, memory_order_release);
}

static NOINLINE void t144BuildYoungChains(_Atomic(uintptr_t) *roots, int nRoots,
                                          int chainLen,
                                          _Atomic(uintptr_t) *oldAnchorSlot,
                                          int deadPadNodes) {
    TestNode *anchor = (TestNode *)helixLoadWideRef(oldAnchorSlot);
    for (int i = 0; i < nRoots; i++) {
        TestNode *head = allocNode(1440000ULL + (uint64_t)i * 16ULL);
        atomic_store_explicit(&roots[i], (uintptr_t)head, memory_order_release);
        if (i == 0 && anchor != NULL) {
            // Dirty Old->Young card immediately so even an auto-triggered
            // Young GC under `--nocache` scans >= 1 real dirty Old card.
            helixStoreRef(&anchor->next, head);
        }
        TestNode *cur = head;
        for (int k = 1; k < chainLen; k++) {
            TestNode *nxt =
                allocNode(1440000ULL + (uint64_t)i * 16ULL + (uint64_t)k);
            helixStoreRef(&cur->next, nxt);
            cur = nxt;
        }
    }
    // Allocate dead nodes spanning >1 Young region so `CollectYoung` executes
    // a real non-empty Young CSet sweep even if stack scanning pins the tail.
    for (int p = 0; p < deadPadNodes; p++) {
        (void)allocNode(1449000ULL + (uint64_t)p);
    }
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct T144LockHolderCtx {
    HelixHeap *heap;
    atomic_bool locked;
    atomic_bool release;
} T144LockHolderCtx;

static void *t144HoldDispatchLockThread(void *arg) {
    T144LockHolderCtx *ctx = (T144LockHolderCtx *)arg;
    mutex_lock(&ctx->heap->taskDispatchLock);
    atomic_store_explicit(&ctx->locked, true, memory_order_release);
    while (!atomic_load_explicit(&ctx->release, memory_order_acquire)) {
        Helix_MicroYield();
    }
    mutex_unlock(&ctx->heap->taskDispatchLock);
    return NULL;
}
#endif

// [Test 144] High-Concurrency STW Parallel Scaling & Telemetry Parity:
// 1. Policy bounds, empty-skip (0), micro-inline (1), cliff-elimination (>=4),
//    and overflow freedom for `ComputeStwYoungDrainUnits`,
//    `ComputeStwMarkWorkUnits`, `ComputeStwOldLvbDrainUnits`, and
//    `ShouldBurstStwRoots` (plus Law-7 2-vCPU heavy STW vs 1-vCPU safety).
// 2. Live `HELIX_TASK_STW_YOUNG_DRAIN` parallel Window-B drain under STW:
//    non-vacuous multi-worker fanout, zero `lastYoungCycleCardsScanned`
//    clobbering, and deadlock-free fallback when `taskDispatchLock` is held.
// 3. Live `HELIX_TASK_STW_FINAL_MARK` on 2 SATB chunks (eliminating legacy
//    `< 4`-chunk single-threaded cliff) with full liveBitmap marking parity.
// 4. Live `HELIX_TASK_STW_OLD_DRAIN_LVB` single-chunk (`>= 64` items via
//    zero-malloc `stwOldLvbSingleChunk` cursor) & multi-chunk parallel drain.
void test_stw_parallel_window_b_and_high_concurrency_scaling(void) {
    printf("[Test 144] High-concurrency STW parallel Window-B/Final-Mark/LVB "
           "drain, root burst & card telemetry...\n");

    // 1. Pure policy contracts (exact match to HelixWorkSpan.lean & CBMC).
    assert(HelixPolicy_ComputeStwYoungDrainUnits(0U, false, 0U, false) == 0U);
    assert(HelixPolicy_ComputeStwYoungDrainUnits(1U, false, 0U, false) == 1U);
    assert(HelixPolicy_ComputeStwYoungDrainUnits(1U, true, 0U, false) == 4U);
    assert(HelixPolicy_ComputeStwYoungDrainUnits(0U, false, 1U, false) == 4U);
    assert(HelixPolicy_ComputeStwYoungDrainUnits(0U, false, 0U, true) == 4U);
    assert(HelixPolicy_ComputeStwYoungDrainUnits(8U, true, 0U, false) == 16U);
    assert(HelixPolicy_ComputeStwYoungDrainUnits(
               SIZE_MAX, true, SIZE_MAX, true) == (size_t)HELIX_MAX_GC_THREADS);

    assert(HelixPolicy_ComputeStwMarkWorkUnits(0U, false, 0U, 0U) == 0U);
    assert(HelixPolicy_ComputeStwMarkWorkUnits(1U, false, 1U, 0U) == 1U);
    assert(HelixPolicy_ComputeStwMarkWorkUnits(1U, true, 0U, 0U) == 4U);
    assert(HelixPolicy_ComputeStwMarkWorkUnits(2U, true, 0U, 0U) == 4U);
    assert(HelixPolicy_ComputeStwMarkWorkUnits(3U, true, 0U, 0U) == 6U);
    assert(HelixPolicy_ComputeStwMarkWorkUnits(9U, true, 0U, 0U) == 18U);
    assert(HelixPolicy_ComputeStwMarkWorkUnits(SIZE_MAX, true, SIZE_MAX,
                                               SIZE_MAX) ==
           (size_t)HELIX_MAX_GC_THREADS);

    assert(HelixPolicy_ComputeStwOldLvbDrainUnits(0U, false) == 0U);
    assert(HelixPolicy_ComputeStwOldLvbDrainUnits(1U, false) == 1U);
    assert(HelixPolicy_ComputeStwOldLvbDrainUnits(1U, true) == 4U);
    assert(HelixPolicy_ComputeStwOldLvbDrainUnits(8U, true) == 16U);
    assert(HelixPolicy_ComputeStwOldLvbDrainUnits(SIZE_MAX, true) ==
           (size_t)HELIX_MAX_GC_THREADS);

    assert(!HelixPolicy_ShouldBurstStwRoots(false, true, 0U, 10U, 65536U,
                                            40960U, 1U));
    assert(HelixPolicy_ShouldBurstStwRoots(false, true, 1024U, 10U, 65536U, 0U,
                                           1U));
    assert(
        HelixPolicy_ShouldBurstStwRoots(false, false, 0U, 64U, 65536U, 0U, 4U));
    assert(
        HelixPolicy_ShouldBurstStwRoots(false, false, 0U, 8U, 262144U, 0U, 2U));
    assert(
        HelixPolicy_ShouldBurstStwRoots(false, false, 0U, 8U, 32768U, 0U, 16U));
    assert(HelixPolicy_ShouldBurstStwRoots(true, false, 0U, 1U, 0U, 0U, 1U));

    // Law-7 1-vCPU strict inline vs 2-vCPU heavy STW helper enablement.
    assert(!HelixPolicy_ShouldRunStwParallelHelpers(1000U, 1, 0, true));
    assert(!HelixPolicy_ShouldRunStwParallelHelpers(2000U, 1, 0, false));
    assert(HelixPolicy_ShouldRunStwParallelHelpers(2000U, 1, 0, true));

    // 2. Live STW parallel Window-B Young drain (`HELIX_TASK_STW_YOUNG_DRAIN`)
    //    + card-count telemetry preservation + busy-dispatchLock fallback.
    HelixHeap *heap = &helixHeap;
    HelixCollector_CollectFullSTW(heap, true, false);
    HelixHeap_EnsureOldMetadata(heap);
    HelixHeap_EnsureWorkersForTask(heap, true);
    const bool expectMultiWorker =
        (HelixHeap_LiveChasingGcThreads(heap) >= 2 &&
         atomic_load_explicit(&heap->totalWorkerCount, memory_order_acquire) >=
             1 &&
         HelixMemoryControl_EffectiveCpuMilli(&heap->memCtrl) >
             HELIX_CPU_MILLI_PER_CORE);

    enum { T144_ROOTS = 512, T144_CHAIN = 4 };
    static _Atomic(uintptr_t) t144Roots[T144_ROOTS + 1];
    for (int i = 0; i < T144_ROOTS + 1; i++) {
        atomic_store_explicit(&t144Roots[i], 0U, memory_order_release);
    }
    HelixHeap_AddCustomRoots(heap, &t144Roots[0], &t144Roots[T144_ROOTS + 1]);

    // Seed an Old-gen anchor and promote it deterministically via 3 Young GCs
    // (same pattern as [Test 142]); then the subsequent Young GC scans >= 1
    // real dirty Old->Young card (non-vacuous proof that Finish-Young STW
    // Window-B drain never overwrites `lastYoungCycleCardsScanned` to 0).
    t144AllocAnchor(&t144Roots[T144_ROOTS]);
    scrubStackFrame();
    for (int yc = 0; yc < 3; yc++) {
        HelixCollector_CollectYoung(heap, true);
    }
    {
        uintptr_t anchorAddr =
            atomic_load_explicit(&t144Roots[T144_ROOTS], memory_order_acquire);
        assert(anchorAddr != 0U &&
               HelixHeap_ContainsPtr(heap, (void *)anchorAddr));
        uint32_t anchorReg = HelixHeap_RegionIndex(heap, anchorAddr);
        assert((HelixRegionState)atomic_load_explicit(
                   &heap->regions[anchorReg].state, memory_order_acquire) ==
               HELIX_REGION_OLD);
    }

    // Build 512 x 4-node chains (2,048 objects, ~96 KiB) + 8,192 dead padding
    // nodes (~384 KiB) in Young inside a NOINLINE frame so >= 2 Young regions
    // exist in both normal and `--nocache` modes, and wire `anchor->next =
    // t144Roots[0]` (dirty Old->Young card).
    atomic_store_explicit(&heap->lastYoungCycleCardsScanned, 0U,
                          memory_order_release);
    uint64_t ycBefore =
        atomic_load_explicit(&heap->youngGcCount, memory_order_acquire);
    t144BuildYoungChains(t144Roots, T144_ROOTS, T144_CHAIN,
                         &t144Roots[T144_ROOTS], 8192);
    scrubStackFrame();

    // Ensure at least one real Young GC ran and assert
    // `lastYoungCycleCardsScanned > 0` survives Finish-Young STW drain intact
    // (fixing `[HELIX_DIAG_YC] cards=0`).
    if (atomic_load_explicit(&heap->youngGcCount, memory_order_acquire) ==
        ycBefore) {
        HelixCollector_CollectYoung(heap, true);
    }
    assert(atomic_load_explicit(&heap->youngGcCount, memory_order_acquire) >
           ycBefore);
    assert(atomic_load_explicit(&heap->lastYoungCycleCardsScanned,
                                memory_order_acquire) >= 1U);
    for (int i = 0; i < T144_ROOTS; i++) {
        TestNode *cur = (TestNode *)helixLoadWideRef(&t144Roots[i]);
        for (int k = 0; k < T144_CHAIN; k++) {
            verifyNode(cur, 1440000ULL + (uint64_t)i * 16ULL + (uint64_t)k);
            cur = (TestNode *)helixLoadRef(&cur->next);
        }
        assert(cur == NULL);
    }

    // Direct STW parallel Window-B drain check: seed sentinel card count, arm
    // Young CSet, evacuate roots into `youngWorkQueue`, and drain via
    // `HELIX_TASK_STW_YOUNG_DRAIN`.
    const size_t sentinelCards = 12345U;
    HelixSynchronizer_AcquireBlocking(true);
    HelixMutatorThreads_ForEach(t) {
        HelixMutatorThread_RetireBuffersEx(t, false);
    }
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeSurvivorCopyPool);
    atomic_store_explicit(&heap->lastYoungCycleCardsScanned, sentinelCards,
                          memory_order_release);
    uint32_t comm = HelixHeap_CommittedRegions(heap);
    for (uint32_t r = 0U; r < comm; r++) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &heap->regions[r].state, memory_order_relaxed);
        if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) {
            heap->csetTable[r] = HELIX_CSET_YOUNG;
        }
    }
    HelixWorkQueue_Clear(&heap->youngWorkQueue);
    HelixArraySliceQueue_Clear(&heap->youngEvacArraySliceQueue);
    HelixYoungPlabSet yp;
    memset(&yp, 0, sizeof(yp));
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        yp.byAge[a].regionId = UINT32_MAX;
        yp.byAge[a].nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES;
    }
    HelixAllocBuffer op = {0, 0, 0, UINT32_MAX, HELIX_ALLOC_BITMAP_WORD_BYTES};
    HelixAllocBuffer olp = {0, 0, 0, UINT32_MAX, HELIX_ALLOC_BITMAP_WORD_BYTES};
    void *evacBuf[T144_ROOTS];
    size_t nEvac = 0U;
    for (int i = 0; i < T144_ROOTS; i++) {
        Object *obj =
            (Object *)atomic_load_explicit(&t144Roots[i], memory_order_relaxed);
        if (obj != NULL && HelixHeap_ContainsPtr(heap, obj)) {
            uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            if (heap->csetTable[rIdx] == HELIX_CSET_YOUNG) {
                Object *ev = helix_evacuateObjectImpl(heap, obj, &yp, &op, &olp,
                                                      NULL, false, true, NULL);
                assert(ev != NULL && ev != obj);
                atomic_store_explicit(&t144Roots[i], (uintptr_t)ev,
                                      memory_order_release);
                evacBuf[nEvac++] = (void *)ev;
            }
        }
    }
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        HelixHeap_RetirePlab(heap, &yp.byAge[a]);
    }
    HelixHeap_RetirePlab(heap, &op);
    HelixHeap_RetirePlab(heap, &olp);
    assert(nEvac == (size_t)T144_ROOTS);
    HelixWorkQueue_PushItems(&heap->youngWorkQueue, evacBuf, nEvac);

    size_t yqChunks = HelixWorkQueue_ChunkCount(&heap->youngWorkQueue);
    size_t yUnits =
        HelixPolicy_ComputeStwYoungDrainUnits(yqChunks, true, 0U, false);
    assert(yUnits >= 4U);
    atomic_store_explicit(&heap->youngEvacWorkingWorkers, 0,
                          memory_order_release);
    HelixChunkDequePool_ResetMetadata(heap->youngWorkDeque);
    HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_YOUNG_DRAIN, yUnits,
                                 true);
    assert(HelixWorkQueue_IsEmpty(&heap->youngWorkQueue));
    assert(HelixArraySliceQueue_Count(&heap->youngEvacArraySliceQueue) == 0U);
    assert(atomic_load_explicit(&heap->lastYoungCycleCardsScanned,
                                memory_order_acquire) == sentinelCards);
    uint32_t yDrainW = (uint32_t)atomic_load_explicit(&heap->lastStwRootWorkers,
                                                      memory_order_acquire);
    // Warm-retry under slow condvar wakeups (2-vCPU CI / TSan / QEMU) without
    // relaxing the non-vacuous `>= 2` multi-worker assertion.
    for (int attempt = 0; expectMultiWorker && yDrainW < 2U && attempt < 100;
         attempt++) {
        // Wait longer each time: the other worker may not have had a CPU at
        // all.
        usleep(1000U * (unsigned)attempt);
        HelixWorkQueue_PushItems(&heap->youngWorkQueue, evacBuf, nEvac);
        atomic_store_explicit(&heap->youngEvacWorkingWorkers, 0,
                              memory_order_release);
        HelixChunkDequePool_ResetMetadata(heap->youngWorkDeque);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_YOUNG_DRAIN, yUnits,
                                     true);
        assert(HelixWorkQueue_IsEmpty(&heap->youngWorkQueue));
        assert(atomic_load_explicit(&heap->lastYoungCycleCardsScanned,
                                    memory_order_acquire) == sentinelCards);
        uint32_t w = (uint32_t)atomic_load_explicit(&heap->lastStwRootWorkers,
                                                    memory_order_acquire);
        if (w > yDrainW) {
            yDrainW = w;
        }
    }
    if (expectMultiWorker) {
        assert(yDrainW >= 2U);
    }

    for (uint32_t r = 0U; r < comm; r++) {
        if (heap->csetTable[r] == HELIX_CSET_YOUNG) {
            heap->csetTable[r] = HELIX_CSET_NONE;
            HelixHeap_FreeRegion(heap, r);
        }
    }
    HelixSynchronizer_Release(true);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Verify genuine non-recursive `mutex_tryLock(&heap->taskDispatchLock)`
    // failure from a SEPARATE non-mutator thread forces deadlock-free inline
    // fallback (`lastStwRootWorkers == 1U`) while preserving `sentinelCards`.
    {
        T144LockHolderCtx holdCtx = {heap, ATOMIC_VAR_INIT(false),
                                     ATOMIC_VAR_INIT(false)};
        pthread_t holderTid;
        assert(pthread_create(&holderTid, NULL, t144HoldDispatchLockThread,
                              &holdCtx) == 0);
        while (!atomic_load_explicit(&holdCtx.locked, memory_order_acquire)) {
            Helix_MicroYield();
        }
        HelixSynchronizer_AcquireBlocking(true);
        atomic_store_explicit(&heap->lastYoungCycleCardsScanned, sentinelCards,
                              memory_order_release);
        HelixWorkQueue_PushItems(&heap->youngWorkQueue, evacBuf, 8U);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_YOUNG_DRAIN, 4U,
                                     true);
        assert(atomic_load_explicit(&heap->lastStwRootWorkers,
                                    memory_order_acquire) == 1U);
        assert(HelixWorkQueue_IsEmpty(&heap->youngWorkQueue));
        assert(atomic_load_explicit(&heap->lastYoungCycleCardsScanned,
                                    memory_order_acquire) == sentinelCards);
        HelixSynchronizer_Release(true);
        atomic_store_explicit(&holdCtx.release, true, memory_order_release);
        assert(pthread_join(holderTid, NULL) == 0);
    }
#endif

    // Every transitive node across all 512 chains must survive intact.
    for (int i = 0; i < T144_ROOTS; i++) {
        TestNode *cur = (TestNode *)helixLoadWideRef(&t144Roots[i]);
        for (int k = 0; k < T144_CHAIN; k++) {
            verifyNode(cur, 1440000ULL + (uint64_t)i * 16ULL + (uint64_t)k);
            cur = (TestNode *)helixLoadRef(&cur->next);
        }
        assert(cur == NULL);
    }

    // 3. Live `HELIX_TASK_STW_FINAL_MARK` on 2 SATB chunks (512 roots, legacy
    //    `< 4`-chunk serial cliff) verifies parallel fanout + complete mark.
    HelixSynchronizer_AcquireBlocking(true);
    HelixMutatorThreads_ForEach(t) {
        HelixMutatorThread_RetireBuffersEx(t, false);
    }
    comm = HelixHeap_CommittedRegions(heap);
    size_t commGran = HelixHeap_CommittedGranules(heap);
    HelixBitmap_ClearAlignedRange(&heap->liveBitmap, 0U, commGran);
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0U, commGran);
    HelixSpanRingPool_Clear(heap->oldSpanRing);
    HelixWorkQueue_Clear(&heap->oldMarkQueue);
    HelixWorkQueue_Clear(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Clear(&heap->satbQueue);
    for (uint32_t r = 0U; r < comm; r++) {
        uintptr_t top =
            atomic_load_explicit(&heap->regions[r].top, memory_order_relaxed);
        atomic_store_explicit(&heap->regions[r].tams, top,
                              memory_order_release);
        atomic_store_explicit(&heap->regions[r].liveBytes, 0U,
                              memory_order_relaxed);
        if (atomic_load_explicit(&heap->regions[r].bitmapState,
                                 memory_order_acquire) != HELIX_BM_FULL) {
            HelixHeap_EnsureRegionBitmapMaterialized(heap, r);
        }
    }
    void *satbBuf[T144_ROOTS];
    for (int i = 0; i < T144_ROOTS; i++) {
        satbBuf[i] =
            (void *)atomic_load_explicit(&t144Roots[i], memory_order_relaxed);
    }
    HelixWorkQueue_PushItems(&heap->satbQueue, satbBuf, (size_t)T144_ROOTS);
    size_t satbChunks = HelixWorkQueue_ChunkCount(&heap->satbQueue);
    assert(satbChunks >= 2U && satbChunks < 4U);
    size_t fmUnits =
        HelixPolicy_ComputeStwMarkWorkUnits(satbChunks, true, 0U, 0U);
    assert(fmUnits >= 4U);
    heap->stwFinalMarkAllowTracer = false;
    heap->stwFinalMarkRecordCrdt = false;
    atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                          memory_order_release);
    HelixChunkDequePool_ResetMetadata(heap->oldMarkDeque);
    HelixSpanRingPool_ResetDomains(heap->oldSpanRing);
    HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_FINAL_MARK, fmUnits,
                                 true);
    heap->stwFinalMarkRecordCrdt = true;
    assert(HelixWorkQueue_IsEmpty(&heap->satbQueue));
    assert(HelixWorkQueue_IsEmpty(&heap->oldMarkQueue));
    assert(HelixWorkQueue_IsEmpty(&heap->oldMarkYoungQueue));
    uint32_t fmW = (uint32_t)atomic_load_explicit(&heap->lastStwRootWorkers,
                                                  memory_order_acquire);
    for (int attempt = 0; expectMultiWorker && fmW < 2U && attempt < 100;
         attempt++) {
        usleep(1000U * (unsigned)attempt);
        HelixBitmap_ClearAlignedRange(&heap->liveBitmap, 0U, commGran);
        HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0U, commGran);
        HelixSpanRingPool_Clear(heap->oldSpanRing);
        HelixWorkQueue_PushItems(&heap->satbQueue, satbBuf, (size_t)T144_ROOTS);
        heap->stwFinalMarkAllowTracer = false;
        heap->stwFinalMarkRecordCrdt = false;
        atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                              memory_order_release);
        HelixChunkDequePool_ResetMetadata(heap->oldMarkDeque);
        HelixSpanRingPool_ResetDomains(heap->oldSpanRing);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_FINAL_MARK, fmUnits,
                                     true);
        heap->stwFinalMarkRecordCrdt = true;
        uint32_t w = (uint32_t)atomic_load_explicit(&heap->lastStwRootWorkers,
                                                    memory_order_acquire);
        if (w > fmW) {
            fmW = w;
        }
    }
    if (expectMultiWorker) {
        assert(fmW >= 2U);
    }
    for (int i = 0; i < T144_ROOTS; i++) {
        TestNode *cur = (TestNode *)satbBuf[i];
        for (int k = 0; k < T144_CHAIN; k++) {
            assert(
                HelixBitmap_Test(&heap->liveBitmap,
                                 HelixHeap_GranuleIndex(heap, (uintptr_t)cur)));
            cur = (TestNode *)helixRawLoadField(&cur->next);
        }
    }

    // 4. Live `HELIX_TASK_STW_OLD_DRAIN_LVB` single-chunk (`>= 64` items via
    //    `stwOldLvbSingleChunk` cursor) & multi-chunk parallel drain check,
    //    verifying real parallel forwarded Old-CSet slot updating.
    HelixGroupPlan savedPlan = heap->groupPlan;
    int savedGroup =
        atomic_load_explicit(&heap->currentOldGroup, memory_order_relaxed);
    TestNode *oldFromTarget = (TestNode *)atomic_load_explicit(
        &t144Roots[T144_ROOTS], memory_order_acquire);
    uint32_t oldFromReg = HelixHeap_RegionIndex(heap, (uintptr_t)oldFromTarget);
    TestNode *oldToTarget = (TestNode *)satbBuf[254];
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)oldToTarget) != oldFromReg);
    uintptr_t savedFromHdr =
        HelixObject_LoadHeaderAcquire((Object *)oldFromTarget);
    HelixBitmap_SetAtomic(
        &heap->liveBitmap,
        HelixHeap_GranuleIndex(heap, (uintptr_t)oldFromTarget));
    HelixObject_StoreHeaderRelaxed(
        (Object *)oldFromTarget,
        HelixObject_MakeForwardingWord((Object *)oldToTarget));
    heap->csetTable[oldFromReg] = HELIX_CSET_OLD;
    heap->groupPlan.groupCount = 1U;
    heap->groupPlan.groups[0].regionIds = &oldFromReg;
    heap->groupPlan.groups[0].count = 1U;
    atomic_store_explicit(&heap->currentOldGroup, 0, memory_order_release);

    const size_t singleCount = 254U;
    void *savedNext[254];
    for (size_t i = 0U; i < singleCount; i++) {
        TestNode *n = (TestNode *)satbBuf[i];
        assert(HelixHeap_RegionIndex(heap, (uintptr_t)n) != oldFromReg);
        savedNext[i] = helixRawLoadField(&n->next);
        helixRawStoreField(&n->next, oldFromTarget);
    }

    uint32_t lvbW = 0U;
    for (int attempt = 0; attempt < 100; attempt++) {
        usleep(1000U * (unsigned)attempt);
        for (size_t i = 0U; i < singleCount; i++) {
            TestNode *n = (TestNode *)satbBuf[i];
            helixRawStoreField(&n->next, oldFromTarget);
        }
        HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);
        HelixWorkQueue_PushItems(&heap->oldLvbCopyQueue, satbBuf, singleCount);
        assert(HelixWorkQueue_ChunkCount(&heap->oldLvbCopyQueue) == 1U);
        assert(HelixWorkQueue_CountAtLeast(&heap->oldLvbCopyQueue, 64U));
        HelixWorkChunk *singleChunk =
            HelixWorkQueue_PopChunk(&heap->oldLvbCopyQueue);
        assert(singleChunk != NULL && singleChunk->count == singleCount);
        heap->stwOldLvbSingleChunk = singleChunk;
        atomic_store_explicit(&heap->stwOldLvbCursor, 0U, memory_order_release);
        HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_OLD_DRAIN_LVB, 4U,
                                     true);
        heap->stwOldLvbSingleChunk = NULL;
        HelixWorkQueue_RecycleChunk(&heap->oldLvbCopyQueue, singleChunk);
        assert(atomic_load_explicit(&heap->stwOldLvbCursor,
                                    memory_order_acquire) >= singleCount);
        for (size_t i = 0U; i < singleCount; i++) {
            TestNode *n = (TestNode *)satbBuf[i];
            assert(helixRawLoadField(&n->next) == (void *)oldToTarget);
        }
        uint32_t w = (uint32_t)atomic_load_explicit(&heap->lastStwRootWorkers,
                                                    memory_order_acquire);
        if (w > lvbW) {
            lvbW = w;
        }
        if (!expectMultiWorker || lvbW >= 2U) {
            break;
        }
    }
    if (expectMultiWorker) {
        assert(lvbW >= 2U);
    }

    // Multi-chunk Finish-Group-g drain (512 items = 2+ chunks).
    for (size_t i = 0U; i < singleCount; i++) {
        TestNode *n = (TestNode *)satbBuf[i];
        helixRawStoreField(&n->next, oldFromTarget);
    }
    HelixWorkQueue_PushItems(&heap->oldLvbCopyQueue, satbBuf,
                             (size_t)T144_ROOTS);
    assert(HelixWorkQueue_ChunkCount(&heap->oldLvbCopyQueue) >= 2U);
    HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_OLD_DRAIN_LVB, 8U, true);
    assert(HelixWorkQueue_IsEmpty(&heap->oldLvbCopyQueue));
    for (size_t i = 0U; i < singleCount; i++) {
        TestNode *n = (TestNode *)satbBuf[i];
        assert(helixRawLoadField(&n->next) == (void *)oldToTarget);
        helixRawStoreField(&n->next, savedNext[i]);
    }

    heap->csetTable[oldFromReg] = HELIX_CSET_NONE;
    HelixObject_StoreHeaderRelaxed((Object *)oldFromTarget, savedFromHdr);
    atomic_store_explicit(&heap->currentOldGroup, savedGroup,
                          memory_order_release);
    heap->groupPlan = savedPlan;
    HelixSynchronizer_Release(true);

    for (int i = 0; i < T144_ROOTS + 1; i++) {
        atomic_store_explicit(&t144Roots[i], 0U, memory_order_release);
    }
    HelixHeap_RemoveCustomRoots(heap, &t144Roots[0],
                                &t144Roots[T144_ROOTS + 1]);
    HelixCollector_CollectFullSTW(heap, true, false);

    printf("  [Test 144] PASS (STW YoungDrain w=%u, FinalMark 2-chunk w=%u, "
           "OldLvbSingle w=%u, cards telemetry & busy-lock fallback OK)\n",
           yDrainW, fmW, lvbW);
}

static NOINLINE void t145AllocMixedAndPinnedLeafBatch(uint32_t *outMixedRIdx,
                                                      uint32_t *outLeafRIdx) {
    HelixHeap *heap = &helixHeap;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);

    TestNode *n0 = allocNode(1450001ULL);
    uint32_t mixedR = HelixHeap_RegionIndex(heap, (uintptr_t)n0);
    // Mix regular nodes + small (< 512 B) byte arrays + large Object[] in
    // mixed Young alongside `>= 512 B` primitive arrays (alloc_array_1,
    // alloc_array, copy_of_prim leafTlab & direct slice) that must land in
    // `YOUNG_LEAF`.
    void *smallBytes = scalanative_GC_helix_alloc_array_1(byteArrayRtti, 64U);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)smallBytes) == mixedR);
    assert(
        !HelixRegion_HasFlag(&heap->regions[mixedR], HELIX_REGION_FLAG_LEAF));

    void *bigObjArr =
        scalanative_GC_alloc_array(objArrayRtti, 256U, sizeof(HelixRef_t));
    uint32_t objArrR = HelixHeap_RegionIndex(heap, (uintptr_t)bigObjArr);
    assert(
        !HelixRegion_HasFlag(&heap->regions[objArrR], HELIX_REGION_FLAG_LEAF));

    uint32_t leafR = UINT32_MAX;
    for (int i = 0; i < 16; i++) {
        (void)allocNode(1451000ULL + (uint64_t)i);
        ArrayHeader *buf1 = (ArrayHeader *)scalanative_GC_helix_alloc_array_1(
            byteArrayRtti, 1024U);
        uint32_t r1 = HelixHeap_RegionIndex(heap, (uintptr_t)buf1);
        assert(r1 != mixedR);
        assert(HelixRegion_HasFlag(&heap->regions[r1], HELIX_REGION_FLAG_LEAF));
        assert(atomic_load_explicit(&heap->regions[r1].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG);
        assert((atomic_load_explicit(&heap->scannableRegionBitmap[r1 >> 6],
                                     memory_order_acquire) &
                (1ULL << (r1 & 63U))) == 0ULL);

        // `copy_of_prim` < 2048 B (`leafTlab`) AND >= 2048 B (direct slice)
        // both route into `YOUNG_LEAF` and preserve exact bytes.
        memset(buf1 + 1, (int)(0x30 + i), 1024U);
        ArrayHeader *cpMed = (ArrayHeader *)scalanative_GC_helix_copy_of_prim(
            byteArrayRtti, buf1, 0U, 1024U, 1024U, 1U);
        uint32_t rCpMed = HelixHeap_RegionIndex(heap, (uintptr_t)cpMed);
        assert(rCpMed != mixedR);
        assert(HelixRegion_HasFlag(&heap->regions[rCpMed],
                                   HELIX_REGION_FLAG_LEAF));
        assert(((uint8_t *)(cpMed + 1))[0] == (uint8_t)(0x30 + i));
        assert(((uint8_t *)(cpMed + 1))[1023] == (uint8_t)(0x30 + i));

        ArrayHeader *cpBig = (ArrayHeader *)scalanative_GC_helix_copy_of_prim(
            byteArrayRtti, buf1, 0U, 1024U, 2619U, 1U);
        uint32_t rCpBig = HelixHeap_RegionIndex(heap, (uintptr_t)cpBig);
        assert(rCpBig != mixedR);
        assert(HelixRegion_HasFlag(&heap->regions[rCpBig],
                                   HELIX_REGION_FLAG_LEAF));
        assert(((uint8_t *)(cpBig + 1))[0] == (uint8_t)(0x30 + i));
        assert(((uint8_t *)(cpBig + 1))[1023] == (uint8_t)(0x30 + i));
        assert(((uint8_t *)(cpBig + 1))[2618] == 0U);

        // Simulate FFI `!(offHeap + off) = buf.at(0)` raw pointer pinning.
        void *pinnedPtr = scalanative_GC_helix_pin_raw_ptr((void *)(cpBig + 1));
        assert(pinnedPtr == (void *)(cpBig + 1));
        leafR = rCpBig;
    }

    assert(atomic_load_explicit(&heap->regions[mixedR].permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&heap->regions[leafR].permanentPinCount,
                                memory_order_acquire) > 0U);

    *outMixedRIdx = mixedR;
    *outLeafRIdx = leafR;
}

static NOINLINE void t145ScrubStack(void) {
    volatile uintptr_t scrub[256];
    for (size_t i = 0; i < 256; i++) {
        scrub[i] = 0U;
    }
    (void)scrub[0];
}

static NOINLINE void t145SetupProbeLiveDeadAndStable(TestNode *oldHolder,
                                                     TestWeakRef *oldWeakLive,
                                                     TestWeakRef *oldWeakDead,
                                                     uint32_t *outSharedLeafR,
                                                     uint32_t *outStableLeafR,
                                                     void **outStableHandle) {
    HelixHeap *heap = &helixHeap;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungLeafPool);

    // Allocate TWO >= 512 B byte arrays into the SAME fresh `YOUNG_LEAF`
    // region and permanently pin BOTH via `pin_raw_ptr`: `liveBuf` is kept
    // reachable through `oldHolder->next` + `oldWeakLive`; `deadBuf` is held
    // ONLY by `oldWeakDead` (unreachable strongly).
    ArrayHeader *liveBuf =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 2619U);
    ArrayHeader *deadBuf =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 2619U);
    assert(liveBuf != NULL && deadBuf != NULL);
    memset(liveBuf + 1, 0x5A, 2619U);
    memset(deadBuf + 1, 0xA5, 2619U);
    uint32_t rLive = HelixHeap_RegionIndex(heap, (uintptr_t)liveBuf);
    uint32_t rDead = HelixHeap_RegionIndex(heap, (uintptr_t)deadBuf);
    assert(rLive == rDead);
    assert(HelixRegion_HasFlag(&heap->regions[rLive], HELIX_REGION_FLAG_LEAF));
    assert(scalanative_GC_helix_pin_raw_ptr((void *)(liveBuf + 1)) ==
           (void *)(liveBuf + 1));
    assert(scalanative_GC_helix_pin_raw_ptr((void *)(deadBuf + 1)) ==
           (void *)(deadBuf + 1));
    assert(atomic_load_explicit(&heap->regions[rLive].permanentPinCount,
                                memory_order_acquire) == 2U);

    helixStoreRef((HelixAtomicRef_t *)&oldHolder->next, (void *)liveBuf);
    helixStoreRef((HelixAtomicRef_t *)&oldWeakLive->referent, (void *)liveBuf);
    helixStoreRef((HelixAtomicRef_t *)&oldWeakDead->referent, (void *)deadBuf);

    // Allocate a separate `YOUNG_LEAF` region holding a `StableRef`-rooted
    // pinned array so `HelixStableRef_EvacuateCSetRootsSTW` must mark it live
    // in `youngPinLiveBitmap`.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungLeafPool);
    ArrayHeader *stableBuf =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 2619U);
    assert(stableBuf != NULL);
    memset(stableBuf + 1, 0x3C, 2619U);
    uint32_t rStable = HelixHeap_RegionIndex(heap, (uintptr_t)stableBuf);
    assert(rStable != rLive);
    assert(
        HelixRegion_HasFlag(&heap->regions[rStable], HELIX_REGION_FLAG_LEAF));
    assert(scalanative_GC_helix_pin_raw_ptr((void *)(stableBuf + 1)) ==
           (void *)(stableBuf + 1));
    void *handle = scalanative_GC_stable_ref_create((void *)stableBuf);
    assert(handle != NULL);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    *outSharedLeafR = rLive;
    *outStableLeafR = rStable;
    *outStableHandle = handle;
}

static NOINLINE void t145VerifyLiveAndDrop(TestNode *holder, TestWeakRef *wLive,
                                           TestWeakRef *wDead,
                                           void *stableHandle) {
    assert(scalanative_GC_helix_weak_ref_get((void *)&wDead->referent) == NULL);
    ArrayHeader *survLive = (ArrayHeader *)scalanative_GC_helix_weak_ref_get(
        (void *)&wLive->referent);
    assert(survLive != NULL);
    assert(survLive ==
           (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&holder->next));
    assert(((uint8_t *)(survLive + 1))[0] == 0x5AU);
    assert(((uint8_t *)(survLive + 1))[2618] == 0x5AU);

    ArrayHeader *survStable =
        (ArrayHeader *)scalanative_GC_stable_ref_get(stableHandle);
    assert(survStable != NULL);
    assert(((uint8_t *)(survStable + 1))[0] == 0x3CU);

    helixStoreRef((HelixAtomicRef_t *)&holder->next, NULL);
    helixStoreRef((HelixAtomicRef_t *)&wLive->referent, NULL);
    scalanative_GC_stable_ref_dispose(stableHandle);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct T145MtWorkerArg {
    _Atomic(int) *stopFlag;
    _Atomic(uint64_t) *opsDone;
    TestNode *sharedOldHolder;
    uint32_t tid;
} T145MtWorkerArg;

static void *t145MtWorkerFn(void *raw) {
    T145MtWorkerArg *arg = (T145MtWorkerArg *)raw;
    uint64_t ops = 0U;
    for (int i = 0;
         i < 400 && !atomic_load_explicit(arg->stopFlag, memory_order_acquire);
         i++) {
        ArrayHeader *buf = (ArrayHeader *)scalanative_GC_helix_alloc_array_1(
            byteArrayRtti, 2619U);
        if (buf != NULL) {
            ((uint8_t *)(buf + 1))[0] = (uint8_t)(arg->tid + 1U);
            ((uint8_t *)(buf + 1))[2618] = (uint8_t)(i & 0xFF);
            void *p = scalanative_GC_helix_pin_raw_ptr((void *)(buf + 1));
            assert(p == (void *)(buf + 1));
            // Publish briefly into an Old holder then overwrite to exercise
            // concurrent LVB + Old->Young card + HELIX_CSET_YOUNG_PINNED!
            if ((i & 7) == 0 && arg->sharedOldHolder != NULL) {
                helixStoreRef((HelixAtomicRef_t *)&arg->sharedOldHolder->next,
                              (void *)buf);
                ArrayHeader *loaded = (ArrayHeader *)helixLoadRef(
                    (HelixAtomicRef_t *)&arg->sharedOldHolder->next);
                if (loaded != NULL) {
                    assert(loaded->length == 2619);
                }
                helixStoreRef((HelixAtomicRef_t *)&arg->sharedOldHolder->next,
                              NULL);
            }
        }
        // Interleave normal mixed Young allocations so Young CSet + Young
        // Pin-Probe co-run concurrently on every cycle.
        (void)allocNode(1458000ULL + (uint64_t)(arg->tid * 1000U) +
                        (uint64_t)i);
        ops++;
        if ((i & 31) == 0) {
            scalanative_GC_yield();
        }
    }
    atomic_fetch_add_explicit(arg->opsDone, ops, memory_order_release);
    return NULL;
}
#endif

static NOINLINE void t145RunInFlightYoungLeafCycle(uint32_t *outR) {
    HelixHeap *heap = &helixHeap;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungLeafPool);
    ArrayHeader *inFlight =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 2619U);
    assert(inFlight != NULL);
    uint32_t inFlightR = HelixHeap_RegionIndex(heap, (uintptr_t)inFlight);
    assert(
        HelixRegion_HasFlag(&heap->regions[inFlightR], HELIX_REGION_FLAG_LEAF));
    assert(scalanative_GC_helix_pin_raw_ptr((void *)(inFlight + 1)) ==
           (void *)(inFlight + 1));
    void *scopedGuard = scalanative_GC_pin_scoped((void *)inFlight);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t permOldInFlightPre = atomic_load_explicit(
        &heap->permPinOldNewSinceMajorGc, memory_order_acquire);
    // YC #1 while `inFlight` is actively held on stack + scopedGuard.
    HelixCollector_CollectYoung(heap, true);
    assert(atomic_load_explicit(&heap->regions[inFlightR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&heap->permPinOldNewSinceMajorGc,
                                memory_order_acquire) == permOldInFlightPre);
    scalanative_GC_unpin_scoped(scopedGuard);
    *outR = inFlightR;
}

static NOINLINE void t145AllocPooledLeafBuffer(TestNode *oldHolder,
                                               uint32_t *outPooledR) {
    HelixHeap *heap = &helixHeap;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungLeafPool);
    ArrayHeader *pooled =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 4096U);
    assert(pooled != NULL);
    memset(pooled + 1, 0x7E, 4096U);
    uint32_t rPooled = HelixHeap_RegionIndex(heap, (uintptr_t)pooled);
    assert(
        HelixRegion_HasFlag(&heap->regions[rPooled], HELIX_REGION_FLAG_LEAF));
    assert(scalanative_GC_helix_pin_raw_ptr((void *)(pooled + 1)) ==
           (void *)(pooled + 1));
    helixStoreRef((HelixAtomicRef_t *)&oldHolder->next, (void *)pooled);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    *outPooledR = rPooled;
}

// [Test 145] General Young `LEAF` Segregation (`activeYoungLeafPool` +
// `leafTlab`), Young Pin-Probe (`HELIX_CSET_YOUNG_PINNED`) Reclamation &
// Unchecked Post-TAMS `permPinOld` Accounting:
// 1. Verifies `< 512 B` primitive arrays and all `Object[]` stay in mixed
// Young,
//    while `>= 512 B` primitive arrays (`alloc_array_1`, `alloc_array`,
//    `copy_of_prim` both `< 2 KiB` and `>= 2 KiB`) isolate into `YOUNG_LEAF`
//    (`HELIX_REGION_FLAG_LEAF`, `scannableRegionBitmap == 0`).
// 2. Verifies FFI `scalanative_GC_helix_pin_raw_ptr` on short-lived
// `Array[Byte]`
//    never poisons mixed Young regions AND `HELIX_CSET_YOUNG_PINNED` reclaims
//    dead pinned `YOUNG_LEAF` regions directly back to FREE on Young GC #1 with
//    zero Old tenuring (`permPinOldNewSinceMajorGc == 0`) and zero Old GC!
// 3. Verifies partial-survival pin pruning (`permanentPinCount`: `2 -> 1`),
//    WeakReference dead-clearing vs live-retention, StableRef preservation,
//    2nd-cycle in-Young reclamation, and long-lived pooled `YOUNG_LEAF`
//    tenuring to `OLD_LEAF` -> O(1) Final-Mark reclamation under
//    `GC_HELIX_VERIFY=1`.
// 4. Verifies `helix_recomputeRegionPermanentPinsSTWEx` detects unchecked
//    post-TAMS allocate-black pins (`hasPostTamsPin == true`) and clears once
//    `tams == top` with dead `liveBitmap`.
// 5. Verifies `leafTlab` byte-exact metrics and `nocache` slow-path auditing.
void test_young_leaf_segregation_and_unchecked_perm_pin_old(void) {
    printf(
        "[Test 145] Young LEAF segregation, HELIX_CSET_YOUNG_PINNED in-Young "
        "reclaim, WeakRef/StableRef & unchecked post-TAMS permPinOld...\n");
    HelixHeap *heap = &helixHeap;
    HelixCollector_CollectFullSTW(heap, true, false);
    bool savedVerify =
        atomic_load_explicit(&heap->verifyEnabled, memory_order_acquire);
    HelixVerify_SetEnabled(heap, true);

    // 0. Policy & demand-activation checks:
    //    - Pure policy boundary checks (inactive, tight-heap headroom guard,
    //      ample headroom, and overflow-safe UINT32_MAX stripes).
    assert(!HelixPolicy_ShouldUseYoungLeafPool(false, 512U, 32U, 2U));
    assert(!HelixPolicy_ShouldUseYoungLeafPool(true, 32U, 32U, 2U));
    assert(!HelixPolicy_ShouldUseYoungLeafPool(true, 36U, 32U, 2U));
    assert(HelixPolicy_ShouldUseYoungLeafPool(true, 37U, 32U, 2U));
    assert(!HelixPolicy_ShouldUseYoungLeafPool(true, 40U, 32U, 4U));
    assert(HelixPolicy_ShouldUseYoungLeafPool(true, 41U, 32U, 4U));
    assert(!HelixPolicy_ShouldUseYoungLeafPool(true, 10U, 32U, 1U));
    assert(
        !HelixPolicy_ShouldUseYoungLeafPool(true, UINT32_MAX, 32U, UINT32_MAX));

    //    - Before any Young FFI pin has been observed, `>= 512 B` primitive
    //      arrays stay on unified `activeYoungPool` (zero dual-pool waste);
    //      the first `pin_scoped` on a Young object latches
    //      `youngLeafSegregationActive = true`.
    atomic_store_explicit(&heap->youngLeafSegregationActive, false,
                          memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);
    ArrayHeader *prePinArr =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 1024U);
    assert(prePinArr != NULL);
    uint32_t prePinR = HelixHeap_RegionIndex(heap, (uintptr_t)prePinArr);
    assert(
        !HelixRegion_HasFlag(&heap->regions[prePinR], HELIX_REGION_FLAG_LEAF));
    void *preScoped = scalanative_GC_pin_scoped((void *)prePinArr);
    assert(preScoped == (void *)prePinArr);
    assert(atomic_load_explicit(&heap->youngLeafSegregationActive,
                                memory_order_acquire));
    scalanative_GC_unpin_scoped(preScoped);

    // 1 & 2. Mixed Young vs dead pinned YOUNG_LEAF: immediate in-Young reclaim.
    uint32_t mixedR = UINT32_MAX;
    uint32_t leafR = UINT32_MAX;
    t145AllocMixedAndPinnedLeafBatch(&mixedR, &leafR);
    t145ScrubStack();

    uint64_t allocBefore =
        HelixMutatorThread_AllocatedBytesExact(currentMutatorThread);
    HelixMutatorThread_RetireLeafTlab(currentMutatorThread);
    uint64_t allocAfter =
        HelixMutatorThread_AllocatedBytesExact(currentMutatorThread);
    assert(allocAfter == allocBefore);

    uint32_t permOldBefore = atomic_load_explicit(
        &heap->permPinOldNewSinceMajorGc, memory_order_acquire);
    HelixCollector_CollectYoung(heap, true);
    // Mixed region must NOT have been poisoned by the FFI byte[] pins.
    HelixRegionState mixedPostY = (HelixRegionState)atomic_load_explicit(
        &heap->regions[mixedR].state, memory_order_acquire);
    assert(mixedPostY != HELIX_REGION_YOUNG &&
           mixedPostY != HELIX_REGION_YOUNG_SURVIVOR &&
           mixedPostY != HELIX_REGION_OLD);

    HelixRegion *lr = &heap->regions[leafR];
    if (HelixHeap_HasYoungPinProbeBitmap(heap)) {
        // Dead pinned YOUNG_LEAF was probed and reclaimed directly back to
        // FREE/RECLAIMING in Young GC with ZERO Old promotion!
        HelixRegionState leafPostY = (HelixRegionState)atomic_load_explicit(
            &lr->state, memory_order_acquire);
        assert(leafPostY != HELIX_REGION_YOUNG &&
               leafPostY != HELIX_REGION_YOUNG_SURVIVOR &&
               leafPostY != HELIX_REGION_OLD);
        assert(atomic_load_explicit(&lr->permanentPinCount,
                                    memory_order_acquire) == 0U);
        assert(atomic_load_explicit(&heap->permPinOldNewSinceMajorGc,
                                    memory_order_acquire) == permOldBefore);
    } else {
        // NO_MMU fallback without `youngPinLiveBitmap`: tenures to OLD_LEAF.
        assert(atomic_load_explicit(&lr->state, memory_order_acquire) ==
               HELIX_REGION_OLD);
        assert(HelixRegion_HasFlag(lr, HELIX_REGION_FLAG_LEAF));
        assert(!HelixRegion_HasFlag(lr, HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
        HelixCollector_CollectOld(heap, true);
    }

    // 3. Partial survival, pin pruning (2 -> 1), WeakRef dead-clear vs live-
    //    keep, StableRef preservation, 2nd-cycle reclaim & pooled OLD_LEAF
    //    tenuring — all checked live under `GC_HELIX_VERIFY=1`!
    if (HelixHeap_HasYoungPinProbeBitmap(heap)) {
        static _Atomic(uintptr_t) t145RootHolder = 0U;
        static _Atomic(uintptr_t) t145RootWeakLive = 0U;
        static _Atomic(uintptr_t) t145RootWeakDead = 0U;
        scalanative_GC_add_roots(&t145RootHolder, &t145RootHolder + 1);
        scalanative_GC_add_roots(&t145RootWeakLive, &t145RootWeakLive + 1);
        scalanative_GC_add_roots(&t145RootWeakDead, &t145RootWeakDead + 1);

        // Allocate holder + WeakRefs in OLD (via `AllocPinned` / aged Young)
        // so card scan + WeakRef queue exercises cross-gen edges into
        // `HELIX_CSET_YOUNG_PINNED`.
        TestNode *holder = allocNode(145001ULL);
        TestWeakRef *wLive = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        TestWeakRef *wDead = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixStoreRef((HelixAtomicRef_t *)&wLive->referent, NULL);
        helixStoreRef((HelixAtomicRef_t *)&wDead->referent, NULL);
        scalanative_GC_helix_pin(holder);
        scalanative_GC_helix_pin(wLive);
        scalanative_GC_helix_pin(wDead);
        atomic_store_explicit(&t145RootHolder, (uintptr_t)holder,
                              memory_order_release);
        atomic_store_explicit(&t145RootWeakLive, (uintptr_t)wLive,
                              memory_order_release);
        atomic_store_explicit(&t145RootWeakDead, (uintptr_t)wDead,
                              memory_order_release);
        t145ScrubStack();
        HelixCollector_CollectYoung(heap, true);
        holder = (TestNode *)atomic_load_explicit(&t145RootHolder,
                                                  memory_order_acquire);
        wLive = (TestWeakRef *)atomic_load_explicit(&t145RootWeakLive,
                                                    memory_order_acquire);
        wDead = (TestWeakRef *)atomic_load_explicit(&t145RootWeakDead,
                                                    memory_order_acquire);
        assert(
            atomic_load_explicit(
                &heap->regions[HelixHeap_RegionIndex(heap, (uintptr_t)holder)]
                     .state,
                memory_order_acquire) == HELIX_REGION_OLD);

        uint32_t sharedR = UINT32_MAX;
        uint32_t stableR = UINT32_MAX;
        void *stableHandle = NULL;
        t145SetupProbeLiveDeadAndStable(holder, wLive, wDead, &sharedR,
                                        &stableR, &stableHandle);
        t145ScrubStack();

        // Young GC #1: probes BOTH `sharedR` and `stableR`.
        HelixCollector_CollectYoung(heap, true);
        assert(atomic_load_explicit(&heap->regions[sharedR].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);
        // `deadBuf`'s pin bit must have been pruned (`2 -> 1`).
        assert(atomic_load_explicit(&heap->regions[sharedR].permanentPinCount,
                                    memory_order_acquire) == 1U);
        // `stableR` must stay alive in `YOUNG_SURVIVOR` as well.
        assert(atomic_load_explicit(&heap->regions[stableR].state,
                                    memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);

        // Verify WeakRef dead-clear vs live-keep, StableRef bytes, then drop
        // all references inside a NOINLINE helper so no stale stack/register
        // pointer remains in this frame before Young GC #2.
        t145VerifyLiveAndDrop(holder, wLive, wDead, stableHandle);
        stableHandle = NULL;
        t145ScrubStack();
        uint32_t permOldPre2 = atomic_load_explicit(
            &heap->permPinOldNewSinceMajorGc, memory_order_acquire);
        HelixCollector_CollectYoung(heap, true);
        HelixRegionState sharedPost2 = (HelixRegionState)atomic_load_explicit(
            &heap->regions[sharedR].state, memory_order_acquire);
        HelixRegionState stablePost2 = (HelixRegionState)atomic_load_explicit(
            &heap->regions[stableR].state, memory_order_acquire);
        assert(sharedPost2 != HELIX_REGION_OLD &&
               sharedPost2 != HELIX_REGION_YOUNG &&
               sharedPost2 != HELIX_REGION_YOUNG_SURVIVOR);
        assert(stablePost2 != HELIX_REGION_OLD &&
               stablePost2 != HELIX_REGION_YOUNG &&
               stablePost2 != HELIX_REGION_YOUNG_SURVIVOR);
        assert(atomic_load_explicit(&heap->permPinOldNewSinceMajorGc,
                                    memory_order_acquire) == permOldPre2);

        // Transient in-flight stack/scoped pin on an age-0 permanently-pinned
        // `YOUNG_LEAF` region must NOT immediately tenure it to OLD on YC #1:
        // it must age `0 -> 1` in `YOUNG_SURVIVOR` (0 card scans), then get
        // probed & reclaimed straight to FREE on YC #2 once the call returns.
        {
            uint32_t inFlightR = UINT32_MAX;
            uint32_t permOldInFlightPre = atomic_load_explicit(
                &heap->permPinOldNewSinceMajorGc, memory_order_acquire);
            t145RunInFlightYoungLeafCycle(&inFlightR);
            t145ScrubStack();
            // YC #2 after the in-flight call returned: must probe and reclaim!
            HelixCollector_CollectYoung(heap, true);
            HelixRegionState postInFlight =
                (HelixRegionState)atomic_load_explicit(
                    &heap->regions[inFlightR].state, memory_order_acquire);
            assert(postInFlight != HELIX_REGION_OLD &&
                   postInFlight != HELIX_REGION_YOUNG &&
                   postInFlight != HELIX_REGION_YOUNG_SURVIVOR);
            assert(atomic_load_explicit(&heap->permPinOldNewSinceMajorGc,
                                        memory_order_acquire) ==
                   permOldInFlightPre);
        }

        // Genuinely long-lived pooled buffer (survives
        // `HELIX_MAX_PROMOTION_AGE` Young GCs) must stay probed in
        // `YOUNG_SURVIVOR` past default age 2 (avoiding premature `OLD_LEAF`
        // tenuring), then tenure cleanly to `OLD_LEAF` (zero scannable cards)
        // and be reclaimed in O(1) at Old Final-Mark once dropped.
        uint32_t pooledR = UINT32_MAX;
        t145AllocPooledLeafBuffer(holder, &pooledR);
        t145ScrubStack();
        HelixRegion *pr = &heap->regions[pooledR];
        // Verify extended `YOUNG_LEAF` horizon: after 3 Young GCs, still in
        // `YOUNG_SURVIVOR` (NOT prematurely tenured at default tenuring=2).
        for (int yc = 0; yc < 3; yc++) {
            HelixCollector_CollectYoung(heap, true);
        }
        assert(atomic_load_explicit(&pr->state, memory_order_acquire) ==
               HELIX_REGION_YOUNG_SURVIVOR);
        for (uint32_t yc = 0U;
             yc < (uint32_t)HELIX_MAX_PROMOTION_AGE + 2U &&
             atomic_load_explicit(&pr->state, memory_order_acquire) !=
                 HELIX_REGION_OLD;
             yc++) {
            HelixCollector_CollectYoung(heap, true);
        }
        assert(atomic_load_explicit(&pr->state, memory_order_acquire) ==
               HELIX_REGION_OLD);
        assert(HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_LEAF));
        assert(!HelixRegion_HasFlag(pr, HELIX_REGION_FLAG_YOUNG_FULL_SCAN));
        assert((atomic_load_explicit(&heap->scannableRegionBitmap[pooledR >> 6],
                                     memory_order_acquire) &
                (1ULL << (pooledR & 63U))) == 0ULL);
        assert(atomic_load_explicit(&heap->permPinOldNewSinceMajorGc,
                                    memory_order_acquire) >= 1U);
        helixStoreRef((HelixAtomicRef_t *)&holder->next, NULL);
        atomic_store_explicit(&t145RootHolder, 0U, memory_order_release);
        atomic_store_explicit(&t145RootWeakLive, 0U, memory_order_release);
        atomic_store_explicit(&t145RootWeakDead, 0U, memory_order_release);
        scalanative_GC_remove_roots(&t145RootHolder, &t145RootHolder + 1);
        scalanative_GC_remove_roots(&t145RootWeakLive, &t145RootWeakLive + 1);
        scalanative_GC_remove_roots(&t145RootWeakDead, &t145RootWeakDead + 1);
        holder = NULL;
        wLive = NULL;
        wDead = NULL;
        t145ScrubStack();
        HelixCollector_CollectOld(heap, true);
        assert(atomic_load_explicit(&pr->state, memory_order_acquire) !=
               HELIX_REGION_OLD);
        assert(atomic_load_explicit(&pr->permanentPinCount,
                                    memory_order_acquire) == 0U);
    }
    HelixVerify_SetEnabled(heap, savedVerify);

    // 4. Unchecked post-TAMS allocate-black pin detection.
    ArrayHeader *postTamsArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 1024U, 1U);
    assert(postTamsArr != NULL);
    scalanative_GC_helix_pin_raw_ptr((void *)(postTamsArr + 1));
    uint32_t ptRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)postTamsArr);
    HelixRegion *ptR = &heap->regions[ptRIdx];
    uintptr_t ptBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, ptRIdx);
    uintptr_t savedTams =
        atomic_load_explicit(&ptR->tams, memory_order_acquire);
    // Simulate allocate-black (`tams == base < obj < top`): recompute MUST
    // keep the pin and report `hasPostTamsPin == true`.
    atomic_store_explicit(&ptR->tams, ptBase, memory_order_release);
    bool hasPostTams = helix_recomputeRegionPermanentPinsSTWEx(heap, ptR);
    assert(hasPostTams);
    assert(atomic_load_explicit(&ptR->permanentPinCount,
                                memory_order_acquire) >= 1U);
    // Once `tams == top` and `liveBitmap == 0`, recompute clears the pin and
    // reports `hasPostTamsPin == false`.
    uintptr_t ptTop = atomic_load_explicit(&ptR->top, memory_order_acquire);
    size_t ptG = HelixHeap_GranuleIndex(heap, (uintptr_t)postTamsArr);
    HelixBitmap_ClearBitAtomic(&heap->liveBitmap, ptG);
    atomic_store_explicit(&ptR->tams, ptTop, memory_order_release);
    bool hasPostTamsAfter = helix_recomputeRegionPermanentPinsSTWEx(heap, ptR);
    assert(!hasPostTamsAfter);
    assert(atomic_load_explicit(&ptR->permanentPinCount,
                                memory_order_acquire) == 0U);
    atomic_store_explicit(&ptR->tams, savedTams, memory_order_release);
    postTamsArr = NULL;

    // 5. `nocache` slow-path auditing on >= 512 B primitive arrays still
    //    segregates into `HELIX_REGION_FLAG_LEAF` and counts slow allocs.
    bool savedNocache = HelixVerify_IsNocache(heap);
    HelixVerify_SetNocache(heap, true);
    uint64_t slowBefore = HelixVerify_GetNocacheSlowAllocs(heap);
    ArrayHeader *ncArr =
        (ArrayHeader *)scalanative_GC_helix_alloc_array_1(byteArrayRtti, 1024U);
    assert(ncArr != NULL);
    uint64_t slowAfter = HelixVerify_GetNocacheSlowAllocs(heap);
    assert(slowAfter > slowBefore);
    uint32_t ncRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)ncArr);
    assert(HelixRegion_HasFlag(&heap->regions[ncRIdx], HELIX_REGION_FLAG_LEAF));
    HelixVerify_SetNocache(heap, savedNocache);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 6. 4-thread concurrent `Array[Byte](2619)` + `pin_raw_ptr` + LVB stress
    //    with active Young GCs under `GC_HELIX_VERIFY=1`: `permPinOld` must
    //    stay bounded (<= 2) instead of accumulating unboundedly across
    //    hundreds of pinned buffers!
    if (HelixHeap_HasYoungPinProbeBitmap(heap)) {
        HelixCollector_CollectFullSTW(heap, true, false);
        HelixVerify_SetEnabled(heap, true);
        static _Atomic(uintptr_t) t145MtRoot = 0U;
        scalanative_GC_add_roots(&t145MtRoot, &t145MtRoot + 1);
        TestNode *mtHolder = allocNode(145999ULL);
        scalanative_GC_helix_pin(mtHolder);
        atomic_store_explicit(&t145MtRoot, (uintptr_t)mtHolder,
                              memory_order_release);
        t145ScrubStack();
        HelixCollector_CollectYoung(heap, true);
        mtHolder =
            (TestNode *)atomic_load_explicit(&t145MtRoot, memory_order_acquire);

        _Atomic(int) stopFlag;
        _Atomic(uint64_t) opsDone;
        atomic_init(&stopFlag, 0);
        atomic_init(&opsDone, 0ULL);
        pthread_t threads[4];
        T145MtWorkerArg args[4];
        for (uint32_t t = 0U; t < 4U; t++) {
            args[t].stopFlag = &stopFlag;
            args[t].opsDone = &opsDone;
            args[t].sharedOldHolder = mtHolder;
            args[t].tid = t;
            int rc = scalanative_GC_pthread_create(&threads[t], NULL,
                                                   t145MtWorkerFn, &args[t]);
            assert(rc == 0);
        }
        for (int gc = 0; gc < 8; gc++) {
            HelixCollector_CollectYoung(heap, true);
        }
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        for (uint32_t t = 0U; t < 4U; t++) {
            pthread_join(threads[t], NULL);
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&opsDone, memory_order_acquire) == 1600ULL);
        helixStoreRef((HelixAtomicRef_t *)&mtHolder->next, NULL);
        t145ScrubStack();
        HelixCollector_CollectYoung(heap, true);
        HelixCollector_CollectYoung(heap, true);

        uint32_t commNow = HelixHeap_CommittedRegions(heap);
        uint32_t permPinOldLeaf = 0U;
        for (uint32_t ri = 0U; ri < commNow; ri++) {
            HelixRegion *rr = &heap->regions[ri];
            if (atomic_load_explicit(&rr->state, memory_order_acquire) ==
                    HELIX_REGION_OLD &&
                HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_LEAF) &&
                atomic_load_explicit(&rr->permanentPinCount,
                                     memory_order_acquire) > 0U) {
                permPinOldLeaf++;
            }
        }
        assert(permPinOldLeaf <= 2U);
        atomic_store_explicit(&t145MtRoot, 0U, memory_order_release);
        scalanative_GC_remove_roots(&t145MtRoot, &t145MtRoot + 1);
        mtHolder = NULL;
        HelixVerify_SetEnabled(heap, savedVerify);
    }
#endif

    t145ScrubStack();
    HelixCollector_CollectFullSTW(heap, true, false);
    HelixSynchronizer_AcquireBlocking(true);
    HelixVerify_CheckSTW(heap, HELIX_VERIFY_FULL_STW, HELIX_CSET_NONE, 0U);
    HelixSynchronizer_Release(true);
    printf("  [Test 145] PASS (YOUNG_LEAF segregation, HELIX_CSET_YOUNG_PINNED "
           "in-Young reclaim + pin pruning 2->1 + WeakRef + StableRef + pooled "
           "OLD_LEAF + 4T MT stress permPinOldLeaf<=2 + post-TAMS & nocache "
           "OK)\n");
}

// ============================================================================
// [Test 146] Direct buffer pool SOTA support:
//            1. O(1) zero-atomic `pin_raw_ptr` on immovable HUMONGOUS slabs
//               (chunk-slab multi-region byte arrays) & Managed-thread
//               already-pinned pooled buffers;
//            2. Lock-free saturating `scalanative_GC_add_memory_pressure` /
//               `scalanative_GC_get_external_memory_bytes` + anti-thrashing
//               delta-watermark policy (steady-state live direct buffer pool =
//               0 extra Old GCs, unpooled leaks proactively trigger Old GC,
//               Cleaner release ratchets baseline down & resets backoff);
//            3. Time-bounded STW stats flush
//            (`HelixSynchronizer_HasPendingStats`
//               / `FlushStatsIfStale`).
// ============================================================================
static NOINLINE void t146ScrubStack(void) {
    volatile uintptr_t pad[64];
    for (size_t i = 0U; i < 64U; i++) {
        pad[i] = 0U;
    }
    (void)pad[0];
}

static NOINLINE uint32_t t146TestHumongousPinFastPath(HelixHeap *heap) {
    // Allocate a > 2*regionSize Humongous LEAF byte array so it spans >= 3
    // regions (HUMONGOUS_START + HUMONGOUS_CONT) even when 4x Medium
    // Super-Regions cover `(regionSize/2, 2*regionSize]`.
    size_t humLen = heap->regionSize * 2U + 4096U;
    ArrayHeader *slab =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1U);
    assert(slab != NULL);
    uint32_t startIdx = HelixHeap_RegionIndex(heap, (uintptr_t)slab);
    HelixRegion *startR = &heap->regions[startIdx];
    assert(atomic_load_explicit(&startR->state, memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_START);
    assert(HelixRegion_HasFlag(startR, HELIX_REGION_FLAG_LEAF));
    assert(startR->humongousSpan >= 2U);

    // Pin base and an interior byte inside HUMONGOUS_CONT: must return exact
    // addresses in O(1) without setting pinBitmap or permanentPinCount.
    void *basePtr = (void *)(slab + 1);
    void *contPtr = (void *)((uint8_t *)slab + heap->regionSize + 128U);
    uint32_t contIdx = HelixHeap_RegionIndex(heap, (uintptr_t)contPtr);
    assert(contIdx == startIdx + 1U);
    assert(atomic_load_explicit(&heap->regions[contIdx].state,
                                memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_CONT);
    assert(
        HelixRegion_HasFlag(&heap->regions[contIdx], HELIX_REGION_FLAG_LEAF));

    assert(scalanative_GC_helix_pin_raw_ptr(basePtr) == basePtr);
    assert(scalanative_GC_helix_pin_raw_ptr(contPtr) == contPtr);
    size_t baseGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)slab);
    assert(!HelixBitmap_Test(&heap->pinBitmap, baseGranule));
    assert(atomic_load_explicit(&startR->permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&startR->transientPinCount,
                                memory_order_acquire) == 0U);

    // Must remain at exact same address across Young GC while live on stack.
    HelixCollector_CollectYoung(heap, true);
    assert(scalanative_GC_helix_pin_raw_ptr(contPtr) == contPtr);
    assert(atomic_load_explicit(&startR->state, memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_START);
    return startIdx;
}

void test_direct_buffer_pool_external_pressure_and_fast_pin(void) {
    printf("[Test 146] Direct buffer pool SOTA: O(1) Humongous/pinned "
           "pin_raw_ptr, saturating external memory pressure & STW stats "
           "flush...\n");
    HelixHeap *heap = &helixHeap;

    // 1. Pure HelixPolicy saturating arithmetic & trigger invariants.
    assert(HelixPolicy_UpdateExternalMemoryBytes(0ULL, 0LL) == 0ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes(100ULL, 50LL) == 150ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes(100ULL, -40LL) == 60ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes(100ULL, -150LL) == 0ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes(UINT64_MAX - 10ULL, 100LL) ==
           UINT64_MAX);
    // UB-free INT64_MIN (-2^63):
    assert(HelixPolicy_UpdateExternalMemoryBytes(0ULL, INT64_MIN) == 0ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes((uint64_t)1ULL << 63,
                                                 INT64_MIN) == 0ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes(((uint64_t)1ULL << 63) + 42ULL,
                                                 INT64_MIN) == 42ULL);
    assert(HelixPolicy_UpdateExternalMemoryBytes(0ULL, INT64_MAX) ==
           (uint64_t)INT64_MAX);

    const uint64_t k4M = HELIX_EXTERNAL_MEM_MIN_TRIGGER_BYTES;
    const uint64_t k16M = (uint64_t)16ULL << 20;
    const uint64_t k64M = (uint64_t)64ULL << 20;
    const uint64_t k256M = (uint64_t)256ULL << 20;
    // Small heap floors at 4 MiB; 64 MiB committed -> 16 MiB base; backoff
    // scales 1x..16x and caps at shift == 4.
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(k4M, k16M, 0U) == k4M);
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(k64M, k256M, 0U) ==
           k16M);
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(k64M, k256M, 1U) ==
           (k16M << 1));
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(k64M, k256M, 2U) ==
           (k16M << 2));
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(k64M, k256M, 4U) ==
           (k16M << 4));
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(k64M, k256M, 99U) ==
           (k16M << 4));
    // Overflow-safe saturating shift on huge values:
    assert(HelixPolicy_ComputeExternalMemoryTriggerBytes(UINT64_MAX, UINT64_MAX,
                                                         4U) == UINT64_MAX);

    // Live steady-state pool (`externalBytes <= baseline`) never triggers.
    assert(!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k256M, k256M, k64M, k256M, 256U, 1024U, 0U, 0U, false));
    assert(!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k64M, k256M, k64M, k256M, 256U, 1024U, 0U, 0U, false));
    // Active Old GC or suppressed `oldMinR >= committed` never triggers.
    assert(!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k256M, 0ULL, k64M, k256M, 256U, 1024U, 0U, 0U, true));
    assert(!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k256M, 0ULL, k64M, k256M, 256U, 1024U, 256U, 0U, false));
    // Unbounded leak crossing trigger fires immediately.
    assert(!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k16M - 1ULL, 0ULL, k64M, k256M, 256U, 1024U, 0U, 0U, false));
    assert(HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k16M, 0ULL, k64M, k256M, 256U, 1024U, 0U, 0U, false));
    assert(!HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k16M, 0ULL, k64M, k256M, 256U, 1024U, 0U, 1U, false));
    assert(HelixPolicy_ShouldTriggerExternalMemoryOldGC(
        k16M << 1, 0ULL, k64M, k256M, 256U, 1024U, 0U, 1U, false));

    // 2. HUMONGOUS immovable slab O(1) `pin_raw_ptr` fast path + clean reclaim.
    uint32_t humIdx = t146TestHumongousPinFastPath(heap);
    t146ScrubStack();
    HelixCollector_CollectOld(heap, true);
    assert(atomic_load_explicit(&heap->regions[humIdx].state,
                                memory_order_acquire) !=
           HELIX_REGION_HUMONGOUS_START);

    // 3. Managed-thread already-pinned pooled buffer O(1) read-only fast path.
    ArrayHeader *poolBuf =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(poolBuf != NULL);
    void *poolData = (void *)(poolBuf + 1);
    void *p1 = scalanative_GC_helix_pin_raw_ptr(poolData);
    assert(p1 == poolData);
    uint32_t pIdx = HelixHeap_RegionIndex(heap, (uintptr_t)poolBuf);
    HelixRegion *pR = &heap->regions[pIdx];
    uint32_t pinCountAfterFirst =
        atomic_load_explicit(&pR->permanentPinCount, memory_order_acquire);
    assert(pinCountAfterFirst >= 1U);
    for (int i = 0; i < 1000; i++) {
        void *pi = scalanative_GC_helix_pin_raw_ptr(poolData);
        assert(pi == poolData);
        scalanative_GC_helix_pin((void *)poolBuf);
    }
    assert(atomic_load_explicit(&pR->permanentPinCount, memory_order_acquire) ==
           pinCountAfterFirst);
    assert(atomic_load_explicit(&pR->transientPinCount, memory_order_acquire) ==
           0U);
    poolBuf = NULL;
    poolData = NULL;

    // 4. End-to-end live direct buffer pool zero-thrash + leak trigger +
    //    Cleaner release baseline ratchet-down.
    quiesceBgGcBegin();
    uint64_t savedExt =
        atomic_load_explicit(&heap->externalMemoryBytes, memory_order_acquire);
    uint64_t savedBase = atomic_load_explicit(
        &heap->externalMemoryBaselineBytes, memory_order_acquire);
    uint32_t savedZero = atomic_load_explicit(&heap->consecutiveZeroExtOldGcs,
                                              memory_order_acquire);
    atomic_store_explicit(&heap->externalMemoryBytes, 0ULL,
                          memory_order_release);
    atomic_store_explicit(&heap->externalMemoryBaselineBytes, 0ULL,
                          memory_order_release);
    atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, 0U,
                          memory_order_release);
    assert(scalanative_GC_get_external_memory_bytes() == 0ULL);

    // 4a. Allocate a steady-state live 64 MiB direct buffer pool while bg GC is
    //     quiesced, run one Old GC, and verify baseline anchors at 64 MiB and
    //     backoff advances 0 -> 1.
    scalanative_GC_add_memory_pressure((int64_t)k64M);
    assert(scalanative_GC_get_external_memory_bytes() == k64M);
    HelixCollector_CollectOld(heap, true);
    assert(atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                memory_order_acquire) == k64M);
    assert(atomic_load_explicit(&heap->consecutiveZeroExtOldGcs,
                                memory_order_acquire) == 1U);

    // An unrelated managed Old GC while pool stays at 64 MiB must NOT
    // spuriously inflate `consecutiveZeroExtOldGcs` past 1.
    HelixCollector_CollectOld(heap, true);
    assert(atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                memory_order_acquire) == k64M);
    assert(atomic_load_explicit(&heap->consecutiveZeroExtOldGcs,
                                memory_order_acquire) == 1U);

    // Releasing all 64 MiB (Cleaner / pool close) must immediately drop
    // `externalMemoryBytes` to 0, ratchet `baseline` to 0, and reset backoff.
    scalanative_GC_add_memory_pressure(-(int64_t)k64M);
    assert(scalanative_GC_get_external_memory_bytes() == 0ULL);
    assert(atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                memory_order_acquire) == 0ULL);
    assert(atomic_load_explicit(&heap->consecutiveZeroExtOldGcs,
                                memory_order_acquire) == 0U);
    quiesceBgGcEnd();

    // 4b. Unpooled leaking direct buffers exceeding triggerBytes proactively
    //     schedule concurrent (or ST sync) Old GC and advance `oldGcCount`.
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint64_t commBytes = (uint64_t)committed * (uint64_t)heap->regionSize;
    uint64_t trigBytes = HelixPolicy_ComputeExternalMemoryTriggerBytes(
        commBytes, (uint64_t)heap->maxHeapSize, 0U);
    uint64_t oldBefore =
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
    // Ensure `oldTriggerMinRegions` is not artificially suppressing Old GC.
    atomic_store_explicit(&heap->oldTriggerMinRegions, 0U,
                          memory_order_release);
    scalanative_GC_add_memory_pressure((int64_t)trigBytes);
    uint64_t waitStart = Time_current_nanos();
    while (atomic_load_explicit(&heap->oldGcCount, memory_order_acquire) ==
               oldBefore &&
           (Time_current_nanos() - waitStart) < 2000000000ULL) {
        scalanative_GC_yield();
        Helix_MicroYield();
    }
    assert(atomic_load_explicit(&heap->oldGcCount, memory_order_acquire) >
           oldBefore);
    // Simulate Cleaner releasing the leaked off-heap bytes back to 0.
    scalanative_GC_add_memory_pressure(-(int64_t)trigBytes);
    assert(scalanative_GC_get_external_memory_bytes() == 0ULL);
    assert(atomic_load_explicit(&heap->externalMemoryBaselineBytes,
                                memory_order_acquire) == 0ULL);
    assert(atomic_load_explicit(&heap->consecutiveZeroExtOldGcs,
                                memory_order_acquire) == 0U);

    // 5. Verify time-bounded STW stats flush API (`FlushStatsIfStale`) never
    //    blocks and drains any pending stats when stale.
    HelixSynchronizer_FlushStatsIfStale(Time_current_nanos() + 1000000000ULL);
    assert(!HelixSynchronizer_HasPendingStats());

    // 6. Verify sub-25 ms back-to-back Young -> Old GC completion does NOT
    //    divide Old GC CPU by a ~1.5 ms gap to create a fake >50 permille
    //    intensity spike, and accumulates the full CPU cleanly into the next
    //    >= 25 ms observation window. Keeps other collections out while the
    //    controller is under test. The background Old GC of step 4b may still
    //    be on its way to its own `HelixMemoryControl_OnGcCycleEnd`.
    quiesceBgGcBegin();
    {
        HelixMemoryController *mc = &heap->memCtrl;
        uint64_t sWall =
            atomic_load_explicit(&mc->lastControlWallNs, memory_order_relaxed);
        uint64_t sCpu =
            atomic_load_explicit(&mc->gcCpuTimeNs, memory_order_relaxed);
        uint64_t sPrevCpu =
            atomic_load_explicit(&mc->lastControlGcCpuNs, memory_order_relaxed);
        uint32_t sEwma = atomic_load_explicit(&mc->gcCpuIntensityPermille,
                                              memory_order_relaxed);
        uint32_t sSoft =
            atomic_load_explicit(&mc->softMaxRegions, memory_order_relaxed);
        uint64_t sStall =
            atomic_load_explicit(&mc->lastControlStallNs, memory_order_relaxed);
        uint64_t curStall = atomic_load_explicit(&heap->allocStallTotalNs,
                                                 memory_order_relaxed);
        // Later than the end of any real cycle, whose late report the
        // controller then drops. One that is under way comes to its end first.
        uint64_t t0 = Time_current_nanos() + 1000000000000ULL;
        atomic_store_explicit(&mc->lastControlWallNs, t0, memory_order_seq_cst);
        while (atomic_load_explicit(&mc->controlMetricsBusy,
                                    memory_order_seq_cst)) {
            thread_yield();
        }
        atomic_store_explicit(&mc->lastControlWallNs, t0, memory_order_relaxed);
        atomic_store_explicit(&mc->lastControlGcCpuNs, 10000000ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&mc->gcCpuTimeNs, 12000000ULL,
                              memory_order_release);
        atomic_store_explicit(&mc->lastControlStallNs, curStall,
                              memory_order_relaxed);
        atomic_store_explicit(&mc->gcCpuIntensityPermille, 10U,
                              memory_order_release);
        // Back-to-back Old GC 1.5 ms later with 2 ms GC CPU: MUST NOT spike!
        HelixMemoryControl_OnGcCycleEnd(heap, true, t0 + 200000ULL,
                                        t0 + 1500000ULL, 10U);
        assert(atomic_load_explicit(&mc->gcCpuIntensityPermille,
                                    memory_order_acquire) == 10U);
        assert(atomic_load_explicit(&mc->lastControlWallNs,
                                    memory_order_relaxed) == t0);
        // Next Young GC 100 ms later with +0.5 ms CPU (total 2.5 ms / 100 ms):
        // advances window and folds ALL 2.5 ms CPU without spiking > 50 pm.
        atomic_store_explicit(&mc->gcCpuTimeNs, 12500000ULL,
                              memory_order_release);
        // A report that a background collection makes at the same time shuts
        // this one out, so repeat it until it counts.
        for (uint32_t i = 0U;
             i < 100000U && atomic_load(&mc->lastControlWallNs) == t0; i++) {
            HelixMemoryControl_OnGcCycleEnd(heap, false, t0 + 99500000ULL,
                                            t0 + 100000000ULL, 8U);
        }
        assert(atomic_load_explicit(&mc->lastControlWallNs,
                                    memory_order_relaxed) == t0 + 100000000ULL);
        assert(atomic_load_explicit(&mc->gcCpuIntensityPermille,
                                    memory_order_acquire) < 50U);
        atomic_store_explicit(&mc->lastControlWallNs, sWall,
                              memory_order_relaxed);
        atomic_store_explicit(&mc->gcCpuTimeNs, sCpu, memory_order_release);
        atomic_store_explicit(&mc->lastControlGcCpuNs, sPrevCpu,
                              memory_order_relaxed);
        atomic_store_explicit(&mc->gcCpuIntensityPermille, sEwma,
                              memory_order_release);
        atomic_store_explicit(&mc->softMaxRegions, sSoft, memory_order_release);
        atomic_store_explicit(&mc->lastControlStallNs, sStall,
                              memory_order_relaxed);
    }
    quiesceBgGcEnd();

    // Restore prior external state and verify full heap invariants.
    atomic_store_explicit(&heap->externalMemoryBytes, savedExt,
                          memory_order_release);
    atomic_store_explicit(&heap->externalMemoryBaselineBytes, savedBase,
                          memory_order_release);
    atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, savedZero,
                          memory_order_release);
    t146ScrubStack();
    HelixCollector_CollectFullSTW(heap, true, false);
    HelixSynchronizer_AcquireBlocking(true);
    HelixVerify_CheckSTW(heap, HELIX_VERIFY_FULL_STW, HELIX_CSET_NONE, 0U);
    HelixSynchronizer_Release(true);
    printf("  [Test 146] PASS (O(1) Humongous/pinned pin_raw_ptr, direct "
           "buffer pool external pressure & STW stats flush OK)\n");
}

// =============================================================================
// [Test 147] Shared 3-Tier DirectPageStore (Cache-Line-Isolated Magazines,
//            SIMD/NT Zeroing, Cross-Thread Remote/Abandoned Reclamation,
//            Medium SWAR & OS Purge, Huge mmap, MaxDirectMemorySize)
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test147Handoff {
    void **ptrs;
    size_t *sizes;
    size_t *aligns;
    size_t count;
} Test147Handoff;

static void *test147ProducerThread(void *arg) {
    Test147Handoff *h = (Test147Handoff *)arg;
    for (size_t i = 0U; i < h->count; i++) {
        size_t sz = h->sizes[i];
        size_t al = h->aligns[i];
        void *p = scalanative_direct_memory_alloc_aligned(sz, al);
        assert(p != NULL);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
        if (al > 0U) {
            assert(((uintptr_t)p & (al - 1U)) == 0U);
        }
#endif
        uint8_t *b = (uint8_t *)p;
        assert(b[0] == 0U && b[sz - 1U] == 0U);
        memset(b, (int)(0x5AU ^ (i & 0xFFU)), sz);
        h->ptrs[i] = p;
    }
    // Exiting thread triggers TLS destructor -> detaches all active slices via
    // lock-free `abandonedLive` protocol while main thread still holds slots!
    return NULL;
}
#endif

void test_direct_page_store_3tier_simd_and_purge(void) {
    printf("[Test 147] Shared 3-tier DirectPageStore, SIMD zeroing, "
           "cross-thread abandon, OS purge & MaxDirectMemorySize...\n");

    // 1. Page size & HelixPolicy direct-memory pure policy checks.
    size_t pageSize = scalanative_direct_memory_page_size();
    assert(pageSize >= 4096U && (pageSize & (pageSize - 1U)) == 0U);

    assert(HelixPolicy_CanReserveDirectMemory(0ULL, 4096ULL, 4096ULL));
    assert(!HelixPolicy_CanReserveDirectMemory(1ULL, 4096ULL, 4096ULL));
    assert(!HelixPolicy_CanReserveDirectMemory(UINT64_MAX - 100ULL, 200ULL,
                                               UINT64_MAX));
    assert(!HelixPolicy_CanReserveDirectMemory(0ULL, 1ULL, 0ULL));
    assert(HelixPolicy_CanReserveDirectMemory(100ULL, 0ULL, 100ULL));

    assert(HelixPolicy_SelectDirectBufferAlignment(128U, pageSize, 0U) == 0U);
    assert(HelixPolicy_SelectDirectBufferAlignment(pageSize, pageSize, 0U) ==
           pageSize);
    assert(HelixPolicy_SelectDirectBufferAlignment(128U, pageSize, 65536U) ==
           65536U);
    assert(HelixPolicy_SelectDirectBufferAlignment(128U, pageSize, 1000U) ==
           0U); // non-power-of-2 ignored

    // 2. Tier 1 small buffers across all 2-per-octave size classes & alignment
    //    promotion (`1.5x` class promoted to exact power-of-two alignment).
    const size_t smallSizes[] = {1U,     7U,     64U,    128U,   192U,  256U,
                                 384U,   512U,   640U,   768U,   1024U, 1536U,
                                 2048U,  3072U,  4096U,  6000U,  6144U, 8192U,
                                 12000U, 12288U, 16384U, 24576U, 32768U};
    const size_t smallAligns[] = {0U,    0U,    64U,   128U,  0U,    256U,
                                  0U,    512U,  0U,    0U,    1024U, 0U,
                                  2048U, 0U,    4096U, 4096U, 0U,    4096U,
                                  4096U, 4096U, 4096U, 4096U, 4096U};
    const size_t nSmall = sizeof(smallSizes) / sizeof(smallSizes[0]);
    void *smallPtrs[32];
    for (size_t i = 0U; i < nSmall; i++) {
        size_t sz = smallSizes[i];
        size_t al = smallAligns[i];
        void *p = scalanative_direct_memory_alloc_aligned(sz, al);
        assert(p != NULL);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
        if (al > 0U) {
            assert(((uintptr_t)p & (al - 1U)) == 0U);
        }
#endif
        uint8_t *b = (uint8_t *)p;
        for (size_t k = 0U; k < sz; k++) {
            assert(b[k] == 0U);
        }
        memset(b, 0xA5, sz);
        smallPtrs[i] = p;
    }
    for (size_t i = 0U; i < nSmall; i++) {
        scalanative_direct_memory_free_aligned(smallPtrs[i], smallSizes[i],
                                               smallAligns[i]);
    }
    // Re-allocate same sizes & verify SIMD reuse zeroing cleared all 0xA5!
    for (size_t i = 0U; i < nSmall; i++) {
        size_t sz = smallSizes[i];
        size_t al = smallAligns[i];
        void *p = scalanative_direct_memory_alloc_aligned(sz, al);
        assert(p != NULL);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
        if (al > 0U) {
            assert(((uintptr_t)p & (al - 1U)) == 0U);
        }
#endif
        uint8_t *b = (uint8_t *)p;
        for (size_t k = 0U; k < sz; k++) {
            assert(b[k] == 0U);
        }
        scalanative_direct_memory_free_aligned(p, sz, al);
    }

    // 3. Fill & detach multiple small slices (forcing `directDetachSmallSlice`
    //    on 100%-full slices) and verify exact-once reclamation on free.
    enum { K_FULL_BATCH = 260 };
    void *batch[K_FULL_BATCH];
    for (int i = 0; i < K_FULL_BATCH; i++) {
        batch[i] = scalanative_direct_memory_alloc_aligned(1024U, 0U);
        assert(batch[i] != NULL);
        memset(batch[i], 0x3C, 1024U);
    }
    for (int i = 0; i < K_FULL_BATCH; i++) {
        scalanative_direct_memory_free_aligned(batch[i], 1024U, 0U);
    }

    // 4. Cross-thread producer -> thread-exit abandon -> consumer free.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        enum { K_XTHREAD = 160 };
        void *xPtrs[K_XTHREAD];
        size_t xSizes[K_XTHREAD];
        size_t xAligns[K_XTHREAD];
        for (size_t i = 0U; i < K_XTHREAD; i++) {
            xSizes[i] =
                (i % 3U == 0U) ? 256U : ((i % 3U == 1U) ? 1536U : 4096U);
            xAligns[i] = (xSizes[i] >= 4096U) ? 4096U : 0U;
            xPtrs[i] = NULL;
        }
        Test147Handoff ho = {xPtrs, xSizes, xAligns, K_XTHREAD};
        pthread_t tid;
        assert(pthread_create(&tid, NULL, test147ProducerThread, &ho) == 0);
        assert(pthread_join(tid, NULL) == 0);
        for (size_t i = 0U; i < K_XTHREAD; i++) {
            assert(xPtrs[i] != NULL);
            uint8_t *b = (uint8_t *)xPtrs[i];
            uint8_t expect = (uint8_t)(0x5AU ^ (i & 0xFFU));
            assert(b[0] == expect && b[xSizes[i] - 1U] == expect);
            scalanative_direct_memory_free_aligned(xPtrs[i], xSizes[i],
                                                   xAligns[i]);
        }
    }
#endif

    // 5. Tier 2 medium multi-slice SWAR (including > 256 KiB non-temporal
    //    SIMD zeroing path), forced OS purge, and post-purge zero safety.
    const size_t medSizes[] = {65536U, 131072U, 393216U, 1048576U};
    const size_t nMed = sizeof(medSizes) / sizeof(medSizes[0]);
    void *medPtrs[4];
    for (size_t i = 0U; i < nMed; i++) {
        medPtrs[i] =
            scalanative_direct_memory_alloc_aligned(medSizes[i], 4096U);
        assert(medPtrs[i] != NULL);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
        assert(((uintptr_t)medPtrs[i] & 4095U) == 0U);
#endif
        uint8_t *b = (uint8_t *)medPtrs[i];
        assert(b[0] == 0U && b[medSizes[i] / 2U] == 0U &&
               b[medSizes[i] - 1U] == 0U);
        memset(b, 0xCC, medSizes[i]);
    }
    for (size_t i = 0U; i < nMed; i++) {
        scalanative_direct_memory_free_aligned(medPtrs[i], medSizes[i], 4096U);
    }
    // Re-allocate medium > 256 KiB BEFORE purge -> exercises non-temporal SIMD
    // zeroing of dirty reused slices!
    void *medReuse = scalanative_direct_memory_alloc_aligned(393216U, 4096U);
    assert(medReuse != NULL);
    {
        uint8_t *b = (uint8_t *)medReuse;
        for (size_t off = 0U; off < 393216U; off += 4096U) {
            assert(b[off] == 0U && b[off + 4095U] == 0U);
        }
        memset(b, 0xEE, 393216U);
    }
    scalanative_direct_memory_free_aligned(medReuse, 393216U, 4096U);

    // Forced OS purge reclaims idle slices (returns > 0 on production MMU
    // builds; 0 under ASan/NO_MMU system allocator).
    uint64_t purged = scalanative_direct_memory_purge_idle(true);
#if !defined(__SANITIZE_ADDRESS__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#if defined(__has_feature)
#if !__has_feature(address_sanitizer)
    assert(purged > 0ULL);
#endif
#else
    assert(purged > 0ULL);
#endif
#endif
    (void)purged;

    // Re-allocate post-purge and verify zero-initialization (even on macOS
    // where MADV_FREE_REUSABLE keeps dirtyMask set!).
    void *postPurge = scalanative_direct_memory_alloc_aligned(131072U, 4096U);
    assert(postPurge != NULL);
    {
        uint8_t *b = (uint8_t *)postPurge;
        assert(b[0] == 0U && b[65536U] == 0U && b[131071U] == 0U);
    }
    scalanative_direct_memory_free_aligned(postPurge, 131072U, 4096U);

    // 6. Tier 3 huge direct mmap (> 2 MiB) & custom alignment (> 64 KiB).
    size_t hugeSize = (size_t)3U << 20;
    void *huge = scalanative_direct_memory_alloc_aligned(hugeSize, pageSize);
    assert(huge != NULL);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
    assert(((uintptr_t)huge & (pageSize - 1U)) == 0U);
#endif
    assert(((uint8_t *)huge)[0] == 0U &&
           ((uint8_t *)huge)[hugeSize - 1U] == 0U);
    scalanative_direct_memory_free_aligned(huge, hugeSize, pageSize);

    void *highAlign = scalanative_direct_memory_alloc_aligned(8192U, 131072U);
    assert(highAlign != NULL);
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
    assert(((uintptr_t)highAlign & 131071U) == 0U);
#endif
    assert(((uint8_t *)highAlign)[0] == 0U &&
           ((uint8_t *)highAlign)[8191U] == 0U);
    scalanative_direct_memory_free_aligned(highAlign, 8192U, 131072U);

    // 7. Striped direct stats & `GC_MAX_DIRECT_MEMORY_SIZE` resolution.
    int64_t st0[3] = {0, 0, 0};
    int64_t st1[3] = {0, 0, 0};
    scalanative_direct_memory_stats(st0);
    scalanative_direct_memory_stats_add(2, 16384, 16384);
    scalanative_direct_memory_stats(st1);
    assert(st1[0] == st0[0] + 2);
    assert(st1[1] == st0[1] + 16384);
    scalanative_direct_memory_stats_add(-2, -16384, -16384);
    scalanative_direct_memory_stats(st1);
    assert(st1[0] == st0[0]);
    assert(st1[1] == st0[1]);

#ifndef _WIN32
    const char *prevEnv = getenv("GC_MAX_DIRECT_MEMORY_SIZE");
    char savedEnv[64];
    bool hadEnv = (prevEnv != NULL);
    if (hadEnv) {
        snprintf(savedEnv, sizeof(savedEnv), "%s", prevEnv);
    }
    setenv("GC_MAX_DIRECT_MEMORY_SIZE", "96M", 1);
    assert(scalanative_GC_get_max_direct_memory_size() == ((size_t)96U << 20));
    setenv("GC_MAX_DIRECT_MEMORY_SIZE", "unlimited", 1);
    assert(scalanative_GC_get_max_direct_memory_size() == SIZE_MAX);
    unsetenv("GC_MAX_DIRECT_MEMORY_SIZE");
    assert(scalanative_GC_get_max_direct_memory_size() ==
           scalanative_GC_get_max_heapsize());
    if (hadEnv) {
        setenv("GC_MAX_DIRECT_MEMORY_SIZE", savedEnv, 1);
    }
#endif

    (void)scalanative_direct_memory_purge_idle(true);
    printf("  [Test 147] PASS (3-tier DirectPageStore, 17-class SIMD/NT zero, "
           "cross-thread abandon, OS purge & MaxDirectMemorySize OK)\n");
}

typedef struct {
    ObjectHeader header;
    void *rawPtr;
} T148BoxedPtr;

static int32_t t148BoxedPtrOffsets[] = {
    LAST_FIELD_OFFSET,
    (int32_t)offsetof(T148BoxedPtr, rawPtr),
    LAST_FIELD_OFFSET,
};

#define T148_MASK ((uintptr_t)0x5A5AA5A55A5AA5A5ULL)
#define T148_BYTES 1024U

// Leaves a box with the address of a byte of a pinned array in `*root`, and
// nothing of either in the caller's frame.
static NOINLINE void t148Setup(Rtti *boxRtti, void **root,
                               volatile uintptr_t *maskedArray) {
    void *array = scalanative_GC_helix_alloc_array_1(byteArrayRtti, T148_BYTES);
    assert(array != NULL);
    uint8_t *bytes = (uint8_t *)((ArrayHeader *)array + 1);
    memset(bytes, 0x5C, T148_BYTES);
    assert(scalanative_GC_helix_pin_raw_ptr(array) == array);
    T148BoxedPtr *box = (T148BoxedPtr *)HelixHeap_AllocRawPtrBox(
        &helixHeap, boxRtti, sizeof(T148BoxedPtr));
    assert(box != NULL);
    box->rawPtr = bytes + 100;
    *root = box;
    *maskedArray = (uintptr_t)array ^ T148_MASK;
}

static NOINLINE void t148Check(void *const *root) {
    const uint8_t *bytes =
        (const uint8_t *)((const T148BoxedPtr *)*root)->rawPtr - 100;
    for (uint32_t i = 0U; i < T148_BYTES; i++)
        assert(bytes[i] == 0x5C);
}

// Test 148: a Young collection takes back a pinned leaf region once it finds no
// object in it alive. An address in a box is all that keeps this array.
NOINLINE void test_raw_ptr_box_keeps_pinned_leaf_region(void) {
    printf("[Test 148] Raw pointer in a box keeps a pinned leaf region...\n");
    HelixHeap *heap = &helixHeap;
    HelixCollector_CollectFullSTW(heap, true, false);
#ifdef USES_COMPACT_CLASS_REF
    Rtti *boxRtti = (Rtti *)(__scalanative_class_base + 0x1E00);
#else
    static Rtti boxRttiStorage;
    Rtti *boxRtti = &boxRttiStorage;
#endif
    memset(boxRtti, 0, sizeof(Rtti));
    boxRtti->rt.flags = RTTI_FLAG_HAS_CONSERVATIVE_FIELDS;
    boxRtti->size = (int32_t)sizeof(T148BoxedPtr);
    boxRtti->refFieldOffsets = t148BoxedPtrOffsets;

    const bool wasActive =
        atomic_exchange(&heap->youngLeafSegregationActive, true);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&heap->activeYoungPool);
    HelixActivePool_ResetSlots(&heap->activeYoungLeafPool);

    static void *t148Root = NULL;
    HelixHeap_AddCustomRoots(heap, &t148Root, &t148Root + 1);
    volatile uintptr_t maskedArray = 0U;
    t148Setup(boxRtti, &t148Root, &maskedArray);
    HelixRegion *region =
        &heap->regions[HelixHeap_RegionIndex(heap, maskedArray ^ T148_MASK)];
    assert(HelixRegion_HasFlag(region, HELIX_REGION_FLAG_LEAF));
    for (int cycle = 0; cycle < 3; cycle++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        t145ScrubStack();
        HelixCollector_CollectYoung(heap, true);
        assert(!HelixRegion_IsInactiveState(
            (HelixRegionState)atomic_load(&region->state)));
        t148Check(&t148Root);
    }
    t148Root = NULL;
    HelixHeap_RemoveCustomRoots(heap, &t148Root, &t148Root + 1);
    atomic_store(&heap->youngLeafSegregationActive, wasActive);
    t145ScrubStack();
    HelixCollector_CollectFullSTW(heap, true, false);
    printf("  [Test 148] PASS\n");
}

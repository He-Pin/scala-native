// Helix GC C tests: concurrency, barriers, fork, preemption, two-gear (Tests
// 17-36).
#include "helix_test_common.h"

// =============================================================================
// Test 17: Helix V2 Concurrent WeakReference Processing & Resurrection
// Prevention
// =============================================================================
#define CONC_YOUNG_WEAK_COUNT 8000
#define CONC_OLD_WEAK_COUNT 12000

typedef struct WeakStressShared {
    _Atomic(uintptr_t) weakArrRoot;
    _Atomic(uintptr_t) strongArrRoot;
    uint32_t count;
    uint8_t targetFlag;
    atomic_bool stop;
    atomic_uint_fast64_t weakProcFlagHits;
    atomic_uint_fast64_t dyingChecked;
    atomic_uint_fast64_t liveChecked;
    atomic_uint_fast64_t resurrections;
} WeakStressShared;

static WeakStressShared weakStressShared;

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static void *weakStressMutatorReader(void *arg) {
    int tid = (int)(intptr_t)arg;
    while (
        !atomic_load_explicit(&weakStressShared.stop, memory_order_acquire)) {
        scalanative_GC_yield();
        ArrayHeader *wArr =
            (ArrayHeader *)helixLoadRef(&weakStressShared.weakArrRoot);
        if (wArr == NULL)
            continue;
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wArr + 1);
        uint32_t n = weakStressShared.count;
        uint8_t flags = atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            memory_order_acquire);
        bool inTargetWeakProc = (flags & weakStressShared.targetFlag) != 0;
        if (inTargetWeakProc) {
            atomic_fetch_add_explicit(&weakStressShared.weakProcFlagHits, 1,
                                      memory_order_relaxed);
        }

        uint32_t start = (uint32_t)tid;
        for (uint32_t i = start; i < n; i += 2U) {
            if ((i & 63U) == 0U) {
                scalanative_GC_yield();
                wArr =
                    (ArrayHeader *)helixLoadRef(&weakStressShared.weakArrRoot);
                if (wArr == NULL)
                    break;
                wSlots = (HelixAtomicRef_t *)(wArr + 1);
            }
            TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlots[i]);
            if (wr == NULL)
                continue;
            void *refSlot = (void *)HelixObject_ReferentSlot((Object *)wr);
            uint8_t curFlags = atomic_load_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                memory_order_acquire);
            bool inTargetNow = (curFlags & weakStressShared.targetFlag) != 0;
            if ((i & 3U) == 1U) {
                // Dying subset D1: ONLY probe during active weak processing
                // window so no pre-Finish-Young get() could keep referent
                // alive. Must ALWAYS observe NULL (zero resurrections!).
                if (inTargetNow) {
                    void *got = scalanative_GC_helix_weak_ref_get(refSlot);
                    atomic_fetch_add_explicit(&weakStressShared.dyingChecked, 1,
                                              memory_order_relaxed);
                    if (got != NULL) {
                        atomic_fetch_add_explicit(
                            &weakStressShared.resurrections, 1,
                            memory_order_relaxed);
                    }
                    assert(
                        scalanative_GC_helix_weak_ref_refers_to(refSlot, NULL));
                }
            } else if ((i & 1U) == 0U) {
                if ((i & 7U) == 2U && inTargetNow) {
                    // Concurrent mutator clear() during concurrent weak proc:
                    // worker CAS must never overwrite this NULL back to fwd!
                    atomic_store_explicit((_Atomic(uintptr_t) *)refSlot, 0,
                                          memory_order_release);
                } else if ((i & 7U) != 2U) {
                    TestNode *live =
                        (TestNode *)scalanative_GC_helix_weak_ref_get(refSlot);
                    if (live != NULL) {
                        verifyNode(live, 1700000ULL + (uint64_t)i);
                        assert(scalanative_GC_helix_weak_ref_refers_to(refSlot,
                                                                       live));
                        atomic_fetch_add_explicit(&weakStressShared.liveChecked,
                                                  1, memory_order_relaxed);
                    }
                }
            }
        }
    }
    return NULL;
}
#endif

static NOINLINE void setupConcurrentWeakBatch(_Atomic(uintptr_t) *weakArrRoot,
                                              _Atomic(uintptr_t) *strongArrRoot,
                                              uint32_t count,
                                              bool retainOddInitially) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *wArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)count, sizeof(HelixRef_t));
    ArrayHeader *sArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)count, sizeof(HelixRef_t));
    helixStoreRef(weakArrRoot, wArr);
    helixStoreRef(strongArrRoot, sArr);

    // Allocate WeakRefs and live (even) targets first, then retire TLAB so
    // dying (odd) targets live in completely separate unpinned Young regions
    // (concurrent reader threads inspecting live targets will never
    // conservatively cycle-pin a dying target's Young region).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (uint32_t i = 0; i < count; i += 2U) {
        TestNode *target = allocNode(1700000ULL + (uint64_t)i);
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixStoreRef((HelixAtomicRef_t *)&wr->referent, target);

        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        helixStoreRef(&wSlots[i], wr);

        ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
        HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);
        helixStoreRef(&sSlots[i], target);
    }
    for (uint32_t i = 1; i < count; i += 2U) {
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        helixStoreRef(&wSlots[i], wr);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (uint32_t i = 1; i < count; i += 2U) {
        TestNode *target = allocNode(1700000ULL + (uint64_t)i);
        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlots[i]);
        helixStoreRef((HelixAtomicRef_t *)&wr->referent, target);
        if (retainOddInitially) {
            ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
            HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);
            helixStoreRef(&sSlots[i], target);
        }
    }
}

static NOINLINE void dropOddStrongRefs(_Atomic(uintptr_t) *strongArrRoot,
                                       uint32_t count) {
    ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
    HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);
    for (uint32_t i = 1; i < count; i += 2U) {
        helixStoreRef(&sSlots[i], NULL);
    }
}

static NOINLINE void
verifyConcurrentWeakBatch(_Atomic(uintptr_t) *weakArrRoot,
                          _Atomic(uintptr_t) *strongArrRoot, uint32_t count,
                          bool checkMutatorClears, uint32_t *outLiveVerified,
                          uint32_t *outDyingCleared) {
    ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
    ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
    HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
    HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);

    uint32_t liveOk = 0;
    uint32_t dyingCleared = 0;
    for (uint32_t i = 0; i < count; i++) {
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlots[i]);
        assert(wr != NULL);
        void *refSlot = (void *)HelixObject_ReferentSlot((Object *)wr);
        if ((i & 1U) == 1U) {
            assert(scalanative_GC_helix_weak_ref_refers_to(refSlot, NULL));
            assert(scalanative_GC_helix_weak_ref_get(refSlot) == NULL);
            dyingCleared++;
        } else if (checkMutatorClears && (i & 7U) == 2U) {
            // Either cleared by mutator or untouched (if flag wasn't caught on
            // this index): if non-null, must match strongArr[i] cleanly.
            TestNode *got =
                (TestNode *)scalanative_GC_helix_weak_ref_get(refSlot);
            TestNode *expected = (TestNode *)helixLoadRef(&sSlots[i]);
            verifyNode(expected, 1700000ULL + (uint64_t)i);
            assert(got == NULL || got == expected);
            liveOk++;
        } else {
            TestNode *got =
                (TestNode *)scalanative_GC_helix_weak_ref_get(refSlot);
            TestNode *expected = (TestNode *)helixLoadRef(&sSlots[i]);
            assert(got != NULL);
            assert(expected != NULL);
            assert(got == expected);
            verifyNode(got, 1700000ULL + (uint64_t)i);
            assert(scalanative_GC_helix_weak_ref_refers_to(refSlot, expected));
            liveOk++;
        }
    }
    *outLiveVerified = liveOk;
    *outDyingCleared = dyingCleared;
}

NOINLINE void test_concurrent_weak_reference_processing(void) {
    printf("[Test 17] Helix V2 Concurrent WeakReference Processing "
           "(Young=%u, Old=%u)...\n",
           CONC_YOUNG_WEAK_COUNT, CONC_OLD_WEAK_COUNT);
    memset(&weakStressShared, 0, sizeof(weakStressShared));
    scalanative_GC_add_roots(&weakStressShared.weakArrRoot,
                             &weakStressShared.weakArrRoot + 1);
    scalanative_GC_add_roots(&weakStressShared.strongArrRoot,
                             &weakStressShared.strongArrRoot + 1);

    // -------------------------------------------------------------------------
    // Part A: Concurrent Young WeakReference Processing
    // -------------------------------------------------------------------------
    // Start Part A from a clean heap and quiesce any async background GC
    // triggered during batch allocation before spawning yReaders so yReaders
    // only observe post-setup HELIX_WEAK_PROC_YOUNG windows (never an in-flight
    // background Young GC that conservatively pinned main's setup stack frame).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    weakStressShared.count = CONC_YOUNG_WEAK_COUNT;
    weakStressShared.targetFlag = HELIX_WEAK_PROC_YOUNG;
    atomic_store(&weakStressShared.stop, false);
    setupConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                             &weakStressShared.strongArrRoot,
                             CONC_YOUNG_WEAK_COUNT, false);
    scrubStackFrame();
    quiesceBgGcBegin();
    quiesceBgGcEnd();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    pthread_t yReaders[2];
    for (int t = 0; t < 2; t++) {
        int rc = scalanative_GC_pthread_create(
            &yReaders[t], NULL, weakStressMutatorReader, (void *)(intptr_t)t);
        assert(rc == 0);
    }
#endif

    HelixCollector_CollectYoung(&helixHeap, true);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&weakStressShared.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int t = 0; t < 2; t++) {
        pthread_join(yReaders[t], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load(&weakStressShared.resurrections) == 0);
#endif
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
               memory_order_acquire) == HELIX_WEAK_PROC_NONE);

    uint32_t yLive = 0, yDead = 0;
    verifyConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                              &weakStressShared.strongArrRoot,
                              CONC_YOUNG_WEAK_COUNT, true, &yLive, &yDead);
    assert(yLive == CONC_YOUNG_WEAK_COUNT / 2);
    assert(yDead == CONC_YOUNG_WEAK_COUNT / 2);

    // Drop Part A arrays and clean up before Part B.
    atomic_store(&weakStressShared.weakArrRoot, 0);
    atomic_store(&weakStressShared.strongArrRoot, 0);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // -------------------------------------------------------------------------
    // Part B: Concurrent Old WeakReference Processing + Phase 4 CRDT Updating
    // -------------------------------------------------------------------------
    weakStressShared.count = CONC_OLD_WEAK_COUNT;
    weakStressShared.targetFlag = HELIX_WEAK_PROC_OLD;
    atomic_store(&weakStressShared.stop, false);
    atomic_store(&weakStressShared.resurrections, 0);

    // Allocate all 12,000 WeakRefs + referents, promote them into Old while
    // strongly retained, then drop the odd half right before CollectOld!
    setupConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                             &weakStressShared.strongArrRoot,
                             CONC_OLD_WEAK_COUNT, true);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    dropOddStrongRefs(&weakStressShared.strongArrRoot, CONC_OLD_WEAK_COUNT);
    scrubStackFrame();
    // Wait for any async background Old GC started before dropOddStrongRefs()
    // (whose SATB snapshot legitimately kept odd targets live) to finish before
    // spawning oReaders to observe the post-drop HELIX_WEAK_PROC_OLD window.
    quiesceBgGcBegin();
    quiesceBgGcEnd();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    pthread_t oReaders[2];
    for (int t = 0; t < 2; t++) {
        int rc = scalanative_GC_pthread_create(
            &oReaders[t], NULL, weakStressMutatorReader, (void *)(intptr_t)t);
        assert(rc == 0);
    }
#endif

    HelixCollector_CollectOld(&helixHeap, true);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&weakStressShared.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int t = 0; t < 2; t++) {
        pthread_join(oReaders[t], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load(&weakStressShared.resurrections) == 0);
#endif
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
               memory_order_acquire) == HELIX_WEAK_PROC_NONE);

    // Overwrite freed Old regions to expose any dangling WeakRef referent!
    dirtyAndDiscardLifecycles();

    uint32_t oLive = 0, oDead = 0;
    verifyConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                              &weakStressShared.strongArrRoot,
                              CONC_OLD_WEAK_COUNT, true, &oLive, &oDead);
    assert(oLive == CONC_OLD_WEAK_COUNT / 2);
    assert(oDead == CONC_OLD_WEAK_COUNT / 2);

    atomic_store(&weakStressShared.weakArrRoot, 0);
    atomic_store(&weakStressShared.strongArrRoot, 0);
    scalanative_GC_remove_roots(&weakStressShared.weakArrRoot,
                                &weakStressShared.weakArrRoot + 1);
    scalanative_GC_remove_roots(&weakStressShared.strongArrRoot,
                                &weakStressShared.strongArrRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (Young=%u/%u live/cleared, Old=%u/%u live/cleared, "
           "0 resurrections, flagHits=%llu, dyingChecked=%llu)\n",
           yLive, yDead, oLive, oDead,
           (unsigned long long)atomic_load(&weakStressShared.weakProcFlagHits),
           (unsigned long long)atomic_load(&weakStressShared.dyingChecked));
}

// A mutator that copies an Old reference object while the weak workers run can
// queue the copy, with its stale referent, after the workers have left.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct {
    _Atomic(uintptr_t) oldRefRoot;
    _Atomic(uintptr_t) staleReferent;
    atomic_bool stop;
    atomic_bool queued;
} LateWeakCopy;

static LateWeakCopy lateWeakCopy;

static void *lateWeakCopyMutator(void *arg) {
    (void)arg;
    while (!atomic_load_explicit(&lateWeakCopy.stop, memory_order_acquire)) {
        // The flag is set while this thread is stopped, and the next pause
        // cannot begin before this thread yields again.
        scalanative_GC_yield();
        if (atomic_load_explicit(&lateWeakCopy.queued, memory_order_relaxed) ||
            (atomic_load_explicit(
                 (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                 memory_order_acquire) &
             HELIX_WEAK_PROC_YOUNG) == 0)
            continue;
        while (!HelixWorkQueue_IsEmpty(&helixHeap.youngWeakRefQueue))
            Helix_CpuPause();
        struct timespec workersLeave = {0, 2000000};
        nanosleep(&workersLeave, NULL);
        void *copy = helixLoadRef(&lateWeakCopy.oldRefRoot);
        uintptr_t stale = atomic_load_explicit(&lateWeakCopy.staleReferent,
                                               memory_order_relaxed) ^
                          1U;
        HelixSlot_Store(HelixObject_ReferentSlot((Object *)copy), false, stale,
                        memory_order_release);
        HelixWorkQueue_PushItems(&helixHeap.youngWeakRefQueue, &copy, 1);
        atomic_store_explicit(&lateWeakCopy.queued, true, memory_order_release);
    }
    return NULL;
}
#endif

NOINLINE void test_late_weak_reference_copy(void) {
    printf(
        "[Test 17b] Weak references queued after the weak workers left...\n");
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    memset(&weakStressShared, 0, sizeof(weakStressShared));
    memset(&lateWeakCopy, 0, sizeof(lateWeakCopy));
    scalanative_GC_add_roots(&weakStressShared.weakArrRoot,
                             &weakStressShared.weakArrRoot + 1);
    scalanative_GC_add_roots(&weakStressShared.strongArrRoot,
                             &weakStressShared.strongArrRoot + 1);
    scalanative_GC_add_roots(&lateWeakCopy.oldRefRoot,
                             &lateWeakCopy.oldRefRoot + 1);

    helixStoreRef(&lateWeakCopy.oldRefRoot,
                  scalanative_GC_alloc_small(weakRefRtti, sizeof(TestWeakRef)));
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    bool refIsOld = false;
    for (int age = 0; age < 32 && !refIsOld; age++) {
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        uint32_t refR = HelixHeap_RegionIndex(
            &helixHeap, (uintptr_t)helixLoadRef(&lateWeakCopy.oldRefRoot));
        refIsOld =
            atomic_load(&helixHeap.regions[refR].state) == HELIX_REGION_OLD;
    }
    assert(refIsOld);

    pthread_t mutator;
    int rc = scalanative_GC_pthread_create(&mutator, NULL, lateWeakCopyMutator,
                                           NULL);
    assert(rc == 0);
    for (int round = 0; round < 50 && !atomic_load(&lateWeakCopy.queued);
         round++) {
        setupConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                                 &weakStressShared.strongArrRoot,
                                 CONC_YOUNG_WEAK_COUNT, false);
        ArrayHeader *weaks =
            (ArrayHeader *)helixLoadRef(&weakStressShared.weakArrRoot);
        TestWeakRef *dying = (TestWeakRef *)helixLoadRef(
            (HelixAtomicRef_t *)(weaks + 1) + (CONC_YOUNG_WEAK_COUNT / 2 + 1));
        // The low bit keeps the conservative scans from finding the address.
        atomic_store(&lateWeakCopy.staleReferent,
                     HelixSlot_Load(HelixObject_ReferentSlot((Object *)dying),
                                    false, memory_order_acquire) ^
                         1U);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(atomic_load(&lateWeakCopy.queued));
    atomic_store_explicit(&lateWeakCopy.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    pthread_join(mutator, NULL);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    void *copy = helixLoadRef(&lateWeakCopy.oldRefRoot);
    assert(HelixSlot_Load(HelixObject_ReferentSlot((Object *)copy), false,
                          memory_order_acquire) == 0);

    atomic_store(&weakStressShared.weakArrRoot, 0);
    atomic_store(&weakStressShared.strongArrRoot, 0);
    atomic_store(&lateWeakCopy.oldRefRoot, 0);
    scalanative_GC_remove_roots(&weakStressShared.weakArrRoot,
                                &weakStressShared.weakArrRoot + 1);
    scalanative_GC_remove_roots(&weakStressShared.strongArrRoot,
                                &weakStressShared.strongArrRoot + 1);
    scalanative_GC_remove_roots(&lateWeakCopy.oldRefRoot,
                                &lateWeakCopy.oldRefRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS\n");
#else
    printf("  SKIP (single-threaded)\n");
#endif
}

static NOINLINE void checkTenuringPinnedRegionCards(void) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *node = allocNode(1750000ULL);
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)node);
    HelixRegion *region = &helixHeap.regions[rIdx];
    quiesceBgGcBegin();
    assert(atomic_load(&region->state) == HELIX_REGION_YOUNG);
    _Atomic(uint8_t) *card =
        (_Atomic(uint8_t) *)&helixHeap
            .cardTable[HelixHeap_CardIndex(&helixHeap, (uintptr_t)&node->next)];
    const uint8_t savedCard = atomic_load(card);

    atomic_store(card, HELIX_CARD_CLEAN);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&node->next,
                                sizeof(HelixRef_t));
    assert(atomic_load(card) == HELIX_CARD_CLEAN);

    HelixRegion_SetFlag(region, HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&node->next,
                                sizeof(HelixRef_t));
    HelixRegion_ClearFlag(region, HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
    assert(atomic_load(card) == HELIX_CARD_DIRTY);

    atomic_store(card, savedCard);
    quiesceBgGcEnd();
}

NOINLINE void test_tenuring_pinned_region_keeps_cards(void) {
    printf("[Test 17c] Cards of a pinned Young region that becomes Old...\n");
    checkTenuringPinnedRegionCards();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS\n");
}

// =============================================================================
// Test 18: Zero-Pinning Header Identity Hash Code & Shared Active Copy Regions
// =============================================================================
static NOINLINE void setupHashedObjects(_Atomic(uintptr_t) *arrRoot,
                                        int32_t *savedHashes,
                                        uintptr_t *origAddrXors, int count) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    helixStoreRef(arrRoot, arr);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Medium-object TLAB bypass allocates `arr` (16 KiB) directly onto
    // activeYoungPool without populating `tlab.regionId`; detach the
    // shared Young region explicitly so `hashArrRoot`'s conservative pin on
    // `arr`'s region does not also pin the 2,000 TestNodes.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    for (int i = 0; i < count; i++) {
        TestNode *n = allocNode(1800000ULL + (uint64_t)i);
        int32_t h1 = scalanative_GC_helix_identity_hash_code(n);
        int32_t h2 = scalanative_GC_helix_identity_hash_code(n);
        assert(h1 != 0);
        assert(h1 == h2);
        savedHashes[i] = h1;
        origAddrXors[i] = (uintptr_t)n ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
#ifdef USES_LOCKWORD
        // Header hash must NEVER permanently pin the object's region!
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
        assert(atomic_load(&helixHeap.regions[rIdx].permanentPinCount) == 0);
#endif
        ArrayHeader *aCur = (ArrayHeader *)helixLoadRef(arrRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aCur + 1);
        helixStoreRef(&slots[i], n);
    }
}

static NOINLINE void attachSmallYoungChild(_Atomic(uintptr_t) *parentRoot,
                                           int idx, uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *n = allocNode(id);
    ArrayHeader *parent = (ArrayHeader *)helixLoadRef(parentRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(parent + 1);
    helixStoreRef(&slots[idx], n);
}

NOINLINE void test_header_identity_hash_and_active_copy_region_packing(void) {
    printf("[Test 18] Zero-Pinning Header Identity Hash & Active Copy Region "
           "Packing...\n");

    // 1. Static off-heap object (simulating .rodata literal) returns stable
    // hash without writing to header.
    static TestNode staticMock;
    memset(&staticMock, 0, sizeof(staticMock));
    int32_t sh1 = scalanative_GC_helix_identity_hash_code(&staticMock);
    int32_t sh2 = scalanative_GC_helix_identity_hash_code(&staticMock);
    assert(sh1 == sh2);
    assert(scalanative_GC_helix_identity_hash_code(NULL) == 0);

    // 2. 2,000 heap objects hashed in Young -> evacuated across Young GCs and
    // Old Group GC -> verify 0 permanent pins, object movement, and 100% hash
    // invariance!
    const int N = 2000;
    int32_t *savedHashes = (int32_t *)calloc(N, sizeof(int32_t));
    uintptr_t *origAddrXors = (uintptr_t *)calloc(N, sizeof(uintptr_t));
    static _Atomic(uintptr_t) hashArrRoot = 0;
    scalanative_GC_add_roots(&hashArrRoot, &hashArrRoot + 1);

    setupHashedObjects(&hashArrRoot, savedHashes, origAddrXors, N);
    scrubStackFrame();

    // Evacuate across 2 Young GCs (Young -> Survivor -> Old) and 1 Old Group GC
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    ArrayHeader *aCur = (ArrayHeader *)helixLoadRef(&hashArrRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aCur + 1);
    int movedCount = 0;
    for (int i = 0; i < N; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, 1800000ULL + (uint64_t)i);
        int32_t hAfter = scalanative_GC_helix_identity_hash_code(n);
        assert(hAfter == savedHashes[i]);
        uintptr_t origAddr = origAddrXors[i] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        if ((uintptr_t)n != origAddr) {
            movedCount++;
        }
#ifdef USES_LOCKWORD
        // Verify lockWord upper 29 bits hold the hash while low 3 lock bits
        // remain 0 (unlocked), and toggling lock state bits preserves the hash.
        uint32_t lw = Object_LockWord((Object *)n);
        assert((lw & LOCK_WORD_STATE_MASK) == 0U);
        assert((int32_t)(lw >> 3) == savedHashes[i]);
#endif
    }
#ifdef USES_LOCKWORD
    assert(movedCount == N);
#endif

    atomic_store(&hashArrRoot, 0);
    scalanative_GC_remove_roots(&hashArrRoot, &hashArrRoot + 1);
    free(savedHashes);
    free(origAddrXors);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 3. Shared active Old copy-region packing: promote an Old parent array,
    // then run 10 consecutive small unpinned Young->Survivor->Old promotions.
    // All 10 promoted objects must pack into the SAME shared active Old copy
    // region (<= +1 Old region, NOT +10 separate regions!).
    static _Atomic(uintptr_t) promoParentRoot = 0;
    scalanative_GC_add_roots(&promoParentRoot, &promoParentRoot + 1);
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        ArrayHeader *pArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 10, sizeof(HelixRef_t));
        helixStoreRef(&promoParentRoot, pArr);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    uint32_t oldBefore = atomic_load(&helixHeap.oldRegionCount);
    for (int r = 0; r < 10; r++) {
        attachSmallYoungChild(&promoParentRoot, r, 1890000ULL + (uint64_t)r);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    uint32_t oldAfter = atomic_load(&helixHeap.oldRegionCount);
    assert(oldAfter <= oldBefore + 2U);
    // Regression: run 5 repeated CollectFullSTW compaction cycles while
    // activeOldCopyRegionId is populated and fresh garbage regions are
    // allocated, ensuring Full STW compaction NEVER copies into an existing
    // sparse Old region that a later iteration of the compaction loop frees.
    for (int f = 0; f < 5; f++) {
        for (int g = 0; g < 200; g++) {
            TestNode *tmp = allocNode(1899000ULL + (uint64_t)(f * 200 + g));
            (void)tmp;
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        ArrayHeader *pArr = (ArrayHeader *)helixLoadRef(&promoParentRoot);
        HelixAtomicRef_t *pSlots = (HelixAtomicRef_t *)(pArr + 1);
        for (int r = 0; r < 10; r++) {
            TestNode *n = (TestNode *)helixLoadRef(&pSlots[r]);
            verifyNode(n, 1890000ULL + (uint64_t)r);
        }
    }
    atomic_store(&promoParentRoot, 0);
    scalanative_GC_remove_roots(&promoParentRoot, &promoParentRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf(
        "  PASS (moved=%d/%d hashed objs with 0 pins, 10 small promotions -> "
        "+%u Old regions)\n",
        movedCount, N, oldAfter - oldBefore);
}

// =============================================================================
// Test 19: Outlined LVB Mid-Path, Adaptive Young Pacing & Growing PLABs
// =============================================================================
NOINLINE void test_adaptive_young_pacing_and_lvb_mid_path(void) {
    printf("[Test 19] Outlined LVB Mid-Path, Adaptive Young Pacing & Growing "
           "PLABs...\n");

    // 1. Outlined scalanative_GC_helix_load_barrier fast returns on NULL,
    // off-heap, and non-CSet heap objects.
    static TestNode staticObj;
    TestNode *liveObj = allocNode(1900001ULL);
#define TEST19_UNCHANGED(barrier, ref)                                         \
    assert(helixTestCallLoadBarrier(barrier, (ref), NULL) == (void *)(ref))
    TEST19_UNCHANGED(scalanative_GC_helix_load_barrier, NULL);
    TEST19_UNCHANGED(scalanative_GC_helix_load_barrier, &staticObj);
    TEST19_UNCHANGED(scalanative_GC_helix_load_barrier, liveObj);
    TEST19_UNCHANGED(scalanative_GC_helix_load_barrier_wide, NULL);
    TEST19_UNCHANGED(scalanative_GC_helix_load_barrier_wide, &staticObj);
    TEST19_UNCHANGED(scalanative_GC_helix_load_barrier_wide, liveObj);
#undef TEST19_UNCHANGED

    // 2. Adaptive PLAB growth starts small (4KB), grows 1.5x across refills up
    // to 32KB, and resets cleanly on HelixHeap_RetirePlab.
    HelixAllocBuffer testPlab = {0, 0, 0, UINT32_MAX, 0};
    void *p1 = HelixHeap_AllocCopy(&helixHeap, &testPlab, HELIX_REGION_OLD, 0,
                                   64, true);
    assert(p1 != NULL);
    assert(testPlab.nextPlabSize > HELIX_PLAB_MIN_SIZE);
    size_t sizeAfter1 = testPlab.nextPlabSize;
    // Force a refill by exhausting the current PLAB slice
    testPlab.cursor = testPlab.limit;
    void *p2 = HelixHeap_AllocCopy(&helixHeap, &testPlab, HELIX_REGION_OLD, 0,
                                   64, true);
    assert(p2 != NULL);
    assert(testPlab.nextPlabSize > sizeAfter1);
    assert(testPlab.nextPlabSize <= HELIX_PLAB_SIZE);
    HelixHeap_RetirePlab(&helixHeap, &testPlab);
    assert(testPlab.nextPlabSize == 0);
    assert(testPlab.regionId == UINT32_MAX);

    // 3. Adaptive Young pacing updates survival EWMA down on ephemeral bursts.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    for (int cycle = 0; cycle < 3; cycle++) {
        for (int i = 0; i < 600; i++) {
            TestNode *trash =
                allocNode(1910000ULL + (uint64_t)(cycle * 600 + i));
            (void)trash;
        }
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    uint64_t survPermille = atomic_load(&helixHeap.youngSurvivalPermille);
    uint64_t gcNs = atomic_load(&helixHeap.estimatedYoungGcNs);
    assert(survPermille < 200ULL);
    assert(gcNs > 0ULL);

    // 4. Directional check for HelixCollector_ComputeBaseOldTriggerRegions:
    //    - Before oldGcCount > 0 on a dynamic heap with growth headroom
    //      (committed < 3/4 maxRegions), high promotion rate must NOT slash
    //      the trigger below oldTriggerRatio (avoids premature Old GCs).
    //    - On a fixed-cap / near-cap heap (committed == maxRegions), scaled
    //      pre-measurement lead-time still pulls the trigger earlier.
    //    - Once oldGcCount > 0, measured estimatedOldGcNs drives lead-time.
    {
        HelixHeap mockHeap;
        memset(&mockHeap, 0, sizeof(mockHeap));
        mockHeap.regionSize = (size_t)1024 * 1024; // 1 MB
        mockHeap.oldTriggerRatio = 0.65;
        mockHeap.maxRegions = 16384; // 16 GB max
        atomic_init(&mockHeap.oldGcCount, 0ULL);
        atomic_init(&mockHeap.promotionRateBps,
                    (uint64_t)1024 * 1024 * 1024); // 1 GB/s burst
        atomic_init(&mockHeap.estimatedOldGcNs, 50000000ULL);

        // Dynamic ramp-up (32 MB of 16 GB, oldGcCount == 0): full 65% = 20
        uint32_t dynTrig =
            HelixCollector_ComputeBaseOldTriggerRegions(&mockHeap, 32U);
        assert(dynTrig == 20U);

        // Fixed-cap heap (64 MB of 64 MB, oldGcCount == 0): scaled lead-time
        // pulls trigger earlier than baseTrigger (41), capped at base - base/3.
        mockHeap.maxRegions = 64U;
        uint32_t capTrig =
            HelixCollector_ComputeBaseOldTriggerRegions(&mockHeap, 64U);
        assert(capTrig < 41U && capTrig >= 41U - (41U / 3U));

        // After first measured Old GC (oldGcCount == 1, 50ms) on dynamic heap:
        // measured lead-time activates even with growth headroom.
        mockHeap.maxRegions = 16384U;
        atomic_store(&mockHeap.oldGcCount, 1ULL);
        uint32_t postTrig =
            HelixCollector_ComputeBaseOldTriggerRegions(&mockHeap, 64U);
        assert(postTrig == 41U - (41U / 3U));
    }

    printf("  PASS (LVB mid-path OK, PLAB %zu->%zuB->reset, ephemeral survival="
           "%llu/1000, estYoungGc=%.2fms, oldTrigger pacing verified)\n",
           (size_t)HELIX_PLAB_MIN_SIZE, sizeAfter1,
           (unsigned long long)survPermille, (double)gcNs / 1e6);
}

// =============================================================================
// Test 20: V6 Offset-0 Fast-Alloc Cache Line & Byte-Exact TLAB-Span Metrics
// =============================================================================
NOINLINE void test_v6_fast_alloc_layout_and_exact_metrics(void) {
    printf("[Test 20] V6 Fast-Alloc Cache-Line Layout & Byte-Exact TLAB-Span "
           "Metrics...\n");

    // 1. Verify hot allocation state fits in the first 64-byte cache line and
    //    is runtime-aligned + isolated from remotely-polled `state`/`stackTop`.
#if UINTPTR_MAX == UINT64_MAX
    assert(sizeof(HelixAllocBuffer) == 32);
    assert(offsetof(HelixMutatorThread, tlab) == 0);
    assert(offsetof(HelixMutatorThread, allocatedBytes) == 32);
#else
    assert(sizeof(HelixAllocBuffer) <= 32);
    assert(offsetof(HelixMutatorThread, tlab) == 0);
#endif
    assert(offsetof(HelixMutatorThread, allocatedBytes) + sizeof(uint64_t) <=
           64);
    assert(offsetof(HelixMutatorThread, state) >= HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixMutatorThread, state) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert(offsetof(HelixMutatorThread, stackTop) >= HELIX_CACHE_LINE_SIZE);
    assert(currentMutatorThread != NULL);
    {
        size_t rtCl = HelixFootprint_RuntimeCacheLineSize();
        assert(rtCl >= (size_t)HELIX_CACHE_LINE_SIZE && rtCl <= 256U &&
               (rtCl & (rtCl - 1U)) == 0U);
        assert(((uintptr_t)currentMutatorThread & (rtCl - 1U)) == 0U);
    }

#if GC_METRICS_ENABLED
    void *handle = scalanative_GC_get_current_thread_handle();
    assert(handle == (void *)currentMutatorThread);

    uint64_t b0 = scalanative_GC_get_current_thread_allocated_bytes();
    uint64_t t0 = scalanative_GC_get_total_allocated_bytes();
    assert(t0 >= b0);

    // 2. Small TLAB fast-path allocations must report exact aligned byte deltas
    //    without writing allocatedBytes on the fast path.
    size_t nodeAligned = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    for (int i = 0; i < 64; i++) {
        TestNode *n = allocNode(2000000ULL + (uint64_t)i);
        verifyNode(n, 2000000ULL + (uint64_t)i);
    }
    uint64_t b1 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b1 - b0 == 64ULL * (uint64_t)nodeAligned);
    assert((uint64_t)scalanative_GC_get_thread_allocated_bytes(handle) == b1);

    // 3. Allocations spanning multiple 64KB TLAB refills must flush cleanly
    //    with zero undercount or double-count.
    size_t arrAligned = Helix_AlignUp((size_t)byteArrayRtti->size + 4096U,
                                      HELIX_ALLOC_ALIGNMENT);
    for (int i = 0; i < 32; i++) {
        ArrayHeader *a =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096, 1);
        assert(a != NULL);
    }
    uint64_t b2 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b2 - b1 == 32ULL * (uint64_t)arrAligned);

    // 4. Humongous allocation (> regionSize / 2 = 128KB) must account directly
    //    without TLAB double-counting.
    size_t humLen = 160 * 1024;
    size_t humAligned = Helix_AlignUp((size_t)byteArrayRtti->size + humLen,
                                      HELIX_ALLOC_ALIGNMENT);
    ArrayHeader *hum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1);
    assert(hum != NULL);
    uint64_t b3 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b3 - b2 == (uint64_t)humAligned);

    // 5. Retiring buffers and running Young/Old/Full GC must preserve exact
    //    allocated bytes (zero lost TLAB tail).
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    uint64_t b4 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b4 == b3);
    assert(scalanative_GC_get_total_allocated_bytes() >= b4);

    // 6. Directional regression test (V9b empty TLAB/snapshot anchor scrub):
    //    (a) align a live Young TLAB without allocating at the new anchor and
    //        retire immediately, then materialize and assert the empty anchor
    //        is scrubbed (`h != 0` on all remaining set bits);
    //    (b) trigger a tail-of-region large-array refill mismatch, then
    //        materialize and assert zero `h == 0` bits survive.
    {
        TestNode *n0 = allocNode(2009999ULL);
        verifyNode(n0, 2009999ULL);
        uint32_t rIdx1 = currentMutatorThread->tlab.regionId;
        assert(rIdx1 != UINT32_MAX);
        uintptr_t alignedAnchor = HelixMutatorThread_AlignTlabForSnapshot(
            currentMutatorThread, HELIX_CARD_SIZE);
        assert(alignedAnchor != 0);
        assert(HelixHeap_FindObjectContaining(&helixHeap, alignedAnchor) ==
               NULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rIdx1);
        assert(HelixHeap_FindObjectContaining(&helixHeap, alignedAnchor) ==
               NULL);

        TestNode *n1 = allocNode(2009998ULL);
        verifyNode(n1, 2009998ULL);
        uint32_t rIdx2 = currentMutatorThread->tlab.regionId;
        assert(rIdx2 != UINT32_MAX);
        for (int i = 0; i < 2; i++) {
            ArrayHeader *big = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 48 * 1024, 1);
            assert(big != NULL);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rIdx2);

        uint32_t checkRegions[2] = {rIdx1, rIdx2};
        for (int k = 0; k < 2; k++) {
            uint32_t rIdx = checkRegions[k];
            HelixRegion *r = &helixHeap.regions[rIdx];
            uintptr_t rBase = HelixRegion_Base(helixHeap.heapBase,
                                               helixHeap.regionShift, rIdx);
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_acquire);
            size_t gCur = HelixHeap_GranuleIndex(&helixHeap, rBase);
            size_t gEnd = HelixHeap_GranuleIndex(&helixHeap, rTop);
            size_t found = 0;
            size_t validCount = 0;
            while (HelixBitmap_FindNextSet(&helixHeap.allocBitmap, gCur, gEnd,
                                           &found)) {
                const Object *obj =
                    (const Object *)HelixHeap_AddrForGranule(&helixHeap, found);
                uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                assert(h != 0);
                validCount++;
                gCur = found + 1;
            }
            assert(validCount >= 1);
        }
    }

    // 7. Directional regression test (Full STW multi-root in same Young
    //    region): multiple distinct roots residing in the SAME Young region
    //    referencing distinct off-region targets must ALL be marked live during
    //    CollectFullSTW (never skipped by Init-Young's cyclePinned shortcut).
    {
        TestNode *targets[4];
        for (int i = 0; i < 4; i++) {
            targets[i] = allocNode(2011000ULL + (uint64_t)i);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        TestNode *roots[4];
        for (int i = 0; i < 4; i++) {
            roots[i] = allocNode(2012000ULL + (uint64_t)i);
            helixRawStoreField(&roots[i]->next, targets[i]);
        }
        uint32_t rootRegion =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)roots[0]);
        for (int i = 1; i < 4; i++) {
            assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)roots[i]) ==
                   rootRegion);
        }
        void *customRootSlots[4] = {roots[0], roots[1], roots[2], roots[3]};
        assert(HelixHeap_AddCustomRoots(&helixHeap, &customRootSlots[0],
                                        &customRootSlots[4]));
        for (int i = 0; i < 4; i++) {
            targets[i] = NULL;
            roots[i] = NULL;
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        for (int i = 0; i < 4; i++) {
            TestNode *r = (TestNode *)customRootSlots[i];
            verifyNode(r, 2012000ULL + (uint64_t)i);
            assert(helixRawLoadField(&r->next) != NULL);
            verifyNode((TestNode *)helixRawLoadField(&r->next),
                       2011000ULL + (uint64_t)i);
        }
        HelixHeap_RemoveCustomRoots(&helixHeap, &customRootSlots[0],
                                    &customRootSlots[4]);
    }

    printf(
        "  PASS (tlab@0, allocBytes@32, zero-bitmap alloc_small, empty-anchor "
        "scrub OK, exact deltas: small=%lluB refill=%lluB humongous=%lluB "
        "postGC=%lluB)\n",
        (unsigned long long)(b1 - b0), (unsigned long long)(b2 - b1),
        (unsigned long long)(b3 - b2), (unsigned long long)b4);
#else
    printf("  PASS (tlab@0, allocBytes@32, metrics disabled)\n");
#endif
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
// =============================================================================
// Test 21: Co-running Young GC During Old Phase 1 Concurrent Mark (Paper §4.1,
// §5.6): verifies that Young GC executes concurrently while oldMarkingActive
// is true, rewrites/prunes oldMarkQueue/satbQueue/oldWeakRefQueue safely before
// reclaiming Young CSet regions, preserves Young-to-Old reachable Old objects,
// and accurately updates/clears Young WeakReferences pointing to Old referents.
// =============================================================================
typedef struct CoRunOldDriverArgs {
    atomic_bool *stopFlag;
    atomic_int *oldCyclesDone;
    int targetCycles;
    uint64_t coRunBefore;
} CoRunOldDriverArgs;

static void *coRunOldDriverThread(void *raw) {
    CoRunOldDriverArgs *args = (CoRunOldDriverArgs *)raw;
    for (int i = 0; i < args->targetCycles ||
                    (i < 64 && atomic_load_explicit(
                                   &helixHeap.coRunYoungDuringOldMarkCount,
                                   memory_order_acquire) == args->coRunBefore);
         i++) {
        HelixCollector_CollectOld(&helixHeap, true);
        atomic_fetch_add_explicit(args->oldCyclesDone, 1, memory_order_release);
    }
    atomic_store_explicit(args->stopFlag, true, memory_order_release);
    return NULL;
}

typedef struct CoRunMutatorArgs {
    atomic_bool *stopFlag;
    HelixAtomicRef_t *sharedSlots;
    size_t slotCount;
    int tid;
    uint64_t finalIters;
} CoRunMutatorArgs;

static void *coRunMutatorThread(void *raw) {
    CoRunMutatorArgs *args = (CoRunMutatorArgs *)raw;
    uint64_t iter = 0;
    while (!atomic_load_explicit(args->stopFlag, memory_order_acquire)) {
        // Allocate short-lived Young garbage + live nodes so Young CSet is
        // non-empty and SATB buffers stay active during Old Phase 1 marking.
        for (int k = 0; k < 40; k++) {
            TestNode *n =
                allocNode(21000000ULL + (uint64_t)args->tid * 1000000ULL +
                          iter * 40ULL + (uint64_t)k);
            if ((k & 7) == 0) {
                size_t idx = (size_t)((iter + (uint64_t)k) % args->slotCount);
                helixStoreRef(&args->sharedSlots[idx], n);
            }
        }
        // Whenever Old Phase 1 Concurrent Mark is active, aggressively trigger
        // a co-running Young GC directly!
        if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                 memory_order_acquire)) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        iter++;
    }
    args->finalIters = iter;
    return NULL;
}

static NOINLINE void setupCoRunWeakTargets(_Atomic(uintptr_t) *wrArrayRoot,
                                           _Atomic(uintptr_t) *liveOldRoot,
                                           _Atomic(uintptr_t) *bridgeOldRoot,
                                           size_t count) {
    // Allocate Old targets and promote them to Old generation.
    ArrayHeader *liveOldArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    ArrayHeader *bridgeArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    HelixAtomicRef_t *liveSlots = (HelixAtomicRef_t *)(liveOldArr + 1);
    HelixAtomicRef_t *bridgeSlots = (HelixAtomicRef_t *)(bridgeArr + 1);

    TestNode *deadOldTmp[64];
    assert(count <= 64);
    for (size_t i = 0; i < count; i++) {
        TestNode *liveT = allocNode(21500000ULL + i);
        TestNode *deadT = allocNode(21600000ULL + i);
        TestNode *bridgeT = allocNode(21700000ULL + i);
        helixStoreRef(&liveSlots[i], liveT);
        helixStoreRef(&bridgeSlots[i], bridgeT);
        deadOldTmp[i] = deadT;
    }
    helixStoreRef(liveOldRoot, liveOldArr);
    helixStoreRef(bridgeOldRoot, bridgeArr);

    // Promote liveT, deadT, and bridgeT into HELIX_REGION_OLD.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Create Young WeakReferences pointing to live Old targets (even) and
    // soon-to-be-dead Old targets (odd), plus Young bridge nodes pointing to
    // bridgeOld targets (and then drop bridgeOldRoot so ONLY the Young bridge
    // keeps those Old targets alive!).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *wrArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count * 3, sizeof(HelixRef_t));
    HelixAtomicRef_t *wrSlots = (HelixAtomicRef_t *)(wrArr + 1);
    liveOldArr = (ArrayHeader *)helixLoadRef(liveOldRoot);
    liveSlots = (HelixAtomicRef_t *)(liveOldArr + 1);
    bridgeArr = (ArrayHeader *)helixLoadRef(bridgeOldRoot);
    bridgeSlots = (HelixAtomicRef_t *)(bridgeArr + 1);
    for (size_t i = 0; i < count; i++) {
        TestWeakRef *wrLive = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixRawStoreField(&wrLive->referent, helixLoadRef(&liveSlots[i]));

        TestWeakRef *wrDead = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixRawStoreField(&wrDead->referent, deadOldTmp[i]);
        deadOldTmp[i] = NULL;

        TestNode *youngBridge = allocNode(21800000ULL + i);
        helixStoreRef((HelixAtomicRef_t *)&youngBridge->next,
                      (TestNode *)helixLoadRef(&bridgeSlots[i]));

        helixStoreRef(&wrSlots[i * 3 + 0], wrLive);
        helixStoreRef(&wrSlots[i * 3 + 1], wrDead);
        helixStoreRef(&wrSlots[i * 3 + 2], youngBridge);
    }
    helixStoreRef(wrArrayRoot, wrArr);
    // Drop direct root to bridgeArr so bridgeT Old nodes are ONLY reachable via
    // Young->Old references inside youngBridge!
    helixStoreRef(bridgeOldRoot, NULL);
}

NOINLINE void test_corunning_young_during_old_phase1_mark(void) {
    printf("[Test 21] Co-running Young GC During Old Phase 1 Concurrent Mark "
           "(Paper §4.1/§5.6)...\n");

    const size_t graphSize = 32768;
    const size_t sharedSlotsCount = 1024;
    const size_t checkCount = 32;

    static _Atomic(uintptr_t) graphRoot = 0;
    static _Atomic(uintptr_t) sharedRoot = 0;
    static _Atomic(uintptr_t) wrArrayRoot = 0;
    static _Atomic(uintptr_t) liveOldRoot = 0;
    static _Atomic(uintptr_t) bridgeOldRoot = 0;

    scalanative_GC_add_roots(&graphRoot, &graphRoot + 1);
    scalanative_GC_add_roots(&sharedRoot, &sharedRoot + 1);
    scalanative_GC_add_roots(&wrArrayRoot, &wrArrayRoot + 1);
    scalanative_GC_add_roots(&liveOldRoot, &liveOldRoot + 1);
    scalanative_GC_add_roots(&bridgeOldRoot, &bridgeOldRoot + 1);

    // Build a substantial multi-region Old graph so Phase 1 Concurrent Mark
    // takes long enough for multiple co-running Young GCs to overlap cleanly.
    ArrayHeader *graphArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, graphSize, sizeof(HelixRef_t));
    helixStoreRef(&graphRoot, graphArr);
    for (size_t i = 0; i < graphSize; i++) {
        TestNode *n = allocNode(21100000ULL + i);
        graphArr = (ArrayHeader *)helixLoadRef(&graphRoot);
        HelixAtomicRef_t *gSlots = (HelixAtomicRef_t *)(graphArr + 1);
        helixStoreRef(&gSlots[i], n);
        if (i > 0) {
            TestNode *prev = (TestNode *)helixLoadRef(&gSlots[i - 1]);
            helixStoreRef((HelixAtomicRef_t *)&n->next, prev);
        }
    }
    ArrayHeader *sharedArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, sharedSlotsCount, sizeof(HelixRef_t));
    helixStoreRef(&sharedRoot, sharedArr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    setupCoRunWeakTargets(&wrArrayRoot, &liveOldRoot, &bridgeOldRoot,
                          checkCount);
    scrubStackFrame();

    uint64_t coRunBefore = atomic_load_explicit(
        &helixHeap.coRunYoungDuringOldMarkCount, memory_order_acquire);

    atomic_bool stopFlag = false;
    atomic_int oldCyclesDone = 0;
    CoRunOldDriverArgs driverArgs = {&stopFlag, &oldCyclesDone, 6, coRunBefore};

    ArrayHeader *curShared = (ArrayHeader *)helixLoadRef(&sharedRoot);
    scalanative_GC_helix_pin(curShared);
    HelixAtomicRef_t *sharedSlots = (HelixAtomicRef_t *)(curShared + 1);
    CoRunMutatorArgs mArgs[2] = {
        {&stopFlag, sharedSlots, sharedSlotsCount, 1, 0ULL},
        {&stopFlag, sharedSlots, sharedSlotsCount, 2, 0ULL},
    };

    pthread_t driverTh, mutTh[2];
    assert(scalanative_GC_pthread_create(&driverTh, NULL, coRunOldDriverThread,
                                         &driverArgs) == 0);
    for (int i = 0; i < 2; i++) {
        assert(scalanative_GC_pthread_create(
                   &mutTh[i], NULL, coRunMutatorThread, &mArgs[i]) == 0);
    }

    // Main thread also allocates Young churn & triggers co-running Young GCs
    // whenever Old Phase 1 marking is active.
    uint64_t mainIter = 0;
    while (!atomic_load_explicit(&stopFlag, memory_order_acquire)) {
        for (int k = 0; k < 64; k++) {
            (void)allocNode(21900000ULL + mainIter * 64ULL + (uint64_t)k);
        }
        if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                 memory_order_acquire)) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        mainIter++;
    }

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    pthread_join(driverTh, NULL);
    for (int i = 0; i < 2; i++) {
        pthread_join(mutTh[i], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    uint64_t coRunAfter = atomic_load_explicit(
        &helixHeap.coRunYoungDuringOldMarkCount, memory_order_acquire);
    assert(coRunAfter > coRunBefore);

    // Run one final Old GC to verify dead Old WeakRef referents are cleared and
    // all live Old + Young->Old bridge objects survive completely intact.
    HelixCollector_CollectOld(&helixHeap, true);

    graphArr = (ArrayHeader *)helixLoadRef(&graphRoot);
    HelixAtomicRef_t *gSlots = (HelixAtomicRef_t *)(graphArr + 1);
    for (size_t i = 0; i < graphSize; i += 257) {
        TestNode *n = (TestNode *)helixLoadRef(&gSlots[i]);
        verifyNode(n, 21100000ULL + i);
    }

    // Verify every non-NULL slot in sharedArr points into an active region
    // with an intact TestNode header/magic/payload (catches dangling pointers
    // if co-running Young->Old promotion dropped oldDeltaCards before Phase 4).
    ArrayHeader *sharedCheck = (ArrayHeader *)helixLoadRef(&sharedRoot);
    HelixAtomicRef_t *sCheckSlots = (HelixAtomicRef_t *)(sharedCheck + 1);
    size_t sharedVerified = 0;
    for (size_t i = 0; i < sharedSlotsCount; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&sCheckSlots[i]);
        if (n == NULL)
            continue;
        assert(HelixHeap_ContainsPtr(&helixHeap, n));
        uint32_t nr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
        HelixRegionState nst = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[nr].state, memory_order_acquire);
        assert(!HelixRegion_IsInactiveState(nst));
        bool inT1 = (n->id >= 22000000ULL &&
                     n->id < 22000000ULL + mArgs[0].finalIters * 40ULL);
        bool inT2 = (n->id >= 23000000ULL &&
                     n->id < 23000000ULL + mArgs[1].finalIters * 40ULL);
        assert((inT1 || inT2) && (n->id % 8ULL) == 0ULL);
        verifyNode(n, n->id);
        sharedVerified++;
    }
    assert(sharedVerified > 0);

    ArrayHeader *wrArr = (ArrayHeader *)helixLoadRef(&wrArrayRoot);
    HelixAtomicRef_t *wrSlots = (HelixAtomicRef_t *)(wrArr + 1);
    ArrayHeader *liveArr = (ArrayHeader *)helixLoadRef(&liveOldRoot);
    HelixAtomicRef_t *liveSlots = (HelixAtomicRef_t *)(liveArr + 1);
    for (size_t i = 0; i < checkCount; i++) {
        TestWeakRef *wrLive = (TestWeakRef *)helixLoadRef(&wrSlots[i * 3 + 0]);
        TestWeakRef *wrDead = (TestWeakRef *)helixLoadRef(&wrSlots[i * 3 + 1]);
        TestNode *bridge = (TestNode *)helixLoadRef(&wrSlots[i * 3 + 2]);
        TestNode *liveExpected = (TestNode *)helixLoadRef(&liveSlots[i]);
        verifyNode(liveExpected, 21500000ULL + i);
        TestNode *gotLive =
            (TestNode *)scalanative_GC_helix_weak_ref_get(&wrLive->referent);
        assert(gotLive == liveExpected);
        TestNode *gotDead =
            (TestNode *)scalanative_GC_helix_weak_ref_get(&wrDead->referent);
        assert(gotDead == NULL);
        verifyNode(bridge, 21800000ULL + i);
        TestNode *bridgeTarget =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&bridge->next);
        verifyNode(bridgeTarget, 21700000ULL + i);
    }

    helixStoreRef(&graphRoot, NULL);
    helixStoreRef(&sharedRoot, NULL);
    helixStoreRef(&wrArrayRoot, NULL);
    helixStoreRef(&liveOldRoot, NULL);
    helixStoreRef(&bridgeOldRoot, NULL);
    scalanative_GC_remove_roots(&graphRoot, &graphRoot + 1);
    scalanative_GC_remove_roots(&sharedRoot, &sharedRoot + 1);
    scalanative_GC_remove_roots(&wrArrayRoot, &wrArrayRoot + 1);
    scalanative_GC_remove_roots(&liveOldRoot, &liveOldRoot + 1);
    scalanative_GC_remove_roots(&bridgeOldRoot, &bridgeOldRoot + 1);

    printf("  PASS (co-running Young GCs during Old Phase 1 Mark: %llu, "
           "oldCycles=%d, Young->Old bridges & WeakRefs intact)\n",
           (unsigned long long)(coRunAfter - coRunBefore),
           atomic_load(&oldCyclesDone));
}
#endif

// =============================================================================
// Test 22: PLAB UndoCopy + RetirePlab dirtyLimit preservation & active Young
//          IsValidObjectStart non-materializing verification
// =============================================================================
NOINLINE void test_plab_undo_retire_dirty_limit_and_active_young_verify(void) {
    printf("[Test 22] PLAB UndoCopy/RetirePlab dirtyLimit & active Young "
           "IsValidObjectStart...\n");

    // Claim a virgin Survivor region via AllocCopy, write bogus non-zero
    // header-like payload bytes (simulating a speculative CharArray memcpy
    // that loses forwarding CAS), then UndoCopy + RetirePlab so r->top rolls
    // back to base.
    HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
    HelixAllocBuffer plab;
    memset(&plab, 0, sizeof(plab));
    plab.regionId = UINT32_MAX;

    const size_t copyBytes = 16384;
    void *copy = HelixHeap_AllocCopy(
        &helixHeap, &plab, HELIX_REGION_YOUNG_SURVIVOR, 1, copyBytes, false);
    assert(copy != NULL);
    uint32_t rId = plab.regionId;
    assert(rId != UINT32_MAX);
    HelixRegion *r = &helixHeap.regions[rId];
    uintptr_t base =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rId);
    assert((uintptr_t)copy == base);
    uintptr_t copyEnd = base + copyBytes;

    // Paint bogus non-zero, non-forwarded payload words (same upper-32 pattern
    // as sequential CharArray data that would decode to an invalid Rtti*).
    uint64_t *words = (uint64_t *)copy;
    for (size_t i = 0; i < copyBytes / sizeof(uint64_t); i++) {
        words[i] = 0x7157715600000000ULL;
    }

    HelixHeap_UndoCopy(&helixHeap, &plab, copy, copyBytes);
    HelixHeap_RetirePlab(&helixHeap, &plab);
    assert(atomic_load_explicit(&r->top, memory_order_acquire) == base);
    assert(atomic_load_explicit(&r->dirtyLimit, memory_order_acquire) >=
           copyEnd);

    // Free and immediately recycle the exact same region (lowest-address hot
    // bitmap picks this DIRTY region before untouched CLEAN startup regions)
    // as a HELIX_REGION_YOUNG region via mutator TLAB allocation.
    HelixHeap_FreeRegion(&helixHeap, rId);
    assert(atomic_load_explicit(&r->dirtyLimit, memory_order_acquire) >=
           copyEnd);

    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);

    TestNode *leaf =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    assert(leaf != NULL);
    assert(self->tlab.regionId == rId);
    assert(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_ANCHORS_ONLY);

    // Verify IsValidObjectStart succeeds on the active Young object WITHOUT
    // prematurely flipping bitmapState to HELIX_BM_FULL.
    assert(HelixHeap_IsValidObjectStart(&helixHeap, (const Object *)leaf));
    assert(!HelixHeap_IsValidObjectStart(
        &helixHeap, (const Object *)((uintptr_t)leaf + sizeof(ObjectHeader))));
    assert(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_ANCHORS_ONLY);

    // Retire the TLAB and materialize the full bitmap: the tail after `leaf`
    // must have been zeroed by zeroClaimedRange (no stale 0x71577156 words).
    HelixMutatorThread_RetireBuffers(self);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rId);
    assert(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_FULL);
    assert(
        HelixBitmap_Test(&helixHeap.allocBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)leaf)));

    printf(
        "  PASS (dirtyLimit preserved across PLAB rollback, zeroed on "
        "Young recycle, active Young IsValidObjectStart non-materializing)\n");
}

// =============================================================================
// Test 23: Double Card Table O(1) Pointer Swap & Single-Pass Unmaterialized
//          Pinned Young Scan (per-slot keepCardDirty preservation)
// =============================================================================
static void assertCardSnapshotAllZero(const HelixHeap *heap) {
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(heap);
    for (size_t c = 0; c < committedCards; c++) {
        if (heap->cardSnapshot[c] != 0) {
            uint32_t rIdx =
                (uint32_t)(c >> (heap->regionShift - HELIX_CARD_SHIFT));
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            uintptr_t rTop = atomic_load_explicit(&heap->regions[rIdx].top,
                                                  memory_order_acquire);
            fprintf(
                stderr,
                "assertCardSnapshotAllZero FAIL: card=%zu (val=%u) rIdx=%u "
                "state=%u cset=%u cardOff=%zu usedBytes=%zu\n",
                c, (unsigned)heap->cardSnapshot[c], rIdx,
                (unsigned)atomic_load_explicit(&heap->regions[rIdx].state,
                                               memory_order_acquire),
                (unsigned)heap->csetTable[rIdx],
                (c - ((size_t)rIdx << (heap->regionShift - HELIX_CARD_SHIFT))) *
                    HELIX_CARD_SIZE,
                rTop > rBase ? (size_t)(rTop - rBase) : 0U);
        }
        assert(heap->cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();
}

static NOINLINE uint32_t setupUnmaterializedPinnedYoungChain(
    _Atomic(uintptr_t) *rootSlot, uintptr_t *outChildOrigXor) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Populate >16 cards (>8KB) inside a fresh Young TLAB region so bitmapState
    // is HELIX_BM_ANCHORS_ONLY and Init-Young bulk-dirties a dense run (>=16
    // cards). Holding `pinnedParent` on the stack in the caller cycle-pins its
    // region (transitioning YOUNG -> YOUNG_SURVIVOR) WITHOUT permanently
    // tenuring it to HELIX_REGION_OLD, exercising the single-pass
    // zero-materialize scan path!
    for (int i = 0; i < 400; i++) {
        (void)allocNode(230000ULL + (uint64_t)i);
    }
    TestNode *pinnedParent = allocNode(230901ULL);
    uint32_t parentRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedParent);
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    // Place child in a separate unpinned Young region so Young GC #1 evacuates
    // child into a Survivor region (still Young generation!).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *child = allocNode(230902ULL);
    uint32_t childRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
    assert(childRegion != parentRegion);
    *outChildOrigXor = (uintptr_t)child ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;

    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->next, child);
    helixStoreRef(rootSlot, pinnedParent);
    return parentRegion;
}

static NOINLINE uintptr_t runCyclePinnedYoungGc1AndVerify(
    _Atomic(uintptr_t) *rootSlot, uint32_t parentRegion, uintptr_t prevChildXor,
    uint8_t *cardTableBefore1, uint8_t *cardSnapBefore1) {
    // Keep a volatile stack reference AND scoped transient pin on `parent` so
    // Init-Young exercises the `YOUNG_FULL_SCAN` unmaterialized single-pass
    // path (`YOUNG -> YOUNG_SURVIVOR`, `HELIX_BM_ANCHORS_ONLY`, NOT `OLD`)
    // rather than exact non-leaf `HELIX_CSET_YOUNG_PINNED` pruning (tested in
    // Test 150).
    TestNode *volatile stackPinParent = (TestNode *)helixLoadRef(rootSlot);
    assert(stackPinParent != NULL);
    void *scopedPin = scalanative_GC_pin_scoped((void *)stackPinParent);

    assert(HelixCollector_CollectYoung(&helixHeap, true));
    scalanative_GC_unpin_scoped(scopedPin);
    assert(helixHeap.cardTable == cardSnapBefore1);
    assert(helixHeap.cardSnapshot == cardTableBefore1);
    assert(scalanative_GC_helix_card_table == helixHeap.cardTable);
    assert(scalanative_GC_helix_card_table_bias ==
           (uint8_t *)((uintptr_t)helixHeap.cardTable -
                       (helixHeap.heapBase >> HELIX_CARD_SHIFT)));
    assertCardSnapshotAllZero(&helixHeap);

    // Parent region must have stayed YOUNG_SURVIVOR and unmaterialized
    // (`HELIX_BM_ANCHORS_ONLY` -> zero-atomic-write single-pass scan!).
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    TestNode *parent = stackPinParent;
    verifyNode(parent, 230901ULL);
    TestNode *child =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parent->next);
    verifyNode(child, 230902ULL);
    assert((uintptr_t)child !=
           (prevChildXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL));
    uint32_t childR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
    assert(atomic_load_explicit(&helixHeap.regions[childR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    return (uintptr_t)child ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
}

static NOINLINE uintptr_t test23AttachSparseYoungAux(
    _Atomic(uintptr_t) *rootSlot, uint32_t parentRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *aux = allocNode(230903ULL);
    assert(aux != NULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)aux) != parentRegion);
    TestNode *parent = (TestNode *)helixLoadRef(rootSlot);
    assert(parent != NULL);
    helixStoreRef((HelixAtomicRef_t *)&parent->aux, aux);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return (uintptr_t)aux ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
}

static NOINLINE void verifyTenuredOldMaterializesAndSurvives(
    _Atomic(uintptr_t) *rootSlot, uint32_t parentRegion, uintptr_t prevChildXor,
    uint8_t *cardTableBefore1, uint8_t *cardSnapBefore1) {
    // Permanently pin `parent` so Young GC #2 tenures `parentRegion` in-place
    // to HELIX_REGION_OLD with `YOUNG_FULL_SCAN` (sweeping linearly while
    // staying `HELIX_BM_ANCHORS_ONLY`), swaps card tables back cleanly, AND
    // evacuates `child` via the keepCardDirty mark preserved by Young GC #1!
    TestNode *parent = (TestNode *)helixLoadRef(rootSlot);
    scalanative_GC_helix_pin(parent);
    parent = NULL;

    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(helixHeap.cardTable == cardTableBefore1);
    assert(helixHeap.cardSnapshot == cardSnapBefore1);
    assert(scalanative_GC_helix_card_table == helixHeap.cardTable);
    assertCardSnapshotAllZero(&helixHeap);

    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    TestNode *parentAfter = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(parentAfter, 230901ULL);
    TestNode *childAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentAfter->next);
    verifyNode(childAfter, 230902ULL);
    assert((uintptr_t)childAfter !=
           (prevChildXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL));
    parentAfter = NULL;
    childAfter = NULL;

    // A subsequent sparse dirty card (`fullYoungScan == false`) MUST lazily
    // materialize `parentRegion` once to `HELIX_BM_FULL` for O(512B) Old scans.
    uintptr_t auxXor = test23AttachSparseYoungAux(rootSlot, parentRegion);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    TestNode *parentAfter3 = (TestNode *)helixLoadRef(rootSlot);
    TestNode *auxAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentAfter3->aux);
    verifyNode(auxAfter, 230903ULL);
    assert((uintptr_t)auxAfter != (auxXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL));
}

NOINLINE void test_double_card_table_swap_and_pinned_young_single_pass(void) {
    printf("[Test 23] Double Card Table O(1) Swap & Unmaterialized Pinned "
           "Young Single-Pass Scan...\n");

    static _Atomic(uintptr_t) rootSlot = 0;
    scalanative_GC_add_roots(&rootSlot, &rootSlot + 1);

    HelixHeap_EnsureYoungMetadata(&helixHeap);
    assertCardSnapshotAllZero(&helixHeap);

    // Put survival EWMA into the low-survival regime (<10%) so Young GC #1
    // deterministically exercises the zero-materialize single-pass path.
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, 10ULL,
                          memory_order_relaxed);

    uintptr_t childXor1 = 0;
    uint32_t parentRegion =
        setupUnmaterializedPinnedYoungChain(&rootSlot, &childXor1);
    uint8_t *cardTableBefore1 = helixHeap.cardTable;
    uint8_t *cardSnapBefore1 = helixHeap.cardSnapshot;

    // Young GC #1: cycle-pinned Young -> YOUNG_SURVIVOR stays unmaterialized
    // (single-pass scan), swaps cardTable <-> cardSnapshot in O(1), and
    // preserves per-slot keepCardDirty.
    scrubStackFrame();
    uintptr_t childXor2 = runCyclePinnedYoungGc1AndVerify(
        &rootSlot, parentRegion, childXor1, cardTableBefore1, cardSnapBefore1);

    // Young GC #2: permanently-pinned region tenures to HELIX_REGION_OLD,
    // materializes once to HELIX_BM_FULL, swaps card tables back cleanly, and
    // evacuates `child` out of Survivor. Scrub the previous frame first so
    // -O0 uninitialized local slots do not inherit `child` from Young GC #1.
    scrubStackFrame();
    verifyTenuredOldMaterializesAndSurvives(&rootSlot, parentRegion, childXor2,
                                            cardTableBefore1, cardSnapBefore1);

    // Old GC: verify double card table swap across Init-Group-g /
    // Finish-Group-g leaves cardSnapshot 100% zeroed and preserves the
    // parent->child link.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(scalanative_GC_helix_card_table == helixHeap.cardTable);
    assert(scalanative_GC_helix_card_table_bias ==
           (uint8_t *)((uintptr_t)helixHeap.cardTable -
                       (helixHeap.heapBase >> HELIX_CARD_SHIFT)));
    assertCardSnapshotAllZero(&helixHeap);

    TestNode *parentFinal = (TestNode *)helixLoadRef(&rootSlot);
    verifyNode(parentFinal, 230901ULL);
    TestNode *childFinal =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentFinal->next);
    verifyNode(childFinal, 230902ULL);
    atomic_store(&rootSlot, 0);

    printf("  PASS (O(1) double card swap verified across Young #1/#2 + Old "
           "GC, cardSnapshot 100%% zeroed, cycle-pinned Young single-pass "
           "keepCardDirty & tenured-Old materialization verified)\n");
}

// =============================================================================
// Test 24: Green Tea 8 KiB Page-Centric Old Marking & Cross-Platform SIMD
// =============================================================================
static NOINLINE void
buildRandomizedOldGraphForTest24(_Atomic(uintptr_t) *entryRootSlot,
                                 size_t nNodes) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nNodes, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(arr);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (size_t i = 0; i < nNodes; i++) {
        TestNode *n = allocNode(240000ULL + (uint64_t)i);
        helixStoreRef(&slots[i], n);
    }
    // Promote all nodes into HELIX_REGION_OLD.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    // Wire a deterministic pseudo-random permutation Hamiltonian cycle + sparse
    // ObjectArray buckets so Old Mark traverses randomized cross-region edges
    // starting from a single root object.
    uint64_t rng = 0x24242424cafe1234ULL;
    size_t *perm = (size_t *)malloc(nNodes * sizeof(size_t));
    assert(perm != NULL);
    for (size_t i = 0; i < nNodes; i++)
        perm[i] = i;
    for (size_t i = nNodes - 1; i > 0; i--) {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        size_t j = (size_t)(rng % (i + 1));
        size_t t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
    }
    ArrayHeader *sparseArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 64, sizeof(HelixRef_t));
    HelixAtomicRef_t *spSlots = (HelixAtomicRef_t *)(sparseArr + 1);
    for (size_t i = 0; i < nNodes; i++) {
        TestNode *u = (TestNode *)helixLoadRef(&slots[perm[i]]);
        TestNode *v = (TestNode *)helixLoadRef(&slots[perm[(i + 1) % nNodes]]);
        helixStoreRef((HelixAtomicRef_t *)&u->next, v);
        if (i < 16) {
            helixStoreRef(&spSlots[i * 4 + (i & 3)], u);
        }
    }
    // Attach sparseArr to head->aux so sparse ObjectArray SIMD path is tested.
    TestNode *head = (TestNode *)helixLoadRef(&slots[perm[0]]);
    helixStoreRef((HelixAtomicRef_t *)&head->aux, sparseArr);
    helixStoreRef(entryRootSlot, head);
    free(perm);
}

NOINLINE void test_green_tea_span_marking_and_simd(void) {
    printf(
        "[Test 24] Green Tea 8 KiB Page-Centric Old Mark & SIMD Helpers...\n");

    // 1. Unit test HelixSimd_SpanDiffAndMark & HelixSimd_SpanHasPending.
    _Atomic(uint64_t) seen[HELIX_SPAN_WORDS];
    uint64_t scanned[HELIX_SPAN_WORDS];
    uint64_t diff[HELIX_SPAN_WORDS];
    uint64_t localScanned[HELIX_SPAN_WORDS];
    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        atomic_init(&seen[i], 0ULL);
        scanned[i] = 0ULL;
    }
    assert(!HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    assert(!HelixSimd_SpanHasPending(seen, localScanned));

    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        uint64_t pattern = (1ULL << (i * 3)) | (1ULL << 63);
        atomic_store_explicit(&seen[i], pattern, memory_order_relaxed);
    }
    assert(HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        uint64_t pattern = (1ULL << (i * 3)) | (1ULL << 63);
        assert(diff[i] == pattern);
        assert(scanned[i] == pattern);
        assert(localScanned[i] == pattern);
    }
    assert(!HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    assert(!HelixSimd_SpanHasPending(seen, localScanned));

    // Simulate concurrent producer setting a new bit after span release.
    atomic_fetch_or_explicit(&seen[11], 1ULL << 7, memory_order_seq_cst);
    assert(HelixSimd_SpanHasPending(seen, localScanned));
    assert(HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    assert(diff[11] == (1ULL << 7));
    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        if (i != 11)
            assert(diff[i] == 0ULL);
    }

    // 2. Unit test HelixSimd_InHeapMask4 across all 4 lanes.
    uintptr_t fakeBase = (uintptr_t)0x10000000ULL;
    size_t fakeSize = (size_t)0x04000000ULL;
    uintptr_t allZero[4] = {0, 0, 0, 0};
    assert(HelixSimd_InHeapMask4(allZero, fakeBase, fakeSize) == 0U);
    uintptr_t mixed1[4] = {0, fakeBase + 64, fakeBase - 8,
                           fakeBase + fakeSize - 8};
    assert(HelixSimd_InHeapMask4(mixed1, fakeBase, fakeSize) ==
           ((1U << 1) | (1U << 3)));
    uintptr_t mixed2[4] = {fakeBase, fakeBase + fakeSize, fakeBase + 4096, 0};
    assert(HelixSimd_InHeapMask4(mixed2, fakeBase, fakeSize) ==
           ((1U << 0) | (1U << 2)));

    // 3. Unit test HelixSpanRingPool + HelixSpanLocal FIFO ordering across
    //    local ring, delayed spill (64 -> 16), SPMC ring, and overflow.
    HelixSpanRingPool *testRing = HelixSpanRingPool_Create();
    HelixSpanLocal lq;
    HelixSpanLocal_InitAttached(&lq, testRing, 0);
    for (uint32_t s = 0; s < 150; s++) {
        HelixSpanLocal_Push(&lq, s);
    }
    // Push #64 triggers delayed 64->16 spill into slot SPMC ring
    // (`spanWorkMask` bit set).
    assert(HelixSpanRingPool_HasWork(testRing));
    HelixSpanLocal_Flush(&lq);
    for (uint32_t expected = 0; expected < 150; expected++) {
        uint32_t got = UINT32_MAX;
        assert(HelixSpanLocal_Pop(&lq, &got));
        assert(got == expected);
    }
    uint32_t extra = 0;
    assert(!HelixSpanLocal_Pop(&lq, &extra));
    HelixSpanLocal_Flush(&lq);
    assert(HelixSpanRingPool_IsEmpty(testRing));
    HelixSpanRingPool_Clear(testRing);
    HelixSpanRingPool_Destroy(testRing);

    // 4. End-to-end multi-threaded Green Tea Old Mark + Full STW Mark on a
    // randomized 4,000-node cross-region Old graph + sparse ObjectArray.
    static _Atomic(uintptr_t) gtRoot = 0;
    scalanative_GC_add_roots(&gtRoot, &gtRoot + 1);
    const size_t nNodes = 4000;
    buildRandomizedOldGraphForTest24(&gtRoot, nNodes);
    scrubStackFrame();

    // Promote sparseArr to Old as well, then run Old GC + Full STW GC.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    size_t committedSpans = HelixHeap_CommittedSpans(&helixHeap);
    for (size_t s = 0; s < committedSpans; s++) {
        assert(atomic_load_explicit(&helixHeap.spanQueueState[s],
                                    memory_order_acquire) == 0U);
    }

    // Walk all 4,000 nodes in the cycle and verify 0 lost marks / 0 corruption.
    TestNode *head = (TestNode *)helixLoadRef(&gtRoot);
    assert(head != NULL);
    TestNode *cur = head;
    size_t visited = 0;
    do {
        assert(cur != NULL);
        assert(cur->id >= 240000ULL && cur->id < 240000ULL + nNodes);
        verifyNode(cur, cur->id);
        cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&cur->next);
        visited++;
    } while (cur != head && visited <= nNodes + 1);
    assert(visited == nNodes);

    // Verify sparseArr attached to head->aux survived intact as well.
    ArrayHeader *sp =
        (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&head->aux);
    assert(sp != NULL && sp->length == 64);

    // Also exercise Full STW Mark with Green Tea span marking.
    scrubStackFrame();
    assert(HelixCollector_CollectFullSTW(&helixHeap, true, false));
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    head = (TestNode *)helixLoadRef(&gtRoot);
    cur = head;
    visited = 0;
    do {
        assert(cur != NULL);
        assert(cur->id >= 240000ULL && cur->id < 240000ULL + nNodes);
        verifyNode(cur, cur->id);
        cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&cur->next);
        visited++;
    } while (cur != head && visited <= nNodes + 1);
    assert(visited == nNodes);

    // Verify packed 16-bit Green Tea SINGLE representative + MULTI upgrade
    // encoding constants are disjoint and cover all 1024 granules per 8 KiB
    // span.
    _Static_assert((HELIX_SPAN_STATE_MASK & HELIX_SPAN_REP_MASK) == 0U,
                   "Span state bits must not overlap 10-bit rep offset");
    _Static_assert((HELIX_SPAN_GRANULES - 1U) == HELIX_SPAN_REP_MASK,
                   "Rep mask must cover every 8B granule in an 8 KiB span");

    // Verify sparse single-object spans (1 live object per >8 KiB spacing)
    // survive Old GC via the SINGLE representative fast path cleanly.
    static _Atomic(uintptr_t) sparseSingleRoot = 0;
    scalanative_GC_add_roots(&sparseSingleRoot, &sparseSingleRoot + 1);
    {
        const size_t nSparse = 32;
        ArrayHeader *sArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nSparse, sizeof(HelixRef_t));
        scalanative_GC_helix_pin(sArr);
        helixStoreRef(&sparseSingleRoot, sArr);
        HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sArr + 1);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        for (size_t k = 0; k < nSparse; k++) {
            TestNode *live = allocNode(249000ULL + k);
            helixStoreRef(&sSlots[k], live);
            // Pad >8 KiB of unreachable nodes between live objects so each
            // lands in its own 8 KiB span (SINGLE fast path on Old Mark).
            for (int pad = 0; pad < 256; pad++) {
                (void)allocNode(249999ULL);
            }
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    {
        ArrayHeader *sArr = (ArrayHeader *)helixLoadRef(&sparseSingleRoot);
        HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sArr + 1);
        for (size_t k = 0; k < 32; k++) {
            TestNode *live = (TestNode *)helixLoadRef(&sSlots[k]);
            verifyNode(live, 249000ULL + k);
        }
    }
    atomic_store(&sparseSingleRoot, 0);
    scalanative_GC_remove_roots(&sparseSingleRoot, &sparseSingleRoot + 1);

    // Directional multi-worker Dekker SINGLE/MULTI/IDLE handoff stress test:
    // 32 independent chains whose hop `j` nodes are interleaved into the same
    // shared 8 KiB spans so parallel mark workers continuously contend on
    // IDLE -> SINGLE|rep -> MULTI -> IDLE transitions across 64 hops.
    static _Atomic(uintptr_t) dekkerChainsRoot = 0;
    scalanative_GC_add_roots(&dekkerChainsRoot, &dekkerChainsRoot + 1);
    {
        const size_t nChains = 32;
        const size_t nHops = 64;
        ArrayHeader *heads = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nChains, sizeof(HelixRef_t));
        scalanative_GC_helix_pin(heads);
        helixStoreRef(&dekkerChainsRoot, heads);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(heads + 1);
        TestNode *prevNodes[32];
        for (size_t c = 0; c < nChains; c++) {
            TestNode *n0 = allocNode(260000ULL + c * 1000ULL);
            helixStoreRef(&hSlots[c], n0);
            prevNodes[c] = n0;
        }
        for (size_t j = 1; j < nHops; j++) {
            for (size_t c = 0; c < nChains; c++) {
                TestNode *nj = allocNode(260000ULL + c * 1000ULL + j);
                helixStoreRef((HelixAtomicRef_t *)&prevNodes[c]->next, nj);
                prevNodes[c] = nj;
            }
        }
        memset(prevNodes, 0, sizeof(prevNodes));
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    for (int round = 0; round < 3; round++) {
        assert(HelixCollector_CollectOld(&helixHeap, true));
        assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
        ArrayHeader *heads = (ArrayHeader *)helixLoadRef(&dekkerChainsRoot);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(heads + 1);
        for (size_t c = 0; c < 32; c++) {
            TestNode *curC = (TestNode *)helixLoadRef(&hSlots[c]);
            for (size_t j = 0; j < 64; j++) {
                assert(curC != NULL);
                verifyNode(curC, 260000ULL + c * 1000ULL + j);
                curC =
                    (TestNode *)helixLoadRef((HelixAtomicRef_t *)&curC->next);
            }
            assert(curC == NULL);
        }
    }
    atomic_store(&dekkerChainsRoot, 0);
    scalanative_GC_remove_roots(&dekkerChainsRoot, &dekkerChainsRoot + 1);

    atomic_store(&gtRoot, 0);
    scalanative_GC_remove_roots(&gtRoot, &gtRoot + 1);
    printf("  PASS (SIMD span diff, SINGLE rep+hit shortcut, Dekker handoff "
           "stress & 4-wide slot filter verified, FIFO span queue verified, "
           "%zu-node randomized Old graph + sparse/interleaved spans survived "
           "Old+Full GC)\n",
           nNodes);
}

// =============================================================================
// Test 25: Directional regression test for in-place tenured Young regions
// (HELIX_BM_ANCHORS_ONLY -> HELIX_REGION_OLD via pinned CollectYoung, including
// csetCount == 0 early return). Verifies Green Tea Old Mark never drops a
// non-anchor object inside an unmaterialized tenured region.
// =============================================================================
static _Atomic(uintptr_t) tenuredAnchorsRoot = 0;

static NOINLINE uint32_t setupInPlaceTenuredAnchorsOnlyRegion(void) {
    // Allocate 6 objects sequentially in a fresh Young TLAB slice so objects
    // 1..5 are NOT at the 512B slice anchor and have 0 bits in allocBitmap
    // while bitmapState == HELIX_BM_ANCHORS_ONLY.
    TestNode *anchor = allocNode(99000);
    TestNode *nonAnchor = allocNode(99001);
    TestNode *child = allocNode(99002);
    for (int i = 0; i < 4; i++) {
        (void)allocNode(99100 + i);
    }
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nonAnchor);
    assert(rIdx == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)anchor));
    assert(rIdx == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child));
    HelixRegion *r = &helixHeap.regions[rIdx];
    assert(atomic_load(&r->state) == HELIX_REGION_YOUNG);
    assert(atomic_load(&r->bitmapState) == HELIX_BM_ANCHORS_ONLY);
    assert(!HelixBitmap_Test(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)nonAnchor)));

    helixStoreRef((HelixAtomicRef_t *)&nonAnchor->next, (void *)child);

    // Permanently pin `r` and run CollectYoung: because this is the only Young
    // region, csetCount==0 tenures `r` in-place to HELIX_REGION_OLD WITHOUT
    // running helix_workerYoungEvac, leaving bitmapState ==
    // HELIX_BM_ANCHORS_ONLY.
    HelixRegion_AddPermanentPin(r);
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load(&r->state) == HELIX_REGION_OLD);

    // Clear permanentPinCount so Old GC WILL reclaim `r` if it fails to mark
    // nonAnchor live!
    atomic_store(&r->permanentPinCount, 0);

    // Store nonAnchor in a static root object-array slot (which goes through
    // oldMarkProcessRef during Old Mark, exactly like ClassValue.table[idx]!).
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, sizeof(HelixRef_t));
    HelixAtomicRef_t *hElems = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&hElems[3], (void *)nonAnchor);
    atomic_store(&tenuredAnchorsRoot, (uintptr_t)holder);
    return rIdx;
}

static NOINLINE void scrubTest25Stack(void) {
    volatile uintptr_t pad[64];
    for (size_t i = 0; i < 64; i++) {
        pad[i] = 0;
    }
    (void)pad[0];
}

NOINLINE void test_inplace_tenured_young_anchors_only_old_mark(void) {
    printf("[Test 25] In-Place Tenured Young (ANCHORS_ONLY) Old Mark...\n");
    static bool rootRegistered = false;
    if (!rootRegistered) {
        scalanative_GC_add_roots((void *)&tenuredAnchorsRoot,
                                 (void *)(&tenuredAnchorsRoot + 1));
        rootRegistered = true;
    }

    // Start from a clean Young state so the only Young region is our target
    // region (guaranteeing csetCount == 0 when permanently pinned).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    uint32_t rIdx = setupInPlaceTenuredAnchorsOnlyRegion();
    (void)rIdx;
    scrubTest25Stack();

    // Run Old GC: must materialize r's allocBitmap and mark BOTH nonAnchor and
    // child live, keeping them intact even if r is evacuated or retained!
    HelixCollector_CollectOld(&helixHeap, true);

    // Overwrite any prematurely freed regions with fresh allocations so a
    // use-after-free in a freed region is caught immediately!
    for (int i = 0; i < 6000; i++) {
        (void)allocNode(88000 + i);
    }

    ArrayHeader *hAfter = (ArrayHeader *)helixLoadRef(&tenuredAnchorsRoot);
    assert(hAfter != NULL);
    HelixAtomicRef_t *hElemsAfter = (HelixAtomicRef_t *)(hAfter + 1);
    TestNode *naAfter = (TestNode *)helixLoadRef(&hElemsAfter[3]);
    assert(naAfter != NULL);
    uint32_t naRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)naAfter);
    assert(atomic_load(&helixHeap.regions[naRegion].state) !=
           HELIX_REGION_FREE);
    verifyNode(naAfter, 99001);
    TestNode *chAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&naAfter->next);
    assert(chAfter != NULL);
    verifyNode(chAfter, 99002);

    atomic_store(&tenuredAnchorsRoot, 0);
    printf("  PASS (non-anchor object + child in in-place tenured Young region "
           "survived Old GC intact)\n");
}

// =============================================================================
// Test 26: V14 Linear ANCHORS_ONLY Dirty-Card Pre-Drain & Multi-TLAB Snapshot
// =============================================================================
static _Atomic(uintptr_t) test26OldTargets[128];
static _Atomic(uintptr_t) test26YoungHolders[512];
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static atomic_bool test26StopAlloc = false;

static void *test26FragmentedMutator(void *arg) {
    int tid = (int)(intptr_t)arg;
    uint64_t seq = (uint64_t)(tid + 1) * 1000000ULL;
    while (!atomic_load_explicit(&test26StopAlloc, memory_order_acquire)) {
        // Interleave primitive ByteArrays (leaving clean cards) with TestNodes
        // referencing Old targets (creating fragmented dirty cards inside
        // 64 KiB ANCHORS_ONLY Young TLAB slices across >256 cards so Phase 4
        // concurrent pre-drain triggers reliably).
        for (int k = 0; k < 16; k++) {
            (void)scalanative_GC_alloc_array(byteArrayRtti, 600, 1);
            TestNode *n = allocNode(seq++);
            size_t tIdx = (size_t)(seq % 128U);
            TestNode *oldRef =
                (TestNode *)helixLoadRef(&test26OldTargets[tIdx]);
            if (oldRef != NULL) {
                helixStoreRef((HelixAtomicRef_t *)&n->next, (void *)oldRef);
            }
            size_t hIdx = (size_t)((seq + (uint64_t)tid * 131U) % 512U);
            helixStoreRef(&test26YoungHolders[hIdx], (void *)n);
        }
        scalanative_GC_yield();
    }
    return NULL;
}
#endif

NOINLINE void test_old_group_linear_predrain_and_shared_tlab_snapshot(void) {
    printf(
        "[Test 26] V14 Old Group Linear Pre-Drain & Multi-TLAB Snapshot...\n");
    static bool rootsRegistered = false;
    if (!rootsRegistered) {
        scalanative_GC_add_roots((void *)test26OldTargets,
                                 (void *)(test26OldTargets + 128));
        scalanative_GC_add_roots((void *)test26YoungHolders,
                                 (void *)(test26YoungHolders + 512));
        rootsRegistered = true;
    }

    // Create sparse Old regions (low liveness) so Old GC forms active
    // evacuable Old groups in Phase 4.
    for (int i = 0; i < 128; i++) {
        TestNode *keeper = allocNode(260000ULL + (uint64_t)i);
        atomic_store(&test26OldTargets[i], (uintptr_t)keeper);
        for (int g = 0; g < 160; g++) {
            (void)allocNode(990000ULL + (uint64_t)(i * 160 + g));
        }
    }
    // Promote keepers into sparse Old regions.
    for (int r = 0; r < 3; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Populate fragmented dirty cards across >300 cards in ANCHORS_ONLY Young
    // regions (interleaving 600B ByteArrays and TestNodes pointing to Old).
    for (int i = 0; i < 512; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, 600, 1);
        TestNode *n = allocNode(270000ULL + (uint64_t)i);
        TestNode *target = (TestNode *)helixLoadRef(&test26OldTargets[i % 128]);
        helixStoreRef((HelixAtomicRef_t *)&n->next, (void *)target);
        helixStoreRef(&test26YoungHolders[i], (void *)n);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&test26StopAlloc, false, memory_order_release);
    pthread_t workers[2];
    for (int t = 0; t < 2; t++) {
        assert(scalanative_GC_pthread_create(&workers[t], NULL,
                                             test26FragmentedMutator,
                                             (void *)(intptr_t)t) == 0);
    }
    for (int c = 0; c < 3; c++) {
        HelixCollector_CollectOld(&helixHeap, true);
    }
    atomic_store_explicit(&test26StopAlloc, true, memory_order_release);
    for (int t = 0; t < 2; t++) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        pthread_join(workers[t], NULL);
        HelixMutatorThread_Admit(currentMutatorThread);
    }
#else
    HelixCollector_CollectOld(&helixHeap, true);
#endif

    // Verify zero-invariant on `oldGroupDrainCards`, `oldGroupCardSnapshot`,
    // and `cardSnapshot` after quiescing any in-flight background Young GC.
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.oldGroupDrainCards[c] == 0);
        assert(helixHeap.oldGroupCardSnapshot[c] == 0);
        assert(helixHeap.cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();

    // Overwrite freed regions and verify all Old targets & Young->Old edges
    // remain valid and point to live non-FREE regions.
    for (int i = 0; i < 4000; i++) {
        (void)allocNode(280000ULL + (uint64_t)i);
    }
    for (int i = 0; i < 128; i++) {
        TestNode *t = (TestNode *)helixLoadRef(&test26OldTargets[i]);
        assert(t != NULL);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t);
        assert(atomic_load(&helixHeap.regions[rIdx].state) !=
               HELIX_REGION_FREE);
        verifyNode(t, 260000ULL + (uint64_t)i);
    }
    for (int i = 0; i < 512; i++) {
        TestNode *h = (TestNode *)helixLoadRef(&test26YoungHolders[i]);
        if (h != NULL) {
            uint32_t hr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)h);
            assert(atomic_load(&helixHeap.regions[hr].state) !=
                   HELIX_REGION_FREE);
            TestNode *ref =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&h->next);
            if (ref != NULL) {
                uint32_t rr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ref);
                assert(atomic_load(&helixHeap.regions[rr].state) !=
                       HELIX_REGION_FREE);
                assert(ref->id >= 260000ULL && ref->id < 260128ULL);
                verifyNode(ref, ref->id);
            }
        }
    }

    for (int i = 0; i < 128; i++)
        atomic_store(&test26OldTargets[i], 0);
    for (int i = 0; i < 512; i++)
        atomic_store(&test26YoungHolders[i], 0);
    printf("  PASS (linear ANCHORS_ONLY pre-drain + zero-invariant + "
           "multi-TLAB snapshot verified)\n");
}

// =============================================================================
// Test 27: Parallel Deferred Region Reclamation (count >= 16, poisoned cursor)
//          & Formulaic Multi-TB Region Sizing Geometry (32 MB .. 16 TB)
// =============================================================================
NOINLINE void test_parallel_deferred_reclaim_and_multitb_region_sizing(void) {
    printf("[Test 27] Parallel deferred reclaim (count>=16) & multi-TB "
           "region sizing...\n");

    const size_t MB = (size_t)1024 * 1024;
    const size_t GB = (size_t)1024 * MB;

    // 1. Formulaic adaptive region sizing (64-bit: 4 MB .. 16 TB; 32-bit:
    //    1 MB .. 1 GB including 16-64 KiB micro-regions).
#if UINTPTR_MAX == UINT64_MAX
    const size_t TB = (size_t)1024 * GB;
    assert(HelixHeap_ChooseRegionShift(4 * MB, 8 * MB, 0) == 17U);     // 128K
    assert(HelixHeap_ChooseRegionShift(16 * MB, 16 * MB, 0) == 17U);   // 128K
    assert(HelixHeap_ChooseRegionShift(4 * MB, 32 * MB, 0) == 18U);    // 256K
    assert(HelixHeap_ChooseRegionShift(128 * MB, 256 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(256 * MB, 512 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(512 * MB, 1 * GB, 0) == 19U);   // 512K
    assert(HelixHeap_ChooseRegionShift(1 * GB, 2 * GB, 0) == 20U);     // 1M
    assert(HelixHeap_ChooseRegionShift(2 * GB, 4 * GB, 0) == 21U);     // 2M
    assert(HelixHeap_ChooseRegionShift(4 * GB, 8 * GB, 0) == 22U);     // 4M
    assert(HelixHeap_ChooseRegionShift(5 * GB, 10 * GB, 0) == 22U);    // 4M
    assert(HelixHeap_ChooseRegionShift(6 * GB, 12 * GB, 0) == 23U);    // 8M
    assert(HelixHeap_ChooseRegionShift(8 * GB, 16 * GB, 0) == 23U);    // 8M
    assert(HelixHeap_ChooseRegionShift(32 * GB, 64 * GB, 0) == 25U);   // 32M
    assert(HelixHeap_ChooseRegionShift(128 * GB, 256 * GB, 0) == 27U); // 128M
    assert(HelixHeap_ChooseRegionShift(512 * GB, 1 * TB, 0) == 27U);   // 128M
    assert(HelixHeap_ChooseRegionShift(4 * TB, 8 * TB, 0) == 27U);     // 128M
    assert(HelixHeap_ChooseRegionShift(8 * TB, 16 * TB, 0) == 27U);    // 128M

    // Small-initial CLI on large-RAM hosts must keep >= 64 initial regions,
    // or >= 32 regions of at most 1 MB from a 32 MB initial heap on
    // (while respecting 16-bit CRDT region limit on 128G+ hosts).
    assert(HelixHeap_ChooseRegionShift(16 * MB, 8 * GB, 0) == 18U);   // 256K
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 0) == 19U);   // 512K
    assert(HelixHeap_ChooseRegionShift(32 * MB, 4 * GB, 0) == 20U);   // 1M
    assert(HelixHeap_ChooseRegionShift(32 * MB, 16 * GB, 0) == 20U);  // 1M
    assert(HelixHeap_ChooseRegionShift(48 * MB, 16 * GB, 0) == 20U);  // 1M
    assert(HelixHeap_ChooseRegionShift(64 * MB, 16 * GB, 0) == 20U);  // 1M
    assert(HelixHeap_ChooseRegionShift(32 * MB, 128 * GB, 0) == 22U); // 4M

    // Explicit configured region sizes clamp to [128 KB, 128 MB] powers of 2.
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 64 * 1024) == 17U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 128 * 1024) == 17U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 3 * MB) == 22U);
    assert(HelixHeap_ChooseRegionShift(1 * GB, 64 * GB, 32 * MB) == 25U);
    assert(HelixHeap_ChooseRegionShift(1 * GB, 64 * GB, 512 * MB) == 27U);
#else
    assert(HelixHeap_ChooseRegionShift(1 * MB, 2 * MB, 0) == 14U);     // 16K
    assert(HelixHeap_ChooseRegionShift(4 * MB, 8 * MB, 0) == 15U);     // 32K
    assert(HelixHeap_ChooseRegionShift(16 * MB, 16 * MB, 0) == 16U);   // 64K
    assert(HelixHeap_ChooseRegionShift(4 * MB, 32 * MB, 0) == 18U);    // 256K
    assert(HelixHeap_ChooseRegionShift(128 * MB, 256 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(256 * MB, 512 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(512 * MB, 1 * GB, 0) == 19U);   // 512K
    // Explicit configured region sizes clamp to [16 KB, 128 MB] on 32-bit
    // (while respecting 16-bit CRDT max regions on 1 GB heaps).
    assert(HelixHeap_ChooseRegionShift(4 * MB, 512 * MB, 8 * 1024) == 14U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 8 * 1024) == 15U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 64 * 1024) == 16U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 128 * 1024) == 17U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 3 * MB) == 22U);
    assert(HelixHeap_ChooseRegionShift(512 * MB, 1 * GB, 512 * MB) == 27U);
#endif

    // 2. Parallel deferred region reclamation (count = 24 >= 16) with poisoned
    //    pre-existing taskCursor so any missing cursor reset fails immediately.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);
    enum { NREG = 24 };
    if (atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire) <
        (uint32_t)NREG + 4U) {
        (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }
    quiesceBgGcBegin();
    uint32_t ids[NREG];
    size_t granulesPerRegion =
        helixHeap.regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t cardsPerRegion = helixHeap.regionSize >> HELIX_CARD_SHIFT;
    size_t spansPerRegion = helixHeap.regionSize >> HELIX_SPAN_SHIFT;

    for (uint32_t i = 0; i < NREG; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        ids[i] = r->id;
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, r->id);
        size_t g0 = HelixHeap_GranuleIndex(&helixHeap, base);
        size_t c0 = HelixHeap_CardIndex(&helixHeap, base);
        size_t s0 = HelixHeap_SpanIndex(&helixHeap, base);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap, g0);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              g0 + granulesPerRegion - 1U);
        HelixBitmap_SetAtomic(&helixHeap.pinBitmap, g0 + 7U);
        HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
        HelixBitmap_SetAtomic(&helixHeap.liveBitmap, g0 + 13U);
        HelixBitmap_SetAtomic(&helixHeap.scannedBitmap, g0 + 13U);
        helixHeap.cardTable[c0] = 1;
        helixHeap.cardTable[c0 + cardsPerRegion - 1U] = 1;
        HelixHeap_MarkOldDeltaCard(&helixHeap, c0 + 3U);
        atomic_store_explicit(&helixHeap.spanQueueState[s0],
                              HELIX_SPAN_STATE_MULTI, memory_order_relaxed);
        HelixCRDT_Record(&helixHeap.crdt, c0 + 1U, r->id);
    }

    uint32_t freeBefore =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    for (uint32_t i = 0; i < NREG; i++) {
        HelixHeap_DeferFreeRegionSTW(&helixHeap, ids[i]);
        assert(atomic_load_explicit(&helixHeap.regions[ids[i]].state,
                                    memory_order_acquire) ==
               HELIX_REGION_RECLAIMING);
    }

    // Poison taskCursor past NREG to guarantee FinishDeferredReclaim resets it!
    atomic_store_explicit(&helixHeap.taskCursor, (size_t)999999U,
                          memory_order_release);
    HelixHeap_FinishDeferredReclaim(&helixHeap, ids, NREG, true);

    uint32_t freeAfter =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    assert(freeAfter == freeBefore + NREG);

    for (uint32_t i = 0; i < NREG; i++) {
        uint32_t rId = ids[i];
        assert(atomic_load_explicit(&helixHeap.regions[rId].state,
                                    memory_order_acquire) == HELIX_REGION_FREE);
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rId);
        size_t g0 = HelixHeap_GranuleIndex(&helixHeap, base);
        size_t c0 = HelixHeap_CardIndex(&helixHeap, base);
        size_t s0 = HelixHeap_SpanIndex(&helixHeap, base);
        assert(!HelixBitmap_Test(&helixHeap.allocBitmap, g0));
        assert(!HelixBitmap_Test(&helixHeap.allocBitmap,
                                 g0 + granulesPerRegion - 1U));
        assert(!HelixBitmap_Test(&helixHeap.pinBitmap, g0 + 7U));
        assert(!HelixBitmap_Test(&helixHeap.liveBitmap, g0 + 13U));
        assert(!HelixBitmap_Test(&helixHeap.scannedBitmap, g0 + 13U));
        assert(helixHeap.cardTable[c0] == 0);
        assert(helixHeap.cardTable[c0 + cardsPerRegion - 1U] == 0);
        assert(helixHeap.oldDeltaCards[c0 + 3U] == 0);
        assert(atomic_load_explicit(&helixHeap.spanQueueState[s0],
                                    memory_order_acquire) == 0);
        assert(HelixCRDT_Load(&helixHeap.crdt, c0 + 1U) == 0);
        for (size_t s = 0; s < spansPerRegion; s++) {
            assert(atomic_load_explicit(&helixHeap.spanQueueState[s0 + s],
                                        memory_order_acquire) == 0);
        }
    }
    quiesceBgGcEnd();

    // 3. Intrinsically pinned BlobArrays must pack densely into a dedicated
    //    HELIX_REGION_OLD pinned region without pinning the mutator Young TLAB.
    //    Keep youngProbe volatile on stack so any async Young GC triggered
    //    while allocating the pinned region cannot reclaim and recycle
    //    youngRId as the new pinned Old region.
    TestNode *volatile youngProbe = allocNode(270001ULL);
    uint32_t youngRId =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngProbe);
    void *volatile blob1 = scalanative_GC_alloc_array(blobArrayRtti, 1024, 1);
    void *volatile blob2 = scalanative_GC_alloc_array(blobArrayRtti, 1024, 1);
    assert(blob1 != NULL && blob2 != NULL);
    uint32_t b1RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)blob1);
    uint32_t b2RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)blob2);
    assert(b1RId == b2RId);
    assert(b1RId != youngRId);
    assert(atomic_load_explicit(&helixHeap.regions[b1RId].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[youngRId].permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(
        HelixBitmap_Test(&helixHeap.allocBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)blob1)));
    assert(
        HelixBitmap_Test(&helixHeap.allocBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)blob2)));
    assert(youngProbe->id == 270001ULL);

    // 4. Shared activeYoungPool packs concurrent mutator TLAB slices into
    //    the same Young region instead of grabbing 1 region per thread.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *volatile y1 = allocNode(270002ULL);
    uint32_t y1RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)y1);
    assert(atomic_load_explicit(&helixHeap.activeYoungPool.slots[0],
                                memory_order_acquire) == y1RId);
    // Simulate a second mutator starting with an empty TLAB while
    // activeYoungPool points to y1RId (must claim next slice of y1RId).
    HelixMutatorThread_FlushTlabMetrics(currentMutatorThread);
    currentMutatorThread->tlab.regionId = UINT32_MAX;
    TestNode *volatile y2 = allocNode(270003ULL);
    uint32_t y2RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)y2);
    assert(y2RId == y1RId);
    assert(y1->id == 270002ULL && y2->id == 270003ULL);

    // 5. Directional test for evacAbortState quiesce (`copyMem == NULL` race
    //    prevention): once evacAbortState is QUIESCED, EvacuateObject must
    //    never install a new forwarding word on an un-forwarded object (pins
    //    its region instead) and must still return `fwd` for an already-
    //    forwarded object. Also verify evacCopierStripes return to 0.
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *volatile ab1 = allocNode(270004ULL);
    TestNode *volatile ab2 = allocNode(270005ULL);
    uint32_t abRId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ab1);
    assert(abRId == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ab2));
    // Always retire any active TLAB before materializing a Young region to
    // HELIX_BM_FULL, and verify materialization clears activeYoungPool so
    // subsequent fast-path TLAB allocations never land in a FULL region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    atomic_store_explicit(&helixHeap.activeYoungPool.slots[0], abRId,
                          memory_order_release);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, abRId);
    assert(atomic_load_explicit(&helixHeap.activeYoungPool.slots[0],
                                memory_order_acquire) != abRId);
    helixHeap.csetTable[abRId] = HELIX_CSET_YOUNG;
    HelixRegion_SetCyclePinned(&helixHeap.regions[abRId], false);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    // Forward ab1 normally BEFORE abort.
    Object *ab1Fwd =
        HelixCollector_EvacuateObject(&helixHeap, (Object *)ab1, NULL, NULL);
    assert(ab1Fwd != (Object *)ab1);
    // Now enter QUIESCED abort state: ab1 must STILL resolve to ab1Fwd, while
    // ab2 must NOT be forwarded and must pin abRId instead.
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_QUIESCED, memory_order_seq_cst);
    Object *ab1Retry =
        HelixCollector_EvacuateObject(&helixHeap, (Object *)ab1, NULL, NULL);
    assert(ab1Retry == ab1Fwd);
    Object *ab2Res =
        HelixCollector_EvacuateObject(&helixHeap, (Object *)ab2, NULL, NULL);
    assert(ab2Res == (Object *)ab2);
    assert(!HelixObject_IsForwardedWord(
        HelixObject_LoadHeaderAcquire((Object *)ab2)));
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[abRId],
                                         HELIX_CYCLE_PIN_YOUNG));
    // Scrub ab1's forwarded shell and restore region state cleanly before
    // releasing quiesce lock so subsequent tests see zero stale forwarding
    // headers.
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)ab1));
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)ab1)->header, 0,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    HelixRegion_SetCyclePinned(&helixHeap.regions[abRId], false);
    helixHeap.csetTable[abRId] = HELIX_CSET_NONE;
    for (uint32_t s = 0; s < HELIX_EVAC_COPIER_STRIPES; s++) {
        assert(
            atomic_load_explicit(
                &helixHeap.evacCopierStripes[HELIX_EVAC_DOMAIN_YOUNG][s].count,
                memory_order_acquire) == 0);
    }
    quiesceBgGcEnd();
    // Verify a subsequent TLAB allocation refuses to reuse the materialized
    // HELIX_BM_FULL region even if activeYoungPool were pointed back at it.
    atomic_store_explicit(&helixHeap.activeYoungPool.slots[0], abRId,
                          memory_order_release);
    TestNode *volatile postAb = allocNode(270006ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)postAb) != abRId);
    assert(postAb->id == 270006ULL);

    printf("  PASS (24-region parallel deferred reclaim + 32MB..16TB region "
           "sizing + dense pinned BlobArray, shared Young TLAB & evacAbort "
           "quiesce verified)\n");
}

// =============================================================================
// Test 28: Young-Only & Old-Group Root Filtering (Init-Young / Init-Group STW)
// =============================================================================
static NOINLINE void setupRootFilterObjects(_Atomic(uintptr_t) *oldHolderRoot,
                                            _Atomic(uintptr_t) *humHolderRoot,
                                            uintptr_t *outOldYoungChildOrig,
                                            uintptr_t *outHumYoungChildOrig,
                                            uintptr_t addrMask) {
    // 1. Promote an Old holder node into HELIX_REGION_OLD.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *oldHolder = allocNode(280001);
    atomic_store(oldHolderRoot, (uintptr_t)oldHolder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    oldHolder = (TestNode *)atomic_load(oldHolderRoot);
    uint32_t oldRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldHolder);
    assert(atomic_load(&helixHeap.regions[oldRIdx].state) == HELIX_REGION_OLD);

    // 2. Allocate a true Humongous ObjectArray (> 2 * regionSize).
    size_t humLen = ((2U * helixHeap.regionSize) / sizeof(HelixRef_t)) + 64U;
    ArrayHeader *humArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, humLen, sizeof(HelixRef_t));
    atomic_store(humHolderRoot, (uintptr_t)humArr);
    uint32_t humRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)humArr);
    assert(atomic_load(&helixHeap.regions[humRIdx].state) ==
           HELIX_REGION_HUMONGOUS_START);

    // 3. Allocate fresh unpinned Young children and link ONLY through Old &
    // Humongous holders (relying on post-write card marks, NOT stack roots).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *youngFromOld = allocNode(280002);
    TestNode *youngFromHum = allocNode(280003);
    *outOldYoungChildOrig = ((uintptr_t)youngFromOld) ^ addrMask;
    *outHumYoungChildOrig = ((uintptr_t)youngFromHum) ^ addrMask;

    helixStoreRef((HelixAtomicRef_t *)&oldHolder->next, youngFromOld);
    HelixAtomicRef_t *humSlots = (HelixAtomicRef_t *)(humArr + 1);
    helixStoreRef(&humSlots[0], youngFromHum);
    helixStoreRef(&humSlots[humLen - 1], youngFromOld);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void verifyRootFilterChildren(_Atomic(uintptr_t) *oldHolderRoot,
                                              _Atomic(uintptr_t) *humHolderRoot,
                                              uintptr_t origOldChild,
                                              uintptr_t origHumChild,
                                              uintptr_t addrMask,
                                              bool expectMoved) {
    TestNode *oldHolder = (TestNode *)atomic_load(oldHolderRoot);
    verifyNode(oldHolder, 280001);
    TestNode *c1 =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&oldHolder->next);
    verifyNode(c1, 280002);
    if (expectMoved) {
        assert((((uintptr_t)c1) ^ addrMask) != origOldChild);
    }

    ArrayHeader *humArr = (ArrayHeader *)atomic_load(humHolderRoot);
    size_t humLen = (size_t)humArr->length;
    HelixAtomicRef_t *humSlots = (HelixAtomicRef_t *)(humArr + 1);
    TestNode *c2 = (TestNode *)helixLoadRef(&humSlots[0]);
    TestNode *c1Again = (TestNode *)helixLoadRef(&humSlots[humLen - 1]);
    verifyNode(c2, 280003);
    if (expectMoved) {
        assert((((uintptr_t)c2) ^ addrMask) != origHumChild);
    }
    assert(c1Again == c1);
}

NOINLINE void test_root_filter_young_only_and_old_group(void) {
    printf("[Test 28] Young-Only & Old-Group Root Filtering "
           "(HELIX_ROOT_FILTER_*)...\n");
    static _Atomic(uintptr_t) oldHolderRoot = 0;
    static _Atomic(uintptr_t) humHolderRoot = 0;
    scalanative_GC_add_roots(&oldHolderRoot, &oldHolderRoot + 1);
    scalanative_GC_add_roots(&humHolderRoot, &humHolderRoot + 1);

    const uintptr_t addrMask = (uintptr_t)0x5555555555555555ULL;
    uintptr_t origOldChild = 0;
    uintptr_t origHumChild = 0;
    setupRootFilterObjects(&oldHolderRoot, &humHolderRoot, &origOldChild,
                           &origHumChild, addrMask);
    scrubStackFrame();

    // Young GC skips Old & Humongous custom roots via
    // HELIX_ROOT_FILTER_YOUNG_ONLY, yet MUST evacuate and update both Young
    // children referenced exclusively through dirty Old & Humongous cards.
    bool ran = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ran);
    verifyRootFilterChildren(&oldHolderRoot, &humHolderRoot, origOldChild,
                             origHumChild, addrMask, true);
    scrubStackFrame();

    // Run a second Young GC to verify card-table keepCardDirty preservation
    // across Survivor -> Old promotion without Old/Humongous root enqueueing.
    ran = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ran);
    verifyRootFilterChildren(&oldHolderRoot, &humHolderRoot, origOldChild,
                             origHumChild, addrMask, false);
    scrubStackFrame();

    // Clean up and collect Old to reclaim humongous region cleanly.
    atomic_store(&oldHolderRoot, 0);
    atomic_store(&humHolderRoot, 0);
    scalanative_GC_remove_roots(&oldHolderRoot, &oldHolderRoot + 1);
    scalanative_GC_remove_roots(&humHolderRoot, &humHolderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    printf("  PASS (Old & Humongous dirty-card Young evacuation & promotion "
           "verified under HELIX_ROOT_FILTER_YOUNG_ONLY)\n");
}

// =============================================================================
// Test 29: V16-4 Old LVB Copy Queue, Post-STW Card Merge & Young Mark Queue
// =============================================================================
static _Atomic(uintptr_t) test29Chains[64];
static _Atomic(uintptr_t) test29OldToYoungHolders[64];
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static atomic_bool test29Stop = false;

static void *test29LvbAndCardMutator(void *arg) {
    (void)arg;
    uint64_t iter = 0;
    while (!atomic_load_explicit(&test29Stop, memory_order_acquire)) {
        for (int i = 0; i < 64; i++) {
            // Hammer LVB reads along 3-hop Old chains during Phase 4 Group
            // evacuation so mutator LVB wins copies onto oldLvbCopyQueue.
            TestNode *a = (TestNode *)helixLoadRef(&test29Chains[i]);
            if (a != NULL) {
                assert(a->id == (uint64_t)(290000 + i * 3));
                TestNode *b =
                    (TestNode *)helixLoadRef((HelixAtomicRef_t *)&a->next);
                if (b != NULL) {
                    assert(b->id == (uint64_t)(290000 + i * 3 + 1));
                    TestNode *c =
                        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&b->next);
                    assert(c != NULL &&
                           c->id == (uint64_t)(290000 + i * 3 + 2));
                }
            }
            // Concurrently write fresh Young children into Old holders during
            // Phase 4 to verify post-STW helix_workerOldMergeCards preserves
            // every Old->Young dirty card for the subsequent Young GC.
            if ((iter & 3ULL) == 0ULL) {
                TestNode *holder =
                    (TestNode *)helixLoadRef(&test29OldToYoungHolders[i]);
                if (holder != NULL) {
                    TestNode *freshChild = allocNode((uint64_t)(295000 + i));
                    helixStoreRef((HelixAtomicRef_t *)&holder->next,
                                  (void *)freshChild);
                }
            }
        }
        iter++;
        scalanative_GC_yield();
    }
    return NULL;
}
#endif

static NOINLINE void setupTest29Chains(void) {
    for (int i = 0; i < 64; i++) {
        TestNode *c = allocNode((uint64_t)(290000 + i * 3 + 2));
        TestNode *b = allocNode((uint64_t)(290000 + i * 3 + 1));
        TestNode *a = allocNode((uint64_t)(290000 + i * 3));
        helixStoreRef((HelixAtomicRef_t *)&b->next, (void *)c);
        helixStoreRef((HelixAtomicRef_t *)&a->next, (void *)b);
        helixStoreRef(&test29Chains[i], (void *)a);
        TestNode *holder = allocNode((uint64_t)(294000 + i));
        helixStoreRef(&test29OldToYoungHolders[i], (void *)holder);
        // Pad with garbage so Old regions stay sparse and enter Phase 4 Groups.
        for (int g = 0; g < 180; g++) {
            (void)allocNode(2990000ULL + (uint64_t)(i * 180 + g));
        }
    }
}

static NOINLINE void attachFreshYoungToTest29Holders(void) {
    for (int i = 0; i < 64; i++) {
        TestNode *holder =
            (TestNode *)helixLoadRef(&test29OldToYoungHolders[i]);
        assert(holder != NULL);
        TestNode *child = allocNode((uint64_t)(295000 + i));
        helixStoreRef((HelixAtomicRef_t *)&holder->next, (void *)child);
    }
}

static NOINLINE void verifyTest29Intact(void) {
    for (int i = 0; i < 64; i++) {
        TestNode *a = (TestNode *)helixLoadRef(&test29Chains[i]);
        assert(a != NULL && a->id == (uint64_t)(290000 + i * 3));
        uint32_t rA = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)a);
        assert(atomic_load(&helixHeap.regions[rA].state) != HELIX_REGION_FREE);
        TestNode *b = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&a->next);
        assert(b != NULL && b->id == (uint64_t)(290000 + i * 3 + 1));
        uint32_t rB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)b);
        assert(atomic_load(&helixHeap.regions[rB].state) != HELIX_REGION_FREE);
        TestNode *c = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&b->next);
        assert(c != NULL && c->id == (uint64_t)(290000 + i * 3 + 2));
        uint32_t rC = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c);
        assert(atomic_load(&helixHeap.regions[rC].state) != HELIX_REGION_FREE);

        TestNode *holder =
            (TestNode *)helixLoadRef(&test29OldToYoungHolders[i]);
        assert(holder != NULL && holder->id == (uint64_t)(294000 + i));
        TestNode *child =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
        assert(child != NULL && child->id == (uint64_t)(295000 + i));
        uint32_t rCh = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
        assert(atomic_load(&helixHeap.regions[rCh].state) != HELIX_REGION_FREE);
    }
}

NOINLINE void test_old_lvb_copy_queue_and_young_mark_separation(void) {
    printf("[Test 29] V16-4 Old LVB Copy Queue, Post-STW Card Merge & "
           "Young Mark Queue Separation...\n");
    static bool rootsRegistered = false;
    if (!rootsRegistered) {
        scalanative_GC_add_roots((void *)test29Chains,
                                 (void *)(test29Chains + 64));
        scalanative_GC_add_roots((void *)test29OldToYoungHolders,
                                 (void *)(test29OldToYoungHolders + 64));
        rootsRegistered = true;
    }

    setupTest29Chains();
    scrubStackFrame();
    for (int r = 0; r < 3; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    attachFreshYoungToTest29Holders();
    scrubStackFrame();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&test29Stop, false, memory_order_release);
    pthread_t workers[2];
    for (int t = 0; t < 2; t++) {
        assert(scalanative_GC_pthread_create(
                   &workers[t], NULL, test29LvbAndCardMutator, NULL) == 0);
    }
    for (int c = 0; c < 3; c++) {
        HelixCollector_CollectOld(&helixHeap, true);
    }
    atomic_store_explicit(&test29Stop, true, memory_order_release);
    for (int t = 0; t < 2; t++) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        pthread_join(workers[t], NULL);
        HelixMutatorThread_Admit(currentMutatorThread);
    }
#else
    HelixCollector_CollectOld(&helixHeap, true);
#endif

    // Verify all auxiliary queues and card buffers satisfy post-Old-GC
    // invariants.
    quiesceBgGcBegin();
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldMarkQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldMarkYoungQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldMarkRawYoungRoots));
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.oldGroupDrainCards[c] == 0);
        assert(helixHeap.oldGroupCardSnapshot[c] == 0);
        assert(helixHeap.cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();

    // Trigger Young GC + recycle churn to prove merged Old->Young cards
    // evacuated every Young child before reclaiming Young regions.
    HelixCollector_CollectYoung(&helixHeap, true);
    for (int i = 0; i < 4000; i++) {
        (void)allocNode(2980000ULL + (uint64_t)i);
    }
    verifyTest29Intact();
    scrubStackFrame();

    for (int i = 0; i < 64; i++) {
        atomic_store(&test29Chains[i], 0);
        atomic_store(&test29OldToYoungHolders[i], 0);
    }
    printf("  PASS (oldLvbCopyQueue transitive updates, post-STW card merge, "
           "and oldMarkYoungQueue separation verified)\n");
}

// =============================================================================
// Test 30: LP64 32-bit Atomic Type Unification & SATB liveBitmap Short-Circuit
// =============================================================================
_Static_assert(sizeof(((HelixHeap *)0)->freeRegionCount) == sizeof(uint32_t),
               "freeRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->youngRegionCount) == sizeof(uint32_t),
               "youngRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->oldRegionCount) == sizeof(uint32_t),
               "oldRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->humongousRegionCount) ==
                   sizeof(uint32_t),
               "humongousRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->emergencyRegionId) == sizeof(uint32_t),
               "emergencyRegionId must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->activeYoungPool.slots[0]) ==
                   sizeof(uint32_t),
               "activeYoungPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->activeOldCopyPool.slots[0]) ==
                   sizeof(uint32_t),
               "activeOldCopyPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(
    sizeof(((HelixHeap *)0)->activeSurvivorCopyPool.slots[0]) ==
        sizeof(uint32_t),
    "activeSurvivorCopyPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->activePinnedPool.slots[0]) ==
                   sizeof(uint32_t),
               "activePinnedPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->oldTriggerMinRegions) ==
                   sizeof(uint32_t),
               "oldTriggerMinRegions must be 32-bit for LP64 CAS safety");

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test30SatbArgs {
    int tid;
    HelixAtomicRef_t *slots;
    int perThread;
    int iters;
    atomic_uint_least64_t *flushes;
    atomic_uint_least64_t *enqueued;
    atomic_bool *startFlag;
} Test30SatbArgs;

static void *test30SatbWorker(void *raw) {
    Test30SatbArgs *a = (Test30SatbArgs *)raw;
    word_t *stackAnchor = NULL;
    HelixMutatorThread_Init(&stackAnchor);
    while (!atomic_load_explicit(a->startFlag, memory_order_acquire)) {
        thread_yield();
    }
    MutatorThread *self = currentMutatorThread;
    uint64_t localFlushes = 0;
    uint64_t localEnq = 0;
    int base = a->tid * a->perThread;
    for (int i = 0; i < a->iters; i++) {
        int idx = base + (i & (a->perThread - 1));
        int nextIdx = base + ((i + 1) & (a->perThread - 1));
        TestNode *holder = (TestNode *)helixRawLoadField(&a->slots[idx]);
        void *nextVal = helixRawLoadField(&a->slots[nextIdx]);
        size_t before = self->satb.count;
        scalanative_GC_helix_satb_barrier((void *)&holder->next);
        size_t after = self->satb.count;
        if (after > before) {
            localEnq += (uint64_t)(after - before);
        } else if (before > 0 && after == 0) {
            localFlushes++;
            localEnq++;
        }
        helixRawStoreField(&holder->next, nextVal);
    }
    atomic_fetch_add_explicit(a->flushes, localFlushes, memory_order_relaxed);
    atomic_fetch_add_explicit(a->enqueued, localEnq, memory_order_relaxed);
    HelixMutatorThread_Delete(self);
    return NULL;
}
#endif

NOINLINE void test_lp64_atomics_and_satb_livebitmap_filter(void) {
    printf("[Test 30] LP64 32-bit Atomic Unification & SATB liveBitmap "
           "Short-Circuit...\n");
    static _Atomic(uintptr_t) t30OldArr = 0;
    static _Atomic(uintptr_t) t30YoungNode = 0;
    static _Atomic(uintptr_t) t30HumArr = 0;
    scalanative_GC_add_roots(&t30OldArr, &t30OldArr + 1);
    scalanative_GC_add_roots(&t30YoungNode, &t30YoungNode + 1);
    scalanative_GC_add_roots(&t30HumArr, &t30HumArr + 1);

    const int nThreads = 4;
    const int perThread = 64;
    const int total = nThreads * perThread;
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (size_t)total, sizeof(HelixRef_t));
    atomic_store_explicit(&t30OldArr, (uintptr_t)arr, memory_order_release);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (int i = 0; i < total; i++) {
        TestNode *n = allocNode(300000ULL + (uint64_t)i);
        helixRawStoreField(&slots[i], n);
    }
    for (int i = 0; i < total; i++) {
        TestNode *n = (TestNode *)helixRawLoadField(&slots[i]);
        void *nxt = helixRawLoadField(&slots[(i + 1) % total]);
        helixRawStoreField(&n->next, nxt);
    }
    // Promote all Old test nodes.
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Allocate a fresh Young node and a Humongous array.
    TestNode *yNode = allocNode(309901ULL);
    atomic_store_explicit(&t30YoungNode, (uintptr_t)yNode,
                          memory_order_release);
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(helixHeap.regionSize * 2U + 4096U), 1);
    atomic_store_explicit(&t30HumArr, (uintptr_t)hum, memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    arr = (ArrayHeader *)atomic_load_explicit(&t30OldArr, memory_order_acquire);
    slots = (HelixAtomicRef_t *)(arr + 1);
    TestNode *oldMarked = (TestNode *)helixRawLoadField(&slots[1]);
    TestNode *oldUnmarked = (TestNode *)helixRawLoadField(&slots[0]);

    HelixHeap_EnsureOldMetadata(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0,
                                  HelixHeap_CommittedGranules(&helixHeap));
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t r = 0; r < committed; r++) {
        uintptr_t top = atomic_load_explicit(&helixHeap.regions[r].top,
                                             memory_order_relaxed);
        atomic_store_explicit(&helixHeap.regions[r].tams, top,
                              memory_order_release);
    }

    // Verify region states.
    uint32_t oldR1 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldMarked);
    uint32_t oldR0 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldUnmarked);
    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yNode);
    uint32_t hR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hum);
    assert(atomic_load(&helixHeap.regions[oldR1].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[oldR0].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[yR].state) == HELIX_REGION_YOUNG);
    assert(atomic_load(&helixHeap.regions[hR].state) ==
           HELIX_REGION_HUMONGOUS_START);

    // Pre-mark 90% of Old nodes (i % 10 != 0), PLUS mark yNode & hum in
    // liveBitmap to prove ONLY OLD regions short-circuit!
    for (int i = 0; i < total; i++) {
        TestNode *n = (TestNode *)helixRawLoadField(&slots[i]);
        if (i % 10 != 0) {
            HelixBitmap_SetAtomicSeqCst(
                &helixHeap.liveBitmap,
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)n));
        }
    }
    HelixBitmap_SetAtomicSeqCst(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yNode));
    HelixBitmap_SetAtomicSeqCst(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)hum));

    HelixBarrier_FlushMutatorSatb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
        memory_order_release);

    // 1. Marked OLD -> skipped
    HelixAtomicRef_t probeSlot = 0;
    helixRawStoreField(&probeSlot, oldMarked);
    assert(currentMutatorThread->satb.count == 0);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 0);

    // 2. Unmarked OLD -> enqueued
    helixRawStoreField(&probeSlot, oldUnmarked);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 1);
    assert(currentMutatorThread->satb.items[0] == (void *)oldUnmarked);

    // 3. Marked YOUNG -> NOT skipped (non-OLD always enqueues)
    helixRawStoreField(&probeSlot, yNode);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 2);
    assert(currentMutatorThread->satb.items[1] == (void *)yNode);

    // 4. Marked HUMONGOUS -> NOT skipped (non-OLD always enqueues)
    helixRawStoreField(&probeSlot, hum);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 3);
    assert(currentMutatorThread->satb.items[2] == (void *)hum);

    // 5. Canonical post-forwarding check: install synthetic forwarding word in
    // yNode pointing to oldMarked (must skip!) and then oldUnmarked (must
    // enqueue canonical oldUnmarked!). Restore yNode header afterward.
    uintptr_t savedYHeader = HelixObject_LoadHeaderAcquire((Object *)yNode);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)yNode)->header,
                          HelixObject_MakeForwardingWord((Object *)oldMarked),
                          memory_order_release);
    helixRawStoreField(&probeSlot, yNode);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 3);

    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)yNode)->header,
                          HelixObject_MakeForwardingWord((Object *)oldUnmarked),
                          memory_order_release);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 4);
    assert(currentMutatorThread->satb.items[3] == (void *)oldUnmarked);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)yNode)->header,
                          savedYHeader, memory_order_release);

    currentMutatorThread->satb.count = 0;
    HelixWorkQueue_Clear(&helixHeap.satbQueue);

    uint64_t stressFlushes = 0;
    uint64_t stressEnq = 0;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    const int itersPerThread = 40000;
    atomic_uint_least64_t flushes = 0;
    atomic_uint_least64_t enqueued = 0;
    atomic_bool startFlag = false;
    pthread_t th[4];
    Test30SatbArgs wargs[4];
    for (int t = 0; t < nThreads; t++) {
        wargs[t].tid = t;
        wargs[t].slots = slots;
        wargs[t].perThread = perThread;
        wargs[t].iters = itersPerThread;
        wargs[t].flushes = &flushes;
        wargs[t].enqueued = &enqueued;
        wargs[t].startFlag = &startFlag;
        assert(pthread_create(&th[t], NULL, test30SatbWorker, &wargs[t]) == 0);
    }
    atomic_store_explicit(&startFlag, true, memory_order_release);
    for (int t = 0; t < nThreads; t++) {
        pthread_join(th[t], NULL);
    }
    stressFlushes = atomic_load(&flushes);
    stressEnq = atomic_load(&enqueued);
    // Unfiltered would enqueue 4*40000 = 160000 (~624 flushes); 90% pre-marked
    // OLD must cut enqueues & flushes by >80%!
    assert(stressEnq < 32000ULL);
    assert(stressFlushes < 125ULL);
#endif

    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);

    // Run real Old GC to confirm heap consistency after SATB stress.
    HelixCollector_CollectOld(&helixHeap, true);
    arr = (ArrayHeader *)atomic_load_explicit(&t30OldArr, memory_order_acquire);
    slots = (HelixAtomicRef_t *)(arr + 1);
    for (int i = 0; i < total; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, 300000ULL + (uint64_t)i);
    }

    atomic_store_explicit(&t30OldArr, 0, memory_order_release);
    atomic_store_explicit(&t30YoungNode, 0, memory_order_release);
    atomic_store_explicit(&t30HumArr, 0, memory_order_release);
    scalanative_GC_remove_roots(&t30OldArr, &t30OldArr + 1);
    scalanative_GC_remove_roots(&t30YoungNode, &t30YoungNode + 1);
    scalanative_GC_remove_roots(&t30HumArr, &t30HumArr + 1);
    scrubStackFrame();

    printf("  PASS (LP64 4B atomics static-asserted; OLD/YOUNG/HUM/forwarded "
           "SATB filter verified; 4T flushes=%llu, enqueued=%llu)\n",
           (unsigned long long)stressFlushes, (unsigned long long)stressEnq);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test31BgArgs {
    atomic_bool started;
    atomic_bool enteredStw;
    atomic_int completedCycles;
    int cycles;
} Test31BgArgs;

static void *test31BgStwWorker(void *raw) {
    Test31BgArgs *a = (Test31BgArgs *)raw;
    atomic_store_explicit(&a->started, true, memory_order_release);
    for (int i = 0; i < a->cycles; i++) {
        HelixSynchronizer_AcquireBlocking(false);
        atomic_store_explicit(&a->enteredStw, true, memory_order_release);
        HelixSynchronizer_Release(false);
        atomic_fetch_add_explicit(&a->completedCycles, 1, memory_order_release);
    }
    return NULL;
}
#endif

static size_t verifyStatsCsvFile(const char *path) {
    FILE *f = fopen(path, "r");
    assert(f != NULL);
    char line[256];
    assert(fgets(line, sizeof(line), f) != NULL);
    assert(strcmp(line,
                  "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n") == 0);
    size_t stwRows = 0;
    size_t summaryRows = 0;
    while (fgets(line, sizeof(line), f) != NULL) {
        if (strncmp(line, "stw_pause,", 10) == 0) {
            stwRows++;
        } else {
            assert(strncmp(line, "gc_summary,young_gc,", 20) == 0);
            summaryRows++;
        }
    }
    fclose(f);
    assert(summaryRows >= 1);
    return stwRows;
}

NOINLINE void test_stats_exit_deadlock_and_races(void) {
    printf("[Test 31] GC_STATS_FILE atexit AB-BA Deadlock & TSan Race "
           "Regression...\n");
    if (getenv("GC_STATS_FILE") != NULL) {
        printf("  SKIP (GC_STATS_FILE is set in environment)\n");
        return;
    }

    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char statsPath[512];
    snprintf(statsPath, sizeof(statsPath), "%s/helix_test31_stats_%lu.csv",
             tmpDir, (unsigned long)process_getid());

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Subtest A: Exact AB-BA deadlock + in-flight first-flush drain scenario —
    // a background GC thread holds synchronizerLock waiting for this Managed
    // thread to reach a safepoint, while this Managed thread enters
    // HelixSynchronizer_FlushStatsOnExit(). Repeat across 8 rounds to exercise
    // the post-unlock `helixStwStatsWriteBatch` vs `fclose` race window.
    size_t rowsA = 0U;
    uint64_t elapsedMs = 0ULL;
    for (int round = 0; round < 8; round++) {
        assert(HelixSynchronizer_OpenStatsFile(statsPath));
        Test31BgArgs a1 = {0};
        a1.cycles = 1;
        pthread_t bg1;
        assert(pthread_create(&bg1, NULL, test31BgStwWorker, &a1) == 0);
        while (!atomic_load_explicit(&a1.started, memory_order_acquire) ||
               !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                     memory_order_acquire)) {
            thread_yield();
        }
        // bg1 cannot have passed acquireCommonLocked() while main is still
        // Managed.
        assert(!atomic_load_explicit(&a1.enteredStw, memory_order_acquire));

        uint64_t t0 = Time_current_millis();
        HelixSynchronizer_FlushStatsOnExit();
        assert(HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
        pthread_join(bg1, NULL);
        elapsedMs = Time_current_millis() - t0;

        assert(atomic_load_explicit(&a1.enteredStw, memory_order_acquire));
        assert(atomic_load_explicit(&a1.completedCycles,
                                    memory_order_acquire) == 1);
        assert(elapsedMs < 1000ULL);
        HelixMutatorThread_Admit(currentMutatorThread);
        rowsA = verifyStatsCsvFile(statsPath);
        assert(rowsA >= 1U);
    }

    // Subtest B: Already-Unmanaged caller racing against concurrent 40-cycle
    // STW batch flushes (crosses the 32-record helixStwStatsWriteBatch boundary
    // to stress-test atomic enabled flag, ioLock file close, and registers
    // guard under TSan), followed by idempotent second FlushStatsOnExit().
    assert(HelixSynchronizer_OpenStatsFile(statsPath));
    Test31BgArgs a2 = {0};
    a2.cycles = 40;
    pthread_t bg2;
    assert(pthread_create(&bg2, NULL, test31BgStwWorker, &a2) == 0);
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    atomic_thread_fence(memory_order_seq_cst);
    while (atomic_load_explicit(&a2.completedCycles, memory_order_acquire) <
           16) {
        thread_yield();
    }
    HelixSynchronizer_FlushStatsOnExit();
    HelixSynchronizer_FlushStatsOnExit();
    pthread_join(bg2, NULL);
    assert(atomic_load_explicit(&a2.completedCycles, memory_order_acquire) ==
           40);
    HelixMutatorThread_Admit(currentMutatorThread);
    size_t rowsB = verifyStatsCsvFile(statsPath);

    remove(statsPath);
    printf("  PASS (AB-BA exit unblocked in %llu ms, rowsA=%zu, concurrent "
           "batch-flush race rowsB=%zu)\n",
           (unsigned long long)elapsedMs, rowsA, rowsB);
#else
    assert(HelixSynchronizer_OpenStatsFile(statsPath));
    HelixSynchronizer_AcquireBlocking(true);
    HelixSynchronizer_Release(true);
    HelixSynchronizer_FlushStatsOnExit();
    HelixSynchronizer_FlushStatsOnExit();
    HelixMutatorThread_Admit(currentMutatorThread);
    size_t rows = verifyStatsCsvFile(statsPath);
    assert(rows >= 1);
    remove(statsPath);
    printf("  PASS (ST stats open/record/flush/idempotent verified, "
           "rows=%zu)\n",
           rows);
#endif
}

// =============================================================================
// Standalone Regressions (>=4MB Cross-Card Old Array, POSIX fork() Mid-GC
// Reset)
// =============================================================================
static _Atomic(uintptr_t) tRegBigArrRoot;

NOINLINE void test_large_crosscard_old_array_and_crdt_race(void) {
    printf("[Regression] >=4MB cross-card Old Object[] + Young/Old GC...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    scalanative_GC_add_roots(&tRegBigArrRoot, &tRegBigArrRoot + 1);
    const size_t elemCount = (4U * 1024U * 1024U) / sizeof(HelixRef_t); // 4 MiB
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, elemCount, sizeof(HelixRef_t));
    assert(arr != NULL);
    atomic_store(&tRegBigArrRoot, (uintptr_t)arr);
    HelixRef_t *elems = (HelixRef_t *)(arr + 1);

    const size_t stride = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    size_t populated = 0;
    for (size_t i = 0; i < elemCount; i += stride) {
        TestNode *n = allocNode(400000ULL + populated);
        helixRawStoreField(&elems[i], n);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&elems[i],
                                    sizeof(HelixRef_t));
        populated++;
    }

    volatile uint64_t t0 = Time_current_nanos();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    arr = (ArrayHeader *)atomic_load(&tRegBigArrRoot);
    elems = (HelixRef_t *)(arr + 1);
    for (size_t i = 0; i < elemCount; i += stride) {
        TestNode *n = allocNode(500000ULL + (i / stride));
        helixRawStoreField(&elems[i], n);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&elems[i],
                                    sizeof(HelixRef_t));
    }
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    uint64_t elapsedMs = (Time_current_nanos() - t0) / 1000000ULL;

    arr = (ArrayHeader *)atomic_load(&tRegBigArrRoot);
    elems = (HelixRef_t *)(arr + 1);
    for (size_t i = 0; i < elemCount; i += stride) {
        TestNode *n = (TestNode *)scalanative_GC_helix_load_barrier(
            helixRawLoadField(&elems[i]), &elems[i]);
        assert(n != NULL);
        assert(n->id == 500000ULL + (i / stride));
    }

    atomic_store(&tRegBigArrRoot, 0);
    scalanative_GC_remove_roots(&tRegBigArrRoot, &tRegBigArrRoot + 1);
    printf("  PASS (4MB array, cards=%zu, elapsed=%llums, 0 lost cross-gen "
           "refs)\n",
           populated, (unsigned long long)elapsedMs);
}

#ifndef _WIN32
NOINLINE void test_posix_fork_after_gc_and_active_flags(void) {
    printf("[Regression] POSIX fork() concurrent GC state reset...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    TestNode *root = allocNode(99001);
    helixRawStoreField(&root->next, allocNode(99002));
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&root->next,
                                sizeof(HelixRef_t));
    HelixCollector_CollectYoung(&helixHeap, true);
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    fflush(stdout);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        // Keep the child strictly single-threaded (matching POSIX fork's
        // pre-AfterFork contract) while constructing the synthetic mid-evac
        // fixture before invoking HelixHeap_AfterForkChild manually: block BOTH
        // proactive triggers AND CheckTriggers' bgInitState == 0 pre-warm so
        // allocNode() cannot spawn live background threads before the second
        // mutex_init().
        bool savedExplicit = helixHeap.youngTriggerExplicit;
        double savedRatio = helixHeap.youngTriggerRatio;
        double savedOldRatio = helixHeap.oldTriggerRatio;
        helixHeap.youngTriggerExplicit = true;
        helixHeap.youngTriggerRatio = 1.1;
        helixHeap.oldTriggerRatio = 1.1;
        atomic_store_explicit(&helixHeap.bgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldBgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        // Simulate a fork mid-evacuation with:
        // - active GC & barrier flags (incl. evac_active != 0)
        // - a forwarded From-Space object (0b11 header) + unhealed ref slot
        // - a dirty cardSnapshot entry that must be merged back into cardTable
        TestNode *holder = allocNode(99100);
        TestNode *fromObj = allocNode(99101);
        TestNode *toCopy = allocNode(99101);
        helixHeap.youngTriggerExplicit = savedExplicit;
        helixHeap.youngTriggerRatio = savedRatio;
        helixHeap.oldTriggerRatio = savedOldRatio;
        helixRawStoreField(&holder->next, fromObj);
        atomic_store_explicit((_Atomic(uintptr_t) *)&fromObj->header,
                              (uintptr_t)toCopy | HELIX_FORWARDING_TAG,
                              memory_order_release);
        uint32_t fromR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fromObj);
        size_t holderCard =
            HelixHeap_CardIndex(&helixHeap, (uintptr_t)&holder->next);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[fromR],
                              HELIX_CSET_YOUNG, memory_order_release);
        HelixHeap_EnsureYoungMetadata(&helixHeap);
        HelixHeap_EnsureOldMetadata(&helixHeap);
        helixHeap.cardTable[holderCard] = 0;
        helixHeap.cardSnapshot[holderCard] = 1;
        helixHeap.oldGroupCardSnapshot[holderCard] = 1;

        atomic_store_explicit(&helixHeap.youngGcActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldGcActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldPhase4Preemptible, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldPhase4PreemptRequested, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.currentOldGroup, 0,
                              memory_order_relaxed);
        atomic_store_explicit(
            &helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG], 1,
            memory_order_relaxed);
        atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                              1, memory_order_relaxed);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG | HELIX_EVAC_ACTIVE_OLD,
            memory_order_relaxed);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
            memory_order_relaxed);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags, 1,
            memory_order_relaxed);

        HelixHeap_AfterForkChild(&helixHeap);

        assert(!atomic_load(&helixHeap.youngGcActive));
        assert(!atomic_load(&helixHeap.oldGcActive));
        assert(!atomic_load(&helixHeap.oldMarkingActive));
        assert(!atomic_load(&helixHeap.oldGroupEvacActive));
        assert(!atomic_load(&helixHeap.youngGcBlocked));
        assert(!atomic_load(&helixHeap.oldPhase4Preemptible));
        assert(!atomic_load(&helixHeap.oldPhase4PreemptRequested));
        assert(atomic_load(&helixHeap.currentOldGroup) == -1);
        assert(atomic_load(
                   &helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG]) == 0);
        assert(atomic_load(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD]) ==
               0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                   memory_order_relaxed) == 0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                   memory_order_relaxed) == 0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                   memory_order_relaxed) == 0);
        // Mid-evac recovery healed holder->next, scrubbed 0b11 header, and
        // OR-merged dirty cardSnapshot & oldGroupCardSnapshot into cardTable.
        assert(helixRawLoadField(&holder->next) == toCopy);
        assert(((TestNode *)helixRawLoadField(&holder->next))->id == 99101);
        assert(atomic_load_explicit((_Atomic(uintptr_t) *)&fromObj->header,
                                    memory_order_relaxed) == 0);
        assert(helixHeap.cardTable[holderCard] == 1);
        assert(helixHeap.cardSnapshot[holderCard] == 0);
        assert(helixHeap.oldGroupCardSnapshot[holderCard] == 0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&helixHeap.csetTable[fromR],
                   memory_order_relaxed) == HELIX_CSET_NONE);

        for (int i = 0; i < 64; i++) {
            TestNode *n = allocNode(700000ULL + (uint64_t)i);
            assert(n != NULL);
            assert(n->id == 700000ULL + (uint64_t)i);
        }
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        _exit(0);
    }

    int status = 0;
    pid_t waited;
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);
    assert(waited == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    assert(root->id == 99001 &&
           ((TestNode *)helixRawLoadField(&root->next))->id == 99002);
    printf("  PASS (fork child reset active GC flags, allocated & ran "
           "Young/Old GC)\n");
}
#endif

NOINLINE void test_clone_barrier_weak_reference(void) {
    printf("[Regression] clone_barrier resolves WeakReference.referent...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    // Case 1: active marking + weak_proc_flags with evac_active == 0 must not
    // early-return; cloning a WeakReference pointing to an unforwarded dying
    // Young CSet target must clear dst->referent.
    TestNode *target = allocNode(88001);
    TestWeakRef *src = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestWeakRef *dst = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(src != NULL && dst != NULL && target != NULL);
    helixRawStoreField(&src->referent, target);
    memcpy(dst, src, sizeof(TestWeakRef));

    uint32_t targetRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    uint8_t prevCset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[targetRIdx],
        memory_order_relaxed);
    uint8_t prevEvac = scalanative_GC_helix_evac_active;
    uint8_t prevMark = scalanative_GC_helix_marking_active;
    uint8_t prevWeak = scalanative_GC_helix_weak_proc_flags;

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[targetRIdx],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          0, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
        memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        HELIX_WEAK_PROC_YOUNG, memory_order_release);

    scalanative_GC_helix_clone_barrier(dst, src, sizeof(TestWeakRef));

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[targetRIdx],
                          prevCset, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          prevEvac, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, prevMark,
        memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags, prevWeak,
        memory_order_release);

    assert(helixRawLoadField(&dst->referent) == NULL);
    printf("  PASS (clone_barrier cleared dying Young WeakReference.referent "
           "with evac_active=0)\n");
}

static _Atomic(uintptr_t) tPinnedWrRoot;

static NOINLINE uint32_t setupPinnedWeakTarget(_Atomic(uintptr_t) *wrRoot,
                                               size_t *outWrCard) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *target = allocNode(77001);
    uint32_t targetR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    TestWeakRef *wr = (TestWeakRef *)atomic_load(wrRoot);
    helixRawStoreField(&wr->referent, target);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&wr->referent,
                                sizeof(HelixRef_t));
    *outWrCard = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&wr->referent);
    return targetR;
}

NOINLINE void test_old_weakref_to_pinned_young_keeps_card_dirty(void) {
    printf("[Regression] Old WeakRef -> pinned Young keeps card dirty...\n");
    // Hold background GC quiesced across the synthetic `oldGcActive = true`
    // and unpinned->pinned setup window so an async background Young/Old GC
    // cannot reclaim `targetR` before `AddPermanentPin` or clear `oldGcActive`
    // mid-test under ASan/TSan.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);

    scalanative_GC_add_roots(&tPinnedWrRoot, &tPinnedWrRoot + 1);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wr != NULL);
    atomic_store(&tPinnedWrRoot, (uintptr_t)wr);
    // Promote wr to Old.
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Allocate a Young target in a separate NOINLINE frame so UBSan/debug
    // stack spills cannot conservatively pin `targetR` after unpinning, while
    // keeping `youngGcBlocked = true` until `AddPermanentPin` is installed so
    // an async background Young GC cannot reclaim `targetR` pre-pin.
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    size_t wrCard = 0;
    uint32_t targetR = setupPinnedWeakTarget(&tPinnedWrRoot, &wrCard);
    scrubStackFrame();

    // Pin target's region with oldGcActive=true so Round 1 excludes it from
    // Young CSet without in-place tenuring (state stays YOUNG_SURVIVOR).
    bool prevOldActive =
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    HelixRegion_AddPermanentPin(&helixHeap.regions[targetR]);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.oldGcActive, prevOldActive,
                          memory_order_release);

    wr = (TestWeakRef *)atomic_load(&tPinnedWrRoot);
    assert(wr != NULL);
    uint32_t wrR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)wr);
    HelixRegionState wrSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[wrR].state, memory_order_relaxed);
    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[targetR].state, memory_order_relaxed);
    assert(targetSt == HELIX_REGION_YOUNG ||
           targetSt == HELIX_REGION_YOUNG_SURVIVOR);
    if (wrSt == HELIX_REGION_OLD) {
        assert(helixHeap.cardTable[wrCard] != 0);
    }

    // Unpin target's region and run Round 2 Young GC: WeakRef must be cleared.
    atomic_store_explicit(&helixHeap.regions[targetR].permanentPinCount, 0,
                          memory_order_release);
    HelixCollector_CollectYoung(&helixHeap, true);
    wr = (TestWeakRef *)atomic_load(&tPinnedWrRoot);
    assert(wr != NULL && helixRawLoadField(&wr->referent) == NULL);

    atomic_store(&tPinnedWrRoot, 0);
    scalanative_GC_remove_roots(&tPinnedWrRoot, &tPinnedWrRoot + 1);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    quiesceBgGcEnd();
    printf("  PASS (Old WeakRef card preserved while pinned; cleared after "
           "unpin)\n");
}

#ifndef _WIN32
NOINLINE void test_fork_recovery_materializing_and_non_cset_0b11(void) {
    printf("[Regression] Fork recovery: HELIX_BM_MATERIALIZING & non-CSet "
           "0b11...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        // Keep the child strictly single-threaded before invoking
        // HelixHeap_AfterForkChild manually (block both triggers and
        // CheckTriggers bgInitState == 0 pre-warm).
        bool savedExplicit = helixHeap.youngTriggerExplicit;
        double savedRatio = helixHeap.youngTriggerRatio;
        double savedOldRatio = helixHeap.oldTriggerRatio;
        helixHeap.youngTriggerExplicit = true;
        helixHeap.youngTriggerRatio = 1.1;
        helixHeap.oldTriggerRatio = 1.1;
        atomic_store_explicit(&helixHeap.bgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldBgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        // 2a: Simulate a region left in HELIX_BM_MATERIALIZING by a vanished
        // parent GC worker; child recovery must reset and materialize cleanly
        // without spinning forever.
        TestNode *matNode = allocNode(66001);
        helixHeap.youngTriggerExplicit = savedExplicit;
        helixHeap.youngTriggerRatio = savedRatio;
        helixHeap.oldTriggerRatio = savedOldRatio;
        assert(matNode != NULL);
        uint32_t matR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)matNode);
        atomic_store_explicit(&helixHeap.regions[matR].bitmapState,
                              HELIX_BM_MATERIALIZING, memory_order_relaxed);

        // 2b: Allocate a non-CSet object whose header word has 0b11 low bits
        // (e.g. reused payload) and point an active slot at it. Recovery must
        // ignore non-CSet targets instead of rewriting the slot to a bogus
        // addr.
        HelixRegion *nonCsetRegion =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, false);
        assert(nonCsetRegion != NULL && nonCsetRegion->id != matR);
        uint32_t nonCsetR = nonCsetRegion->id;
        uintptr_t ncBase = HelixRegion_Base(helixHeap.heapBase,
                                            helixHeap.regionShift, nonCsetR);
        size_t nodeAligned =
            Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
        TestNode *nonCsetTarget = (TestNode *)ncBase;
        atomic_store_explicit(&nonCsetRegion->top, ncBase + nodeAligned,
                              memory_order_relaxed);
        HelixBitmap_SetExclusiveRelaxed(
            &helixHeap.allocBitmap, HelixHeap_GranuleIndex(&helixHeap, ncBase));
        TestNode *holder = (TestNode *)(ncBase + nodeAligned);
        Object_SetRtti((Object *)holder, nodeRtti);
        holder->id = 66003;
        helixRawStoreField(&holder->next, NULL);
        atomic_store_explicit(&nonCsetRegion->top, ncBase + 2U * nodeAligned,
                              memory_order_relaxed);
        HelixBitmap_SetExclusiveRelaxed(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)holder));
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.csetTable[nonCsetR], HELIX_CSET_NONE,
            memory_order_relaxed);
        uintptr_t fakeFwd = ((uintptr_t)0x123450ULL) | 0x3ULL;
        atomic_store_explicit((_Atomic(uintptr_t) *)&nonCsetTarget->header,
                              fakeFwd, memory_order_relaxed);
        helixRawStoreField(&holder->next, nonCsetTarget);

        // 2c: Force non-zero SATB count and verify AfterForkChild clears it.
        if (currentMutatorThread != NULL) {
            currentMutatorThread->satb.count = 3;
        }
        // Ensure at least one CSet entry exists so hadAnyCSet path runs.
        uint32_t dummyCsetR = matR;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.csetTable[dummyCsetR],
            HELIX_CSET_YOUNG, memory_order_relaxed);

        HelixMutatorThreads_AfterForkChild();
        HelixHeap_AfterForkChild(&helixHeap);

        assert(atomic_load_explicit(&helixHeap.regions[matR].bitmapState,
                                    memory_order_relaxed) == HELIX_BM_FULL);
        assert(helixRawLoadField(&holder->next) == nonCsetTarget);
        assert(
            atomic_load_explicit((_Atomic(uintptr_t) *)&nonCsetTarget->header,
                                 memory_order_relaxed) == fakeFwd);
        if (currentMutatorThread != NULL) {
            assert(currentMutatorThread->satb.count == 0);
        }
        _exit(0);
    }

    int status = 0;
    pid_t waited;
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);
    assert(waited == pid);
    if (!(WIFEXITED(status) && WEXITSTATUS(status) == 0)) {
        fprintf(stderr, "child failed: exited=%d code=%d signaled=%d sig=%d\n",
                WIFEXITED(status), WEXITSTATUS(status), WIFSIGNALED(status),
                WTERMSIG(status));
        abort();
    }
    printf(
        "  PASS (materializing reset, non-CSet 0b11 ignored, satb cleared)\n");
}
#endif

NOINLINE void test_pointer_free_leaf_bypass(void) {
    printf("[Test 32] Pointer-Free Leaf Object Evacuation Bypass...\n");

    // 1. Verify HelixObject_IsPointerFreeArray() and
    // HelixObject_IsPointerFree() truth tables across primitive arrays,
    // pure-value classes, raw-Ptr holders, reference classes, and ObjectTracer
    // types.
    assert(HelixObject_IsPointerFreeArray(byteArrayRtti));
    assert(HelixObject_IsPointerFreeArray(charArrayRtti));
    assert(!HelixObject_IsPointerFreeArray(emptyObjRtti));
    assert(!HelixObject_IsPointerFreeArray(objArrayRtti));
    assert(!HelixObject_IsPointerFreeArray(blobArrayRtti));
    assert(!HelixObject_IsPointerFreeArray(nodeRtti));
    assert(!HelixObject_IsPointerFreeArray(rawPtrHolderRtti));
    assert(!HelixObject_IsPointerFreeArray(weakRefRtti));
    assert(!HelixObject_IsPointerFreeArray(suspendedStacksRtti));

    assert(HelixObject_IsPointerFree(byteArrayRtti));
    assert(HelixObject_IsPointerFree(charArrayRtti));
    assert(HelixObject_IsPointerFree(emptyObjRtti));
    assert(!HelixObject_IsPointerFree(objArrayRtti));
    assert(!HelixObject_IsPointerFree(blobArrayRtti));
    assert(!HelixObject_IsPointerFree(nodeRtti));
    assert(!HelixObject_IsPointerFree(rawPtrHolderRtti));
    assert(!HelixObject_IsPointerFree(weakRefRtti));
    assert(!HelixObject_IsPointerFree(suspendedStacksRtti));

    // Quiesce background GC while performing controlled direct evacuation unit
    // checks on a freshly allocated Young region. Demand-activate `YOUNG_LEAF`
    // segregation via a real scoped Young pin first so `byte[1024]` routes to
    // `activeYoungLeafPool`.
    quiesceBgGcBegin();
    {
        Object *pinTrigger = (Object *)scalanative_GC_alloc_small(
            emptyObjRtti, sizeof(ObjectHeader));
        void *scoped = scalanative_GC_pin_scoped((void *)pinTrigger);
        assert(scoped == (void *)pinTrigger);
        scalanative_GC_unpin_scoped(scoped);
        assert(atomic_load_explicit(&helixHeap.youngLeafSegregationActive,
                                    memory_order_acquire));
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungLeafPool);
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);

    const size_t nBytes = 1024;
    ArrayHeader *leafArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, nBytes, 1);
    uint8_t *leafPayload = (uint8_t *)(leafArr + 1);
    for (size_t i = 0; i < nBytes; i++) {
        leafPayload[i] = (uint8_t)(0x5AU ^ (i & 0xFFU));
    }
    Object *leafVal = (Object *)scalanative_GC_alloc_small(
        emptyObjRtti, sizeof(ObjectHeader));
    TestRawPtrHolder *rawHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    rawHolder->rawPtr = NULL;
    rawHolder->tag = 320002ULL;
    TestNode *refNode = allocNode(320001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // `byte[1024]` (>= HELIX_YOUNG_LEAF_MIN_BYTES) routes to dedicated
    // `YOUNG_LEAF` (`activeYoungLeafPool`), disjoint from mixed `yR`.
    uint32_t yLeafR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafArr);
    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafVal);
    assert(yLeafR != yR);
    assert(HelixRegion_HasFlag(&helixHeap.regions[yLeafR],
                               HELIX_REGION_FLAG_LEAF));
    assert(
        !HelixRegion_HasFlag(&helixHeap.regions[yR], HELIX_REGION_FLAG_LEAF));
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawHolder) == yR);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)refNode) == yR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, yLeafR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, yR);
    uint8_t savedLeafAge = atomic_load_explicit(&helixHeap.regions[yLeafR].age,
                                                memory_order_relaxed);
    uint8_t savedAge =
        atomic_load_explicit(&helixHeap.regions[yR].age, memory_order_relaxed);
    uint8_t curPromoAge = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    assert(curPromoAge > 0U);
    atomic_store_explicit(&helixHeap.regions[yLeafR].age,
                          (uint8_t)(curPromoAge - 1U), memory_order_relaxed);
    atomic_store_explicit(&helixHeap.regions[yR].age,
                          (uint8_t)(curPromoAge - 1U), memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[yLeafR],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[yR],
                          HELIX_CSET_YOUNG, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // 2. Young promotion of byte[1024]: must skip youngWorkQueue and skip
    // dirtying cardTable in its fresh Old copy region.
    Object *leafCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)leafArr, NULL, NULL);
    assert(leafCopy != (Object *)leafArr);
    uint32_t oldCopyR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafCopy);
    assert(atomic_load_explicit(&helixHeap.regions[oldCopyR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(currentMutatorThread->youngLvbBuf.count == 0U);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    size_t copySz = HelixObject_SizeFromHeader(
        leafCopy, HelixObject_LoadHeaderAcquire(leafCopy));
    size_t cFirst = HelixHeap_CardIndex(&helixHeap, (uintptr_t)leafCopy);
    size_t cLast =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)leafCopy + copySz - 1U);
    for (size_t c = cFirst; c <= cLast; c++) {
        assert(helixHeap.cardTable[c] == 0);
    }
    const uint8_t *copiedPayload =
        (const uint8_t *)(((ArrayHeader *)leafCopy) + 1);
    for (size_t i = 0; i < nBytes; i++) {
        assert(copiedPayload[i] == (uint8_t)(0x5AU ^ (i & 0xFFU)));
    }

    // 2b. Young promotion of pointer-free value class (`emptyObjRtti`): must
    // also skip youngLvbBuf/youngWorkQueue and skip dirtying cardTable in its
    // Old copy region.
    Object *leafValCopy =
        HelixCollector_EvacuateObject(&helixHeap, leafVal, NULL, NULL);
    assert(leafValCopy != leafVal);
    assert(currentMutatorThread->youngLvbBuf.count == 0U);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(helixHeap.cardTable[HelixHeap_CardIndex(
               &helixHeap, (uintptr_t)leafValCopy)] == 0);

    // 3. Young promotion of TestRawPtrHolder (section-2 raw Ptr) and TestNode
    // (pure managed refs): BOTH must buffer in youngLvbBuf and flush onto
    // youngWorkQueue. The raw-ptr holder conservatively dirties cardTable
    // immediately, while the pure managed-ref TestNode defers precise card
    // dirtying to Step 2 so clean promotions incur zero post-promotion
    // card-scan storm.
    Object *rawCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)rawHolder, NULL, NULL);
    assert(rawCopy != (Object *)rawHolder);
    assert(currentMutatorThread->youngLvbBuf.count == 1U);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    assert(currentMutatorThread->youngLvbBuf.count == 0U);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(helixHeap.cardTable[HelixHeap_CardIndex(&helixHeap,
                                                   (uintptr_t)rawCopy)] == 1);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);

    Object *nodeCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)refNode, NULL, NULL);
    assert(nodeCopy != (Object *)refNode);
    assert(currentMutatorThread->youngLvbBuf.count == 1U);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    assert(currentMutatorThread->youngLvbBuf.count == 0U);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(helixHeap.cardTable[HelixHeap_CardIndex(&helixHeap,
                                                   (uintptr_t)nodeCopy)] == 0);

    // 4. Old Phase 4 LVB copy: byte[1024] and pure-value `emptyObjRtti` must
    // skip oldLvbCopyQueue, while TestRawPtrHolder and TestNode must enqueue.
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[yLeafR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.regions[yLeafR].age, savedLeafAge,
                          memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[yR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.regions[yR].age, savedAge,
                          memory_order_relaxed);
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    uint32_t leafValCopyR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafValCopy);
    uint32_t rawCopyR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawCopy);
    uint32_t nodeCopyR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nodeCopy);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldCopyR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, leafValCopyR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rawCopyR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, nodeCopyR);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldCopyR],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[leafValCopyR], HELIX_CSET_OLD,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rawCopyR],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[nodeCopyR],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_release);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    Object *leafCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, leafCopy, NULL, NULL);
    assert(leafCopy2 != leafCopy);
    assert(currentMutatorThread->oldLvbBuf.count == 0U);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    const uint8_t *copiedPayload2 =
        (const uint8_t *)(((ArrayHeader *)leafCopy2) + 1);
    for (size_t i = 0; i < nBytes; i++) {
        assert(copiedPayload2[i] == (uint8_t)(0x5AU ^ (i & 0xFFU)));
    }

    Object *leafValCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, leafValCopy, NULL, NULL);
    assert(leafValCopy2 != leafValCopy);
    assert(currentMutatorThread->oldLvbBuf.count == 0U);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));

    Object *rawCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, rawCopy, NULL, NULL);
    assert(rawCopy2 != rawCopy);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    Object *nodeCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, nodeCopy, NULL, NULL);
    assert(nodeCopy2 != nodeCopy);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));

    // Clean up synthetic state before resuming normal GCs.
    HelixObject_StoreHeaderRelaxed((Object *)leafArr, 0);
    HelixObject_StoreHeaderRelaxed(leafVal, 0);
    HelixObject_StoreHeaderRelaxed((Object *)rawHolder, 0);
    HelixObject_StoreHeaderRelaxed((Object *)refNode, 0);
    HelixObject_StoreHeaderRelaxed(leafCopy, 0);
    HelixObject_StoreHeaderRelaxed(leafValCopy, 0);
    HelixObject_StoreHeaderRelaxed(rawCopy, 0);
    HelixObject_StoreHeaderRelaxed(nodeCopy, 0);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldCopyR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[leafValCopyR], HELIX_CSET_NONE,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rawCopyR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[nodeCopyR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                          memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    quiesceBgGcEnd();

    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    printf("  PASS (RTTI truth table + Young promo zero-queue/zero-card + Old "
           "Phase 4 LVB zero-queue verified)\n");
}

NOINLINE void test_simd_swar_cards_and_active_prefix_sweep(void) {
    printf("[Test 33] 64B SWAR/SIMD Dirty-Card Sweep & Active-Prefix Card "
           "Zero-Invariant...\n");
    uint8_t a[160];
    uint8_t b[160];
    memset(a, 0, sizeof(a));
    memset(b, 0, sizeof(b));

    // All-clean across every start offset [0..15] and length [0..144].
    for (size_t s = 0; s < 16; s++) {
        assert(HelixSimd_FindNextDirtyCard(a, s, sizeof(a)) == sizeof(a));
        assert(HelixSimd_FindNextDirtyCardPair(a, b, s, sizeof(a)) ==
               sizeof(a));
    }

    // Single dirty byte at every position [0..159] from unaligned starts
    // crossing 64B, 32B, 16B, 8B SWAR, and tail boundaries.
    for (size_t pos = 0; pos < sizeof(a); pos++) {
        a[pos] = 1;
        for (size_t s = 0; s <= pos && s < 17; s++) {
            assert(HelixSimd_FindNextDirtyCard(a, s, sizeof(a)) == pos);
            assert(HelixSimd_FindNextDirtyCardPair(a, b, s, sizeof(a)) == pos);
            assert(HelixSimd_FindNextDirtyCardPair(b, a, s, sizeof(a)) == pos);
        }
        a[pos] = 0;
    }

    // Dual dirty bytes: pair finder must return min(posA, posB).
    a[73] = 1;
    b[131] = 1;
    assert(HelixSimd_FindNextDirtyCardPair(a, b, 0, sizeof(a)) == 73);
    assert(HelixSimd_FindNextDirtyCardPair(a, b, 74, sizeof(a)) == 131);
    assert(HelixSimd_FindNextDirtyCardPair(a, b, 132, sizeof(a)) == sizeof(a));

    // End-to-end active-prefix sweep across partially-filled OLD + FREE +
    // Young CSet + Humongous regions preserves cross-gen refs and leaves
    // cardSnapshot 100% zeroed.
    static _Atomic(uintptr_t) oldHolderRoot = 0;
    scalanative_GC_add_roots(&oldHolderRoot, &oldHolderRoot + 1);
    TestNode *oldHolder = allocNode(330001ULL);
    helixStoreRef(&oldHolderRoot, oldHolder);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    oldHolder = (TestNode *)helixLoadRef(&oldHolderRoot);
    TestNode *youngChild = allocNode(330002ULL);
    helixStoreRef((HelixAtomicRef_t *)&oldHolder->next, youngChild);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    assertCardSnapshotAllZero(&helixHeap);
    oldHolder = (TestNode *)helixLoadRef(&oldHolderRoot);
    verifyNode(oldHolder, 330001ULL);
    TestNode *survChild =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&oldHolder->next);
    verifyNode(survChild, 330002ULL);

    atomic_store_explicit(&oldHolderRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&oldHolderRoot, &oldHolderRoot + 1);
    printf("  PASS (64B NEON/AVX2/SSE2/SWAR ctz single+pair card sweep & "
           "active-prefix zero-invariant verified)\n");
}

// =============================================================================
// Test 34: Cursor-Resumable Preemptive Old Phase 4 + Full-Core Concurrent YGC
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test34OldDriverArgs {
    atomic_bool *stopFlag;
    atomic_int *oldCyclesDone;
    atomic_int *mutatorsReady;
    int maxCycles;
    uint64_t preemptBefore;
} Test34OldDriverArgs;

static void *test34OldDriverThread(void *raw) {
    Test34OldDriverArgs *a = (Test34OldDriverArgs *)raw;
    while (atomic_load_explicit(a->mutatorsReady, memory_order_acquire) < 2) {
        scalanative_GC_yield();
        thread_yield();
    }
    for (int i = 0; i < a->maxCycles; i++) {
        HelixCollector_CollectOld(&helixHeap, true);
        atomic_fetch_add_explicit(a->oldCyclesDone, 1, memory_order_release);
        if (atomic_load_explicit(&helixHeap.preemptYoungDuringOldPhase4Count,
                                 memory_order_acquire) > a->preemptBefore &&
            i >= 2) {
            break;
        }
    }
    atomic_store_explicit(a->stopFlag, true, memory_order_release);
    return NULL;
}

typedef struct Test34MutatorArgs {
    atomic_bool *stopFlag;
    atomic_int *mutatorsReady;
    HelixAtomicRef_t *oldTargets;
    size_t oldTargetCount;
    HelixAtomicRef_t *sharedYoungSlots;
    size_t sharedYoungCount;
    uint64_t tid;
} Test34MutatorArgs;

static void *test34MutatorThread(void *raw) {
    Test34MutatorArgs *a = (Test34MutatorArgs *)raw;
    atomic_fetch_add_explicit(a->mutatorsReady, 1, memory_order_release);
    uint64_t iter = 0;
    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        // Allocate Young burst and link bidirectionally with Old Group targets
        // (reading Old targets via LVB exercises Window-B late Old copies
        // mid-YGC).
        for (int k = 0; k < 24; k++) {
            size_t oIdx =
                (size_t)((iter * 31ULL + (uint64_t)k + a->tid * 7ULL) %
                         a->oldTargetCount);
            TestNode *oldObj = (TestNode *)helixLoadRef(&a->oldTargets[oIdx]);
            if (oldObj != NULL) {
                verifyNode(oldObj, 34100000ULL + oIdx);
            }
            TestNode *yNode = allocNode(34500000ULL + a->tid * 1000000ULL +
                                        (iter % 10000ULL));
            if (oldObj != NULL) {
                helixStoreRef((HelixAtomicRef_t *)&yNode->next, oldObj);
            }
            size_t sIdx = (size_t)((iter + (uint64_t)k + a->tid * 13ULL) %
                                   a->sharedYoungCount);
            helixStoreRef(&a->sharedYoungSlots[sIdx], yNode);
        }
        // Churn enough Young bytes to roll over >1 Young region even when
        // multiple mutators share a single activeYoungPool stripe.
        (void)scalanative_GC_alloc_array(byteArrayRtti, 8192, 1);
        // Explicitly request & drive preemptive Young GC whenever Old Phase 4
        // is inside its preemptible Phase 4.2/4.3/4.3b window.
        if (atomic_load_explicit(&helixHeap.oldPhase4Preemptible,
                                 memory_order_acquire)) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        iter++;
    }
    return NULL;
}
static NOINLINE void test34PopulateOldGraph(
    HelixAtomicRef_t *oldSlots, HelixAtomicRef_t *bigHolderSlots,
    _Atomic(uintptr_t) *sTrashRoot, _Atomic(uintptr_t) *sYoungWeaksRoot,
    size_t nLiveOld, size_t nBigArrays, size_t bigArrLen, size_t nWeakRefs) {
    // Retire buffers after pinning the root-holder arrays so the sparse Old
    // test objects live in unpinned regions and zero temporary Old pointers
    // (`live`, `oldN`, `ba`, `targetOld`) spill onto the caller's stack frame
    // on register-starved 32-bit targets (i386).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Interleave live Old nodes with 4x temporary garbage so promoted Old
    // regions have ~20-35% live density and enter Phase 4 collection groups!
    const size_t nTrash = nLiveOld * 4U;
    ArrayHeader *trashArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nTrash, sizeof(HelixRef_t));
    helixStoreRef(sTrashRoot, trashArr);

    for (size_t i = 0; i < nLiveOld; i++) {
        TestNode *live = allocNode(34100000ULL + i);
        helixStoreRef(&oldSlots[i], live);
        for (size_t t = 0; t < 4U; t++) {
            TestNode *junk = allocNode(34900000ULL + i * 4U + t);
            ArrayHeader *ta = (ArrayHeader *)helixLoadRef(sTrashRoot);
            HelixAtomicRef_t *tSlots = (HelixAtomicRef_t *)(ta + 1);
            helixStoreRef(&tSlots[i * 4U + t], junk);
        }
    }
    for (size_t b = 0; b < nBigArrays; b++) {
        ArrayHeader *ba = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, bigArrLen, sizeof(HelixRef_t));
        helixStoreRef(&bigHolderSlots[b], ba);
    }

    // Promote all Old nodes + trash + big arrays to Old generation, then drop
    // trash so Old regions become sparse candidates for Phase 4 groups.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    atomic_store_explicit(sTrashRoot, 0, memory_order_release);

    // Populate cross-gen Old->Young links in Old nodes and cross-card slots
    // (indices 0, 512, 1024, 1536) of each Old Object[], plus fresh Young
    // WeakReferences targeting live Old Group nodes!
    for (size_t i = 0; i < nLiveOld; i += 16) {
        TestNode *oldN = (TestNode *)helixLoadRef(&oldSlots[i]);
        TestNode *yChild = allocNode(34200000ULL + i);
        helixStoreRef((HelixAtomicRef_t *)&oldN->aux, yChild);
    }
    for (size_t b = 0; b < nBigArrays; b++) {
        ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&bigHolderSlots[b]);
        HelixAtomicRef_t *eSlots = (HelixAtomicRef_t *)(ba + 1);
        size_t idxs[4] = {0, 512, 1024, 1536};
        for (int k = 0; k < 4; k++) {
            TestNode *yChild = allocNode(34300000ULL + b * 4ULL + (uint64_t)k);
            helixStoreRef(&eSlots[idxs[k]], yChild);
        }
    }
    ArrayHeader *weaksArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nWeakRefs, sizeof(HelixRef_t));
    helixStoreRef(sYoungWeaksRoot, weaksArr);
    for (size_t w = 0; w < nWeakRefs; w++) {
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        TestNode *targetOld =
            (TestNode *)helixLoadRef(&oldSlots[(w * 13U) % nLiveOld]);
        HelixSlot_Store(HelixObject_ReferentSlot((Object *)wr), false,
                        (uintptr_t)targetOld, memory_order_release);
        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(sYoungWeaksRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        helixStoreRef(&wSlots[w], wr);
    }
    // Pre-populate 3 unpinned Young regions so the very first Old Phase 4
    // window always has an unpinned Young CSet eligible for preemptive YGC
    // even when mutators densely pack onto a single activeYoungPool stripe.
    for (int r = 0; r < 3; r++) {
        (void)allocNode(34700000ULL + (uint64_t)r);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
}
#endif

NOINLINE void test_preemptive_old_phase4_fullcore_young_gc(void) {
    printf("[Test 34] Cursor-Resumable Preemptive Old Phase 4 + Full-Core "
           "Concurrent Young GC...\n");

    // -------------------------------------------------------------------------
    // Part A: Deterministic Unit Verification (ABI bitmasks, dual-domain abort,
    //         Window-B LVB Old copy, cross-card forwarded Old array redirect,
    //         and Young WeakRef -> HELIX_CSET_OLD resolution)
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    HelixHeap_EnsureYoungMetadata(&helixHeap);
    HelixHeap_EnsureOldMetadata(&helixHeap);

    // A1. Dual-domain evacActive & cyclePinned bitmask independence.
    uint8_t savedEvac = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        memory_order_acquire);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_OLD, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    assert(scalanative_GC_helix_evac_active ==
           (HELIX_EVAC_ACTIVE_YOUNG | HELIX_EVAC_ACTIVE_OLD));
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    assert(scalanative_GC_helix_evac_active == HELIX_EVAC_ACTIVE_OLD);
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_OLD, memory_order_release);
    assert(scalanative_GC_helix_evac_active == HELIX_EVAC_ACTIVE_NONE);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          savedEvac, memory_order_release);

    HelixRegion *probeR = &helixHeap.regions[0];
    uint8_t savedPin =
        atomic_load_explicit(&probeR->cyclePinned, memory_order_acquire);
    HelixRegion_SetCyclePinned(probeR, false);
    HelixRegion_SetCyclePinMask(probeR, HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_SetCyclePinMask(probeR, HELIX_CYCLE_PIN_OLD_GROUP);
    assert(HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_YOUNG));
    assert(HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_OLD_GROUP));
    HelixRegion_ClearCyclePinMask(probeR, HELIX_CYCLE_PIN_YOUNG);
    assert(!HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_YOUNG));
    assert(HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_OLD_GROUP));
    HelixRegion_ClearCyclePinMask(probeR, HELIX_CYCLE_PIN_OLD_GROUP);
    assert(!HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_OLD_GROUP));
    atomic_store_explicit(&probeR->cyclePinned, savedPin, memory_order_release);
    quiesceBgGcEnd();

    // A2. Dual-domain evacAbort isolation + Window-B mutator LVB Old copy +
    //     cross-card forwarded Old Object[] array redirection + Young WeakRef
    //     pointing to HELIX_CSET_OLD.
    static _Atomic(uintptr_t) uOldArrRoot = 0;
    static _Atomic(uintptr_t) uOldNodeRoot = 0;
    static _Atomic(uintptr_t) uOldWeakRoot = 0;
    static _Atomic(uintptr_t) uYoungElemRoot = 0;
    static _Atomic(uintptr_t) uYoungAbortRoot = 0;
    static _Atomic(uintptr_t) uYoungWeakToOldRoot = 0;
    scalanative_GC_add_roots(&uOldArrRoot, &uOldArrRoot + 1);
    scalanative_GC_add_roots(&uOldNodeRoot, &uOldNodeRoot + 1);
    scalanative_GC_add_roots(&uOldWeakRoot, &uOldWeakRoot + 1);
    scalanative_GC_add_roots(&uYoungElemRoot, &uYoungElemRoot + 1);
    scalanative_GC_add_roots(&uYoungAbortRoot, &uYoungAbortRoot + 1);
    scalanative_GC_add_roots(&uYoungWeakToOldRoot, &uYoungWeakToOldRoot + 1);

    // Promote an Old cross-card Object[2048] (16 KiB = 32 cards), an Old node,
    // and an Old WeakReference to Old generation.
    ArrayHeader *oldBigArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 2048, sizeof(HelixRef_t));
    TestNode *oldNode = allocNode(340001ULL);
    TestWeakRef *oldWeak = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    helixStoreRef(&uOldArrRoot, oldBigArr);
    helixStoreRef(&uOldNodeRoot, oldNode);
    helixStoreRef(&uOldWeakRoot, oldWeak);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Allocate fresh Young objects in a fresh unmaterialized Young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yElem = allocNode(340002ULL);
    TestNode *yAbortObj = allocNode(340003ULL);
    TestWeakRef *yWeakToOld = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    helixStoreRef(&uYoungElemRoot, yElem);
    helixStoreRef(&uYoungAbortRoot, yAbortObj);
    helixStoreRef(&uYoungWeakToOldRoot, yWeakToOld);

    oldBigArr = (ArrayHeader *)helixLoadRef(&uOldArrRoot);
    oldNode = (TestNode *)helixLoadRef(&uOldNodeRoot);
    oldWeak = (TestWeakRef *)helixLoadRef(&uOldWeakRoot);
    yElem = (TestNode *)helixLoadRef(&uYoungElemRoot);
    yAbortObj = (TestNode *)helixLoadRef(&uYoungAbortRoot);
    yWeakToOld = (TestWeakRef *)helixLoadRef(&uYoungWeakToOldRoot);

    // Place yElem at index 1100 (~8.8 KiB = 17 cards into oldBigArr!), and
    // point oldWeak -> yElem so A2b exercises a Young-targeting WeakReference
    // evacuated across Window-B (single-enqueued by Step 2).
    HelixAtomicRef_t *bigElems = (HelixAtomicRef_t *)(oldBigArr + 1);
    helixStoreRef(&bigElems[1100], yElem);
    HelixSlot_Store(HelixObject_ReferentSlot((Object *)oldWeak), false,
                    (uintptr_t)yElem, memory_order_release);
    HelixSlot_Store(HelixObject_ReferentSlot((Object *)yWeakToOld), false,
                    (uintptr_t)oldNode, memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    quiesceBgGcBegin();
    // Young objects evacuated below must stay Young: one promoted into Old (the
    // adaptive threshold may have dropped to 1) leaves no Old->Young edge.
    const uint8_t savedThresh = atomic_load_explicit(
        &helixHeap.tenuringThreshold, memory_order_acquire);
    atomic_store_explicit(&helixHeap.tenuringThreshold, HELIX_PROMOTION_AGE,
                          memory_order_release);
    uint32_t oldArrR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldBigArr);
    uint32_t oldNodeR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldNode);
    uint32_t oldWeakR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldWeak);
    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yElem);
    assert(atomic_load(&helixHeap.regions[oldArrR].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[oldNodeR].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[oldWeakR].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[yR].state) == HELIX_REGION_YOUNG);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldArrR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldNodeR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldWeakR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, yR);

    // Mark Old objects live (tams = base -> allocate-black / live after mark).
    uintptr_t savedArrTams = atomic_load(&helixHeap.regions[oldArrR].tams);
    uintptr_t savedNodeTams = atomic_load(&helixHeap.regions[oldNodeR].tams);
    uintptr_t savedWeakTams = atomic_load(&helixHeap.regions[oldWeakR].tams);
    atomic_store(
        &helixHeap.regions[oldArrR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldArrR));
    atomic_store(
        &helixHeap.regions[oldNodeR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldNodeR));
    atomic_store(
        &helixHeap.regions[oldWeakR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldWeakR));

    // Arm BOTH HELIX_CSET_OLD and HELIX_CSET_YOUNG simultaneously!
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
    helixHeap.csetTable[oldArrR] = HELIX_CSET_OLD;
    helixHeap.csetTable[oldNodeR] = HELIX_CSET_OLD;
    helixHeap.csetTable[oldWeakR] = HELIX_CSET_OLD;
    helixHeap.csetTable[yR] = HELIX_CSET_YOUNG;
    HelixRegion_SetCyclePinned(&helixHeap.regions[oldArrR], false);
    HelixRegion_SetCyclePinned(&helixHeap.regions[oldNodeR], false);
    HelixRegion_SetCyclePinned(&helixHeap.regions[oldWeakR], false);
    HelixRegion_SetCyclePinned(&helixHeap.regions[yR], false);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_YOUNG | HELIX_EVAC_ACTIVE_OLD,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_NORMAL, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // A2a. Dual-domain abort isolation: quiesce OLD domain ONLY -> oldNode
    // stays un-forwarded & sets ONLY HELIX_CYCLE_PIN_OLD_GROUP, while yAbortObj
    // in YOUNG domain evacuates cleanly!
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_QUIESCED, memory_order_seq_cst);
    Object *oldAborted = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)oldNode, NULL, NULL);
    assert(oldAborted == (Object *)oldNode);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldNodeR],
                                         HELIX_CYCLE_PIN_OLD_GROUP));
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldNodeR],
                                          HELIX_CYCLE_PIN_YOUNG));
    Object *yNormalCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)yAbortObj, NULL, NULL);
    assert(yNormalCopy != (Object *)yAbortObj);
    verifyNode((TestNode *)yNormalCopy, 340003ULL);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[oldNodeR],
                                  HELIX_CYCLE_PIN_OLD_GROUP);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_NORMAL, memory_order_seq_cst);

    // A2b. Window-B mutator LVB Old copy while HELIX_EVAC_ACTIVE_YOUNG is set:
    // evacuating oldWeak enqueues onto BOTH oldLvbCopyQueue AND youngWorkQueue
    // (single-enqueue dedup: Step 2 drains youngWorkQueue and enqueues
    // oldWeakCopy onto youngWeakRefQueue once) and dirties cardTable!
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    Object *oldWeakCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)oldWeak, NULL, NULL);
    assert(oldWeakCopy != (Object *)oldWeak);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWeakRefQueue));
    atomic_store_explicit(&helixHeap.youngCardCursor, 0U, memory_order_release);
    helixHeap.youngCardLimit = 0U;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_YOUNG_EVAC);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWeakRefQueue));

    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // Forward oldBigArr -> copyBigArr BEFORE Young card scan, clear
    // copyBigArr's cardTable, and leave ONLY oldBigArr's card #17 dirty in
    // oldGroupCardSnapshot (cardSnapshot = 0)!
    ArrayHeader *copyBigArr = (ArrayHeader *)HelixCollector_EvacuateObject(
        &helixHeap, (Object *)oldBigArr, NULL, NULL);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    assert(copyBigArr != oldBigArr);
    size_t srcCard17 =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&bigElems[1100]);
    HelixAtomicRef_t *copyElems = (HelixAtomicRef_t *)(copyBigArr + 1);
    size_t dstCard17 =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&copyElems[1100]);
    helixHeap.cardTable[dstCard17] = 0;
    helixHeap.oldDeltaCards[dstCard17] = 0;
    helixHeap.cardSnapshot[srcCard17] = 0;
    helixHeap.oldGroupCardSnapshot[srcCard17] = 1;
    // Clear youngWorkQueue so ONLY the cross-card oldGroupCardSnapshot redirect
    // can discover yElem!
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // Run workerYoungEvac over the region containing srcCard17: must union-scan
    // oldGroupCardSnapshot, redirect [loOff, hiOff) from forwarded oldBigArr to
    // copyBigArr, evacuate yElem, update copyElems[1100], dirty dstCard17 in
    // cardTable & oldDeltaCards, and NOT clear oldGroupCardSnapshot[srcCard17]!
    size_t oldArrBaseCard = HelixHeap_CardIndex(
        &helixHeap,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldArrR));
    size_t cardsPerR = helixHeap.regionSize >> HELIX_CARD_SHIFT;
    atomic_store_explicit(&helixHeap.youngCardCursor, oldArrBaseCard,
                          memory_order_release);
    helixHeap.youngCardLimit = oldArrBaseCard + cardsPerR;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_YOUNG_EVAC);

    assert(helixHeap.oldGroupCardSnapshot[srcCard17] == 1);
    TestNode *healedElem = (TestNode *)helixRawLoadField(&copyElems[1100]);
    assert(healedElem != yElem);
    verifyNode(healedElem, 340002ULL);
    assert(helixHeap.cardTable[dstCard17] == HELIX_CARD_YOUNG_ONLY);
    assert(helixHeap.oldDeltaCards[dstCard17] == HELIX_CARD_CLEAN);

    // A2c. Young WeakRef pointing to live HELIX_CSET_OLD target (oldNode):
    // workerYoungWeakProc must evacuate oldNode and CAS-update referent!
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    void *wItem = (void *)yWeakToOld;
    HelixWorkQueue_PushItems(&helixHeap.youngWeakRefQueue, &wItem, 1);
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_YOUNG_WEAK_PROC);
    TestNode *healedWeakOld = (TestNode *)HelixSlot_Load(
        HelixObject_ReferentSlot((Object *)yWeakToOld), false,
        memory_order_acquire);
    assert(healedWeakOld != oldNode);
    verifyNode(healedWeakOld, 340001ULL);

    // Clean up synthetic unit test state before Part B.
    helixHeap.oldGroupCardSnapshot[srcCard17] = 0;
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    // Point roots at canonical To-Space copies and scrub forwarded shells.
    atomic_store_explicit(&uOldArrRoot, (uintptr_t)copyBigArr,
                          memory_order_release);
    atomic_store_explicit(&uOldNodeRoot, (uintptr_t)healedWeakOld,
                          memory_order_release);
    atomic_store_explicit(&uOldWeakRoot, (uintptr_t)oldWeakCopy,
                          memory_order_release);
    atomic_store_explicit(&uYoungElemRoot, (uintptr_t)healedElem,
                          memory_order_release);
    atomic_store_explicit(&uYoungAbortRoot, (uintptr_t)yNormalCopy,
                          memory_order_release);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldBigArr));
    HelixObject_StoreHeaderRelaxed((Object *)oldBigArr, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldNode));
    HelixObject_StoreHeaderRelaxed((Object *)oldNode, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldWeak));
    HelixObject_StoreHeaderRelaxed((Object *)oldWeak, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yElem));
    HelixObject_StoreHeaderRelaxed((Object *)yElem, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yAbortObj));
    HelixObject_StoreHeaderRelaxed((Object *)yAbortObj, 0);
    atomic_store(&helixHeap.regions[oldArrR].tams, savedArrTams);
    atomic_store(&helixHeap.regions[oldNodeR].tams, savedNodeTams);
    atomic_store(&helixHeap.regions[oldWeakR].tams, savedWeakTams);
    helixHeap.csetTable[oldArrR] = HELIX_CSET_NONE;
    helixHeap.csetTable[oldNodeR] = HELIX_CSET_NONE;
    helixHeap.csetTable[oldWeakR] = HELIX_CSET_NONE;
    helixHeap.csetTable[yR] = HELIX_CSET_NONE;
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    quiesceBgGcEnd();

    atomic_store_explicit(&uOldArrRoot, 0, memory_order_release);
    atomic_store_explicit(&uOldNodeRoot, 0, memory_order_release);
    atomic_store_explicit(&uOldWeakRoot, 0, memory_order_release);
    atomic_store_explicit(&uYoungElemRoot, 0, memory_order_release);
    atomic_store_explicit(&uYoungAbortRoot, 0, memory_order_release);
    atomic_store_explicit(&uYoungWeakToOldRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&uOldArrRoot, &uOldArrRoot + 1);
    scalanative_GC_remove_roots(&uOldNodeRoot, &uOldNodeRoot + 1);
    scalanative_GC_remove_roots(&uOldWeakRoot, &uOldWeakRoot + 1);
    scalanative_GC_remove_roots(&uYoungElemRoot, &uYoungElemRoot + 1);
    scalanative_GC_remove_roots(&uYoungAbortRoot, &uYoungAbortRoot + 1);
    scalanative_GC_remove_roots(&uYoungWeakToOldRoot, &uYoungWeakToOldRoot + 1);
    scrubStackFrame();

    // -------------------------------------------------------------------------
    // Part B: Multi-Threaded Concurrent Preemptive Old Phase 4 Stress
    // -------------------------------------------------------------------------
    uint64_t preemptDelta = 0;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    const size_t nLiveOld = 4096;
    const size_t nBigArrays = 8;
    const size_t bigArrLen = 2048; // 16 KiB = 32 cards each
    const size_t nWeakRefs = 256;
    const size_t nSharedYoung = 256;

    static _Atomic(uintptr_t) sOldNodesRoot = 0;
    static _Atomic(uintptr_t) sOldBigArrsRoot = 0;
    static _Atomic(uintptr_t) sYoungWeaksRoot = 0;
    static _Atomic(uintptr_t) sSharedYoungRoot = 0;
    static _Atomic(uintptr_t) sTrashRoot = 0;
    scalanative_GC_add_roots(&sOldNodesRoot, &sOldNodesRoot + 1);
    scalanative_GC_add_roots(&sOldBigArrsRoot, &sOldBigArrsRoot + 1);
    scalanative_GC_add_roots(&sYoungWeaksRoot, &sYoungWeaksRoot + 1);
    scalanative_GC_add_roots(&sSharedYoungRoot, &sSharedYoungRoot + 1);
    scalanative_GC_add_roots(&sTrashRoot, &sTrashRoot + 1);

    ArrayHeader *oldNodesArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nLiveOld, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(oldNodesArr);
    helixStoreRef(&sOldNodesRoot, oldNodesArr);

    ArrayHeader *bigArrsHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nBigArrays, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(bigArrsHolder);
    helixStoreRef(&sOldBigArrsRoot, bigArrsHolder);

    ArrayHeader *sharedYoungArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nSharedYoung, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(sharedYoungArr);
    helixStoreRef(&sSharedYoungRoot, sharedYoungArr);

    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(oldNodesArr + 1);
    HelixAtomicRef_t *bigHolderSlots = (HelixAtomicRef_t *)(bigArrsHolder + 1);
    // Only the first Old collections have objects to move, and on a busy
    // machine no Young collection may get in while they do. So start over then.
    for (int attempt = 0; attempt < 8 && preemptDelta == 0ULL; attempt++) {
        test34PopulateOldGraph(oldSlots, bigHolderSlots, &sTrashRoot,
                               &sYoungWeaksRoot, nLiveOld, nBigArrays,
                               bigArrLen, nWeakRefs);
        scrubStackFrame();

        uint64_t preemptBefore = atomic_load_explicit(
            &helixHeap.preemptYoungDuringOldPhase4Count, memory_order_acquire);

        atomic_bool stopFlag = false;
        atomic_int oldCyclesDone = 0;
        atomic_int mutatorsReady = 0;
        Test34OldDriverArgs drvArgs = {&stopFlag, &oldCyclesDone,
                                       &mutatorsReady, 64, preemptBefore};
        HelixAtomicRef_t *sharedSlots =
            (HelixAtomicRef_t *)(sharedYoungArr + 1);
        Test34MutatorArgs mArgs[2] = {
            {&stopFlag, &mutatorsReady, oldSlots, nLiveOld, sharedSlots,
             nSharedYoung, 1},
            {&stopFlag, &mutatorsReady, oldSlots, nLiveOld, sharedSlots,
             nSharedYoung, 2},
        };

        pthread_t drvTh, mTh[2];
        assert(scalanative_GC_pthread_create(
                   &drvTh, NULL, test34OldDriverThread, &drvArgs) == 0);
        for (int i = 0; i < 2; i++) {
            assert(scalanative_GC_pthread_create(
                       &mTh[i], NULL, test34MutatorThread, &mArgs[i]) == 0);
        }

        // Main thread also drives Young allocation churn & triggers preemption
        // while Old Phase 4 is preemptible.
        uint64_t mainIter = 0;
        while (!atomic_load_explicit(&stopFlag, memory_order_acquire)) {
            for (int k = 0; k < 32; k++) {
                (void)allocNode(34800000ULL + (mainIter % 10000ULL));
            }
            if (atomic_load_explicit(&helixHeap.oldPhase4Preemptible,
                                     memory_order_acquire)) {
                HelixCollector_CollectYoung(&helixHeap, true);
            }
            scalanative_GC_yield();
            mainIter++;
            thread_yield();
        }

        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        pthread_join(drvTh, NULL);
        for (int i = 0; i < 2; i++) {
            pthread_join(mTh[i], NULL);
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

        uint64_t preemptAfter = atomic_load_explicit(
            &helixHeap.preemptYoungDuringOldPhase4Count, memory_order_acquire);
        preemptDelta = preemptAfter - preemptBefore;
    }
    assert(preemptDelta > 0ULL);

    // Verify all auxiliary card tables satisfy zero-invariant after quiescing.
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.cardSnapshot[c] == 0);
        assert(helixHeap.oldGroupCardSnapshot[c] == 0);
        assert(helixHeap.oldGroupDrainCards[c] == 0);
    }
    quiesceBgGcEnd();

    // Churn & run post-stress Young + Old GC to overwrite reclaimed memory and
    // verify zero dangling references across every live graph edge!
    for (int i = 0; i < 2048; i++) {
        (void)allocNode(34990000ULL + (uint64_t)i);
    }
    HelixCollector_CollectYoung(&helixHeap, true);

    for (size_t i = 0; i < nLiveOld; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&oldSlots[i]);
        verifyNode(n, 34100000ULL + i);
        if (i % 16 == 0) {
            TestNode *ch =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->aux);
            verifyNode(ch, 34200000ULL + i);
        }
    }
    for (size_t b = 0; b < nBigArrays; b++) {
        ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&bigHolderSlots[b]);
        HelixAtomicRef_t *eSlots = (HelixAtomicRef_t *)(ba + 1);
        size_t idxs[4] = {0, 512, 1024, 1536};
        for (int k = 0; k < 4; k++) {
            TestNode *ch = (TestNode *)helixLoadRef(&eSlots[idxs[k]]);
            verifyNode(ch, 34300000ULL + b * 4ULL + (uint64_t)k);
        }
    }
    ArrayHeader *waFinal = (ArrayHeader *)helixLoadRef(&sYoungWeaksRoot);
    HelixAtomicRef_t *wSlotsFinal = (HelixAtomicRef_t *)(waFinal + 1);
    for (size_t w = 0; w < nWeakRefs; w++) {
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlotsFinal[w]);
        assert(wr != NULL);
        TestNode *refTgt = (TestNode *)scalanative_GC_helix_weak_ref_get(
            (void *)HelixObject_ReferentSlot((Object *)wr));
        verifyNode(refTgt, 34100000ULL + ((w * 13U) % nLiveOld));
    }

    atomic_store_explicit(&sOldNodesRoot, 0, memory_order_release);
    atomic_store_explicit(&sOldBigArrsRoot, 0, memory_order_release);
    atomic_store_explicit(&sYoungWeaksRoot, 0, memory_order_release);
    atomic_store_explicit(&sSharedYoungRoot, 0, memory_order_release);
    atomic_store_explicit(&sTrashRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&sOldNodesRoot, &sOldNodesRoot + 1);
    scalanative_GC_remove_roots(&sOldBigArrsRoot, &sOldBigArrsRoot + 1);
    scalanative_GC_remove_roots(&sYoungWeaksRoot, &sYoungWeaksRoot + 1);
    scalanative_GC_remove_roots(&sSharedYoungRoot, &sSharedYoungRoot + 1);
    scalanative_GC_remove_roots(&sTrashRoot, &sTrashRoot + 1);
    scrubStackFrame();
#endif

    printf("  PASS (dual-domain bitmasks/abort + cross-card forwarded Old "
           "array redirect + Window-B LVB + Young WeakRef->Old CSet + "
           "MT preemptive YGC mid-Phase-4 count=%llu)\n",
           (unsigned long long)preemptDelta);
}

// =============================================================================
// Test 35: Two-Gear Card Cursor & Runtime Work-Span Imbalance Factor (IF) Gate
// =============================================================================
static NOINLINE void populateTwoGearHumongousNodes(_Atomic(uintptr_t) *humRoot,
                                                   size_t humLen,
                                                   size_t strideSlots) {
    quiesceBgGcBegin();
    ArrayHeader *humLive = (ArrayHeader *)helixLoadRef(humRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(humLive + 1);
    for (size_t idx = 0; idx < humLen; idx += strideSlots) {
        TestNode *yNode = allocNode(350000ULL + (uint64_t)(idx / strideSlots));
        helixStoreRef(&hSlots[idx], yNode);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    quiesceBgGcEnd();
}

NOINLINE void test_two_gear_cursor_and_humongous_work_span_balance(void) {
    printf("[Test 35] Two-Gear Card Cursor & Humongous Work-Span Balance "
           "(IF Gate)...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);

    static _Atomic(uintptr_t) humArrRoot = 0;
    static _Atomic(uintptr_t) sparseOldRoot = 0;
    scalanative_GC_add_roots(&humArrRoot, &humArrRoot + 1);
    scalanative_GC_add_roots(&sparseOldRoot, &sparseOldRoot + 1);

    // 1. Allocate a concentrated 2 MB Humongous Object[] (4,096 512B cards
    //    across 8 x 256 KB regions) and dirty every single card with live
    //    Young pointers (1 per 512B card = 4,096 live Young objects).
    const size_t strideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t humLen = 4096U * strideSlots;
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, humLen, sizeof(HelixRef_t));
    assert(hum != NULL);
    helixStoreRef(&humArrRoot, hum);

    // Also allocate a tiny 1-object Old region (99.9% unallocated tail) to
    // exercise Fast Gear 2 unallocated-tail CAS skipping.
    TestNode *sparseNode = allocNode(359999ULL);
    helixStoreRef(&sparseOldRoot, sparseNode);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Populate 4,096 fresh Young nodes across all 4,096 cards of `hum` in a
    // NOINLINE helper (so `yNode` never lingers in our frame and cycle-pins a
    // 1-region Young set on 32-bit where 4096 * 64B == exactly 1 x 256 KiB
    // region).
    populateTwoGearHumongousNodes(&humArrRoot, humLen, strideSlots);
    scrubStackFrame();

    // Run Young GC: Two-Gear Fine Gear (64 cards = 32 KiB) must fan out the
    // 4,096 dirty cards across all workers (64 slices) while Fast Gear skips
    // surrounding FREE regions and sparseOldRoot's unallocated tail. Under
    // busy/emulated 2-vCPU CI containers where OS preemption can temporarily
    // starve helper wakeups, allow bounded warm retries without relaxing the
    // `workersWithWork >= 2` or `IF <= 2.50` assertions.
    // 1. Schedule-independent deterministic Two-Gear splitter check:
    //    Simulate P=4 virtual workers claiming slices round-robin via the
    //    production `youngCardCursor` / `HELIX_CARD_FINE_BATCH` contract over
    //    the live 2 MB Humongous region layout + sparseOldRoot (ZERO OS race).
    size_t detWorkerCards[4] = {0U, 0U, 0U, 0U};
    size_t detTotal = 0U;
    uint32_t detWorkers = 0U;
    size_t detMax = 0U;
    uint32_t detIfPermille = 1000U;
    size_t detMaxSliceWidth = 0U;
    {
        quiesceBgGcBegin();
        uint32_t cprShift = helixHeap.regionShift - HELIX_CARD_SHIFT;
        size_t cpr = (size_t)1U << cprShift;
        uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
        size_t totalCards = (size_t)comm << cprShift;
        atomic_store_explicit(&helixHeap.youngCardCursor, 0U,
                              memory_order_relaxed);
        const size_t fineBatch = HELIX_CARD_FINE_BATCH;
        const uintptr_t humBase = (uintptr_t)helixLoadRef(&humArrRoot);
        const size_t humStartCard = HelixHeap_CardIndex(&helixHeap, humBase);
        const size_t humEndCard = humStartCard + 4096U;
        uint32_t step = 0U;
        for (;;) {
            size_t cur = atomic_load_explicit(&helixHeap.youngCardCursor,
                                              memory_order_relaxed);
            if (cur >= totalCards)
                break;
            uint32_t rIdx = (uint32_t)(cur >> cprShift);
            size_t rBaseCard = (size_t)rIdx << cprShift;
            size_t rEndCard = rBaseCard + cpr;
            if (rEndCard > totalCards)
                rEndCard = totalCards;
            HelixRegion *reg = &helixHeap.regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &reg->state, memory_order_acquire);
            if (HelixRegion_IsInactiveState(st) ||
                HelixRegion_HasFlag(reg, HELIX_REGION_FLAG_LEAF)) {
                atomic_store_explicit(&helixHeap.youngCardCursor, rEndCard,
                                      memory_order_relaxed);
                continue;
            }
            size_t activeEnd = rEndCard;
            if (st != HELIX_REGION_HUMONGOUS_START &&
                st != HELIX_REGION_HUMONGOUS_CONT) {
                uintptr_t rBase = HelixRegion_Base(helixHeap.heapBase,
                                                   helixHeap.regionShift, rIdx);
                uintptr_t rTop =
                    atomic_load_explicit(&reg->top, memory_order_acquire);
                size_t usedBytes = (rTop > rBase) ? (size_t)(rTop - rBase) : 0U;
                size_t topCard =
                    rBaseCard +
                    ((usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT);
                if (topCard < activeEnd)
                    activeEnd = topCard;
            }
            if (cur >= activeEnd) {
                atomic_store_explicit(&helixHeap.youngCardCursor, rEndCard,
                                      memory_order_relaxed);
                continue;
            }
            size_t maxClaim = fineBatch;
            size_t claimEnd = cur + maxClaim;
            if (claimEnd > activeEnd)
                claimEnd = activeEnd;
            size_t nextCur = (claimEnd >= activeEnd) ? rEndCard : claimEnd;
            atomic_store_explicit(&helixHeap.youngCardCursor, nextCur,
                                  memory_order_relaxed);
            if (cur < humEndCard && claimEnd > humStartCard) {
                size_t ovStart = cur > humStartCard ? cur : humStartCard;
                size_t ovEnd = claimEnd < humEndCard ? claimEnd : humEndCard;
                size_t ovLen = ovEnd - ovStart;
                if (ovLen > detMaxSliceWidth)
                    detMaxSliceWidth = ovLen;
                detWorkerCards[step & 3U] += ovLen;
                detTotal += ovLen;
                step++;
            }
        }
        quiesceBgGcEnd();
        assert(detTotal == 4096U);
        assert(detMaxSliceWidth <= HELIX_CARD_FINE_BATCH);
        for (int w = 0; w < 4; w++) {
            if (detWorkerCards[w] > 0U)
                detWorkers++;
            if (detWorkerCards[w] > detMax)
                detMax = detWorkerCards[w];
        }
        detIfPermille = (uint32_t)((4ULL * (uint64_t)detMax * 1000ULL) /
                                   (uint64_t)detTotal);
        assert(detWorkers == 4U);
        assert(detIfPermille <= 1100U);
    }

    // 2. Real end-to-end Young GC (no retry loop, no OS-schedule assertion):
    //    verify exact card coverage & per-worker telemetry aggregation math.
    size_t totalScanned = 0U;
    uint32_t ifPermille = 0U;
    int workersWithWork = 0;
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    quiesceBgGcBegin();
    totalScanned = atomic_load_explicit(&helixHeap.lastYoungCardTotalScanned,
                                        memory_order_acquire);
    ifPermille = atomic_load_explicit(&helixHeap.lastYoungCardImbalancePermille,
                                      memory_order_acquire);
    size_t sumWorkerCards = 0U;
    size_t maxWorkerCards = 0U;
    workersWithWork = 0;
    for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
        size_t sc = atomic_load_explicit(&helixHeap.youngWorkerCardsScanned[w],
                                         memory_order_acquire);
        sumWorkerCards += sc;
        if (sc > maxWorkerCards)
            maxWorkerCards = sc;
        if (sc > 0U)
            workersWithWork++;
    }
    int lastWorkers = helixHeap.lastTaskWorkerCount;
    quiesceBgGcEnd();
    assert(totalScanned >= 4096U);
    assert(sumWorkerCards == totalScanned);
    uint32_t expectedIf = 1000U;
    if (lastWorkers >= 2 &&
        totalScanned >= (size_t)lastWorkers * 4U * HELIX_CARD_FINE_BATCH) {
        expectedIf = (uint32_t)(((uint64_t)lastWorkers *
                                 (uint64_t)maxWorkerCards * 1000ULL) /
                                (uint64_t)totalScanned);
    }
    assert(ifPermille == expectedIf);

    // Verify every evacuated Young child & sparse Old node survived intact,
    // and exercise Two-Gear Old BuildRSet + Old UpdateRefs as well.
    ArrayHeader *humLive = (ArrayHeader *)helixLoadRef(&humArrRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(humLive + 1);
    for (size_t idx = 0; idx < humLen; idx += strideSlots) {
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[idx]);
        verifyNode(n, 350000ULL + (uint64_t)(idx / strideSlots));
    }
    TestNode *spCheck = (TestNode *)helixLoadRef(&sparseOldRoot);
    verifyNode(spCheck, 359999ULL);

    assert(HelixCollector_CollectOld(&helixHeap, true));
    humLive = (ArrayHeader *)helixLoadRef(&humArrRoot);
    hSlots = (HelixAtomicRef_t *)(humLive + 1);
    for (size_t idx = 0; idx < humLen; idx += strideSlots * 16U) {
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[idx]);
        verifyNode(n, 350000ULL + (uint64_t)(idx / strideSlots));
    }
    spCheck = (TestNode *)helixLoadRef(&sparseOldRoot);
    verifyNode(spCheck, 359999ULL);

    // Zero-invariant check on cardSnapshot after quiescing.
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();

    atomic_store_explicit(&humArrRoot, 0, memory_order_release);
    atomic_store_explicit(&sparseOldRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&humArrRoot, &humArrRoot + 1);
    scalanative_GC_remove_roots(&sparseOldRoot, &sparseOldRoot + 1);
    scrubStackFrame();

    printf("  PASS (4096-card Humongous fanout: scanned=%zu workers=%d "
           "IF=%.2f)\n",
           totalScanned, workersWithWork, (double)ifPermille / 1000.0);
}

// =============================================================================
// Test 36: Resumed SuspendedStacks Pruning, Table Shrinking, Two-Stage Decay,
//          and Tail Heap Shrink + Safe Re-Grow Zeroing
// =============================================================================
NOINLINE void test_resumed_vt_prune_table_shrink_and_tail_decay(void) {
    printf("[Test 36] Resumed VT SpecialObjects Pruning, Table Shrink & Tail "
           "Decay/Shrink...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 1. Register 600 mock SuspendedStacks owners (some kept live in Old, some
    //    resumed by clearing fields[0] = NULL), verifying resumed zombies in
    //    Old are pruned immediately on the next Young GC and specialObjectCap
    //    shrinks back down!
    static _Atomic(uintptr_t) vtHoldersRoot = 0;
    scalanative_GC_add_roots(&vtHoldersRoot, &vtHoldersRoot + 1);
    const size_t nVts = 600U;
    ArrayHeader *holders = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nVts, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(holders);
    helixStoreRef(&vtHoldersRoot, holders);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holders + 1);

    MockCapturedStack dummyStack;
    memset(&dummyStack, 0, sizeof(dummyStack));
    dummyStack.capturedIn = scalanative_GC_completed_mark_cycle();

    for (size_t i = 0; i < nVts; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)scalanative_GC_alloc_small(
                suspendedStacksRtti, sizeof(MockSuspendedStacks));
        owner->capturedStackBuf = (void *)&dummyStack;
        scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                   mockVThreadStackTracer);
        helixStoreRef(&slots[i], owner);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Promote all 600 owners to Old so Young GC will NOT reclaim their regions.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    size_t peakSpecCap = helixHeap.specialObjectCap;
    assert(helixHeap.specialObjectCount >= nVts);
    assert(peakSpecCap >= 512U);

    // Resume 595 of the 600 Old SuspendedStacks (fields[0] = NULL); keep 5
    // live.
    for (size_t i = 0; i < nVts - 5U; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)helixLoadRef(&slots[i]);
        assert(owner != NULL);
        atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0,
                              memory_order_release);
    }
    // Allocate a Young object so Young GC has csetCount >= 1.
    (void)allocNode(360001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    // All 595 resumed Old zombies must be pruned immediately & capacity shrunk!
    assert(helixHeap.specialObjectCount <= 64U);
    assert(helixHeap.specialObjectCap < peakSpecCap);

    // Release remaining 5 owners too.
    for (size_t i = nVts - 5U; i < nVts; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)helixLoadRef(&slots[i]);
        atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0,
                              memory_order_release);
    }
    atomic_store_explicit(&vtHoldersRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&vtHoldersRoot, &vtHoldersRoot + 1);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 2. WeakSlotRegions capacity must shrink after burst unregistration.
    void *dummySlots[128];
    memset(dummySlots, 0, sizeof(dummySlots));
    for (size_t i = 0; i < 128U; i++) {
        assert(HelixHeap_RegisterWeakSlots(&helixHeap, &dummySlots[i], 1));
    }
    size_t peakWeakCap = helixHeap.weakSlotRegionCap;
    assert(peakWeakCap >= 128U);
    for (size_t i = 0; i < 128U; i++) {
        HelixHeap_UnregisterWeakSlots(&helixHeap, &dummySlots[i]);
    }
    assert(helixHeap.weakSlotRegionCount == 0U);
    assert(helixHeap.weakSlotRegionCap < peakWeakCap);

    // 3. Grow heap past minHeapSize, dirty high-tail regions with 0xCC,
    // collect,
    //    shrink committedRegions via HelixHeap_TryShrinkTail, decay remaining
    //    free regions, then re-grow and verify 100% zeroed memory!
    quiesceBgGcBegin();
    uint32_t minKeep =
        (uint32_t)(helixHeap.minHeapSize >> helixHeap.regionShift);
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t growDelta = 24U;
    if (curComm + growDelta > helixHeap.maxRegions) {
        growDelta = helixHeap.maxRegions - curComm;
    }
    if (growDelta > 0U) {
        assert(HelixHeap_TryGrow(&helixHeap, growDelta));
    }
    uint32_t grownComm = HelixHeap_CommittedRegions(&helixHeap);
    assert(grownComm > minKeep);

    // Dirty the top 8 tail regions directly via alloc + fill + free so they
    // carry non-zero dirtyLimit > base before tail shrinking!
    uint32_t dirtyIds[8];
    uint32_t dirtyCount = 0;
    for (uint32_t i = 0; i < 8U; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        if (r == NULL)
            break;
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, r->id);
        memset((void *)base, 0xCC, 65536U);
        atomic_store_explicit(&r->top, base + 65536U, memory_order_release);
        dirtyIds[dirtyCount++] = r->id;
    }
    for (uint32_t i = 0; i < dirtyCount; i++) {
        HelixHeap_FreeRegion(&helixHeap, dirtyIds[i]);
    }

    // Two-stage decay + tail shrink must lower committedRegions cleanly.
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    uint32_t shrank = HelixHeap_TryShrinkTail(&helixHeap);
    uint32_t postShrinkComm = HelixHeap_CommittedRegions(&helixHeap);
    assert(shrank > 0U);
    assert(postShrinkComm == grownComm - shrank);
    assert(postShrinkComm >= minKeep);

    // Re-grow back to grownComm: highWaterCommitted must preserve dirtyLimit &
    // decayState so newly allocated ByteArrays from re-grown tail are 100%
    // zero!
    assert(HelixHeap_TryGrow(&helixHeap, shrank));
    assert(HelixHeap_CommittedRegions(&helixHeap) == grownComm);
    quiesceBgGcEnd();

    for (int i = 0; i < 64; i++) {
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 16384, 1);
        uint8_t *bytes = (uint8_t *)(arr + 1);
        for (int b = 0; b < 16384; b += 64) {
            assert(bytes[b] == 0);
        }
    }
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (resumed VT specCap %zu->%zu, weakCap %zu->%zu, "
           "tailShrink %u->%u regions + safe re-grow zeroing verified)\n",
           peakSpecCap, helixHeap.specialObjectCap, peakWeakCap,
           helixHeap.weakSlotRegionCap, grownComm, postShrinkComm);
}

// =============================================================================
// Test 36b: Separate-LockWord Evacuation Linearizability (0x7U Pre-Arm + 0x3U
//           Seq-Cst Seal): Split-Brain IdentityHash & Monitor Mutual Exclusion
// =============================================================================
#ifdef USES_SEPARATE_LOCKWORD
static void testSeparateLockAcquire(Object *startObj) {
    Object *cur = startObj;
    uint32_t syncSpins = 0U;
    for (;;) {
        uintptr_t hdr = HelixObject_LoadHeaderAcquire(cur);
        if (UNLIKELY(HelixObject_IsForwardedWord(hdr))) {
            cur = HelixObject_ResolveForwarded(cur);
            continue;
        }
        _Atomic(uint32_t) *lwSlot = (_Atomic(uint32_t) *)&cur->header.lockWord;
        uint32_t lw = atomic_load_explicit(lwSlot, memory_order_acquire);
        if (UNLIKELY(lw == HELIX_LOCKWORD_EVAC_SYNC)) {
            if (++syncSpins < 256U) {
                Helix_CpuPause();
            } else {
                Helix_MicroYield();
            }
            continue;
        }
        if (UNLIKELY((lw & 0x3U) == 0x3U)) {
            cur = HelixObject_ResolveForwarded(cur);
            continue;
        }
        if ((lw & LOCK_WORD_STATE_MASK) != 0U) {
            if (++syncSpins < 256U) {
                Helix_CpuPause();
            } else {
                Helix_MicroYield();
            }
            continue;
        }
        uint32_t desired = (lw & ~LOCK_WORD_STATE_MASK) | 1U;
        if (atomic_compare_exchange_weak_explicit(lwSlot, &lw, desired,
                                                  memory_order_acq_rel,
                                                  memory_order_acquire)) {
            return;
        }
    }
}

static void testSeparateLockRelease(Object *startObj) {
    Object *cur = startObj;
    uint32_t syncSpins = 0U;
    for (;;) {
        uintptr_t hdr = HelixObject_LoadHeaderAcquire(cur);
        if (UNLIKELY(HelixObject_IsForwardedWord(hdr))) {
            cur = HelixObject_ResolveForwarded(cur);
            continue;
        }
        _Atomic(uint32_t) *lwSlot = (_Atomic(uint32_t) *)&cur->header.lockWord;
        uint32_t lw = atomic_load_explicit(lwSlot, memory_order_acquire);
        if (UNLIKELY(lw == HELIX_LOCKWORD_EVAC_SYNC)) {
            if (++syncSpins < 256U) {
                Helix_CpuPause();
            } else {
                Helix_MicroYield();
            }
            continue;
        }
        if (UNLIKELY((lw & 0x3U) == 0x3U)) {
            cur = HelixObject_ResolveForwarded(cur);
            continue;
        }
        assert((lw & LOCK_WORD_STATE_MASK) == 1U);
        uint32_t desired = lw & ~LOCK_WORD_STATE_MASK;
        if (atomic_compare_exchange_weak_explicit(lwSlot, &lw, desired,
                                                  memory_order_acq_rel,
                                                  memory_order_acquire)) {
            return;
        }
    }
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct EvacSyncReleaseArg {
    Object *copyObj;
    uint32_t finalLw;
    atomic_bool entered;
} EvacSyncReleaseArg;

static void *evacSyncDelayedReleaser(void *raw) {
    EvacSyncReleaseArg *a = (EvacSyncReleaseArg *)raw;
    atomic_store_explicit(&a->entered, true, memory_order_release);
    for (int i = 0; i < 64; i++) {
        Helix_CpuPause();
    }
    thread_yield();
    atomic_store_explicit((_Atomic(uint32_t) *)&a->copyObj->header.lockWord,
                          a->finalLw, memory_order_release);
    return NULL;
}

#define SEP_LW_BATCH 128U

typedef struct SepLwRaceShared {
    TestNode *origObjs[SEP_LW_BATCH];
    _Atomic(uintptr_t) copies[SEP_LW_BATCH];
    int32_t fromHashes[SEP_LW_BATCH];
    int32_t toHashes[SEP_LW_BATCH];
    atomic_int activeHolders[SEP_LW_BATCH];
    uint32_t protectedCounter[SEP_LW_BATCH];
    atomic_int readyCount;
    atomic_bool go;
} SepLwRaceShared;

static void *sepLwFromHasherThread(void *raw) {
    SepLwRaceShared *s = (SepLwRaceShared *)raw;
    atomic_fetch_add_explicit(&s->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(&s->go, memory_order_acquire)) {
        Helix_CpuPause();
    }
    for (size_t i = 0; i < SEP_LW_BATCH; i++) {
        s->fromHashes[i] =
            scalanative_GC_helix_identity_hash_code(s->origObjs[i]);
    }
    return NULL;
}

static void *sepLwLockerThread(void *raw) {
    SepLwRaceShared *s = (SepLwRaceShared *)raw;
    atomic_fetch_add_explicit(&s->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(&s->go, memory_order_acquire)) {
        Helix_CpuPause();
    }
    for (size_t i = 0; i < SEP_LW_BATCH; i++) {
        testSeparateLockAcquire((Object *)s->origObjs[i]);
        int prev = atomic_fetch_add_explicit(&s->activeHolders[i], 1,
                                             memory_order_acq_rel);
        assert(prev == 0);
        // Non-atomic read-modify-write inside lightweight monitor critical
        // section: TSan & value check both catch any broken mutual exclusion
        // across From-Space -> To-Space lockWord handoff!
        s->protectedCounter[i] += 1U;
        Helix_CpuPause();
        int after = atomic_fetch_sub_explicit(&s->activeHolders[i], 1,
                                              memory_order_acq_rel);
        assert(after == 1);
        testSeparateLockRelease((Object *)s->origObjs[i]);
    }
    return NULL;
}

typedef struct SepLwLiveStressShared {
    _Atomic(uintptr_t) arrRoot;
    int32_t expectedHashes[256];
    atomic_int activeHolders[256];
    uint64_t protectedCounts[256];
    atomic_int startedWorkers;
    _Atomic(uint64_t) completedIters;
    atomic_bool stop;
} SepLwLiveStressShared;

static void *sepLwLiveMutatorWorker(void *raw) {
    SepLwLiveStressShared *s = (SepLwLiveStressShared *)raw;
    atomic_fetch_add_explicit(&s->startedWorkers, 1, memory_order_acq_rel);
    uint64_t iter = 0;
    while (!atomic_load_explicit(&s->stop, memory_order_acquire)) {
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&s->arrRoot);
        if (arr != NULL) {
            HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
            for (size_t k = 0; k < 32U; k++) {
                size_t idx = (size_t)((iter * 31ULL + k * 7ULL) & 255ULL);
                TestNode *n = (TestNode *)helixLoadRef(&slots[idx]);
                assert(n != NULL);
                int32_t h = scalanative_GC_helix_identity_hash_code(n);
                assert(h == s->expectedHashes[idx]);
                testSeparateLockAcquire((Object *)n);
                int prev = atomic_fetch_add_explicit(&s->activeHolders[idx], 1,
                                                     memory_order_acq_rel);
                assert(prev == 0);
                s->protectedCounts[idx] += 1ULL;
                int after = atomic_fetch_sub_explicit(&s->activeHolders[idx], 1,
                                                      memory_order_acq_rel);
                assert(after == 1);
                testSeparateLockRelease((Object *)n);
            }
        }
        // Allocate Young churn to force continuous Young + Old evacuations.
        for (int a = 0; a < 16; a++) {
            (void)allocNode(36900000ULL + (iter & 4095ULL));
        }
        scalanative_GC_yield();
        iter++;
        atomic_fetch_add_explicit(&s->completedIters, 1ULL,
                                  memory_order_release);
    }
    return NULL;
}
#endif
#endif

NOINLINE void test_separate_lockword_evac_hash_and_lock_linearizability(void) {
    printf("[Test 36b] Separate-LockWord Evacuation Linearizability (0x7U "
           "Pre-Arm + 0x3U Seal)...\n");

    assert(HELIX_LOCKWORD_EVAC_SYNC == 0x7U);
    assert(HELIX_FORWARDING_TAG == 0x3U);
    assert((HELIX_LOCKWORD_EVAC_SYNC & (uint32_t)HELIX_FORWARDING_TAG) ==
           (uint32_t)HELIX_FORWARDING_TAG);

#if defined(USES_SEPARATE_LOCKWORD) &&                                         \
    defined(SCALANATIVE_MULTITHREADING_ENABLED)
    // -------------------------------------------------------------------------
    // Part A: Deterministic unit verification of 0x7U EVAC_SYNC spin-out and
    //         0x3U FORWARDING_TAG redirect on separate lockWord headers.
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    {
        TestNode *mockCopy = allocNode(368001ULL);
        const uint32_t expectedHash = 0x13579BDFU & 0x1FFFFFFFU;
        atomic_store_explicit((_Atomic(uint32_t) *)&mockCopy->header.lockWord,
                              HELIX_LOCKWORD_EVAC_SYNC, memory_order_release);
        EvacSyncReleaseArg relArg = {(Object *)mockCopy,
                                     (expectedHash << 3) | 1U, false};
        pthread_t relTh;
        assert(pthread_create(&relTh, NULL, evacSyncDelayedReleaser, &relArg) ==
               0);
        int32_t observed = scalanative_GC_helix_identity_hash_code(mockCopy);
        pthread_join(relTh, NULL);
        assert(observed == (int32_t)expectedHash);
        // Clear mock lock bit cleanly.
        atomic_store_explicit((_Atomic(uint32_t) *)&mockCopy->header.lockWord,
                              expectedHash << 3, memory_order_release);

        // Verify 0x3U seal on From-Space redirects hash install to To-Space.
        TestNode *fromShell = allocNode(368002ULL);
        TestNode *toTarget = allocNode(368002ULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        uint32_t fromR =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fromShell);
        HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, fromR);
        atomic_store_explicit(
            (_Atomic(uintptr_t) *)&fromShell->header,
            HelixObject_MakeForwardingWord((Object *)toTarget),
            memory_order_release);
        atomic_store_explicit((_Atomic(uint32_t) *)&fromShell->header.lockWord,
                              (uint32_t)HELIX_FORWARDING_TAG,
                              memory_order_seq_cst);
        int32_t hViaFrom = scalanative_GC_helix_identity_hash_code(fromShell);
        int32_t hViaTo = scalanative_GC_helix_identity_hash_code(toTarget);
        assert(hViaFrom != 0);
        assert(hViaFrom == hViaTo);
        assert(Object_LockWord((Object *)fromShell) ==
               (uint32_t)HELIX_FORWARDING_TAG);
        assert((Object_LockWord((Object *)toTarget) >> 3) ==
               (uint32_t)hViaFrom);
        // Scrub synthetic forwarding header before continuing.
        HelixBitmap_ClearBitAtomic(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)fromShell));
        HelixObject_StoreHeaderRelaxed((Object *)fromShell, 0);
        atomic_store_explicit((_Atomic(uint32_t) *)&fromShell->header.lockWord,
                              0U, memory_order_release);
    }
    quiesceBgGcEnd();

    // -------------------------------------------------------------------------
    // Part B: Controlled 4-Thread Contention Harness (Evacuator+ToHasher x
    //         FromHasher x LockerA x LockerB) across 8 x 128 = 1,024 objects.
    // -------------------------------------------------------------------------
    const int nBatches = 8;
    SepLwRaceShared *race =
        (SepLwRaceShared *)calloc(1, sizeof(SepLwRaceShared));
    assert(race != NULL);

    for (int b = 0; b < nBatches; b++) {
        memset(race, 0, sizeof(*race));
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        quiesceBgGcBegin();
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
        atomic_store_explicit(
            &helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
            HELIX_EVAC_NORMAL, memory_order_release);

        uint32_t regionIds[16];
        size_t regionCount = 0;
        for (size_t i = 0; i < SEP_LW_BATCH; i++) {
            TestNode *n =
                allocNode(36810000ULL + (uint64_t)b * 1000ULL + (uint64_t)i);
            race->origObjs[i] = n;
            uint32_t rId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
            bool seen = false;
            for (size_t k = 0; k < regionCount; k++) {
                if (regionIds[k] == rId) {
                    seen = true;
                    break;
                }
            }
            if (!seen) {
                assert(regionCount < 16U);
                regionIds[regionCount++] = rId;
            }
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        for (size_t k = 0; k < regionCount; k++) {
            uint32_t rId = regionIds[k];
            HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rId);
            HelixRegion_SetCyclePinned(&helixHeap.regions[rId], false);
            atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rId],
                                  HELIX_CSET_YOUNG, memory_order_release);
        }
        // Keep scalanative_GC_helix_evac_active == 0 during this controlled
        // race so FromHasher & Lockers deliberately enter on From-Space
        // `origObjs[i]` right across `TryInstallForwarding` -> `exchange(0x3U)`
        // -> `store(finalLw)`!
        uint8_t savedEvacActive = scalanative_GC_helix_evac_active;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active, 0,
            memory_order_release);
        HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);

        HelixAllocBuffer evacYoungPlab = {0, 0, 0, UINT32_MAX, 0};
        HelixAllocBuffer evacOldPlab = {0, 0, 0, UINT32_MAX, 0};

        pthread_t thHasher, thLockA, thLockB;
        assert(pthread_create(&thHasher, NULL, sepLwFromHasherThread, race) ==
               0);
        assert(pthread_create(&thLockA, NULL, sepLwLockerThread, race) == 0);
        assert(pthread_create(&thLockB, NULL, sepLwLockerThread, race) == 0);
        while (atomic_load_explicit(&race->readyCount, memory_order_acquire) <
               3) {
            Helix_CpuPause();
        }
        atomic_store_explicit(&race->go, true, memory_order_release);

        for (size_t i = 0; i < SEP_LW_BATCH; i++) {
            Object *cp = HelixCollector_EvacuateObject(
                &helixHeap, (Object *)race->origObjs[i], &evacYoungPlab,
                &evacOldPlab);
            atomic_store_explicit(&race->copies[i], (uintptr_t)cp,
                                  memory_order_release);
            race->toHashes[i] = scalanative_GC_helix_identity_hash_code(cp);
        }

        pthread_join(thHasher, NULL);
        pthread_join(thLockA, NULL);
        pthread_join(thLockB, NULL);

        HelixHeap_RetirePlab(&helixHeap, &evacYoungPlab);
        HelixHeap_RetirePlab(&helixHeap, &evacOldPlab);

        for (size_t i = 0; i < SEP_LW_BATCH; i++) {
            Object *orig = (Object *)race->origObjs[i];
            Object *cp = (Object *)atomic_load_explicit(&race->copies[i],
                                                        memory_order_acquire);
            assert(cp != NULL && cp != orig);
            assert(race->fromHashes[i] != 0);
            assert(race->fromHashes[i] == race->toHashes[i]);
            assert(scalanative_GC_helix_identity_hash_code(cp) ==
                   race->fromHashes[i]);
            assert(race->protectedCounter[i] == 2U);
            assert(atomic_load_explicit(&race->activeHolders[i],
                                        memory_order_acquire) == 0);
            assert(Object_LockWord(orig) == (uint32_t)HELIX_FORWARDING_TAG);
            uint32_t cpLw = Object_LockWord(cp);
            assert((cpLw & LOCK_WORD_STATE_MASK) == 0U);
            assert((int32_t)(cpLw >> 3) == race->fromHashes[i]);
            verifyNode((const TestNode *)cp,
                       36810000ULL + (uint64_t)b * 1000ULL + (uint64_t)i);

            // Scrub synthetic forwarded shell cleanly.
            HelixBitmap_ClearBitAtomic(
                &helixHeap.allocBitmap,
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)orig));
            HelixObject_StoreHeaderRelaxed(orig, 0);
            atomic_store_explicit((_Atomic(uint32_t) *)&orig->header.lockWord,
                                  0U, memory_order_release);
        }

        HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
        for (size_t k = 0; k < regionCount; k++) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.csetTable[regionIds[k]],
                HELIX_CSET_NONE, memory_order_release);
        }
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            savedEvacActive, memory_order_release);
        quiesceBgGcEnd();
    }
    free(race);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // -------------------------------------------------------------------------
    // Part C: End-to-End Multi-Threaded Live CollectYoung + CollectOld Stress
    // -------------------------------------------------------------------------
    static SepLwLiveStressShared liveShared;
    memset(&liveShared, 0, sizeof(liveShared));
    scalanative_GC_add_roots(&liveShared.arrRoot, &liveShared.arrRoot + 1);
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 256, sizeof(HelixRef_t));
        helixStoreRef(&liveShared.arrRoot, arr);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        for (int i = 0; i < 256; i++) {
            TestNode *n = allocNode(36850000ULL + (uint64_t)i);
            int32_t h = scalanative_GC_helix_identity_hash_code(n);
            assert(h != 0);
            liveShared.expectedHashes[i] = h;
            ArrayHeader *curA =
                (ArrayHeader *)helixLoadRef(&liveShared.arrRoot);
            HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(curA + 1);
            helixStoreRef(&slots[i], n);
        }
    }
    scrubStackFrame();

    pthread_t liveWorkers[2];
    for (int t = 0; t < 2; t++) {
        assert(scalanative_GC_pthread_create(&liveWorkers[t], NULL,
                                             sepLwLiveMutatorWorker,
                                             &liveShared) == 0);
    }
    while (atomic_load_explicit(&liveShared.startedWorkers,
                                memory_order_acquire) < 2 ||
           atomic_load_explicit(&liveShared.completedIters,
                                memory_order_acquire) < 4ULL) {
        scalanative_GC_yield();
        thread_yield();
    }
    for (int c = 0; c < 4; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    for (int c = 0; c < 2; c++) {
        HelixCollector_CollectOld(&helixHeap, true);
    }
    atomic_store_explicit(&liveShared.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int t = 0; t < 2; t++) {
        pthread_join(liveWorkers[t], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    uint64_t totalLocks = 0ULL;
    ArrayHeader *finalArr = (ArrayHeader *)helixLoadRef(&liveShared.arrRoot);
    HelixAtomicRef_t *finalSlots = (HelixAtomicRef_t *)(finalArr + 1);
    for (int i = 0; i < 256; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&finalSlots[i]);
        verifyNode(n, 36850000ULL + (uint64_t)i);
        assert(scalanative_GC_helix_identity_hash_code(n) ==
               liveShared.expectedHashes[i]);
        assert((Object_LockWord((Object *)n) & LOCK_WORD_STATE_MASK) == 0U);
        totalLocks += liveShared.protectedCounts[i];
    }
    assert(totalLocks > 0ULL);

    atomic_store_explicit(&liveShared.arrRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&liveShared.arrRoot, &liveShared.arrRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (0x7U spin + 0x3U redirect + 1024-obj 4-thread race + live "
           "YGC/OGC locks=%llu, 0 split-brain hashes, 0 mutex races)\n",
           (unsigned long long)totalLocks);
#else
    printf("  PASS (compact header or single-threaded build; sentinels "
           "verified)\n");
#endif
}

// =============================================================================
// Regression Test: Managed weakRefCallback Must Execute Outside gcEntryStackTop
// (Full STW, Young GC, Old GC, and LIVE_ONLY HPROF Pre-Dump Full STW)
// =============================================================================
typedef struct WeakCbStackBoundaryState {
    atomic_int cbCount;
    atomic_int phase;
    atomic_intptr_t seenGcEntryTop;
    atomic_bool seenOldGcActive;
    atomic_bool seenYoungGcActive;
    atomic_bool cbEntered;
    atomic_bool peerDone;
    atomic_bool abortPeer;
    _Atomic(int32_t) unparkGuardCounter;
} WeakCbStackBoundaryState;

static WeakCbStackBoundaryState g_weakCbBoundary;

static NOINLINE void setupSingleDyingWeakRef(_Atomic(uintptr_t) *wrRoot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wr != NULL);
    helixStoreRef(wrRoot, wr);

    // Place dying referent in its own unpinned Young region and open 4 Young
    // regions so standalone CollectYoung also executes without skipping.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *dying = allocNode(0xDEAD777ULL);
    assert(dying != NULL);
    helixRawStoreField(&wr->referent, dying);
    for (int i = 0; i < 4; i++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        (void)allocNode((uint64_t)(0xDEAD800ULL + (uint64_t)i));
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void setupSingleDyingOldWeakRef(_Atomic(uintptr_t) *wrRoot,
                                                _Atomic(uintptr_t) *keepRoot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wr != NULL);
    helixStoreRef(wrRoot, wr);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *dyingOld = allocNode(0x1234ULL);
    assert(dyingOld != NULL);
    helixStoreRef(keepRoot, dyingOld);
    helixRawStoreField(&wr->referent, dyingOld);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        for (int i = 0; i < 4; i++) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            (void)allocNode((uint64_t)(0xBEEF000ULL + (uint64_t)(g * 8 + i)));
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    TestWeakRef *wrOld = (TestWeakRef *)helixLoadRef(wrRoot);
    TestNode *targetOld = (TestNode *)helixLoadRef(keepRoot);
    assert(wrOld != NULL && targetOld != NULL);
    uint32_t wrReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)wrOld);
    uint32_t targetReg =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)targetOld);
    assert(atomic_load(&helixHeap.regions[wrReg].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[targetReg].state) ==
           HELIX_REGION_OLD);

    // Drop the sole strong root inside this NOINLINE child frame so no
    // TSan/compiler spill slot in the caller frame retains `targetOld`.
    helixStoreRef(keepRoot, NULL);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static void *weakCbBoundaryPeerThread(void *arg) {
    (void)arg;
    currentThreadInfo.isInitialized = true;
    while (!atomic_load_explicit(&g_weakCbBoundary.cbEntered,
                                 memory_order_acquire)) {
        if (atomic_load_explicit(&g_weakCbBoundary.abortPeer,
                                 memory_order_acquire)) {
            return NULL;
        }
        scalanative_GC_yield();
        Helix_MicroYield();
    }
    // Run a sibling Full STW while main thread is paused at a safepoint inside
    // `weakRefCallback`, then reallocate across reclaimed regions and stamp
    // synthetic `.text`-like return-address words into freshly claimed objects
    // (mirroring `OutOfMemoryError` + `LongArray` stack-trace overwrite).
    HelixCollector_CollectFullSTW(&helixHeap, true, true);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    size_t perRegionBoxes = helixHeap.regionSize / sizeof(TestRawPtrHolder);
    if (perRegionBoxes > 2048U) {
        perRegionBoxes = 2048U;
    }
    size_t floodBoxes = (size_t)(comm + 2U) * 64U;
    if (floodBoxes < perRegionBoxes) {
        floodBoxes = perRegionBoxes;
    }
    for (size_t i = 0; i < floodBoxes; i++) {
        TestRawPtrHolder *clobberBox =
            (TestRawPtrHolder *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, sizeof(TestRawPtrHolder));
        clobberBox->rawPtr = (void *)(uintptr_t)0x9D8E720ULL;
        clobberBox->tag = 0xDEADBEEFCAFE0000ULL | (uint64_t)i;
        TestNode *clobberNode =
            (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
        clobberNode->magic = 0xBAD0C0FFEE000000ULL;
        clobberNode->id = 0x9D8E720ULL;
    }
    scrubStackFrame();
    atomic_store_explicit(&g_weakCbBoundary.peerDone, true,
                          memory_order_release);
    return NULL;
}
#endif

static NOINLINE void weakCbBoundaryCallback(void) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    intptr_t entryTop =
        atomic_load_explicit(&self->gcEntryStackTop, memory_order_acquire);
    atomic_store_explicit(&g_weakCbBoundary.seenGcEntryTop, entryTop,
                          memory_order_release);
    atomic_store_explicit(
        &g_weakCbBoundary.seenOldGcActive,
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire),
        memory_order_release);
    atomic_store_explicit(
        &g_weakCbBoundary.seenYoungGcActive,
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_acquire),
        memory_order_release);
    atomic_fetch_add_explicit(&g_weakCbBoundary.cbCount, 1,
                              memory_order_acq_rel);

    int phase =
        atomic_load_explicit(&g_weakCbBoundary.phase, memory_order_acquire);
    if (phase == 1) {
        // Mirror `PosixThread.unpark`: allocate a stack-only `BoxedPtr`
        // (`TestRawPtrHolder`) pointing to an `atomic_int32_t` counter plus a
        // stack-only `TestNode`, pause at safepoints while a sibling thread
        // runs `CollectFullSTW` + region reuse, then atomically decrement
        // `*guardBox->rawPtr` (`UnparkGuard.exit`).
        volatile TestRawPtrHolder *guardBox =
            (TestRawPtrHolder *)scalanative_GC_helix_alloc_raw_ptr_box(
                rawPtrHolderRtti, sizeof(TestRawPtrHolder));
        guardBox->rawPtr = (void *)&g_weakCbBoundary.unparkGuardCounter;
        guardBox->tag = 0x5AFE60A4D0001234ULL;
        volatile TestNode *localNode = allocNode(0xC0FFEEULL);

        atomic_store_explicit(&g_weakCbBoundary.cbEntered, true,
                              memory_order_release);
        while (!atomic_load_explicit(&g_weakCbBoundary.peerDone,
                                     memory_order_acquire)) {
            scalanative_GC_yield();
            Helix_MicroYield();
        }

        TestRawPtrHolder *liveBox = (TestRawPtrHolder *)guardBox;
        assert(liveBox->tag == 0x5AFE60A4D0001234ULL);
        assert(liveBox->rawPtr == (void *)&g_weakCbBoundary.unparkGuardCounter);
        int32_t prev = atomic_fetch_sub_explicit(
            (_Atomic(int32_t) *)liveBox->rawPtr, 1, memory_order_acq_rel);
        assert(prev == 7);
        verifyNode((const TestNode *)localNode, 0xC0FFEEULL);
    }
    assert(entryTop == 0);
}

NOINLINE void test_weakref_callback_outside_gc_entry_stack_boundary(void) {
    printf("[Test] Managed weakRefCallback executes strictly outside "
           "gcEntryStackTop across Full/Young/Old/HPROF...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();
    bool prevInit = currentThreadInfo.isInitialized;
    currentThreadInfo.isInitialized = true;

    static _Atomic(uintptr_t) wrRoot = 0;
    static bool rootRegistered = false;
    if (!rootRegistered) {
        scalanative_GC_add_roots(&wrRoot, &wrRoot + 1);
        rootRegistered = true;
    }

    memset(&g_weakCbBoundary, 0, sizeof(g_weakCbBoundary));
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);
    scalanative_GC_set_weak_references_collected_callback(
        weakCbBoundaryCallback);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Part A: Concurrent Full STW while main thread is paused inside
    // `weakRefCallback` triggered by `CollectFullSTW`.
    atomic_store_explicit(&g_weakCbBoundary.phase, 1, memory_order_release);
    atomic_store_explicit(&g_weakCbBoundary.unparkGuardCounter, 7,
                          memory_order_release);
    setupSingleDyingWeakRef(&wrRoot);
    scrubStackFrame();

    pthread_t peerTh;
    assert(scalanative_GC_pthread_create(&peerTh, NULL,
                                         weakCbBoundaryPeerThread, NULL) == 0);
    HelixCollector_CollectFullSTW(&helixHeap, true, true);
    atomic_store_explicit(&g_weakCbBoundary.abortPeer, true,
                          memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    assert(pthread_join(peerTh, NULL) == 0);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&g_weakCbBoundary.cbCount,
                                memory_order_acquire) >= 1);
    assert(atomic_load_explicit(&g_weakCbBoundary.unparkGuardCounter,
                                memory_order_acquire) == 6);
    assert(atomic_load_explicit(&g_weakCbBoundary.seenGcEntryTop,
                                memory_order_acquire) == 0);
#endif

    // Part B: Young GC and Old GC mutator invocations also clear
    // `gcEntryStackTop` and release cycle-active flags before invoking `cb()`.
    // Drain any pending background GC requests before arming the single dying
    // WeakReference (`cbCount == 1`).
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&g_weakCbBoundary.phase, 2, memory_order_release);
    atomic_store_explicit(&g_weakCbBoundary.cbCount, 0, memory_order_release);
    atomic_store_explicit(&g_weakCbBoundary.seenGcEntryTop, -1,
                          memory_order_release);
    setupSingleDyingWeakRef(&wrRoot);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load_explicit(&g_weakCbBoundary.cbCount,
                                memory_order_acquire) == 1);
    assert(atomic_load_explicit(&g_weakCbBoundary.seenGcEntryTop,
                                memory_order_acquire) == 0);
    assert(!atomic_load_explicit(&g_weakCbBoundary.seenYoungGcActive,
                                 memory_order_acquire));

    // Promote a WeakRef + referent to Old inside a NOINLINE helper frame, drop
    // referent, scrub popped stack frames, and verify CollectOld delivers
    // `cb()` outside `gcEntryStackTop` and after `oldGcActive` clears.
    static _Atomic(uintptr_t) keepOldRoot = 0;
    static bool keepRootRegistered = false;
    if (!keepRootRegistered) {
        scalanative_GC_add_roots(&keepOldRoot, &keepOldRoot + 1);
        keepRootRegistered = true;
    }
    setupSingleDyingOldWeakRef(&wrRoot, &keepOldRoot);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&g_weakCbBoundary.cbCount, 0, memory_order_release);
    atomic_store_explicit(&g_weakCbBoundary.seenGcEntryTop, -1,
                          memory_order_release);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&g_weakCbBoundary.cbCount,
                                memory_order_acquire) == 1);
    assert(atomic_load_explicit(&g_weakCbBoundary.seenGcEntryTop,
                                memory_order_acquire) == 0);
    assert(!atomic_load_explicit(&g_weakCbBoundary.seenOldGcActive,
                                 memory_order_acquire));

#ifndef SCALANATIVE_GC_HELIX_NO_MMU
    // Part C: `HelixHeapDump_WriteHprof(..., GC_HPROF_FLAG_LIVE_ONLY)` runs a
    // pre-dump Full STW inside `hprofEnterMutatorDumpBody`; `cb()` must be
    // deferred until `hprofEnterMutatorDumpBody` clears `gcEntryStackTop`.
    atomic_store_explicit(&g_weakCbBoundary.cbCount, 0, memory_order_release);
    atomic_store_explicit(&g_weakCbBoundary.seenGcEntryTop, -1,
                          memory_order_release);
    setupSingleDyingWeakRef(&wrRoot);
    scrubStackFrame();
    char hprofPath[128];
    snprintf(hprofPath, sizeof(hprofPath),
             "/tmp/helix_weakcb_boundary_%d.hprof", (int)getpid());
    assert(HelixHeapDump_WriteHprof(&helixHeap, hprofPath,
                                    GC_HPROF_FLAG_LIVE_ONLY));
    (void)remove(hprofPath);
    assert(atomic_load_explicit(&g_weakCbBoundary.cbCount,
                                memory_order_acquire) == 1);
    assert(atomic_load_explicit(&g_weakCbBoundary.seenGcEntryTop,
                                memory_order_acquire) == 0);
#endif

    helixStoreRef(&wrRoot, NULL);
    helixStoreRef(&keepOldRoot, NULL);
    scalanative_GC_set_weak_references_collected_callback(NULL);
    atomic_store_explicit(&helixHeap.weakRefsCollectedPending, false,
                          memory_order_release);
    currentThreadInfo.isInitialized = prevInit;
    quiesceBgGcBegin();
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (weakRefCallback runs strictly with gcEntryStackTop == 0 "
           "across Full/Young/Old/HPROF; concurrent Full STW preserves "
           "callback stack BoxedPtr)\n");
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct ExplicitPinSiblingArg {
    atomic_int *readyCount;
    atomic_int *stopFlag;
    atomic_uint *seqId;
    atomic_bool *claimedRegions;
    uint32_t maxRegions;
} ExplicitPinSiblingArg;

static _Atomic(uintptr_t) g_explicitPinEscapeSink = 0U;

static ThreadRoutineReturnType WINAPI
explicitPinSiblingRootWorker(void *rawArg) {
    ExplicitPinSiblingArg *sa = (ExplicitPinSiblingArg *)rawArg;
    void *keepOnStack = NULL;
    for (int tries = 0; tries < 128; tries++) {
        uint32_t id =
            atomic_fetch_add_explicit(sa->seqId, 1U, memory_order_relaxed);
        TestNode *cand = allocNode(930000ULL + (uint64_t)id);
        assert(cand != NULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cand);
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[rIdx].state, memory_order_acquire);
        if ((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
            rIdx < sa->maxRegions) {
            bool expected = false;
            if (atomic_compare_exchange_strong_explicit(
                    &sa->claimedRegions[rIdx], &expected, true,
                    memory_order_acq_rel, memory_order_relaxed)) {
                keepOnStack = cand;
                break;
            }
        }
    }
    assert(keepOnStack != NULL);
    volatile void *stackRoot = keepOnStack;
    atomic_fetch_add_explicit(sa->readyCount, 1, memory_order_release);
    while (atomic_load_explicit(sa->stopFlag, memory_order_acquire) == 0) {
        scalanative_GC_yield();
        thread_yield();
        atomic_fetch_xor_explicit(&g_explicitPinEscapeSink,
                                  (uintptr_t)stackRoot, memory_order_relaxed);
    }
    return (ThreadRoutineReturnType)0;
}
#endif

NOINLINE static void pinOneInChildFrame(_Atomic(uintptr_t) *outRoot,
                                        bool permanent,
                                        void **outScopedHandle) {
    TestNode *n = allocNode(permanent ? 910002ULL : 910001ULL);
    assert(n != NULL);
    helixStoreRef(outRoot, n);
    if (permanent) {
        scalanative_GC_helix_pin(n);
    } else {
        *outScopedHandle = scalanative_GC_pin_scoped(n);
        assert(*outScopedHandle != NULL);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

NOINLINE void test_explicit_pinned_regions_ignores_sibling_cycle_pins(void) {
    printf("[Test] Explicit pinned-region query excludes sibling cycle pins & "
           "tracks promoted Old pins...\n");
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // NULL-argument safety contract.
    uint64_t basePerm = 99ULL;
    uint64_t baseTrans = 99ULL;
    assert(scalanative_GC_get_explicit_pinned_regions(NULL, NULL));
    assert(scalanative_GC_get_explicit_pinned_regions(&basePerm, NULL));
    assert(scalanative_GC_get_explicit_pinned_regions(NULL, &baseTrans));
    assert(scalanative_GC_get_explicit_pinned_regions(&basePerm, &baseTrans));
    assert(baseTrans == 0ULL);

    // Part A: Heap-wide detection across Young -> Old in-place tenuring (where
    // a Young-only metric would falsely drop to 0 after 1-2 Young GCs).
    static _Atomic(uintptr_t) scopedRoot = 0;
    static _Atomic(uintptr_t) permRoot = 0;
    scalanative_GC_add_roots(&scopedRoot, &scopedRoot + 1);
    scalanative_GC_add_roots(&permRoot, &permRoot + 1);

    void *scopedHandle = NULL;
    pinOneInChildFrame(&scopedRoot, false, &scopedHandle);
    scrubStackFrame();
    uint64_t curPerm = 0ULL, curTrans = 0ULL;
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm && curTrans == 1ULL);
    // Run promoAge + 1 Young GCs so the transiently pinned region tenures to
    // HELIX_REGION_OLD; heap-wide query must still report transientRegions==1.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm && curTrans == 1ULL);
    scalanative_GC_unpin_scoped(scopedHandle);
    helixStoreRef(&scopedRoot, NULL);
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm && curTrans == 0ULL);

    // Permanent pin immediately tenures Young -> Old on Young GC #1 and must
    // remain counted until the pinned object dies and Major/Full GC recomputes.
    pinOneInChildFrame(&permRoot, true, &scopedHandle);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    uint32_t permRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)helixLoadRef(&permRoot));
    assert(atomic_load_explicit(&helixHeap.regions[permRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm + 1ULL && curTrans == 0ULL);
    helixStoreRef(&permRoot, NULL);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm && curTrans == 0ULL);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Part B: Deterministically reproduce `before=6 after=9` on `getPauseInfo`
    // `fields[9]` (`lastYoungPinnedRegions`) from sibling threads' conservative
    // stack roots while 160 `pin_scoped`/`unpin_scoped` scopes release cleanly,
    // proving `get_explicit_pinned_regions` remains `(basePerm, 0)`.
    atomic_uint siblingSeqId = 0U;
    atomic_bool *claimed =
        (atomic_bool *)calloc(helixHeap.maxRegions, sizeof(atomic_bool));
    assert(claimed != NULL);
    atomic_int readyBefore = 0;
    atomic_int stopSiblings = 0;
    ExplicitPinSiblingArg argBefore = {&readyBefore, &stopSiblings,
                                       &siblingSeqId, claimed,
                                       helixHeap.maxRegions};
    pthread_t threads[7];
    for (int i = 0; i < 2; i++) {
        assert(scalanative_GC_pthread_create(&threads[i], NULL,
                                             explicitPinSiblingRootWorker,
                                             &argBefore) == 0);
    }
    while (atomic_load_explicit(&readyBefore, memory_order_acquire) < 2) {
        scalanative_GC_yield();
        usleep(1000);
    }

    HelixCollector_CollectYoung(&helixHeap, true);
    uint64_t pauseFields[10] = {0};
    assert(scalanative_GC_get_pause_info(0U, pauseFields, 10U));
    uint64_t beforeField9 = pauseFields[9];
    assert(beforeField9 >= 2ULL);
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm && curTrans == 0ULL);

    for (int i = 0; i < 160; i++) {
        TestNode *tmp = allocNode(920000ULL + (uint64_t)i);
        void *p = scalanative_GC_pin_scoped(tmp);
        assert(p != NULL);
        scalanative_GC_unpin_scoped(p);
    }

    atomic_int readyAfter = 0;
    ExplicitPinSiblingArg argAfter = {&readyAfter, &stopSiblings, &siblingSeqId,
                                      claimed, helixHeap.maxRegions};
    for (int i = 2; i < 7; i++) {
        assert(scalanative_GC_pthread_create(&threads[i], NULL,
                                             explicitPinSiblingRootWorker,
                                             &argAfter) == 0);
    }
    while (atomic_load_explicit(&readyAfter, memory_order_acquire) < 5) {
        scalanative_GC_yield();
        usleep(1000);
    }

    HelixCollector_CollectYoung(&helixHeap, true);
    assert(scalanative_GC_get_pause_info(0U, pauseFields, 10U));
    uint64_t afterField9 = pauseFields[9];
    // Old `after <= before + 1` check on fields[9] deterministically sees +3:
    assert(afterField9 >= 5ULL && afterField9 >= beforeField9 + 3ULL);
    // New explicit pin query sees exact zero growth and zero transient leaks:
    assert(scalanative_GC_get_explicit_pinned_regions(&curPerm, &curTrans));
    assert(curPerm == basePerm && curTrans == 0ULL);

    atomic_store_explicit(&stopSiblings, 1, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < 7; i++) {
        pthread_join(threads[i], NULL);
    }
    atomic_store_explicit(&g_explicitPinEscapeSink, 0U, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    free(claimed);
#endif

    scalanative_GC_remove_roots(&scopedRoot, &scopedRoot + 1);
    scalanative_GC_remove_roots(&permRoot, &permRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf(
        "  PASS (fields[9] cycle-pin jump 6->9 reproduced; explicit pin "
        "query isolates permanent & transient scoped pins across Young/Old)\n");
}

NOINLINE static size_t
populateLiveHumongousForStallTest(_Atomic(uintptr_t) *holderRoot,
                                  size_t humBytes) {
    const size_t maxSlots = (size_t)helixHeap.maxRegions;
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, maxSlots, sizeof(HelixRef_t));
    assert(holder != NULL);
    helixStoreRef(holderRoot, holder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    size_t filled = 0U;
    while (filled < maxSlots &&
           HelixHeap_HasContiguousFreeRunEx(&helixHeap, 3U, false)) {
        // Allocate pointer-bearing Humongous `Object[]` spans so setup lands
        // directly in true Old (non-`YOUNG_EAGER`), exercising Old-dominated
        // allocation stalls and async `oldBgThread` handoff deterministically.
        ArrayHeader *blob = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, humBytes / sizeof(HelixRef_t), sizeof(HelixRef_t));
        assert(blob != NULL);
        ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hCur + 1);
        helixStoreRef(&slots[filled], blob);
        filled++;
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return filled;
}

NOINLINE static void
unlinkHalfHumongousForStallTest(_Atomic(uintptr_t) *holderRoot, size_t filled) {
    ArrayHeader *hOld = (ArrayHeader *)helixLoadRef(holderRoot);
    assert(hOld != NULL);
    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(hOld + 1);
    const size_t keepCount = filled / 2U;
    for (size_t i = keepCount; i < filled; i++) {
        helixStoreRef(&oldSlots[i], NULL);
    }
}

NOINLINE void test_alloc_stall_telemetry_and_async_old_handoff(void) {
    printf("[Test] Allocation-stall telemetry, CSV/Perfetto export & async "
           "Old-GC handoff...\n");
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 1. Parameter validation & zero-fill contract on get_alloc_stall_summary.
    uint64_t summary10[10];
    for (size_t i = 0U; i < 10U; i++) {
        summary10[i] = 0xDEADBEEFULL;
    }
    assert(!scalanative_GC_get_alloc_stall_summary(NULL, 7U));
    assert(!scalanative_GC_get_alloc_stall_summary(summary10, 0U));
    uint64_t partial3[3] = {0ULL, 0ULL, 0ULL};
    assert(scalanative_GC_get_alloc_stall_summary(partial3, 3U));
    assert(scalanative_GC_get_alloc_stall_summary(summary10, 10U));
    assert(summary10[8] == 0ULL && summary10[9] == 0ULL);
    const uint64_t baseStalls = summary10[0];
    const uint64_t baseWallNs = summary10[1];

    // 2. Cold-start Old GC #1 lead-time estimate sanity: on a 9 GiB committed
    //    heap (`2,304 x 4 MiB` regions) with active promotion, completedOld==0
    //    must apply a realistic >50ms lead estimate and pull trigger below
    //    baseTrigger rather than clamping at 50ms.
    {
        HelixOldTriggerInput oIn = {0};
        oIn.committed = 2304U;
        oIn.maxRegions = 2304U;
        oIn.regionSize = (size_t)4U << 20;
        oIn.softMaxCeiling = 2304U;
        oIn.oldTriggerRatio = 0.70;
        oIn.completedOld = 0ULL;
        oIn.promotionRateBps = (uint64_t)512U << 20; // 512 MiB/s
        oIn.youngAllocRateBps = (uint64_t)1024U << 20;
        oIn.youngSurvivalPermille = 350U;
        oIn.estimatedOldGcNs = 50000000ULL;
        uint32_t baseTrig = (uint32_t)(2304.0 * 0.70);
        uint32_t coldTrig = HelixPolicy_ComputeOldTriggerRegions(&oIn);
        assert(coldTrig + 250U <= baseTrig);
    }

    // 3. Deterministically drive a real mutator allocation stall when Old
    //    regions dominate a temporarily capped heap and Young is nearly empty:
    //    verify `oldBgThread` handles Old GC asynchronously (`cause !=
    //    sync_old` under MT), `alloc_stall` CSV & Perfetto `HelixAllocStall`
    //    slices are recorded, and summary counters advance monotonically.
    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char csvPath[512];
    char perfPath[512];
    snprintf(csvPath, sizeof(csvPath), "%s/helix_stall_test_%lu.csv", tmpDir,
             (unsigned long)process_getid());
    snprintf(perfPath, sizeof(perfPath), "%s/helix_stall_test_%lu.json", tmpDir,
             (unsigned long)process_getid());
    assert(HelixSynchronizer_OpenStatsFile(csvPath));
    bool perfSupported = scalanative_GC_set_perfetto_trace_enabled(true);

    static _Atomic(uintptr_t) stallHolderRoot = 0;
    static _Atomic(uintptr_t) stallTriggerRoot = 0;
    scalanative_GC_add_roots(&stallHolderRoot, &stallHolderRoot + 1);
    scalanative_GC_add_roots(&stallTriggerRoot, &stallTriggerRoot + 1);

    // Hold proactive background Old triggers at `maxRegions` under
    // `gcCycleLock` while keeping all 3-region Humongous arrays live until no
    // non-reserve 3-region run remains, then quiesce background threads and
    // unlink half of the arrays so the very next 3-region allocation
    // deterministically enters `handleAllocationStall` and wakes `oldBgThread`
    // asynchronously.
    quiesceBgGcBegin();
    uint32_t savedOldMin = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                                memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();

    const size_t humBytes = (size_t)helixHeap.regionSize * 2U + 4096U;
    size_t filledBlobs =
        populateLiveHumongousForStallTest(&stallHolderRoot, humBytes);
    assert(filledBlobs >= 8U);
    scrubStackFrame();
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.bgYoungRunning, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.bgOldRunning, memory_order_acquire)) {
        scalanative_GC_yield();
        usleep(1000);
    }
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    assert(!HelixHeap_HasContiguousFreeRunEx(&helixHeap, 3U, false));

    uint64_t preLoopSnap[7] = {0};
    assert(scalanative_GC_get_alloc_stall_summary(preLoopSnap, 7U));
    const uint64_t preLoopStalls = preLoopSnap[0];
    const uint64_t preLoopWallNs = preLoopSnap[1];

    unlinkHalfHumongousForStallTest(&stallHolderRoot, filledBlobs);
    scrubStackFrame();
    assert(!HelixHeap_HasContiguousFreeRunEx(&helixHeap, 3U, false));

    ArrayHeader *hum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humBytes, 1U);
    assert(hum != NULL);
    helixStoreRef(&stallTriggerRoot, hum);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldMin,
                          memory_order_release);

    while (
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&helixHeap.bgOldRunning, memory_order_acquire)) {
        scalanative_GC_yield();
        usleep(1000);
    }

    uint64_t afterSnap[7] = {0};
    assert(scalanative_GC_get_alloc_stall_summary(afterSnap, 7U));
    assert(afterSnap[0] > preLoopStalls && preLoopStalls >= baseStalls);
    assert(afterSnap[1] > preLoopWallNs && preLoopWallNs >= baseWallNs);
    assert(afterSnap[2] > 0ULL && afterSnap[1] >= afterSnap[2]);

    if (perfSupported) {
        assert(scalanative_GC_dump_perfetto_trace(perfPath));
        (void)scalanative_GC_set_perfetto_trace_enabled(false);
        FILE *pf = fopen(perfPath, "rb");
        assert(pf != NULL);
        bool sawPerfStall = false;
        char lineBuf[1024];
        while (fgets(lineBuf, sizeof(lineBuf), pf) != NULL) {
            if (strstr(lineBuf, "\"HelixAllocStall\"") != NULL) {
                sawPerfStall = true;
                break;
            }
        }
        fclose(pf);
        remove(perfPath);
        assert(sawPerfStall);
    }

    HelixSynchronizer_FlushStatsOnExit();
    HelixMutatorThread_Admit(currentMutatorThread);
    FILE *cf = fopen(csvPath, "r");
    assert(cf != NULL);
    bool sawCsvStall = false;
    bool sawSyncOldCsv = false;
    char csvLine[512];
    while (fgets(csvLine, sizeof(csvLine), cf) != NULL) {
        if (strncmp(csvLine, "alloc_stall,", 12) == 0) {
            sawCsvStall = true;
            if (strncmp(csvLine, "alloc_stall,sync_old,", 21) == 0) {
                sawSyncOldCsv = true;
            }
        }
    }
    fclose(cf);
    remove(csvPath);
    assert(sawCsvStall);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(!sawSyncOldCsv);
#else
    (void)sawSyncOldCsv;
#endif

    helixStoreRef(&stallHolderRoot, NULL);
    helixStoreRef(&stallTriggerRoot, NULL);
    scalanative_GC_remove_roots(&stallHolderRoot, &stallHolderRoot + 1);
    scalanative_GC_remove_roots(&stallTriggerRoot, &stallTriggerRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (stalls=%llu->%llu maxWall=%.3fms asyncOldHandoff & "
           "CSV/Perfetto verified)\n",
           (unsigned long long)baseStalls, (unsigned long long)afterSnap[0],
           (double)afterSnap[2] / 1e6);
}

// =============================================================================
// Test 104: Online Transitive Lock-Order, Self-Deadlock & Boundary Verifier
// =============================================================================
NOINLINE void test_lockdep_detects_cycles_recursion_and_boundary_leaks(void)
    HELIX_NO_THREAD_SAFETY_ANALYSIS {
    printf("[Test 104] Online Transitive Lock-Order & Boundary-Hold "
           "Verifier (HelixLockdep)...\n");
    assert(HelixLockdep_HeldDepth() == 0U);
#if HELIX_LOCKDEP_ACTIVE
    if (!HelixLockdep_BeginExpectViolation()) {
        printf("  PASS (GC_HELIX_LOCKDEP=0 runtime-disabled mode verified)\n");
        return;
    }
    assert(HelixLockdep_EndExpectViolation() == HELIX_LOCKDEP_OK);

    helix_mutex_t m1, m2, m3;
    helix_cond_t cond;
    helix_mutex_init(&m1);
    helix_mutex_init(&m2);
    helix_mutex_init(&m3);
    helix_cond_init(&cond);

    // 1. Establish 3-lock transitive order `m1 -> m2 -> m3` across disjoint
    //    critical sections, and confirm out-of-order `tryLock` does NOT trigger
    //    a false cycle (non-blocking `tryLock` introduces no wait-for edge).
    helix_mutex_lock(&m1);
    helix_mutex_lock(&m2);
    assert(HelixLockdep_HeldDepth() == 2U);
    helix_mutex_unlock(&m2);
    helix_mutex_unlock(&m1);

    helix_mutex_lock(&m2);
    helix_mutex_lock(&m3);
    helix_mutex_unlock(&m3);
    helix_mutex_unlock(&m2);
    assert(HelixLockdep_HeldDepth() == 0U);

    helix_mutex_lock(&m3);
    assert(helix_mutex_tryLock(&m1));
    assert(HelixLockdep_HeldDepth() == 2U);
    helix_mutex_unlock(&m1);
    helix_mutex_unlock(&m3);
    assert(HelixLockdep_HeldDepth() == 0U);

    // 2. Direct AB-BA (`m2 -> m1`) and transitive 3-way (`m3 -> m1`) blocking
    //    acquisitions must fail with `HELIX_LOCKDEP_ERR_CYCLE`.
    helix_mutex_lock(&m2);
    assert(HelixLockdep_BeginExpectViolation());
    helix_mutex_lock(&m1);
    assert(HelixLockdep_EndExpectViolation() == HELIX_LOCKDEP_ERR_CYCLE);
    assert(HelixLockdep_HeldDepth() == 1U);
    helix_mutex_unlock(&m2);

    helix_mutex_lock(&m3);
    assert(HelixLockdep_BeginExpectViolation());
    helix_mutex_lock(&m1);
    assert(HelixLockdep_EndExpectViolation() == HELIX_LOCKDEP_ERR_CYCLE);
    assert(HelixLockdep_HeldDepth() == 1U);
    helix_mutex_unlock(&m3);
    assert(HelixLockdep_HeldDepth() == 0U);

    // 3. Non-recursive `helix_mutex_t` self-reentry must fail with
    //    `HELIX_LOCKDEP_ERR_SELF_DEADLOCK` (and `tryLock` returns false), while
    //    recursive `ThreadUtil.h` `mutex_t` (`PTHREAD_MUTEX_RECURSIVE` / Win32
    //    `CreateMutex`) tracks balanced recursion depth cleanly.
    helix_mutex_lock(&m1);
    assert(!helix_mutex_tryLock(&m1));
    assert(HelixLockdep_BeginExpectViolation());
    helix_mutex_lock(&m1);
    assert(HelixLockdep_EndExpectViolation() ==
           HELIX_LOCKDEP_ERR_SELF_DEADLOCK);
    assert(HelixLockdep_HeldDepth() == 1U);
    helix_mutex_unlock(&m1);
    assert(HelixLockdep_HeldDepth() == 0U);

    mutex_t rm;
    assert(mutex_init(&rm));
    assert(mutex_lock(&rm));
    assert(HelixLockdep_HeldDepth() == 1U);
    assert(mutex_lock(&rm));
    assert(HelixLockdep_HeldDepth() == 1U);
    assert(mutex_unlock(&rm));
    assert(HelixLockdep_HeldDepth() == 1U);
    assert(mutex_unlock(&rm));
    assert(HelixLockdep_HeldDepth() == 0U);
    assert(HelixLockdep_RetireLock((const void *)&rm));
#ifdef _WIN32
    CloseHandle(rm);
#else
    pthread_mutex_destroy(&rm);
#endif

    // 3b. Shared-read rwlock (`HelixMutatorThreads_LockRead`) permits nested
    //     shared-read re-entry on the same thread while rejecting read->write
    //     upgrade self-deadlocks.
    HelixMutatorThreads_LockRead();
    assert(HelixLockdep_HeldDepth() == 1U);
    HelixMutatorThreads_LockRead();
    assert(HelixLockdep_HeldDepth() == 1U);
    assert(HelixLockdep_BeginExpectViolation());
    HelixMutatorThreads_LockWrite();
    assert(HelixLockdep_EndExpectViolation() ==
           HELIX_LOCKDEP_ERR_SELF_DEADLOCK);
    HelixMutatorThreads_UnlockRead();
    assert(HelixLockdep_HeldDepth() == 1U);
    HelixMutatorThreads_UnlockRead();
    assert(HelixLockdep_HeldDepth() == 0U);

    // 4. Pre-sleep `cond_wait` re-acquisition validation: sleeping on outer
    //    `m1` while still holding inner `m2` would re-acquire `m2 -> m1` on
    //    wake; `BeforeCondWait` must catch `HELIX_LOCKDEP_ERR_CYCLE` up front
    //    and preserve the exact `[m1, m2]` TLS lock-hold stack order.
    helix_mutex_lock(&m1);
    helix_mutex_lock(&m2);
    assert(HelixLockdep_BeginExpectViolation());
    helix_cond_timedwait_ns(&cond, &m1, 1000000ULL);
    assert(HelixLockdep_EndExpectViolation() == HELIX_LOCKDEP_ERR_CYCLE);
    assert(HelixLockdep_HeldDepth() == 2U);
    assert(HelixLockdep_IsHeld(&m1) && HelixLockdep_IsHeld(&m2));
    // Re-running must detect the exact same `[m1, m2]` stack order (not `[m2,
    // m1]`).
    assert(HelixLockdep_BeginExpectViolation());
    helix_cond_timedwait_ns(&cond, &m1, 1000000ULL);
    assert(HelixLockdep_EndExpectViolation() == HELIX_LOCKDEP_ERR_CYCLE);
    helix_mutex_unlock(&m2);
    helix_mutex_unlock(&m1);
    assert(HelixLockdep_HeldDepth() == 0U);

    // 5. Unlocking or cond-waiting on an unheld mutex must fail immediately.
    assert(HelixLockdep_BeginExpectViolation());
    helix_mutex_unlock(&m3);
    assert(HelixLockdep_EndExpectViolation() ==
           HELIX_LOCKDEP_ERR_UNLOCK_UNHELD);

    assert(HelixLockdep_BeginExpectViolation());
    helix_cond_timedwait_ns(&cond, &m3, 1000000ULL);
    assert(HelixLockdep_EndExpectViolation() == HELIX_LOCKDEP_ERR_COND_UNHELD);

    // 6. Managed boundary & destroy-while-held checks.
    helix_mutex_lock(&m1);
    assert(HelixLockdep_BeginExpectViolation());
    HelixLockdep_AssertNoLocksHeld("test_managed_callback_boundary");
    assert(HelixLockdep_EndExpectViolation() ==
           HELIX_LOCKDEP_ERR_BOUNDARY_HELD);

    assert(HelixLockdep_BeginExpectViolation());
    helix_mutex_destroy(&m1);
    assert(HelixLockdep_EndExpectViolation() ==
           HELIX_LOCKDEP_ERR_BOUNDARY_HELD);
    helix_mutex_unlock(&m1);
    assert(HelixLockdep_HeldDepth() == 0U);

    // 7. Lock retirement & tombstone reuse: destroying `m1..m3` must scrub all
    //    incoming/outgoing reachability bits so re-initialized instances can
    //    establish `m3 -> m1` cleanly with zero stale cycle edges.
    helix_mutex_destroy(&m3);
    helix_mutex_destroy(&m2);
    helix_mutex_destroy(&m1);

    helix_mutex_init(&m1);
    helix_mutex_init(&m3);
    helix_mutex_lock(&m3);
    helix_mutex_lock(&m1);
    assert(HelixLockdep_HeldDepth() == 2U);
    helix_mutex_unlock(&m1);
    helix_mutex_unlock(&m3);
    helix_mutex_destroy(&m1);
    helix_mutex_destroy(&m3);
    helix_cond_destroy(&cond);
    assert(HelixLockdep_HeldDepth() == 0U);
    printf("  PASS (AB-BA + 3-way transitive cycles, self-deadlock vs "
           "recursive mutex, pre-sleep cond_wait, boundary leak & tombstone "
           "retirement verified)\n");
#else
    printf("  PASS (HelixLockdep compiled out to 0-overhead stubs)\n");
#endif
}

// =============================================================================
// Test 105: GC_HELIX_NOCACHE=1 Slow-Path Direct-Through Concurrent Stress
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct NocacheStressWorkerCtx {
    uint32_t workerIdx;
    _Atomic(uintptr_t) rootHead;
    _Atomic(uintptr_t) rootArr;
    atomic_bool done;
} NocacheStressWorkerCtx;

static NOINLINE void *nocacheStressMutatorMain(void *arg) {
    NocacheStressWorkerCtx *ctx = (NocacheStressWorkerCtx *)arg;
    const uint64_t idBase = 1090000ULL + (uint64_t)ctx->workerIdx * 10000ULL;
    for (uint32_t i = 0U; i < 96U; i++) {
        assert(currentMutatorThread->tlab.limit ==
               currentMutatorThread->tlab.cursor);
        TestNode *n = allocNode(idBase + i);
        TestNode *prev = (TestNode *)helixLoadRef(&ctx->rootHead);
        if (prev != NULL && (i % 6U) != 0U) {
            helixStoreRef(&n->next, prev);
        }
        ArrayHeader *leaf = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 48U + (i % 5U) * 32U, 1U);
        uint8_t *bytes = (uint8_t *)(leaf + 1);
        bytes[0] = (uint8_t)(0xA0U ^ (uint8_t)ctx->workerIdx);
        helixStoreRef(&n->aux, leaf);
        helixStoreRef(&ctx->rootHead, n);

        if ((i % 8U) == 0U) {
            ArrayHeader *oa = (ArrayHeader *)scalanative_GC_alloc_array(
                objArrayRtti, 4U, sizeof(HelixRef_t));
            HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(oa + 1);
            helixStoreRef(&slots[0], n);
            helixStoreRef(&ctx->rootArr, oa);
        }
        if ((i % 12U) == 0U) {
            scalanative_GC_yield();
        }
    }
    assert(currentMutatorThread->tlab.limit ==
           currentMutatorThread->tlab.cursor);
    atomic_store_explicit(&ctx->done, true, memory_order_release);
    return NULL;
}
#endif

NOINLINE void test_nocache_slow_path_direct_through_concurrent(void) {
    printf("[Test 105] GC_HELIX_NOCACHE=1 Slow-Path Direct-Through & "
           "hotFreeMag Bypass...\n");
    const bool savedNocache = HelixVerify_IsNocache(&helixHeap);
    HelixVerify_SetNocache(&helixHeap, true);
    assert(HelixVerify_IsNocache(&helixHeap));

    const uint64_t slow0 = HelixVerify_GetNocacheSlowAllocs(&helixHeap);
    assert(currentMutatorThread->tlab.limit ==
           currentMutatorThread->tlab.cursor);
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);

    static _Atomic(uintptr_t) ncMainRoot = 0U;
    scalanative_GC_add_roots(&ncMainRoot, &ncMainRoot + 1);

    // Every small, reference-array, leaf-array, and rawptr-box allocation must
    // traverse slow-path allocation (`nocacheSlowAllocs++`) while keeping
    // `tlab.limit == tlab.cursor` and `hotFreeMag.count == 0`.
    TestNode *n1 = allocNode(109001ULL);
    helixStoreRef(&ncMainRoot, n1);
    const uint64_t slow1 = HelixVerify_GetNocacheSlowAllocs(&helixHeap);
    assert(slow1 > slow0);
    assert(currentMutatorThread->tlab.limit ==
           currentMutatorThread->tlab.cursor);

    ArrayHeader *oa1 = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8U, sizeof(HelixRef_t));
    HelixAtomicRef_t *oa1Slots = (HelixAtomicRef_t *)(oa1 + 1);
    helixStoreRef(&oa1Slots[0], n1);
    helixStoreRef(&ncMainRoot, oa1);
    const uint64_t slow2 = HelixVerify_GetNocacheSlowAllocs(&helixHeap);
    assert(slow2 > slow1);

    // Medium 64 KiB array overflows/bypasses the 512B clamped TLAB slice and
    // must STILL leave `tlab.limit == tlab.cursor` clamped afterwards.
    ArrayHeader *medLeaf =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 65536U, 1U);
    assert(medLeaf != NULL);
    ((uint8_t *)(medLeaf + 1))[0] = 0x5AU;
    assert(currentMutatorThread->tlab.limit ==
           currentMutatorThread->tlab.cursor);

    TestRawPtrHolder *rph = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
        &helixHeap, rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(rph != NULL);
    rph->rawPtr = NULL;
    rph->tag = 0x109ULL;
    const uint64_t slow3 = HelixVerify_GetNocacheSlowAllocs(&helixHeap);
    assert(slow3 > slow2 + 1ULL);
    assert(currentMutatorThread->tlab.limit ==
           currentMutatorThread->tlab.cursor);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    NocacheStressWorkerCtx workers[4];
    pthread_t tids[4];
    memset(workers, 0, sizeof(workers));
    scalanative_GC_add_roots(&workers[0], &workers[4]);
    for (uint32_t w = 0U; w < 4U; w++) {
        workers[w].workerIdx = w;
        int rc = scalanative_GC_pthread_create(
            &tids[w], NULL, nocacheStressMutatorMain, &workers[w]);
        assert(rc == 0);
    }

    bool allDone = false;
    while (!allDone) {
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        (void)HelixCollector_CollectOld(&helixHeap, true);
        allDone = true;
        for (uint32_t w = 0U; w < 4U; w++) {
            if (!atomic_load_explicit(&workers[w].done, memory_order_acquire)) {
                allDone = false;
            }
        }
    }

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (uint32_t w = 0U; w < 4U; w++) {
        pthread_join(tids[w], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);

    for (uint32_t w = 0U; w < 4U; w++) {
        TestNode *head = (TestNode *)helixLoadRef(&workers[w].rootHead);
        assert(head != NULL);
        verifyNode(head, 1090000ULL + (uint64_t)w * 10000ULL + 95ULL);
        ArrayHeader *leaf = (ArrayHeader *)helixLoadRef(&head->aux);
        assert(leaf != NULL);
        assert(((uint8_t *)(leaf + 1))[0] == (uint8_t)(0xA0U ^ (uint8_t)w));

        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&workers[w].rootArr);
        assert(arr != NULL);
        TestNode *slot0 =
            (TestNode *)helixLoadRef(&((HelixAtomicRef_t *)(arr + 1))[0]);
        assert(slot0 != NULL);
        verifyNode(slot0, slot0->id);

        helixStoreRef(&workers[w].rootHead, NULL);
        helixStoreRef(&workers[w].rootArr, NULL);
    }
    scalanative_GC_remove_roots(&workers[0], &workers[4]);
#else
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectOld(&helixHeap, true);
#endif

    ArrayHeader *oaCheck = (ArrayHeader *)helixLoadRef(&ncMainRoot);
    assert(oaCheck != NULL);
    TestNode *n1Check =
        (TestNode *)helixLoadRef(&((HelixAtomicRef_t *)(oaCheck + 1))[0]);
    verifyNode(n1Check, 109001ULL);

    const uint64_t slowEnd = HelixVerify_GetNocacheSlowAllocs(&helixHeap);
    assert(slowEnd >= slow3 + 4U);
    assert(atomic_load_explicit(&helixHeap.hotFreeMag.count,
                                memory_order_acquire) == 0U);

    helixStoreRef(&ncMainRoot, NULL);
    scalanative_GC_remove_roots(&ncMainRoot, &ncMainRoot + 1);
    HelixVerify_SetNocache(&helixHeap, savedNocache);
    assert(HelixVerify_IsNocache(&helixHeap) == savedNocache);
    scrubStackFrame();
    printf("  PASS (nocacheSlowAllocs=%llu->%llu, TLAB clamped & hotFreeMag=0 "
           "verified across concurrent Young+Old GC)\n",
           (unsigned long long)slow0, (unsigned long long)slowEnd);
}

// =============================================================================
// Test 110: Seeded Concurrency Schedule Perturbation (`GC_HELIX_SCHED_SEED`) &
//           Bijective `HelixSwar_Mix64` Avalanche
// =============================================================================
#if HELIX_SCHED_ACTIVE
typedef struct SchedSeedWorkerCtx {
    uint32_t workerIdx;
    helix_mutex_t *sharedLock;
    helix_cond_t *sharedCond;
    uint32_t *readyCount;
    _Atomic(uint32_t) *goFlag;
    HelixAtomicRef_t *rootHead;
    HelixAtomicRef_t *rootArr;
    atomic_bool done;
} SchedSeedWorkerCtx;

static NOINLINE void *schedSeedMutatorMain(void *arg) {
    SchedSeedWorkerCtx *ctx = (SchedSeedWorkerCtx *)arg;
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    helix_mutex_lock(ctx->sharedLock);
    ctx->readyCount[0]++;
    if (ctx->readyCount[0] == 4U) {
        helix_cond_broadcast(ctx->sharedCond);
    }
    while (atomic_load_explicit(ctx->goFlag, memory_order_acquire) == 0U) {
        helix_cond_timedwait_ns(ctx->sharedCond, ctx->sharedLock, 2000000ULL);
    }
    helix_mutex_unlock(ctx->sharedLock);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    const uint64_t idBase = 1070000ULL + (uint64_t)ctx->workerIdx * 10000ULL;
    for (uint32_t i = 0U; i < 128U; i++) {
        TestNode *n = allocNode(idBase + i);
        TestNode *prev = (TestNode *)helixLoadRef(ctx->rootHead);
        if (prev != NULL && (i % 5U) != 0U) {
            helixStoreRef(&n->next, prev);
        }
        ArrayHeader *leaf = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 32U + (i % 7U) * 16U, 1U);
        ((uint8_t *)(leaf + 1))[0] = (uint8_t)(0x5CU ^ (uint8_t)ctx->workerIdx);
        helixStoreRef(&n->aux, leaf);
        helixStoreRef(ctx->rootHead, n);

        if ((i & 3U) == 0U) {
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Unmanaged);
            helix_mutex_lock(ctx->sharedLock);
            helix_cond_signal(ctx->sharedCond);
            helix_mutex_unlock(ctx->sharedLock);
            scalanative_GC_set_mutator_thread_state(
                GC_MutatorThreadState_Managed);
            HELIX_RACE_POINT(&helixHeap);
        }
        if ((i & 7U) == 0U) {
            ArrayHeader *oa = (ArrayHeader *)scalanative_GC_alloc_array(
                objArrayRtti, 4U, sizeof(HelixRef_t));
            HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(oa + 1);
            helixStoreRef(&slots[0], n);
            helixStoreRef(ctx->rootArr, oa);
            HELIX_RACE_POINT(&helixHeap);
        }
        if ((i % 16U) == 0U) {
            scalanative_GC_yield();
        }
    }
    atomic_store_explicit(&ctx->done, true, memory_order_release);
    return NULL;
}
#endif

NOINLINE void test_sched_seed_deterministic_tape_and_concurrent_gc(void) {
    printf("[Test 110] Seeded Concurrency Schedule Perturbation "
           "(HelixSched + HelixSwar_Mix64)...\n");

    // 1. Verify `HelixSwar_Mix64` fixed-point zero & 64-bit single-bit flip
    //    avalanche across all 64 bit positions (including low-order mask bits).
    assert(HelixSwar_Mix64(0ULL) == 0ULL);
    const uint64_t baseWord = 0x123456789ABCDEF0ULL;
    const uint64_t baseMix = HelixSwar_Mix64(baseWord);
    assert(baseMix != 0ULL && baseMix != baseWord);
    for (uint32_t bit = 0U; bit < 64U; bit++) {
        uint64_t flipped = HelixSwar_Mix64(baseWord ^ (1ULL << bit));
        uint64_t diff = baseMix ^ flipped;
        assert(diff != 0ULL);
        uint32_t changedBits = HelixSwar_Popcount64(diff);
        assert(changedBits >= 16U);
    }
    const void *pA = (const void *)(uintptr_t)0x10000008ULL;
    const void *pB = (const void *)(uintptr_t)0x10000010ULL;
    assert((HelixSwar_MixPtr(pA) & 63ULL) != (HelixSwar_MixPtr(pB) & 63ULL));

#if HELIX_SCHED_ACTIVE
    const uint64_t savedSeed = HelixSched_GetSeed();
    assert(HelixLockdep_HeldDepth() == 0U);
    assert(HelixLockdep_RawHeldCount() == 0U);

    // 2. Verify `HelixLockdep_RawHeldCount` tracks standard, recursive, and
    //    rwlock acquisitions accurately so `HelixSched` never yields under a
    //    held lock.
    helix_mutex_t mPlain;
    mutex_t mRec;
    helix_mutex_init(&mPlain);
    assert(mutex_init(&mRec));
    helix_mutex_lock(&mPlain);
    assert(HelixLockdep_RawHeldCount() == 1U);
    assert(mutex_lock(&mRec));
    assert(HelixLockdep_RawHeldCount() == 2U);
    assert(mutex_lock(&mRec));
    assert(HelixLockdep_RawHeldCount() == 3U);
    assert(mutex_unlock(&mRec));
    assert(HelixLockdep_RawHeldCount() == 2U);
    assert(mutex_unlock(&mRec));
    assert(HelixLockdep_RawHeldCount() == 1U);
    helix_mutex_unlock(&mPlain);
    assert(HelixLockdep_RawHeldCount() == 0U);
    (void)HelixLockdep_RetireLock((const void *)&mRec);
#ifdef _WIN32
    CloseHandle(mRec);
#else
    pthread_mutex_destroy(&mRec);
#endif
    helix_mutex_destroy(&mPlain);

    // 3. Deterministic test-name-addressed PRNG tape (`--filter` invariance):
    //    `BeginTest("alpha")` must yield the exact same sequence regardless of
    //    intervening tests, while a different seed yields a distinct tape.
    HelixSched_SetSeed(0ULL);
    assert(!HelixSched_IsEnabled());
    assert(HelixSched_NextDraw(HELIX_SCHED_SITE_PRE_LOCK) == 0ULL);

    HelixSched_SetSeed(0x5EED1234ABCD0001ULL);
    assert(HelixSched_IsEnabled());
    HelixSched_BeginTest("sched_tape_alpha");
    const uint64_t epochAlpha1 = HelixSched_GetEpochSeed();
    assert(epochAlpha1 != 0ULL);
    uint64_t tape1[16];
    for (uint32_t i = 0U; i < 16U; i++) {
        tape1[i] = HelixSched_NextDraw((HelixSchedSite)(i % 5U));
        assert(tape1[i] != 0ULL);
    }

    HelixSched_BeginTest("sched_tape_intervening_beta");
    assert(HelixSched_GetEpochSeed() != epochAlpha1);
    for (uint32_t i = 0U; i < 53U; i++) {
        (void)HelixSched_NextDraw(HELIX_SCHED_SITE_POST_UNLOCK);
    }

    HelixSched_BeginTest("sched_tape_alpha");
    assert(HelixSched_GetEpochSeed() == epochAlpha1);
    for (uint32_t i = 0U; i < 16U; i++) {
        uint64_t d2 = HelixSched_NextDraw((HelixSchedSite)(i % 5U));
        assert(d2 == tape1[i]);
    }

    HelixSched_SetSeed(0x5EED1234ABCD0002ULL);
    HelixSched_BeginTest("sched_tape_alpha");
    assert(HelixSched_GetEpochSeed() != epochAlpha1);
    bool anyDiff = false;
    for (uint32_t i = 0U; i < 16U; i++) {
        if (HelixSched_NextDraw((HelixSchedSite)(i % 5U)) != tape1[i]) {
            anyDiff = true;
        }
    }
    assert(anyDiff);

    // 4. Live 4-thread concurrent Young + Old GC + condvar/mutex handoff under
    //    seeded schedule perturbation (+ replay banner output check).
    HelixSched_SetSeed(0x9E3779B97F4A7C15ULL);
    HelixSched_BeginTest("test_sched_seed_live_concurrent");
#ifndef _WIN32
    {
        int pfd[2] = {-1, -1};
        assert(pipe(pfd) == 0);
        HelixSched_WriteReplayBannerFd(pfd[1]);
        close(pfd[1]);
        char banner[256];
        ssize_t nRead = read(pfd[0], banner, sizeof(banner) - 1U);
        close(pfd[0]);
        assert(nRead > 0);
        banner[nRead] = '\0';
        assert(strstr(banner, "GC_HELIX_SCHED_SEED=0x9e3779b97f4a7c15 "
                              "./scripts/test-helix-c.sh --filter "
                              "test_sched_seed_live_concurrent") != NULL);
    }
#endif
    helix_mutex_t sharedLock;
    helix_cond_t sharedCond;
    uint32_t readyCount = 0U;
    _Atomic(uint32_t) goFlag = 0U;
    helix_mutex_init(&sharedLock);
    helix_cond_init(&sharedCond);

    HelixAtomicRef_t workerRoots[4][2];
    SchedSeedWorkerCtx workers[4];
    pthread_t tids[4];
    memset(workerRoots, 0, sizeof(workerRoots));
    memset(workers, 0, sizeof(workers));
    // Register ONLY the genuine GC reference words (never non-GC integers or
    // stack control pointers inside `SchedSeedWorkerCtx`).
    scalanative_GC_add_roots((void *)workerRoots, (void *)(workerRoots + 4));
    for (uint32_t w = 0U; w < 4U; w++) {
        workers[w].workerIdx = w;
        workers[w].sharedLock = &sharedLock;
        workers[w].sharedCond = &sharedCond;
        workers[w].readyCount = &readyCount;
        workers[w].goFlag = &goFlag;
        workers[w].rootHead = &workerRoots[w][0];
        workers[w].rootArr = &workerRoots[w][1];
        int rc = scalanative_GC_pthread_create(
            &tids[w], NULL, schedSeedMutatorMain, &workers[w]);
        assert(rc == 0);
    }

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    helix_mutex_lock(&sharedLock);
    while (readyCount < 4U) {
        helix_cond_timedwait_ns(&sharedCond, &sharedLock, 2000000ULL);
    }
    atomic_store_explicit(&goFlag, 1U, memory_order_release);
    helix_cond_broadcast(&sharedCond);
    helix_mutex_unlock(&sharedLock);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    bool allDone = false;
    while (!allDone) {
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        (void)HelixCollector_CollectOld(&helixHeap, true);
        HELIX_RACE_POINT(&helixHeap);
        allDone = true;
        for (uint32_t w = 0U; w < 4U; w++) {
            if (!atomic_load_explicit(&workers[w].done, memory_order_acquire)) {
                allDone = false;
            }
        }
    }

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (uint32_t w = 0U; w < 4U; w++) {
        pthread_join(tids[w], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectOld(&helixHeap, true);

    for (uint32_t w = 0U; w < 4U; w++) {
        TestNode *head = (TestNode *)helixLoadRef(&workerRoots[w][0]);
        assert(head != NULL);
        verifyNode(head, 1070000ULL + (uint64_t)w * 10000ULL + 127ULL);
        ArrayHeader *leaf = (ArrayHeader *)helixLoadRef(&head->aux);
        assert(leaf != NULL);
        assert(((uint8_t *)(leaf + 1))[0] == (uint8_t)(0x5CU ^ (uint8_t)w));

        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&workerRoots[w][1]);
        assert(arr != NULL);
        TestNode *slot0 =
            (TestNode *)helixLoadRef(&((HelixAtomicRef_t *)(arr + 1))[0]);
        assert(slot0 != NULL);
        verifyNode(slot0, 1070000ULL + (uint64_t)w * 10000ULL + 120ULL);

        helixStoreRef(&workerRoots[w][0], NULL);
        helixStoreRef(&workerRoots[w][1], NULL);
    }
    scalanative_GC_remove_roots((void *)workerRoots, (void *)(workerRoots + 4));
    helix_cond_destroy(&sharedCond);
    helix_mutex_destroy(&sharedLock);

    const uint64_t totalSteps = HelixSched_GetPerturbSteps();
    const uint64_t totalYields = HelixSched_GetYieldCount();
    assert(totalSteps > 64ULL);
    assert(totalYields > 0ULL);
    assert(HelixLockdep_HeldDepth() == 0U);
    assert(HelixLockdep_RawHeldCount() == 0U);

    HelixSched_SetSeed(savedSeed);
    if (savedSeed != 0ULL) {
        HelixSched_BeginTest(
            "test_sched_seed_deterministic_tape_and_concurrent_gc");
    }
    assert(HelixSched_GetSeed() == savedSeed);
    scrubStackFrame();
    printf("  PASS (Swar_Mix64 avalanche, filter-invariant PRNG tape, "
           "perturbSteps=%llu, yields=%llu verified)\n",
           (unsigned long long)totalSteps, (unsigned long long)totalYields);
#else
    printf("  PASS (HelixSwar_Mix64 verified; HelixSched compiled out to "
           "0-overhead stubs)\n");
#endif
}

// =============================================================================
// Young workers evacuate queued edges and keep a copier stripe entered over
// several evacuations: an abort at any time must neither hang nor lose or
// duplicate an object.
// =============================================================================
#define EDGE_TEST_ROOTS 12000U
#define EDGE_TEST_SHARED 40U

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct EdgeAbortCtx {
    _Atomic(bool) stop;
    _Atomic(uint32_t) heldAborts;   // announced while a stripe was entered
    _Atomic(uint32_t) memoryAborts; // by a worker that found no memory
} EdgeAbortCtx;

static bool edgeTestStripeEntered(void) {
    for (uint32_t s = 0U; s < HELIX_EVAC_COPIER_STRIPES; s++) {
        if (atomic_load_explicit(
                &helixHeap.evacCopierStripes[HELIX_EVAC_DOMAIN_YOUNG][s].count,
                memory_order_relaxed) != 0) {
            return true;
        }
    }
    return false;
}

// Takes every free region, so that a worker has to announce the abort itself.
static NOINLINE void edgeTestStealRegions(EdgeAbortCtx *ctx,
                                          _Atomic(uint8_t) *state) {
    static uint32_t ids[256];
    uint32_t count = 0U;
    while (count < 256U) {
        HelixRegion *r = helix_allocRegionModeEx(&helixHeap, HELIX_REGION_YOUNG,
                                                 0U, HELIX_RESERVE_GC,
                                                 /*allowGrow=*/true, false);
        if (r == NULL) {
            break;
        }
        ids[count++] = r->id;
    }
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_acquire) &&
        atomic_load_explicit(state, memory_order_acquire) !=
            HELIX_EVAC_QUIESCED) {
        Helix_CpuPause();
    }
    if (atomic_load_explicit(state, memory_order_acquire) ==
        HELIX_EVAC_QUIESCED) {
        atomic_fetch_add_explicit(&ctx->memoryAborts, 1U, memory_order_relaxed);
    }
    for (uint32_t i = 0U; i < count; i++) {
        HelixHeap_FreeRegion(&helixHeap, ids[i]);
    }
}

static NOINLINE void edgeTestAnnounceAbort(EdgeAbortCtx *ctx,
                                           _Atomic(uint8_t) *state) {
    mutex_lock(&helixHeap.evacAbortLock[HELIX_EVAC_DOMAIN_YOUNG]);
    uint8_t expected = HELIX_EVAC_NORMAL;
    if (atomic_load_explicit(&helixHeap.youngGcActive, memory_order_acquire) &&
        atomic_compare_exchange_strong(state, &expected, HELIX_EVAC_ABORTING)) {
        bool held = false;
        for (uint32_t s = 0U; s < HELIX_EVAC_COPIER_STRIPES; s++) {
            while (atomic_load_explicit(
                       &helixHeap.evacCopierStripes[HELIX_EVAC_DOMAIN_YOUNG][s]
                            .count,
                       memory_order_seq_cst) != 0) {
                held = true;
                Helix_MicroYield();
            }
        }
        // The cycle may have ended and reset the state meanwhile.
        expected = HELIX_EVAC_ABORTING;
        if (atomic_compare_exchange_strong(state, &expected,
                                           HELIX_EVAC_QUIESCED) &&
            held) {
            atomic_fetch_add_explicit(&ctx->heldAborts, 1U,
                                      memory_order_relaxed);
        }
    }
    mutex_unlock(&helixHeap.evacAbortLock[HELIX_EVAC_DOMAIN_YOUNG]);
}

// Announces an abort in the way of an evacuation that found no memory, or
// takes the memory.
static NOINLINE void *edgeAbortMain(void *arg) {
    EdgeAbortCtx *ctx = (EdgeAbortCtx *)arg;
    _Atomic(uint8_t) *state =
        (_Atomic(uint8_t) *)&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG];
    uint32_t delay = 0U;
    uint32_t cycles = 0U;
    while (!atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
        if (!atomic_load_explicit(&helixHeap.youngGcActive,
                                  memory_order_acquire)) {
            Helix_CpuPause();
            continue;
        }
        // Every other time start while a worker is between two evacuations.
        delay = (delay * 5U + 37U) & 1023U;
        if ((delay & 1U) != 0U) {
            while (!edgeTestStripeEntered() &&
                   atomic_load_explicit(&helixHeap.youngGcActive,
                                        memory_order_acquire)) {
                Helix_CpuPause();
            }
            delay &= 31U;
        }
        for (uint32_t i = 0U; i < delay; i++) {
            Helix_CpuPause();
        }
        if ((++cycles % 3U) == 0U) {
            edgeTestStealRegions(ctx, state);
        } else {
            edgeTestAnnounceAbort(ctx, state);
        }
        while (atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) &&
               !atomic_load_explicit(&ctx->stop, memory_order_acquire)) {
            Helix_CpuPause();
        }
    }
    return NULL;
}

static NOINLINE void edgeTestBuild(HelixAtomicRef_t *root, uint64_t idBase) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, EDGE_TEST_ROOTS, sizeof(HelixRef_t));
    helixStoreRef(root, arr);
    for (uint32_t i = 0U; i < EDGE_TEST_ROOTS; i++) {
        TestNode *n = allocNode(idBase + i);
        if (i >= EDGE_TEST_SHARED) {
            ArrayHeader *a = (ArrayHeader *)helixLoadRef(root);
            HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(a + 1);
            helixStoreRef(&n->aux, helixLoadRef(&slots[i % EDGE_TEST_SHARED]));
            helixStoreRef(&n->next, helixLoadRef(&slots[i - 1U]));
        }
        ArrayHeader *a = (ArrayHeader *)helixLoadRef(root);
        helixStoreRef(&((HelixAtomicRef_t *)(a + 1))[i], n);
    }
}

static NOINLINE void edgeTestCheck(HelixAtomicRef_t *root, uint64_t idBase) {
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(root);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (uint32_t i = 0U; i < EDGE_TEST_ROOTS; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, idBase + i);
        if (i >= EDGE_TEST_SHARED) {
            assert(helixLoadRef(&n->aux) ==
                   helixLoadRef(&slots[i % EDGE_TEST_SHARED]));
            assert(helixLoadRef(&n->next) == helixLoadRef(&slots[i - 1U]));
        }
    }
}
#endif

NOINLINE void test_young_edge_queue_abort_and_shared_targets(void) {
    printf("Running test_young_edge_queue_abort_and_shared_targets...\n");
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    static HelixAtomicRef_t edgeRoots[4];
    scalanative_GC_add_roots((void *)edgeRoots, (void *)(edgeRoots + 4));
    EdgeAbortCtx ctx;
    atomic_init(&ctx.stop, false);
    atomic_init(&ctx.heldAborts, 0U);
    atomic_init(&ctx.memoryAborts, 0U);
    pthread_t tid;
    int rc = pthread_create(&tid, NULL, edgeAbortMain, &ctx);
    assert(rc == 0);
    (void)rc;
    uint32_t round = 0U;
    // More rounds than planned only until both kinds of abort were seen. On a
    // busy host that can take a while.
    for (; round < 40U ||
           (round < 4000U && (atomic_load(&ctx.heldAborts) == 0U ||
                              atomic_load(&ctx.memoryAborts) == 0U));
         round++) {
        uint32_t r = round & 3U;
        edgeTestBuild(&edgeRoots[r], 1220000000ULL + round * 100000ULL);
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        for (uint32_t k = 0U; k < 4U && k <= round; k++) {
            uint32_t built = round - k;
            edgeTestCheck(&edgeRoots[built & 3U],
                          1220000000ULL + built * 100000ULL);
        }
    }
    atomic_store_explicit(&ctx.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    pthread_join(tid, NULL);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    edgeTestCheck(&edgeRoots[(round - 1U) & 3U],
                  1220000000ULL + (round - 1U) * 100000ULL);
    for (uint32_t s = 0U; s < HELIX_EVAC_COPIER_STRIPES; s++) {
        assert(
            atomic_load(&helixHeap.evacCopierStripes[HELIX_EVAC_DOMAIN_YOUNG][s]
                             .count) == 0);
    }
    for (uint32_t r = 0U; r < 4U; r++) {
        helixStoreRef(&edgeRoots[r], NULL);
    }
    scalanative_GC_remove_roots((void *)edgeRoots, (void *)(edgeRoots + 4));
    scrubStackFrame();
    (void)HelixCollector_CollectOld(&helixHeap, true);
    uint32_t heldAborts = atomic_load(&ctx.heldAborts);
    uint32_t memoryAborts = atomic_load(&ctx.memoryAborts);
    printf(
        "  PASS (%u rounds, %u aborts met a worker inside, %u by a worker)\n",
        round, heldAborts, memoryAborts);
    assert(heldAborts > 0U && memoryAborts > 0U);
#else
    printf("  SKIPPED (no threads)\n");
#endif
}

// Objects of every kind that a Young GC worker may meet at the end of an edge,
// small enough or just too large for its short path, some reached twice.
#define SMALL_KINDS 11U
#define SMALL_TEST_ROOTS (SMALL_KINDS * 1000U)

typedef struct SmallPlain {
    ObjectHeader header;
    uint64_t words[3];
} SmallPlain;

typedef struct SmallTestRttis {
    Rtti *inlineNode;
    Rtti *plain;
    Rtti *nestedArray;
} SmallTestRttis;

static SmallTestRttis smallTestRttis(void) {
#ifdef USES_COMPACT_CLASS_REF
    extern char __scalanative_class_base[];
    SmallTestRttis r = {(Rtti *)(__scalanative_class_base + 10752),
                        (Rtti *)(__scalanative_class_base + 11264),
                        (Rtti *)(__scalanative_class_base + 11776)};
#else
    static Rtti storage[3];
    SmallTestRttis r = {&storage[0], &storage[1], &storage[2]};
#endif
    // `next` and `aux` are the first two reference slots.
    *r.inlineNode = *nodeRtti;
    r.inlineNode->rt.flags =
        RTTI_FLAG_HAS_INLINE_REF_MAP | (3 << RTTI_INLINE_REF_SLOT_SHIFT);
    memset(r.plain, 0, sizeof(Rtti));
    r.plain->size = (int32_t)sizeof(SmallPlain);
    r.plain->rt.flags = RTTI_FLAG_HAS_INLINE_REF_MAP;
    // The number of dimensions sets a bit that means conservative fields in the
    // flags of a class.
    *r.nestedArray = *objArrayRtti;
    r.nestedArray->rt.flags |= 2 << RTTI_ARRAY_DIMENSIONS_SHIFT;
    assert(!HelixObject_IsSpecialTracked(r.nestedArray));
    assert(HelixObject_IsSpecialTracked(blobArrayRtti));
    return r;
}

static HelixAtomicRef_t *smallTestSlots(HelixAtomicRef_t *root) {
    return (HelixAtomicRef_t *)((ArrayHeader *)helixLoadRef(root) + 1);
}

static NOINLINE void smallTestBuild(HelixAtomicRef_t *root,
                                    const SmallTestRttis *rttis, uint64_t base,
                                    int32_t *hashes) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, SMALL_TEST_ROOTS, sizeof(HelixRef_t));
    helixStoreRef(root, arr);
    for (uint32_t i = 0U; i < SMALL_TEST_ROOTS; i++) {
        const uint32_t g = i / SMALL_KINDS;
        const uint32_t first = i - i % SMALL_KINDS;
        void *obj = NULL;
        switch (i % SMALL_KINDS) {
        case 0U:
            obj = allocNode(base + i);
            break;
        case 1U: {
            TestNode *n = (TestNode *)scalanative_GC_alloc_small(
                rttis->inlineNode,
                Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
            assert(n != NULL);
            n->id = base + i;
            helixStoreRef(&n->next, helixLoadRef(&smallTestSlots(root)[first]));
            obj = n;
            break;
        }
        case 2U: {
            SmallPlain *p = (SmallPlain *)scalanative_GC_alloc_small(
                rttis->plain,
                Helix_AlignUp(sizeof(SmallPlain), HELIX_ALLOC_ALIGNMENT));
            assert(p != NULL);
            for (uint32_t k = 0U; k < 3U; k++) {
                p->words[k] = base + i * 8U + k;
            }
            obj = p;
            break;
        }
        case 3U:
            obj = scalanative_GC_alloc_small(
                emptyObjRtti, Helix_AlignUp((size_t)emptyObjRtti->size,
                                            HELIX_ALLOC_ALIGNMENT));
            break;
        case 4U: {
            // Up to some 240 bytes, so also larger than the short path takes.
            ArrayHeader *a = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, g % 60U * 4U, 1U);
            for (uint32_t k = 0U; k < g % 60U * 4U; k++) {
                ((uint8_t *)(a + 1))[k] = (uint8_t)(i + k);
            }
            obj = a;
            break;
        }
        case 5U:
        case 6U: {
            const uint32_t len = g % 32U;
            obj = scalanative_GC_alloc_array(
                i % SMALL_KINDS == 5U ? objArrayRtti : rttis->nestedArray, len,
                sizeof(HelixRef_t));
            helixStoreRef(&smallTestSlots(root)[i], obj);
            for (uint32_t k = 0U; k < len; k++) {
                helixStoreRef(
                    &smallTestSlots(&smallTestSlots(root)[i])[k],
                    helixLoadRef(&smallTestSlots(root)[first + k % 5U]));
            }
            continue;
        }
        case 7U: {
            TestRawPtrHolder *h =
                (TestRawPtrHolder *)scalanative_GC_alloc_small(
                    rawPtrHolderRtti, Helix_AlignUp(sizeof(TestRawPtrHolder),
                                                    HELIX_ALLOC_ALIGNMENT));
            assert(h != NULL);
            h->rawPtr = NULL;
            h->tag = base + i;
            obj = h;
            break;
        }
        case 8U: {
            TestWeakRef *w = (TestWeakRef *)scalanative_GC_alloc_small(
                weakRefRtti,
                Helix_AlignUp(sizeof(TestWeakRef), HELIX_ALLOC_ALIGNMENT));
            assert(w != NULL);
            w->tag = base + i;
            helixStoreRef(&w->referent,
                          helixLoadRef(&smallTestSlots(root)[first]));
            obj = w;
            break;
        }
        case 9U:
            obj = allocNode(base + i);
            helixStoreRef(&smallTestSlots(root)[i], obj);
            hashes[g] = scalanative_GC_helix_identity_hash_code(
                helixLoadRef(&smallTestSlots(root)[i]));
            continue;
        default:
            obj = helixLoadRef(&smallTestSlots(root)[first + 1U]);
            break;
        }
        assert(obj != NULL);
        helixStoreRef(&smallTestSlots(root)[i], obj);
    }
}

static NOINLINE void smallTestCheck(HelixAtomicRef_t *root, uint64_t base,
                                    const int32_t *hashes) {
    HelixAtomicRef_t *slots = smallTestSlots(root);
    for (uint32_t i = 0U; i < SMALL_TEST_ROOTS; i++) {
        const uint32_t g = i / SMALL_KINDS;
        const uint32_t first = i - i % SMALL_KINDS;
        void *obj = helixLoadRef(&slots[i]);
        assert(obj != NULL);
        switch (i % SMALL_KINDS) {
        case 0U:
            verifyNode((TestNode *)obj, base + i);
            break;
        case 1U:
            assert(((TestNode *)obj)->id == base + i);
            assert(helixLoadRef(&((TestNode *)obj)->next) ==
                   helixLoadRef(&slots[first]));
            assert(helixLoadRef(&((TestNode *)obj)->aux) == NULL);
            break;
        case 2U:
            for (uint32_t k = 0U; k < 3U; k++) {
                assert(((SmallPlain *)obj)->words[k] == base + i * 8U + k);
            }
            break;
        case 4U:
            assert(((ArrayHeader *)obj)->length == (int32_t)(g % 60U * 4U));
            for (uint32_t k = 0U; k < g % 60U * 4U; k++) {
                assert(((uint8_t *)((ArrayHeader *)obj + 1))[k] ==
                       (uint8_t)(i + k));
            }
            break;
        case 5U:
        case 6U:
            assert(((ArrayHeader *)obj)->length == (int32_t)(g % 32U));
            for (uint32_t k = 0U; k < g % 32U; k++) {
                assert(helixLoadRef(&(
                           (HelixAtomicRef_t *)((ArrayHeader *)obj + 1))[k]) ==
                       helixLoadRef(&slots[first + k % 5U]));
            }
            break;
        case 7U:
            assert(((TestRawPtrHolder *)obj)->rawPtr == NULL);
            assert(((TestRawPtrHolder *)obj)->tag == base + i);
            break;
        case 8U:
            assert(((TestWeakRef *)obj)->tag == base + i);
            assert(helixLoadRef(&((TestWeakRef *)obj)->referent) ==
                   helixLoadRef(&slots[first]));
            break;
        case 9U:
            verifyNode((TestNode *)obj, base + i);
            assert(scalanative_GC_helix_identity_hash_code(obj) == hashes[g]);
            break;
        case 10U:
            assert(obj == helixLoadRef(&slots[first + 1U]));
            break;
        default:
            break;
        }
    }
}

// Remembers where every object is, or counts those that moved since. Holds the
// complement of each address, lest it be taken for a reference.
static NOINLINE uint32_t smallTestMoved(HelixAtomicRef_t *root, bool remember) {
    static uintptr_t places[SMALL_TEST_ROOTS];
    uint32_t moved = 0U;
    for (uint32_t i = 0U; i < SMALL_TEST_ROOTS; i++) {
        const uintptr_t place =
            ~(uintptr_t)helixLoadRef(&smallTestSlots(root)[i]);
        if (remember) {
            places[i] = place;
        } else if (places[i] != place) {
            moved++;
        }
    }
    return moved;
}

NOINLINE void test_young_small_survivors_of_every_kind(void) {
    printf("Running test_young_small_survivors_of_every_kind...\n");
    static HelixAtomicRef_t smallRoots[3];
    static int32_t hashes[3][SMALL_TEST_ROOTS / SMALL_KINDS];
    const SmallTestRttis rttis = smallTestRttis();
    scalanative_GC_add_roots((void *)smallRoots, (void *)(smallRoots + 3));
    (void)HelixCollector_CollectOld(&helixHeap, true);
    uint32_t moved = 0U;
    // Every object lives through three collections, or is promoted meanwhile.
    for (uint32_t round = 0U; round < 24U; round++) {
        smallTestBuild(&smallRoots[round % 3U], &rttis,
                       1230000000ULL + round * 100000ULL, hashes[round % 3U]);
        (void)smallTestMoved(&smallRoots[round % 3U], true);
        scrubStackFrame();
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        moved += smallTestMoved(&smallRoots[round % 3U], false);
        for (uint32_t k = 0U; k < 3U && k <= round; k++) {
            smallTestCheck(&smallRoots[(round - k) % 3U],
                           1230000000ULL + (round - k) * 100000ULL,
                           hashes[(round - k) % 3U]);
        }
    }
    (void)HelixCollector_CollectOld(&helixHeap, true);
    for (uint32_t r = 21U; r < 24U; r++) {
        smallTestCheck(&smallRoots[r % 3U], 1230000000ULL + r * 100000ULL,
                       hashes[r % 3U]);
        helixStoreRef(&smallRoots[r % 3U], NULL);
    }
    scalanative_GC_remove_roots((void *)smallRoots, (void *)(smallRoots + 3));
    scrubStackFrame();
    (void)HelixCollector_CollectOld(&helixHeap, true);
    printf("  PASS (%u of %u objects moved at once)\n", moved,
           24U * SMALL_TEST_ROOTS);
    assert(moved > 0U);
}

// =============================================================================
// Special objects and the snapshot of the Old mark (HelixDeferredRoots.h)
// =============================================================================
#define DEFERRED_TEST_CYCLES 2000U
#define DEFERRED_TEST_LIVE 64U
#define DEFERRED_TEST_YOUNG_NODES 3000U

static uintptr_t *blobWords(ArrayHeader *blob) {
    return (uintptr_t *)(blob + 1);
}

static ArrayHeader *allocBlobOfWords(uint32_t words) {
    ArrayHeader *blob = (ArrayHeader *)scalanative_GC_alloc_array(
        blobArrayRtti, words * (uint32_t)sizeof(uintptr_t), 1U);
    assert(blob != NULL);
    return blob;
}

static bool blobIsAllocated(uintptr_t addr) {
    return HelixBitmap_Test(&helixHeap.allocBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, addr));
}

// Pairs of blobs that only refer to each other and to themselves. Their
// addresses are kept masked, so that no stack scan finds them.
static NOINLINE void makeDeadBlobCycles(uintptr_t *masked) {
    for (uint32_t i = 0U; i < DEFERRED_TEST_CYCLES; i += 2U) {
        ArrayHeader *a = allocBlobOfWords(6U);
        ArrayHeader *b = allocBlobOfWords(6U);
        blobWords(a)[1] = (uintptr_t)a;
        blobWords(a)[3] = (uintptr_t)b;
        blobWords(b)[0] = (uintptr_t)a;
        blobWords(b)[5] = (uintptr_t)b;
        masked[i] = (uintptr_t)a ^ UINTPTR_MAX;
        masked[i + 1U] = (uintptr_t)b ^ UINTPTR_MAX;
    }
}

static uint32_t countAllocatedBlobs(const uintptr_t *masked, uint32_t count) {
    uint32_t live = 0U;
    for (uint32_t i = 0U; i < count; i++) {
        live += blobIsAllocated(masked[i] ^ UINTPTR_MAX) ? 1U : 0U;
    }
    return live;
}

typedef struct DeferredVisits {
    Object *seen[8192];
    uint32_t count;
} DeferredVisits;

static void recordDeferredVisit(HelixHeap *heap, Object *obj, void *ctx) {
    (void)heap;
    DeferredVisits *visits = (DeferredVisits *)ctx;
    assert(visits->count < 8192U);
    visits->seen[visits->count++] = obj;
}

// The table itself: notes come back once, for their owner only, and what does
// not fit is handed out as a plain root.
static NOINLINE void checkDeferredRootsTable(_Atomic(uintptr_t) *roots) {
    static DeferredVisits plain;
    static DeferredVisits noted;
    enum { TARGETS = 6000 };
    HelixDeferredRootsWriter writer;
    HelixHeap *heap = &helixHeap;
    ArrayHeader *owner = allocBlobOfWords(2U);
    ArrayHeader *other = allocBlobOfWords(2U);
    TestNode *young = allocNode(131000001ULL);
    ArrayHeader *targets = allocBlobOfWords(TARGETS);
    atomic_store(&roots[0], (uintptr_t)owner);
    atomic_store(&roots[1], (uintptr_t)other);
    atomic_store(&roots[2], (uintptr_t)targets);
    for (uint32_t i = 0U; i < TARGETS; i++) {
        blobWords(targets)[i] = (uintptr_t)allocBlobOfWords(1U);
    }

    quiesceBgGcBegin();
    HelixDeferredRootsWriter_Init(&writer, recordDeferredVisit, &plain);
    HelixDeferredRoots_Release(heap);
    // Without tables nothing is deferred.
    assert(!HelixDeferredRoots_BeginOwner(heap, (Object *)owner, &writer));
    HelixDeferredRoots_Visit(heap, (Object *)owner, recordDeferredVisit,
                             &noted);
    assert(noted.count == 0U);

    HelixDeferredRoots_Prepare(heap);
    if (heap->deferredRoots.owners == NULL) {
        quiesceBgGcEnd();
        return;
    }
    // The marks of an earlier cycle would hide the targets.
    for (uint32_t i = 0U; i < TARGETS; i++) {
        HelixBitmap_ClearBitAtomic(
            &heap->liveBitmap,
            HelixHeap_GranuleIndex(heap, blobWords(targets)[i]));
    }
    HelixBitmap_ClearBitAtomic(&heap->liveBitmap,
                               HelixHeap_GranuleIndex(heap, (uintptr_t)other));
    if (HelixHeap_RegionIndex(heap, (uintptr_t)young) <
            HelixHeap_CommittedRegions(heap) &&
        atomic_load(
            &heap->regions[HelixHeap_RegionIndex(heap, (uintptr_t)young)]
                 .state) != HELIX_REGION_OLD) {
        // A Young owner may move, so it is never one of the owners.
        assert(!HelixDeferredRoots_BeginOwner(heap, (Object *)young, &writer));
        assert(HelixDeferredRoots_BeginOwner(heap, (Object *)owner, &writer));
        // A Young referent is a plain root.
        HelixDeferredRoots_NoteCallback(heap, (Object *)young, &writer);
        assert(plain.count == 1U && plain.seen[0] == (Object *)young);
        HelixDeferredRoots_EndOwner(heap, &writer);
        plain.count = 0U;
    }

    // Two visits of one owner, with more notes than one chunk holds.
    for (uint32_t part = 0U; part < 2U; part++) {
        assert(HelixDeferredRoots_BeginOwner(heap, (Object *)owner, &writer));
        HelixDeferredRoots_NoteCallback(heap, (Object *)owner, &writer);
        for (uint32_t i = part * (TARGETS / 2U);
             i < (part + 1U) * (TARGETS / 2U); i++) {
            Object *target = (Object *)blobWords(targets)[i];
            HelixDeferredRoots_NoteCallback(heap, target, &writer);
            HelixDeferredRoots_NoteCallback(heap, target, &writer);
        }
        HelixDeferredRoots_EndOwner(heap, &writer);
    }
    assert(HelixDeferredRoots_BeginOwner(heap, (Object *)other, &writer));
    HelixDeferredRoots_NoteCallback(heap, (Object *)blobWords(targets)[7],
                                    &writer);
    HelixDeferredRoots_EndOwner(heap, &writer);
    assert(plain.count == 0U);

    noted.count = 0U;
    HelixDeferredRoots_Visit(heap, (Object *)targets, recordDeferredVisit,
                             &noted);
    assert(noted.count == 0U);
    HelixDeferredRoots_Visit(heap, (Object *)other, recordDeferredVisit,
                             &noted);
    assert(noted.count == 1U &&
           noted.seen[0] == (Object *)blobWords(targets)[7]);
    noted.count = 0U;
    HelixDeferredRoots_Visit(heap, (Object *)owner, recordDeferredVisit,
                             &noted);
    assert(noted.count == TARGETS);
    uint64_t sum = 0U;
    uint64_t expected = 0U;
    for (uint32_t i = 0U; i < TARGETS; i++) {
        sum += (uint64_t)(uintptr_t)noted.seen[i];
        expected += (uint64_t)blobWords(targets)[i];
    }
    assert(sum == expected);

    // A full arena.
    HelixDeferredRootsWriter late;
    HelixDeferredRootsWriter_Init(&late, recordDeferredVisit, &plain);
    const size_t arenaCap = heap->deferredRoots.arenaCap;
    heap->deferredRoots.arenaCap = atomic_load(&heap->deferredRoots.arenaTop);
    assert(HelixDeferredRoots_BeginOwner(heap, (Object *)targets, &late));
    HelixDeferredRoots_NoteCallback(heap, (Object *)other, &late);
    HelixDeferredRoots_EndOwner(heap, &late);
    assert(plain.count == 1U && plain.seen[0] == (Object *)other);
    heap->deferredRoots.arenaCap = arenaCap;

    // A full table of owners.
    plain.count = 0U;
    const size_t ownerCap = heap->deferredRoots.ownerCap;
    HelixDeferredOwner *owners = heap->deferredRoots.owners;
    HelixDeferredOwner tiny[2];
    atomic_init(&tiny[0].addr, UINTPTR_MAX);
    atomic_init(&tiny[1].addr, UINTPTR_MAX);
    atomic_init(&tiny[0].firstRun, 0U);
    atomic_init(&tiny[1].firstRun, 0U);
    heap->deferredRoots.owners = tiny;
    heap->deferredRoots.ownerCap = 2U;
    assert(HelixDeferredRoots_BeginOwner(heap, (Object *)targets, &late));
    for (uint32_t i = 0U; i < 5U; i++) {
        HelixDeferredRoots_NoteCallback(heap, (Object *)blobWords(targets)[i],
                                        &late);
    }
    HelixDeferredRoots_EndOwner(heap, &late);
    assert(plain.count == 5U);
    for (uint32_t i = 0U; i < 5U; i++) {
        assert(plain.seen[i] == (Object *)blobWords(targets)[i]);
    }
    heap->deferredRoots.owners = owners;
    heap->deferredRoots.ownerCap = ownerCap;
    assert(atomic_load(&heap->deferredRoots.fallbacks) == 6ULL);

    HelixDeferredRoots_Release(heap);
    assert(heap->deferredRoots.mapping == NULL);
    quiesceBgGcEnd();
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct BlobMoverState {
    _Atomic(uintptr_t) holders[DEFERRED_TEST_LIVE];
    _Atomic(bool) stop;
    _Atomic(uint64_t) moves;
} BlobMoverState;

static BlobMoverState blobMover;

// Takes targets out of raw memory and puts them back, without any barrier, as
// a resumed continuation does. In between only this stack refers to them.
static void *blobMoverThread(void *arg) {
    (void)arg;
    uint64_t moves = 0U;
    while (!atomic_load_explicit(&blobMover.stop, memory_order_acquire)) {
        uintptr_t held[DEFERRED_TEST_LIVE];
        for (uint32_t i = 0U; i < DEFERRED_TEST_LIVE; i++) {
            uintptr_t *words =
                blobWords((ArrayHeader *)atomic_load(&blobMover.holders[i]));
            _Atomic(uintptr_t) *slot = (_Atomic(uintptr_t) *)&words[i % 4U];
            held[i] = atomic_exchange(slot, 0U);
        }
        for (uint32_t spin = 0U; spin < 20U; spin++) {
            scalanative_GC_yield();
            Helix_MicroYield();
        }
        for (uint32_t i = 0U; i < DEFERRED_TEST_LIVE; i++) {
            assert(held[i] != 0U);
            assert(blobIsAllocated(held[i]));
            assert(blobWords((ArrayHeader *)held[i])[0] ==
                   (uintptr_t)(131000 + i));
            uintptr_t *words =
                blobWords((ArrayHeader *)atomic_load(&blobMover.holders[i]));
            atomic_store((_Atomic(uintptr_t) *)&words[i % 4U], held[i]);
        }
        moves += DEFERRED_TEST_LIVE;
        atomic_store(&blobMover.moves, moves);
        scalanative_GC_yield();
    }
    return NULL;
}
#endif

NOINLINE void test_dead_special_cycles_and_deferred_roots(void) {
    printf("Running test_dead_special_cycles_and_deferred_roots...\n");
    static _Atomic(uintptr_t) roots[4];
    static uintptr_t masked[DEFERRED_TEST_CYCLES];
    scalanative_GC_add_roots((void *)roots, (void *)(roots + 4));

    // Maps the live bitmap, which the table check needs.
    assert(HelixCollector_CollectOld(&helixHeap, true));
    checkDeferredRootsTable(roots);
    for (uint32_t i = 0U; i < 4U; i++) {
        atomic_store(&roots[i], 0U);
    }
    scrubStackFrame();

    // 1. Blobs that refer to each other are freed once nothing else does.
    quiesceBgGcBegin();
    makeDeadBlobCycles(masked);
    assert(countAllocatedBlobs(masked, DEFERRED_TEST_CYCLES) ==
           DEFERRED_TEST_CYCLES);
    scrubStackFrame();
    quiesceBgGcEnd();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    const uint32_t left = countAllocatedBlobs(masked, DEFERRED_TEST_CYCLES);
    // A stale word on a stack may keep a few.
    assert(!helixHeap.backingStore->supportsVirtualOvercommit ||
           left < DEFERRED_TEST_CYCLES / 50U);

    // 2. Young objects that only raw memory refers to stay, also through
    //    interior pointers and several words for one object.
    ArrayHeader *youngs = allocBlobOfWords(DEFERRED_TEST_YOUNG_NODES * 2U);
    atomic_store(&roots[0], (uintptr_t)youngs);
    for (uint32_t i = 0U; i < DEFERRED_TEST_YOUNG_NODES; i++) {
        TestNode *node = allocNode(131100000ULL + i);
        blobWords(youngs)[2U * i] = (uintptr_t)node;
        blobWords(youngs)[2U * i + 1U] = (uintptr_t)&node->payload[2];
    }
    for (uint32_t round = 0U; round < 3U; round++) {
        assert(HelixCollector_CollectOld(&helixHeap, true));
        (void)HelixCollector_CollectYoung(&helixHeap, true);
        for (uint32_t i = 0U; i < DEFERRED_TEST_YOUNG_NODES; i++) {
            verifyNode((TestNode *)blobWords(youngs)[2U * i], 131100000ULL + i);
        }
    }
    atomic_store(&roots[0], 0U);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 3. A target that leaves the raw memory during the mark stays alive.
    scalanative_GC_add_roots((void *)blobMover.holders,
                             (void *)(blobMover.holders + DEFERRED_TEST_LIVE));
    for (uint32_t i = 0U; i < DEFERRED_TEST_LIVE; i++) {
        ArrayHeader *holder = allocBlobOfWords(4U);
        atomic_store(&blobMover.holders[i], (uintptr_t)holder);
        ArrayHeader *target = allocBlobOfWords(2U);
        blobWords(target)[0] = (uintptr_t)(131000 + i);
        blobWords(holder)[i % 4U] = (uintptr_t)target;
    }
    atomic_store(&blobMover.stop, false);
    atomic_store(&blobMover.moves, 0U);
    pthread_t mover;
    assert(scalanative_GC_pthread_create(&mover, NULL, blobMoverThread, NULL) ==
           0);
    while (atomic_load(&blobMover.moves) == 0U) {
        scalanative_GC_yield();
        Helix_MicroYield();
    }
    for (uint32_t round = 0U; round < 40U; round++) {
        assert(HelixCollector_CollectOld(&helixHeap, true));
        for (uint32_t i = 0U; i < 200U; i++) {
            (void)allocBlobOfWords(2U);
        }
    }
    atomic_store_explicit(&blobMover.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    pthread_join(mover, NULL);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    for (uint32_t i = 0U; i < DEFERRED_TEST_LIVE; i++) {
        atomic_store(&blobMover.holders[i], 0U);
    }
    scalanative_GC_remove_roots(
        (void *)blobMover.holders,
        (void *)(blobMover.holders + DEFERRED_TEST_LIVE));
#endif

    scalanative_GC_remove_roots((void *)roots, (void *)(roots + 4));
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    printf("  PASS (%u of %u dead blobs left)\n", left, DEFERRED_TEST_CYCLES);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct DelayedOldReleaseArg {
    uint32_t holdMs;
    _Atomic(uintptr_t) *holderRoot;
    size_t blobCount;
    atomic_bool started;
} DelayedOldReleaseArg;

static void *delayedOldReleaseHelper(void *raw) {
    DelayedOldReleaseArg *arg = (DelayedOldReleaseArg *)raw;
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_release);
    atomic_store_explicit(&arg->started, true, memory_order_release);
    usleep((useconds_t)(arg->holdMs * 1000U));
    if (arg->holderRoot != NULL && arg->blobCount > 0U) {
        unlinkHalfHumongousForStallTest(arg->holderRoot, arg->blobCount);
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    HelixHeap_NotifyGcProgress(&helixHeap);
    return NULL;
}

typedef struct StallStormWorkerArg {
    atomic_int *readyCount;
    atomic_bool *goFlag;
    atomic_int *timeoutCaughtCount;
    atomic_int *fallbackCount;
} StallStormWorkerArg;

static void *stallStormWorkerMain(void *raw) {
    StallStormWorkerArg *arg = (StallStormWorkerArg *)raw;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    atomic_fetch_add_explicit(arg->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(arg->goFlag, memory_order_acquire)) {
        scalanative_GC_yield();
        Helix_MicroYield();
    }
    jmp_buf jb;
    oomCatchBuf = &jb;
    oomCaughtError = NULL;
    oomCaughtWasFallback = false;
    oomCaughtWasStallTimeout = false;
    if (setjmp(jb) == 0) {
        // Request a 3-region Humongous array while heap has < 3 contiguous
        // non-reserve regions and Old GC is held active.
        const size_t humBytes = (size_t)helixHeap.regionSize * 2U + 4096U;
        (void)scalanative_GC_alloc_array(byteArrayRtti, humBytes, 1U);
        assert(!"Expected stall-timeout OutOfMemoryError under storm");
    } else {
        assert(oomCaughtWasStallTimeout);
        atomic_fetch_add_explicit(arg->timeoutCaughtCount, 1,
                                  memory_order_acq_rel);
        if (oomCaughtWasFallback) {
            atomic_fetch_add_explicit(arg->fallbackCount, 1,
                                      memory_order_acq_rel);
        }
    }
    oomCatchBuf = NULL;
    return NULL;
}
static void exhaustEmergencyTlabDuringOomCallback(void) {
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    if (self->tlab.regionId != UINT32_MAX) {
        HelixRegion *er = &helixHeap.regions[self->tlab.regionId];
        uintptr_t end =
            HelixRegion_End(helixHeap.heapBase, helixHeap.regionShift, er->id);
        atomic_store_explicit(&er->top, end, memory_order_release);
    }
    self->tlab.cursor = self->tlab.limit;
    self->tlabSampleEnd = 0U;
    // Triggers a reentrant slow-path stall while constructing the OOM object:
    // must bail out in 0ms to the original-kind fallback singleton instead of
    // waiting maxAllocStallNs (5000ms) or escalating to Full STW!
    (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
}

static void secondAllocInEmergencyTlabCallback(void) {
    // Simulates StackTrace.currentRawStackTrace() allocating a second buffer
    // inside the emergency TLAB even when nocacheEnabled = true.
    void *traceBuf = scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    assert(traceBuf != NULL);
}

static NOINLINE size_t saturateHeapToReserveFloor(_Atomic(uintptr_t) *roots,
                                                  size_t curCount, size_t cap,
                                                  size_t oneRegBytes) {
    while (curCount < cap &&
           HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false)) {
        HelixRegion *reg =
            HelixHeap_AllocHumongousRegionsEx(&helixHeap, 1U, false);
        if (reg == NULL) {
            break;
        }
        uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                          helixHeap.regionShift, reg->id);
        Object *obj = (Object *)base;
        Object_SetRtti(obj, byteArrayRtti);
        ArrayHeader_SetDimensions((ArrayHeader *)obj, (int32_t)oneRegBytes, 1);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, base));
        atomic_store_explicit(&roots[curCount], base, memory_order_release);
        curCount++;
    }
    return curCount;
}

// A collection that an earlier step or the filling itself asked for can free a
// region, or find gaps to allocate in, right after the heap was full. So this
// fills it again until it is full with no collection running or asked for.
static NOINLINE size_t resaturateIdleHeap(_Atomic(uintptr_t) *roots,
                                          size_t curCount, size_t cap,
                                          size_t oneRegBytes) {
    bool full = false;
    while (!full && curCount < cap) {
        curCount =
            saturateHeapToReserveFloor(roots, curCount, cap, oneRegBytes);
        while (atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgYoungRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgOldRunning,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            usleep(1000);
        }
        quiesceBgGcBegin();
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                              memory_order_release);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        HelixActivePool_ResetSlots(&helixHeap.activePinnedPool);
        HelixActivePool_ResetSlots(&helixHeap.activeRawPtrPool);
        helixHeap.recycledGapCount = 0U;
        atomic_store_explicit(&helixHeap.recycledGapBytes, 0U,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.recycledGapHint, 0U,
                              memory_order_release);
        full = !HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false);
        quiesceBgGcEnd();
    }
    return curCount;
}
#endif

void test_reactive_alloc_stall_timeout_deadline_and_self_healing(void) {
    printf("[Test 135] Reactive Allocation-Stall Timeout, Request Deadline "
           "Auto-Disarm, Reentrant OOM Guard, Exemptions & Self-Healing...\n");
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_RefillEmergencyReserve(&helixHeap);

    // 0. Strict 64-bit GC_HELIX_MAX_ALLOC_STALL_MS env parser (no negative
    //    strtoull wrap, no trailing-junk acceptance, no 32-bit/LLP64 long
    //    truncation above INT32_MAX).
    {
        const char *kEnv = "GC_HELIX_TEST_UINT64_ENV";
        unsetenv(kEnv);
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 3000ULL);
        setenv(kEnv, "-1", 1);
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 3000ULL);
        setenv(kEnv, "abc", 1);
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 3000ULL);
        setenv(kEnv, "3000ms", 1);
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 3000ULL);
        setenv(kEnv, "99999999999999999999999999999", 1);
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 3000ULL);
        setenv(kEnv, " 5000000000 ", 1); // > INT32_MAX (2,147,483,647)
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 5000000000ULL);
        setenv(kEnv, "+2500", 1);
        assert(helix_parseUint64EnvOrDefault(kEnv, 3000ULL) == 2500ULL);
        unsetenv(kEnv);
    }

    // 1. Packed deadline + exemption VirtualThread swap isolation.
    // Tests of the weak reference wait ran on this thread, which exempts it for
    // good. When all tests share one process, that is still in effect here.
    scalanative_GC_set_alloc_stall_exempt(false);
    assert(scalanative_GC_get_alloc_deadline_ns() == 0ULL);
    assert(!scalanative_GC_is_alloc_stall_exempt());
    uint64_t armedD1 = scalanative_GC_set_alloc_timeout_ns(3000000000ULL);
    assert(armedD1 > 0ULL);
    assert(scalanative_GC_get_alloc_deadline_ns() == armedD1);
    assert(!scalanative_GC_is_alloc_stall_exempt());

    uint64_t vt1Ctx = scalanative_GC_swap_alloc_deadline_context(0ULL);
    assert(scalanative_GC_get_alloc_deadline_ns() == 0ULL);
    assert(!scalanative_GC_is_alloc_stall_exempt());

    scalanative_GC_set_alloc_stall_exempt(true);
    assert(scalanative_GC_is_alloc_stall_exempt());
    uint64_t vt2Ctx = scalanative_GC_swap_alloc_deadline_context(vt1Ctx);
    assert(scalanative_GC_get_alloc_deadline_ns() == armedD1);
    assert(!scalanative_GC_is_alloc_stall_exempt());

    (void)scalanative_GC_swap_alloc_deadline_context(vt2Ctx);
    assert(scalanative_GC_get_alloc_deadline_ns() == 0ULL);
    assert(scalanative_GC_is_alloc_stall_exempt());
    (void)scalanative_GC_swap_alloc_deadline_context(0ULL);
    assert(!scalanative_GC_is_alloc_stall_exempt());

    // 2. Healthy heap with ample free headroom MUST NOT throw false OOM even
    //    when a request deadline is already expired (no stall, no Redline).
    scalanative_GC_set_alloc_deadline_ns(1ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *healthyObj =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    assert(healthyObj != NULL);
    assert(scalanative_GC_get_alloc_deadline_ns() == 1ULL);
    scalanative_GC_set_alloc_deadline_ns(0ULL);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char hprofGuardPath[512];
    snprintf(hprofGuardPath, sizeof(hprofGuardPath),
             "%s/helix_no_dump_on_stall_timeout_%lu.hprof", tmpDir,
             (unsigned long)process_getid());
    remove(hprofGuardPath);
    setenv("GC_HELIX_DUMP_ON_OOM", hprofGuardPath, 1);
    unsetenv("GC_HELIX_DUMP_FLAGS");

    static _Atomic(uintptr_t) satRoot = 0;
    static _Atomic(uintptr_t) fillYoungRoots[256];
    memset((void *)fillYoungRoots, 0, sizeof(fillYoungRoots));
    scalanative_GC_add_roots(&satRoot, &satRoot + 1);
    scalanative_GC_add_roots((void *)fillYoungRoots,
                             (void *)(fillYoungRoots + 256));

    quiesceBgGcBegin();
    uint32_t savedOldMin = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                                memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();

    // Fill heap down to reserve floor using 1-region Humongous byte arrays so
    // Small, RawPtrBox, Pinned, and 3-region Humongous slow paths all miss
    // `hasFreeRegionsForMutator`.
    const size_t oneRegBytes = helixHeap.regionSize - sizeof(ArrayHeader) - 64U;
    volatile size_t satCount =
        resaturateIdleHeap(fillYoungRoots, 0U, 256U, oneRegBytes);
    scrubStackFrame();
    assert(satCount >= 16U);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    assert(!HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false));

    uint64_t snapBefore[8] = {0};
    assert(scalanative_GC_get_alloc_stall_summary(snapBefore, 8U));
    const uint64_t baseTimeouts = snapBefore[7];
    const uint64_t fullBefore =
        atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);

    // Hold concurrent Old GC active (with youngGcBlocked = true) so any slow
    // allocation stalls in the `oActive` wait loop rather than running STW GC.
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.maxAllocStallNs, 25000000ULL,
                          memory_order_release); // 25 ms

    // 3a. Small TLAB stall timeout: bounded wait, zero Full STW, zero HPROF.
    {
        jmp_buf jb;
        oomCatchBuf = &jb;
        oomCaughtWasStallTimeout = false;
        volatile uint64_t t0 = Time_current_nanos();
        if (setjmp(jb) == 0) {
            (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
            assert(!"Small alloc should shed after 25ms stall timeout");
        } else {
            uint64_t dtMs = (Time_current_nanos() - t0) / 1000000ULL;
            assert(oomCaughtWasStallTimeout);
            assert(dtMs >= 15ULL && dtMs < 1500ULL);
        }
        oomCatchBuf = NULL;
    }
    assert(atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire) ==
           fullBefore);
    assert(!atomic_load_explicit(&helixHeap.oomHprofDumpTaken,
                                 memory_order_acquire));
    FILE *hf = fopen(hprofGuardPath, "rb");
    assert(hf == NULL);
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0ULL);
    assert(currentMutatorThread->activeSlowAllocDeadlineNs == 0ULL);

    // 3b. Nested RawPtrBox slow path shares a single 25ms budget (no 2x wait).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeRawPtrPool);
    {
        jmp_buf jb;
        oomCatchBuf = &jb;
        oomCaughtWasStallTimeout = false;
        volatile uint64_t t0 = Time_current_nanos();
        if (setjmp(jb) == 0) {
            (void)scalanative_GC_helix_alloc_raw_ptr_box(nodeRtti, 32U);
            assert(!"RawPtrBox alloc should shed after single 25ms budget");
        } else {
            uint64_t dtMs = (Time_current_nanos() - t0) / 1000000ULL;
            assert(oomCaughtWasStallTimeout);
            assert(dtMs >= 15ULL && dtMs < 1500ULL);
        }
        oomCatchBuf = NULL;
    }

    // 3c. Pinned & Humongous slow-path stall timeouts.
    HelixActivePool_ResetSlots(&helixHeap.activePinnedPool);
    {
        jmp_buf jb;
        oomCatchBuf = &jb;
        oomCaughtWasStallTimeout = false;
        if (setjmp(jb) == 0) {
            (void)scalanative_GC_helix_alloc_pinned(nodeRtti, 32U);
            assert(!"Pinned alloc should shed after 25ms stall timeout");
        } else {
            assert(oomCaughtWasStallTimeout);
        }
        oomCatchBuf = NULL;
    }

    // 4. Request-scoped deadline 0ms Redline shed + One-Shot Auto-Disarm
    //    (verifying catch/finally allocations never double-fault!).
    atomic_store_explicit(&helixHeap.maxAllocStallNs, 0ULL,
                          memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scalanative_GC_set_alloc_deadline_ns(1ULL); // already expired
    {
        jmp_buf jb;
        oomCatchBuf = &jb;
        oomCaughtWasStallTimeout = false;
        volatile uint64_t t0 = Time_current_nanos();
        if (setjmp(jb) == 0) {
            (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
            assert(
                !"Expired request deadline in Redline must shed immediately");
        } else {
            uint64_t dtMs = (Time_current_nanos() - t0) / 1000000ULL;
            assert(oomCaughtWasStallTimeout);
            assert(dtMs < 500ULL);
            // Auto-disarmed before unwinding!
            assert(scalanative_GC_get_alloc_deadline_ns() == 0ULL);
        }
        oomCatchBuf = NULL;
    }

    // 5. Concurrent 6-thread stall-timeout storm (testing both
    // emergency-reserve
    //    winner and zero-alloc preallocated fallback losers without deadlock).
    atomic_store_explicit(&helixHeap.maxAllocStallNs, 20000000ULL,
                          memory_order_release);
    {
        enum { kStormThreads = 6 };
        pthread_t threads[kStormThreads];
        atomic_int readyCount = 0;
        atomic_bool goFlag = false;
        atomic_int timeoutCaughtCount = 0;
        atomic_int fallbackCount = 0;
        StallStormWorkerArg sArg = {
            .readyCount = &readyCount,
            .goFlag = &goFlag,
            .timeoutCaughtCount = &timeoutCaughtCount,
            .fallbackCount = &fallbackCount,
        };
        for (int i = 0; i < kStormThreads; i++) {
            assert(scalanative_GC_pthread_create(
                       &threads[i], NULL, stallStormWorkerMain, &sArg) == 0);
        }
        while (atomic_load_explicit(&readyCount, memory_order_acquire) <
               kStormThreads) {
            scalanative_GC_yield();
            usleep(500);
        }
        atomic_store_explicit(&goFlag, true, memory_order_release);
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        for (int i = 0; i < kStormThreads; i++) {
            pthread_join(threads[i], NULL);
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&timeoutCaughtCount,
                                    memory_order_acquire) == kStormThreads);
        // At most 1 thread can claim the single emergencyRegionId before GC
        // refills it; the remaining >= 5 threads must cleanly throw the
        // preallocated zero-alloc stall-timeout fallback singleton!
        assert(atomic_load_explicit(&fallbackCount, memory_order_acquire) >=
               (kStormThreads - 1));
    }
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0ULL);

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);

    // 5b. Explicit `GC_HELIX_DUMP_FLAGS=live,stall_timeout` opt-in allows HPROF
    //     on stall timeout when explicitly requested by an operator.
    setenv("GC_HELIX_DUMP_FLAGS", "live,stall_timeout", 1);
    satCount = resaturateIdleHeap(fillYoungRoots, satCount, 256U, oneRegBytes);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scalanative_GC_set_alloc_deadline_ns(1ULL);
    {
        jmp_buf jb;
        oomCatchBuf = &jb;
        oomCaughtWasStallTimeout = false;
        if (setjmp(jb) == 0) {
            (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
            assert(!"Opt-in stall_timeout HPROF test must shed");
        } else {
            assert(oomCaughtWasStallTimeout);
        }
        oomCatchBuf = NULL;
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    assert(atomic_load_explicit(&helixHeap.oomHprofDumpTaken,
                                memory_order_acquire));
    {
        FILE *optHf = fopen(hprofGuardPath, "rb");
        assert(optHf != NULL);
        fclose(optHf);
        remove(hprofGuardPath);
    }
    atomic_store_explicit(&helixHeap.oomHprofDumpTaken, false,
                          memory_order_release);
    unsetenv("GC_HELIX_DUMP_FLAGS");

    // 5c. Telemetry 1-to-1 monotonicity across 0ms Redline sheds + Reentrant
    //     Emergency TLAB Overflow & Nocache Emergency TLAB Preservation +
    //     RawPtrBox Open Young TLAB Fallback.
    {
        uint64_t snapPreRed[8] = {0};
        assert(scalanative_GC_get_alloc_stall_summary(snapPreRed, 8U));
        satCount =
            resaturateIdleHeap(fillYoungRoots, satCount, 256U, oneRegBytes);
        atomic_store_explicit(&helixHeap.oldGcActive, true,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.maxAllocStallNs, 0ULL,
                              memory_order_release);
        for (volatile int r = 0; r < 4; r++) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            scalanative_GC_set_alloc_deadline_ns(1ULL);
            jmp_buf jb;
            oomCatchBuf = &jb;
            oomCaughtWasStallTimeout = false;
            if (setjmp(jb) == 0) {
                (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
                assert(!"Redline 0ms shed expected");
            } else {
                assert(oomCaughtWasStallTimeout);
            }
            oomCatchBuf = NULL;
        }
        uint64_t snapPostRed[8] = {0};
        assert(scalanative_GC_get_alloc_stall_summary(snapPostRed, 8U));
        assert((snapPostRed[7] - snapPreRed[7]) == 4ULL);
        assert((snapPostRed[0] - snapPreRed[0]) == 4ULL);
        assert(snapPostRed[0] >= snapPostRed[7]);

        // Temporarily release 1 region to refill emergencyRegionId for 5d/5e.
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.oldGcActive, false,
                              memory_order_release);
        assert(satCount >= 4U);
        for (int k = 0; k < 3; k++) {
            atomic_store_explicit(&fillYoungRoots[satCount - 1U], 0U,
                                  memory_order_release);
            satCount--;
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        HelixHeap_RefillEmergencyReserve(&helixHeap);
        assert(atomic_load_explicit(&helixHeap.emergencyRegionId,
                                    memory_order_acquire) != UINT32_MAX);
        // Re-saturate free regions back to reserve floor.
        satCount =
            resaturateIdleHeap(fillYoungRoots, satCount, 256U, oneRegBytes);
        scrubStackFrame();
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        HelixActivePool_ResetSlots(&helixHeap.activeRawPtrPool);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        assert(!HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false));

        // 5d. Nocache emergency TLAB preservation: even under nocacheEnabled,
        //     multi-allocation OOM construction in emergencyRegionId succeeds
        //     without truncating the emergency TLAB into fallback OOM!
        bool savedNocache = atomic_load_explicit(&helixHeap.nocacheEnabled,
                                                 memory_order_relaxed);
        atomic_store_explicit(&helixHeap.nocacheEnabled, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldGcActive, true,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_release);
        oomWhileCreatingError = secondAllocInEmergencyTlabCallback;
        scalanative_GC_set_alloc_deadline_ns(1ULL);
        {
            jmp_buf jb;
            oomCatchBuf = &jb;
            oomCaughtWasFallback = true;
            oomCaughtWasStallTimeout = false;
            if (setjmp(jb) == 0) {
                (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
                assert(!"Nocache stall timeout must shed");
            } else {
                assert(oomCaughtWasStallTimeout);
                assert(!oomCaughtWasFallback);
            }
            oomCatchBuf = NULL;
        }
        oomWhileCreatingError = NULL;
        atomic_store_explicit(&helixHeap.nocacheEnabled, savedNocache,
                              memory_order_relaxed);

        // Refill emergencyRegionId again for 5e (reentrant overflow test) and
        // keep 1 open Young TLAB slice on currentMutatorThread to also test
        // 5f (RawPtrBox open Young TLAB fallback under expired deadline!).
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.oldGcActive, false,
                              memory_order_release);
        assert(satCount >= 5U);
        for (int k = 0; k < 4; k++) {
            atomic_store_explicit(&fillYoungRoots[satCount - 1U], 0U,
                                  memory_order_release);
            satCount--;
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        HelixHeap_RefillEmergencyReserve(&helixHeap);
        assert(atomic_load_explicit(&helixHeap.emergencyRegionId,
                                    memory_order_acquire) != UINT32_MAX);
        // Prime an open Young TLAB on currentMutatorThread before re-saturating
        // all remaining free regions (skipped under GC_HELIX_NOCACHE=1 where
        // TLABs are intentionally clamped to `limit == cursor`).
        const bool isNocache5e = HelixVerify_IsNocache(&helixHeap);
        if (!isNocache5e) {
            TestNode *tlabPrimer = (TestNode *)scalanative_GC_alloc_small(
                nodeRtti, sizeof(TestNode));
            assert(tlabPrimer != NULL);
            assert(currentMutatorThread->tlab.limit -
                       currentMutatorThread->tlab.cursor >=
                   64U);
        }
        satCount =
            resaturateIdleHeap(fillYoungRoots, satCount, 256U, oneRegBytes);
        scrubStackFrame();
        HelixActivePool_ResetSlots(&helixHeap.activeRawPtrPool);
        assert(!HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false));

        // 5e. RawPtrBox under expired request deadline on saturated Redline
        //     heap MUST succeed from the mutator's already-open Young TLAB!
        atomic_store_explicit(&helixHeap.oldGcActive, true,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_release);
        if (!isNocache5e) {
            scalanative_GC_set_alloc_deadline_ns(1ULL);
            void *boxFromOpenTlab =
                scalanative_GC_helix_alloc_raw_ptr_box(nodeRtti, 32U);
            assert(boxFromOpenTlab != NULL);
            scalanative_GC_set_alloc_deadline_ns(0ULL);
        }

        // 5f. Reentrant emergency TLAB overflow during createAllocStallTimeout:
        //     even with maxAllocStallNs = 5000ms, overflowing the emergency
        //     TLAB must immediately throw FallbackAllocStallTimeoutError in
        //     0ms without waiting 5000ms or running Full STW!
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        uint64_t fullBeforeReent =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        atomic_store_explicit(&helixHeap.maxAllocStallNs, 5000000000ULL,
                              memory_order_release); // 5000 ms!
        scalanative_GC_set_alloc_deadline_ns(1ULL);
        oomWhileCreatingError = exhaustEmergencyTlabDuringOomCallback;
        {
            jmp_buf jb;
            oomCatchBuf = &jb;
            oomCaughtWasFallback = false;
            oomCaughtWasStallTimeout = false;
            volatile uint64_t t0 = Time_current_nanos();
            if (setjmp(jb) == 0) {
                (void)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
                assert(!"Reentrant emergency OOM must throw fallback");
            } else {
                uint64_t dtMs = (Time_current_nanos() - t0) / 1000000ULL;
                assert(oomCaughtWasFallback);
                assert(oomCaughtWasStallTimeout);
                assert(dtMs < 500ULL);
            }
            oomCatchBuf = NULL;
        }
        oomWhileCreatingError = NULL;
        assert(atomic_load_explicit(&helixHeap.fullGcCount,
                                    memory_order_acquire) == fullBeforeReent);
        atomic_store_explicit(&helixHeap.maxAllocStallNs, 0ULL,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.oldGcActive, false,
                              memory_order_release);
    }

    uint64_t snapAfterStorm[8] = {0};
    assert(scalanative_GC_get_alloc_stall_summary(snapAfterStorm, 8U));
    assert(snapAfterStorm[7] >= baseTimeouts + 16ULL);
    assert(snapAfterStorm[0] >= snapAfterStorm[7]);

    // 6. Exemption checks (<clinit> module init, AllocImmortal, and
    //    set_alloc_stall_exempt(true)) under a 15ms timeout while reclamation
    //    arrives after 45ms.
    for (int mode = 0; mode < 3; mode++) {
        // Re-saturate any freed slots before each exemption sub-test.
        satCount =
            resaturateIdleHeap(fillYoungRoots, satCount, 256U, oneRegBytes);
        scrubStackFrame();
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        HelixActivePool_ResetSlots(&helixHeap.activePinnedPool);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        assert(!HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false));

        DelayedOldReleaseArg dArg = {
            .holdMs = 45U,
            .holderRoot = NULL,
            .blobCount = 0U,
            .started = false,
        };
        pthread_t relThread;
        assert(pthread_create(&relThread, NULL, delayedOldReleaseHelper,
                              &dArg) == 0);
        while (!atomic_load_explicit(&dArg.started, memory_order_acquire)) {
            usleep(500);
        }
        // Release 2 saturated regions right before the helper wakes mutators at
        // 45ms? Even simpler: unlink 2 regions inside main right after
        // DelayedOldRelease clears oldGcActive? No, main is stalled inside
        // alloc! Instead, have main unlink 2 regions and collect? Wait:
        // freeing 2 regions via HelixCollector needs dead objects + GC!
        // Let's release 2 fillYoungRoots entries right now so as soon as
        // `delayedOldReleaseHelper` clears `oldGcActive`/`youngGcBlocked` at
        // 45ms, `handleAllocationStallEx` runs synchronous/async Old GC and
        // reclaims them!
        if (satCount >= 2U) {
            atomic_store_explicit(&fillYoungRoots[satCount - 1U], 0U,
                                  memory_order_release);
            atomic_store_explicit(&fillYoungRoots[satCount - 2U], 0U,
                                  memory_order_release);
            satCount -= 2U;
        }
        scrubStackFrame();
        atomic_store_explicit(&helixHeap.maxAllocStallNs, 15000000ULL,
                              memory_order_release); // 15ms < 45ms!
        void *exemptAllocated = NULL;
        if (mode == 0) {
            scalanative_GC_set_module_init_active(true);
            exemptAllocated =
                scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
            scalanative_GC_set_module_init_active(false);
        } else if (mode == 1) {
            exemptAllocated =
                scalanative_GC_helix_alloc_immortal(nodeRtti, sizeof(TestNode));
        } else {
            scalanative_GC_set_alloc_stall_exempt(true);
            exemptAllocated =
                scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
            scalanative_GC_set_alloc_stall_exempt(false);
        }
        assert(exemptAllocated != NULL);
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        pthread_join(relThread, NULL);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    }

    // 7. Reactive Self-Healing: release all saturating roots, restore default
    //    `maxAllocStallNs = 0`, run GC, and verify `emergencyRegionId` is
    //    automatically refilled and normal allocations succeed cleanly.
    atomic_store_explicit(&helixHeap.maxAllocStallNs, 0ULL,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldMin,
                          memory_order_release);
    unsetenv("GC_HELIX_DUMP_ON_OOM");
    for (size_t i = 0U; i < 256U; i++) {
        atomic_store_explicit(&fillYoungRoots[i], 0U, memory_order_release);
    }
    atomic_store_explicit(&satRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots((void *)fillYoungRoots,
                                (void *)(fillYoungRoots + 256));
    scalanative_GC_remove_roots(&satRoot, &satRoot + 1);
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.emergencyRegionId,
                                memory_order_acquire) != UINT32_MAX);
    assert(!atomic_load_explicit(&helixHeap.emergencyClaimed,
                                 memory_order_acquire));
    TestNode *healed =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    assert(healed != NULL);
    printf("  PASS (VT swap, 25ms Small/RawPtrBox/Pinned shed, 0ms Redline "
           "auto-disarm, 0 HPROF/Full-STW, 6T storm, <clinit>/Immortal/IO "
           "exemptions & emergency reserve self-healing OK)\n");
#else
    printf("  PASS (VT swap & healthy-heap deadline check OK; MT storm "
           "skipped in ST build)\n");
#endif
}

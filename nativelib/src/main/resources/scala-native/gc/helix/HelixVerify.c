#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixVerify.h"
#include "HelixAllocProfile.h"
#include "HelixCollector.h"
#include "HelixCollectorInternal.h"
#include "HelixHeapInternal.h"
#include "HelixRoots.h"
#include "HelixSwar.h"
#include "HelixSynchronizer.h"
#include "nativeThreadTLS.h"
#include "shared/Log.h"
#include "staticSections.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _MSC_VER
#include <intrin.h>
#endif

#if !defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include <sys/mman.h>
#endif

#if HELIX_ASAN_ACTIVE
#if defined(__has_include) && __has_include(<sanitizer/asan_interface.h>)
#include <sanitizer/asan_interface.h>
#else
extern int __asan_address_is_poisoned(void const volatile *addr);
#endif
#endif

static bool verifyParseBoolEnv(const char *name) {
    const char *v = getenv(name);
    if (v == NULL || v[0] == '\0') {
        return false;
    }
    return strcmp(v, "1") == 0 || strcmp(v, "true") == 0 ||
           strcmp(v, "TRUE") == 0 || strcmp(v, "yes") == 0;
}

static uint32_t verifyParseExplainRegionEnv(uint32_t maxRegions) {
    const char *v = getenv("GC_HELIX_EXPLAIN_REGION");
    if (v == NULL || v[0] == '\0' || v[0] == '-') {
        return UINT32_MAX;
    }
    char *end = NULL;
    unsigned long parsed = strtoul(v, &end, 10);
    if (end == v || *end != '\0' || parsed >= (unsigned long)maxRegions) {
        return UINT32_MAX;
    }
    return (uint32_t)parsed;
}

static uint32_t verifyParseU32Env(const char *name, uint32_t maxVal) {
    const char *v = getenv(name);
    if (v == NULL || v[0] == '\0') {
        return 0U;
    }
    char *end = NULL;
    unsigned long parsed = strtoul(v, &end, 10);
    if (end == v || parsed == 0UL) {
        return 0U;
    }
    if (parsed > (unsigned long)maxVal) {
        return maxVal;
    }
    return (uint32_t)parsed;
}

static HelixStressMode verifyParseStressEnv(void) {
    const char *v = getenv("GC_HELIX_STRESS");
    if (v == NULL || v[0] == '\0') {
        return HELIX_STRESS_NONE;
    }
    if (strcmp(v, "aggressive") == 0 || strcmp(v, "chaos") == 0) {
        return HELIX_STRESS_AGGRESSIVE;
    }
    if (strcmp(v, "unique_stack") == 0 || strcmp(v, "unique-stack") == 0) {
        return HELIX_STRESS_UNIQUE_STACK;
    }
    return HELIX_STRESS_NONE;
}

static inline void verifySyncStressActionBit(const HelixHeap *heap,
                                             HelixStressMode mode) {
    if (heap != &helixHeap) {
        return;
    }
    if (mode == HELIX_STRESS_UNIQUE_STACK) {
        HelixSynchronizer_SetActionBit(HELIX_SP_ACTION_STRESS);
    } else {
        HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_STRESS);
    }
}

void HelixVerify_InitFromEnv(HelixHeap *heap) {
    HelixLockdep_InitFromEnv();
    HelixSched_InitFromEnv();
    HelixStressMode stressMode = verifyParseStressEnv();
    uint32_t qCap =
        verifyParseU32Env("GC_HELIX_QUARANTINE", HELIX_QUARANTINE_MAX_CAP);
    uint32_t histTop = verifyParseU32Env("GC_HELIX_HISTOGRAM_TOP", 128U);
    if (histTop == 0U && verifyParseBoolEnv("GC_HELIX_HISTOGRAM")) {
        histTop = 20U;
    }
    bool verifyEn = verifyParseBoolEnv("GC_HELIX_VERIFY");
    bool checkmarkEn = verifyParseBoolEnv("GC_HELIX_CHECKMARK");
    bool stressEvacEn = verifyParseBoolEnv("GC_HELIX_STRESS_EVAC");
    bool raceJitterEn = verifyParseBoolEnv("GC_HELIX_RACE_JITTER");
    bool nocacheEn = verifyParseBoolEnv("GC_HELIX_NOCACHE");
    bool qProt = qCap > 0U && verifyParseBoolEnv("GC_HELIX_QUARANTINE_PROT");
    if (stressMode == HELIX_STRESS_AGGRESSIVE) {
        verifyEn = true;
        checkmarkEn = true;
        stressEvacEn = true;
        raceJitterEn = true;
        if (qCap < 8U) {
            qCap = 8U;
        }
#if !defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        qProt = true;
#endif
    }
    atomic_init(&heap->verifyEnabled, verifyEn);
    atomic_init(&heap->checkmarkEnabled, checkmarkEn);
    atomic_init(&heap->stressEvacEnabled, stressEvacEn);
    atomic_init(&heap->raceJitterEnabled, raceJitterEn);
    atomic_init(&heap->nocacheEnabled, nocacheEn);
    atomic_init(&heap->quarantineCap, qCap);
    atomic_init(&heap->histogramTopN, histTop);
    atomic_init(&heap->explainRegionId,
                verifyParseExplainRegionEnv(heap->maxRegions));
    atomic_init(&heap->quarantineProtNone, qProt);
    heap->quarantineHead = 0U;
    heap->quarantineCount = 0U;
    heap->quarantineProtMask = 0U;
    memset(heap->quarantineRing, 0, sizeof(heap->quarantineRing));
    atomic_init(&heap->verifyPasses, 0ULL);
    atomic_init(&heap->checkmarkPasses, 0ULL);
    atomic_init(&heap->histogramPrints, 0ULL);
    atomic_init(&heap->quarantinePoisonedCount, 0ULL);
    atomic_init(&heap->racePointsHit, 0ULL);
    atomic_init(&heap->nocacheSlowAllocs, 0ULL);
    atomic_init(&heap->stressUniqueTriggers, 0ULL);
    atomic_init(&heap->stressUniqueSkipped, 0ULL);
    atomic_init(&heap->stressUniqueOccupied, 0U);
    _Atomic(uint64_t) *uniqueTbl = NULL;
    if (stressMode == HELIX_STRESS_UNIQUE_STACK) {
        uniqueTbl = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, HELIX_STRESS_UNIQUE_CAP,
            sizeof(_Atomic(uint64_t)));
        if (uniqueTbl == NULL) {
            GC_LOG_WARN("Helix GC: OOM allocating unique_stack stress table; "
                        "disabling GC_HELIX_STRESS=unique_stack");
            stressMode = HELIX_STRESS_NONE;
        }
    }
    atomic_init(&heap->stressUniqueTable, (uintptr_t)uniqueTbl);
    atomic_init(&heap->stressMode, (uint8_t)stressMode);
    verifySyncStressActionBit(heap, stressMode);
    heap->checkmarkInitRoots = NULL;
    heap->checkmarkInitRootCount = 0U;
    heap->checkmarkInitRootCap = 0U;
}

void HelixVerify_Shutdown(HelixHeap *heap) {
    if (heap == NULL) {
        return;
    }
    // Precondition: invoked strictly from `HelixHeap_Shutdown` once workers
    // and mutators are quiesced; lock `regionLock` for serialization against
    // any test-driven `HelixVerify_SetStressMode`.
    mutex_lock(&heap->regionLock);
    atomic_store_explicit(&heap->stressMode, (uint8_t)HELIX_STRESS_NONE,
                          memory_order_release);
    verifySyncStressActionBit(heap, HELIX_STRESS_NONE);
    _Atomic(uint64_t) *tbl = (_Atomic(uint64_t) *)atomic_exchange_explicit(
        &heap->stressUniqueTable, 0U, memory_order_acq_rel);
    atomic_store_explicit(&heap->stressUniqueOccupied, 0U,
                          memory_order_relaxed);
    mutex_unlock(&heap->regionLock);
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, tbl,
                        HELIX_STRESS_UNIQUE_CAP * sizeof(_Atomic(uint64_t)));
}

void HelixVerify_SetStressMode(HelixHeap *heap, HelixStressMode mode) {
    if (heap == NULL) {
        return;
    }
    if (mode == HELIX_STRESS_UNIQUE_STACK) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        // Eagerly start the background coordinator outside any yieldpoint so
        // `HelixVerify_OnSafepointSlow` never spawns threads or acquires
        // `bgLock` for lazy init from an arbitrary mutator safepoint.
        if (heap->initialized) {
            (void)HelixHeap_EnsureBgCoordinator(heap);
        }
#endif
        _Atomic(uint64_t) *freshTbl = NULL;
        if (atomic_load_explicit(&heap->stressUniqueTable,
                                 memory_order_acquire) == 0U) {
            freshTbl = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
                HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, HELIX_STRESS_UNIQUE_CAP,
                sizeof(_Atomic(uint64_t)));
        }
        // Pause active probes while clearing/re-arming so concurrent readers do
        // not double-trigger or drift `stressUniqueOccupied`.
        atomic_store_explicit(&heap->stressMode, (uint8_t)HELIX_STRESS_NONE,
                              memory_order_release);
        verifySyncStressActionBit(heap, HELIX_STRESS_NONE);
        mutex_lock(&heap->regionLock);
        _Atomic(uint64_t) *tbl = (_Atomic(uint64_t) *)atomic_load_explicit(
            &heap->stressUniqueTable, memory_order_acquire);
        if (tbl == NULL) {
            tbl = freshTbl;
            freshTbl = NULL;
            atomic_store_explicit(&heap->stressUniqueTable, (uintptr_t)tbl,
                                  memory_order_release);
        } else {
            for (uint32_t i = 0U; i < HELIX_STRESS_UNIQUE_CAP; i++) {
                atomic_store_explicit(&tbl[i], 0ULL, memory_order_relaxed);
            }
        }
        atomic_store_explicit(&heap->stressUniqueOccupied, 0U,
                              memory_order_relaxed);
        bool ok = (tbl != NULL);
        mutex_unlock(&heap->regionLock);
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, freshTbl,
                            HELIX_STRESS_UNIQUE_CAP *
                                sizeof(_Atomic(uint64_t)));
        if (!ok) {
            GC_LOG_WARN("Helix GC: OOM allocating unique_stack stress table");
        }
        HelixStressMode finalMode =
            ok ? HELIX_STRESS_UNIQUE_STACK : HELIX_STRESS_NONE;
        atomic_store_explicit(&heap->stressMode, (uint8_t)finalMode,
                              memory_order_release);
        verifySyncStressActionBit(heap, finalMode);
        return;
    }
    if (mode == HELIX_STRESS_AGGRESSIVE) {
        HelixVerify_SetEnabled(heap, true);
        HelixVerify_SetCheckmark(heap, true);
        HelixVerify_SetStressEvac(heap, true);
        HelixVerify_SetRaceJitter(heap, true);
        uint32_t curQ =
            atomic_load_explicit(&heap->quarantineCap, memory_order_acquire);
#if !defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        bool curProt = atomic_load_explicit(&heap->quarantineProtNone,
                                            memory_order_acquire);
        if (curQ < 8U || !curProt) {
            HelixVerify_SetQuarantine(heap, curQ > 8U ? curQ : 8U, true);
        }
#else
        if (curQ < 8U) {
            HelixVerify_SetQuarantine(heap, 8U, false);
        }
#endif
        atomic_store_explicit(&heap->stressMode,
                              (uint8_t)HELIX_STRESS_AGGRESSIVE,
                              memory_order_release);
        verifySyncStressActionBit(heap, HELIX_STRESS_AGGRESSIVE);
        return;
    }
    atomic_store_explicit(&heap->stressMode, (uint8_t)HELIX_STRESS_NONE,
                          memory_order_release);
    verifySyncStressActionBit(heap, HELIX_STRESS_NONE);
}

void HelixVerify_SetEnabled(HelixHeap *heap, bool enabled) {
    atomic_store_explicit(&heap->verifyEnabled, enabled, memory_order_release);
}

void HelixVerify_SetCheckmark(HelixHeap *heap, bool enabled) {
    atomic_store_explicit(&heap->checkmarkEnabled, enabled,
                          memory_order_release);
}

void HelixVerify_SetHistogramTopN(HelixHeap *heap, uint32_t topN) {
    if (topN > 128U) {
        topN = 128U;
    }
    atomic_store_explicit(&heap->histogramTopN, topN, memory_order_release);
}

void HelixVerify_SetQuarantine(HelixHeap *heap, uint32_t cap, bool protNone) {
    if (cap > HELIX_QUARANTINE_MAX_CAP) {
        cap = HELIX_QUARANTINE_MAX_CAP;
    }
    // Close the quarantine gate under `regionLock` BEFORE flushing so no
    // concurrent deferred-reclaim worker can enqueue new regions between flush
    // and cap update (prevents `quarantineCount > quarantineCap` or stranded
    // PROT_NONE entries when disabling/shrinking).
    mutex_lock(&heap->regionLock);
    atomic_store_explicit(&heap->quarantineCap, 0U, memory_order_release);
    atomic_store_explicit(&heap->quarantineProtNone, false,
                          memory_order_release);
    mutex_unlock(&heap->regionLock);

    (void)HelixVerify_FlushQuarantine(heap);

    if (cap > 0U) {
        mutex_lock(&heap->regionLock);
        atomic_store_explicit(&heap->quarantineProtNone, protNone,
                              memory_order_release);
        atomic_store_explicit(&heap->quarantineCap, cap, memory_order_release);
        HelixHeap_DrainHotFreeMagLocked(heap);
        mutex_unlock(&heap->regionLock);
    }
}

void HelixVerify_SetStressEvac(HelixHeap *heap, bool enabled) {
    atomic_store_explicit(&heap->stressEvacEnabled, enabled,
                          memory_order_release);
}

void HelixVerify_SetRaceJitter(HelixHeap *heap, bool enabled) {
    atomic_store_explicit(&heap->raceJitterEnabled, enabled,
                          memory_order_release);
}

void HelixVerify_SetNocache(HelixHeap *heap, bool enabled) {
    if (heap == NULL) {
        return;
    }
    if (!heap->initialized) {
        atomic_store_explicit(&heap->nocacheEnabled, enabled,
                              memory_order_release);
        return;
    }
    MutatorThread *self = currentMutatorThread;
    bool callerManaged =
        (self != NULL &&
         atomic_load_explicit(&self->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed);
    HelixSynchronizer_AcquireBlocking(callerManaged);
    mutex_lock(&heap->regionLock);
    atomic_store_explicit(&heap->nocacheEnabled, enabled, memory_order_release);
    if (enabled) {
        HelixHeap_DrainHotFreeMagLocked(heap);
    }
    mutex_unlock(&heap->regionLock);
    HelixMutatorThreads_ForEach(it) {
        if (enabled) {
            HelixMutatorThread_RetireRawPtrLab(it);
            HelixMutatorThread_RetireLeafTlab(it);
            if (it->tlab.limit > it->tlab.cursor) {
                if (it->tlabSampleEnd < it->tlab.limit) {
                    it->tlabSampleEnd = it->tlab.limit;
                }
                it->tlab.limit = it->tlab.cursor;
            }
        } else if (!HelixAllocProfile_IsEnabled() &&
                   it->tlabSampleEnd > it->tlab.limit) {
            bool regionOk =
                (it->tlab.regionId != UINT32_MAX &&
                 it->tlab.regionId < heap->maxRegions &&
                 it->tlab.cursor != 0U &&
                 atomic_load_explicit(
                     (_Atomic(uint8_t) *)&heap->csetTable[it->tlab.regionId],
                     memory_order_acquire) == HELIX_CSET_NONE);
            if (regionOk) {
                it->tlab.limit = it->tlabSampleEnd;
            }
            it->tlabSampleEnd = 0U;
        }
    }
    HelixSynchronizer_Release(callerManaged);
}

bool HelixVerify_IsNocache(const HelixHeap *heap) {
    return heap != NULL &&
           atomic_load_explicit(&heap->nocacheEnabled, memory_order_acquire);
}

uint64_t HelixVerify_GetNocacheSlowAllocs(const HelixHeap *heap) {
    return heap != NULL ? atomic_load_explicit(&heap->nocacheSlowAllocs,
                                               memory_order_acquire)
                        : 0ULL;
}

static void verifyProtectRegion(const HelixHeap *heap, uint32_t regionId,
                                bool protNone) {
#if !defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        return;
    }
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    int prot = protNone ? PROT_NONE : (PROT_READ | PROT_WRITE);
    (void)mprotect((void *)base, heap->regionSize, prot);
#else
    (void)heap;
    (void)regionId;
    (void)protNone;
#endif
}

static void verifyPoisonRegion(HelixHeap *heap, uint32_t regionId,
                               bool protNone) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    memset((void *)base, 0xDD, heap->regionSize);
    helixRegionRaiseDirtyLimit(r, base + heap->regionSize);
    r->decayState = HELIX_REGION_DECAY_DIRTY;
    if (protNone) {
        verifyProtectRegion(heap, regionId, true);
    }
    atomic_fetch_add_explicit(&heap->quarantinePoisonedCount, 1ULL,
                              memory_order_relaxed);
}

void HelixVerify_ReleaseOrQuarantineBatch(HelixHeap *heap, const uint32_t *ids,
                                          uint32_t count) {
    if (ids == NULL || count == 0U) {
        return;
    }
    if (LIKELY(atomic_load_explicit(&heap->quarantineCap,
                                    memory_order_relaxed) == 0U)) {
        mutex_lock(&heap->regionLock);
        assert(heap->reclaimingDeferredCount >= count);
        heap->reclaimingDeferredCount =
            (heap->reclaimingDeferredCount >= count)
                ? (heap->reclaimingDeferredCount - count)
                : 0U;
        HelixHeap_ReleaseFreeRegionsBatchLocked(heap, ids, count, count >= 2U);
        atomic_fetch_add_explicit(&heap->reclaimProgressEpoch, (uint64_t)count,
                                  memory_order_release);
        mutex_unlock(&heap->regionLock);
        return;
    }

    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t rId = ids[k];
        uint32_t freeNow =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
        bool canQuarantine = (freeNow > reserveR + 4U);
        bool useProt = atomic_load_explicit(&heap->quarantineProtNone,
                                            memory_order_acquire);
        if (canQuarantine) {
            verifyPoisonRegion(heap, rId, useProt);
        }

        uint32_t evictedId = UINT32_MAX;
        bool evictedProt = false;
        mutex_lock(&heap->regionLock);
        assert(heap->reclaimingDeferredCount >= 1U);
        if (heap->reclaimingDeferredCount > 0U) {
            heap->reclaimingDeferredCount--;
        }
        uint32_t qCap =
            atomic_load_explicit(&heap->quarantineCap, memory_order_acquire);
        if (canQuarantine && qCap > 0U) {
            if (heap->quarantineCount >= qCap) {
                uint32_t headIdx = heap->quarantineHead;
                evictedId = heap->quarantineRing[headIdx];
                evictedProt =
                    (heap->quarantineProtMask & (1U << headIdx)) != 0U;
                heap->quarantineProtMask &= ~(1U << headIdx);
                heap->quarantineHead =
                    (headIdx + 1U) % HELIX_QUARANTINE_MAX_CAP;
                heap->quarantineCount--;
                heap->reclaimingTransientCount++;
            }
            uint32_t tail = (heap->quarantineHead + heap->quarantineCount) %
                            HELIX_QUARANTINE_MAX_CAP;
            heap->quarantineRing[tail] = rId;
            if (useProt) {
                heap->quarantineProtMask |= (1U << tail);
            } else {
                heap->quarantineProtMask &= ~(1U << tail);
            }
            heap->quarantineCount++;
        } else {
            // Low free headroom (or quarantine disabled mid-batch): restore
            // RW protection if armed and return immediately to FREE.
            if (canQuarantine && useProt) {
                heap->reclaimingTransientCount++;
                mutex_unlock(&heap->regionLock);
                verifyProtectRegion(heap, rId, false);
                mutex_lock(&heap->regionLock);
                assert(heap->reclaimingTransientCount >= 1U);
                if (heap->reclaimingTransientCount > 0U) {
                    heap->reclaimingTransientCount--;
                }
            }
            HelixRegion *r = &heap->regions[rId];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, rId);
            atomic_fetch_add_explicit(&heap->freeRegionCount, 1U,
                                      memory_order_release);
            atomic_fetch_add_explicit(&heap->reclaimProgressEpoch, 1ULL,
                                      memory_order_release);
        }
        mutex_unlock(&heap->regionLock);

        if (evictedId != UINT32_MAX) {
            if (evictedProt) {
                verifyProtectRegion(heap, evictedId, false);
            }
            mutex_lock(&heap->regionLock);
            assert(heap->reclaimingTransientCount >= 1U);
            if (heap->reclaimingTransientCount > 0U) {
                heap->reclaimingTransientCount--;
            }
            HelixRegion *er = &heap->regions[evictedId];
            atomic_store_explicit(&er->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, evictedId);
            atomic_fetch_add_explicit(&heap->freeRegionCount, 1U,
                                      memory_order_release);
            atomic_fetch_add_explicit(&heap->reclaimProgressEpoch, 1ULL,
                                      memory_order_release);
            mutex_unlock(&heap->regionLock);
        }
    }
}

uint32_t HelixVerify_FlushQuarantine(HelixHeap *heap) {
    uint32_t drained[HELIX_QUARANTINE_MAX_CAP];
    bool drainedProt[HELIX_QUARANTINE_MAX_CAP];
    uint32_t n = 0U;

    mutex_lock(&heap->regionLock);
    while (heap->quarantineCount > 0U && n < HELIX_QUARANTINE_MAX_CAP) {
        uint32_t headIdx = heap->quarantineHead;
        drained[n] = heap->quarantineRing[headIdx];
        drainedProt[n] = (heap->quarantineProtMask & (1U << headIdx)) != 0U;
        heap->quarantineProtMask &= ~(1U << headIdx);
        heap->quarantineHead = (headIdx + 1U) % HELIX_QUARANTINE_MAX_CAP;
        heap->quarantineCount--;
        n++;
    }
    heap->reclaimingTransientCount += n;
    mutex_unlock(&heap->regionLock);

    if (n == 0U) {
        return 0U;
    }
    for (uint32_t i = 0U; i < n; i++) {
        if (drainedProt[i]) {
            verifyProtectRegion(heap, drained[i], false);
        }
    }
    mutex_lock(&heap->regionLock);
    assert(heap->reclaimingTransientCount >= n);
    heap->reclaimingTransientCount = (heap->reclaimingTransientCount >= n)
                                         ? (heap->reclaimingTransientCount - n)
                                         : 0U;
    for (uint32_t i = 0U; i < n; i++) {
        uint32_t rId = drained[i];
        HelixRegion *r = &heap->regions[rId];
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        helixFreeBitmapAddLocked(heap, rId);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, n, memory_order_release);
    atomic_fetch_add_explicit(&heap->reclaimProgressEpoch, (uint64_t)n,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
    return n;
}

void HelixVerify_EnsureRegionWritable(const HelixHeap *heap,
                                      uint32_t regionId) {
    if (heap == NULL) {
        return;
    }
    if (atomic_load_explicit(&heap->quarantineProtNone, memory_order_relaxed) ||
        atomic_load_explicit(&heap->quarantinePoisonedCount,
                             memory_order_relaxed) > 0ULL) {
        verifyProtectRegion(heap, regionId, false);
    }
}

void HelixVerify_RacePointSlow(HelixHeap *heap) {
    uint64_t n = 0ULL;
    if (heap != NULL) {
        n = atomic_fetch_add_explicit(&heap->racePointsHit, 1ULL,
                                      memory_order_relaxed) +
            1ULL;
    }
    if (HelixSched_IsEnabled()) {
        HelixSched_PerturbSlow(HELIX_SCHED_SITE_RACE_POINT);
        return;
    }
    if ((n & 7ULL) == 0ULL) {
        Helix_MicroYield();
    }
}

// =============================================================================
// Full-Phase STW Invariant Verifier (`GC_HELIX_VERIFY=1`)
// =============================================================================
typedef struct VerifyGraphCtx {
    HelixHeap *heap;
    HelixVerifyPhase phase;
    uint8_t csetTag;
    uint8_t pinDomainMask;
    uint32_t committed;
    bool oldBmValid;
    bool oldReclaimedEver;
    HelixRegionState srcState;
    bool srcIsLeaf;
    bool srcYoungPinTenuring;
    bool checkOldToYoungCards;
    bool inExactRootSection;
    bool abortOnFail;
    bool failed;
    const char *failReason;
    const char *seedSource;
    uint64_t *visitedWords;
    size_t visitedGranules;
    Object *inlineStack[1024];
    Object **stack;
    size_t count;
    size_t cap;
} VerifyGraphCtx;

static void verifyGraphInit(VerifyGraphCtx *gctx, HelixHeap *heap,
                            HelixVerifyPhase phase, uint8_t csetTag,
                            uint8_t pinDomainMask, uint32_t committed,
                            size_t committedGranules, bool oldBmValid,
                            bool oldReclaimedEver, bool abortOnFail) {
    gctx->heap = heap;
    gctx->phase = phase;
    gctx->csetTag = csetTag;
    gctx->pinDomainMask = pinDomainMask;
    gctx->committed = committed;
    gctx->oldBmValid = oldBmValid;
    gctx->oldReclaimedEver = oldReclaimedEver;
    gctx->srcState = HELIX_REGION_FREE;
    gctx->srcIsLeaf = false;
    gctx->srcYoungPinTenuring = false;
    gctx->checkOldToYoungCards = (phase == HELIX_VERIFY_FINISH_YOUNG);
    gctx->inExactRootSection = false;
    gctx->abortOnFail = abortOnFail;
    gctx->failed = false;
    gctx->failReason = NULL;
    gctx->seedSource = "none";
    size_t words = (committedGranules + 63U) >> 6;
    gctx->visitedWords = words > 0U ? (uint64_t *)HelixFootprint_Calloc(
                                          HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS,
                                          words, sizeof(uint64_t))
                                    : NULL;
    if (words > 0U && gctx->visitedWords == NULL) {
        abort();
    }
    gctx->visitedGranules = committedGranules;
    gctx->stack = gctx->inlineStack;
    gctx->count = 0U;
    gctx->cap = 1024U;
}

static void verifyGraphDestroy(VerifyGraphCtx *gctx) {
    if (gctx->stack != NULL && gctx->stack != gctx->inlineStack) {
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, gctx->stack,
                            gctx->cap * sizeof(Object *));
    }
    size_t words = (gctx->visitedGranules + 63U) >> 6;
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, gctx->visitedWords,
                        words * sizeof(uint64_t));
    gctx->visitedWords = NULL;
    gctx->stack = gctx->inlineStack;
    gctx->count = 0U;
    gctx->cap = 1024U;
}

static void verifyGraphStackPush(VerifyGraphCtx *gctx, Object *obj) {
    if (UNLIKELY(gctx->count == gctx->cap)) {
        size_t newCap = gctx->cap * 2U;
        Object **grown = (Object **)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, newCap * sizeof(Object *));
        if (grown == NULL) {
            abort();
        }
        memcpy(grown, gctx->stack, gctx->count * sizeof(Object *));
        if (gctx->stack != gctx->inlineStack) {
            HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, gctx->stack,
                                gctx->cap * sizeof(Object *));
        }
        gctx->stack = grown;
        gctx->cap = newCap;
    }
    gctx->stack[gctx->count++] = obj;
}

static const char *verifyPhaseName(HelixVerifyPhase p) {
    switch (p) {
    case HELIX_VERIFY_FINISH_YOUNG:
        return "Finish-Young";
    case HELIX_VERIFY_FINISH_GROUP:
        return "Finish-Group";
    case HELIX_VERIFY_FULL_STW:
        return "Full-STW";
    default:
        return "Unknown";
    }
}

static void verifyFail(const char *phase, const char *msg, uintptr_t a,
                       uintptr_t b) {
    fprintf(stderr,
            "[Helix GC|VERIFY FAILURE] phase=%s: %s (a=0x%llx b=0x%llx)\n",
            phase, msg, (unsigned long long)a, (unsigned long long)b);
    fflush(stderr);
    abort();
}

static void formatRttiClassName(const Rtti *rtti, char *buf, size_t cap);

static void verifyPrintSlotDiag(HelixHeap *heap, const VerifyGraphCtx *gctx,
                                void *slot, bool isWideSlot, Object *owner,
                                uintptr_t val, uint32_t dstR,
                                HelixRegionState dstSt, uintptr_t th) {
    bool ownerInHeap = (owner != NULL && HelixHeap_ContainsPtr(heap, owner));
    uint32_t srcR = ownerInHeap ? HelixHeap_RegionIndex(heap, (uintptr_t)owner)
                                : UINT32_MAX;
    HelixRegion *sr = (srcR < gctx->committed) ? &heap->regions[srcR] : NULL;
    HelixRegion *dr = (dstR < gctx->committed) ? &heap->regions[dstR] : NULL;
    bool slotInHeap =
        (slot != NULL && HelixHeap_ContainsAddr(heap, (uintptr_t)slot));
    size_t sCard = slotInHeap ? HelixHeap_CardIndex(heap, (uintptr_t)slot) : 0U;
    uintptr_t oh = ownerInHeap ? HelixObject_LoadHeaderRelaxed(owner) : 0U;
    Rtti *ownerRtti = (oh != 0U && !HelixObject_IsForwardedWord(oh))
                          ? HelixObject_RttiFromHeader(oh)
                          : NULL;
    char clsName[96];
    formatRttiClassName(ownerRtti, clsName, sizeof(clsName));
    int srcAlloc = ownerInHeap
                       ? (int)HelixBitmap_Test(
                             &heap->allocBitmap,
                             HelixHeap_GranuleIndex(heap, (uintptr_t)owner))
                       : -1;
    bool hasOldMeta = HelixHeap_HasOldMetadata(heap);
    int srcLive = (hasOldMeta && heap->liveBitmap.words != NULL && ownerInHeap)
                      ? (int)HelixBitmap_Test(
                            &heap->liveBitmap,
                            HelixHeap_GranuleIndex(heap, (uintptr_t)owner))
                      : -1;
    bool valInHeap = (val != 0U && HelixHeap_ContainsAddr(heap, val));
    int dstAlloc =
        valInHeap ? (int)HelixBitmap_Test(&heap->allocBitmap,
                                          HelixHeap_GranuleIndex(heap, val))
                  : -1;
    int dstLive = (hasOldMeta && heap->liveBitmap.words != NULL && valInHeap)
                      ? (int)HelixBitmap_Test(&heap->liveBitmap,
                                              HelixHeap_GranuleIndex(heap, val))
                      : -1;
    uint32_t p4Lim =
        (sr != NULL && hasOldMeta && heap->oldPhase4YoungLimitOff != NULL)
            ? atomic_load_explicit(&heap->oldPhase4YoungLimitOff[srcR],
                                   memory_order_relaxed)
            : 0U;
    fprintf(
        stderr,
        "[Helix GC|VERIFY DIAG] cls=%s srcR=%u srcSt=%d srcCset=%u "
        "srcFlags=0x%x srcPermPin=%u srcCycPin=%u srcBm=%u srcTams=0x%llx "
        "srcTop=0x%llx p4Lim=0x%x srcAlloc=%d srcLive=%d srcRefKind=%d wide=%d "
        "card=%u oldDelta=%u grpSnap=%u slotOff=%llu | dstR=%u dstSt=%d "
        "dstCset=%u dstFlags=0x%x dstPermPin=%u dstCycPin=%u dstTams=0x%llx "
        "dstTop=0x%llx dstAlloc=%d dstLive=%d th=0x%llx | oldBmValid=%d "
        "oldReclEver=%d youngGc=%llu oldGc=%llu fullGc=%llu oldAct=%d "
        "oldMark=%d oldGrp=%d snapCons=%d\n",
        clsName, srcR, (int)gctx->srcState,
        sr ? (unsigned)heap->csetTable[srcR] : 99U,
        sr ? (unsigned)atomic_load_explicit(&sr->regionFlags,
                                            memory_order_relaxed)
           : 0U,
        sr ? (unsigned)atomic_load_explicit(&sr->permanentPinCount,
                                            memory_order_relaxed)
           : 0U,
        sr ? (unsigned)atomic_load_explicit(&sr->cyclePinned,
                                            memory_order_relaxed)
           : 0U,
        sr ? (unsigned)atomic_load_explicit(&sr->bitmapState,
                                            memory_order_relaxed)
           : 99U,
        sr ? (unsigned long long)atomic_load_explicit(&sr->tams,
                                                      memory_order_relaxed)
           : 0ULL,
        sr ? (unsigned long long)atomic_load_explicit(&sr->top,
                                                      memory_order_relaxed)
           : 0ULL,
        (unsigned)p4Lim, srcAlloc, srcLive,
        ownerRtti != NULL ? (int)Rtti_ReferenceKind(ownerRtti) : -1,
        (int)isWideSlot, slotInHeap ? (unsigned)heap->cardTable[sCard] : 99U,
        (slotInHeap && hasOldMeta && heap->oldDeltaCards != NULL)
            ? (unsigned)heap->oldDeltaCards[sCard]
            : 99U,
        (slotInHeap && hasOldMeta && heap->oldGroupCardSnapshot != NULL)
            ? (unsigned)heap->oldGroupCardSnapshot[sCard]
            : 99U,
        ownerInHeap && slotInHeap
            ? (unsigned long long)((uintptr_t)slot - (uintptr_t)owner)
            : 0ULL,
        dstR, (int)dstSt, dr ? (unsigned)heap->csetTable[dstR] : 99U,
        dr ? (unsigned)atomic_load_explicit(&dr->regionFlags,
                                            memory_order_relaxed)
           : 0U,
        dr ? (unsigned)atomic_load_explicit(&dr->permanentPinCount,
                                            memory_order_relaxed)
           : 0U,
        dr ? (unsigned)atomic_load_explicit(&dr->cyclePinned,
                                            memory_order_relaxed)
           : 0U,
        dr ? (unsigned long long)atomic_load_explicit(&dr->tams,
                                                      memory_order_relaxed)
           : 0ULL,
        dr ? (unsigned long long)atomic_load_explicit(&dr->top,
                                                      memory_order_relaxed)
           : 0ULL,
        dstAlloc, dstLive, (unsigned long long)th,
        (int)atomic_load_explicit(&heap->oldLiveBitmapValid,
                                  memory_order_relaxed),
        (int)atomic_load_explicit(&heap->oldReclaimedEver,
                                  memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&heap->youngGcCount,
                                                 memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&heap->oldGcCount,
                                                 memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&heap->fullGcCount,
                                                 memory_order_relaxed),
        (int)atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed),
        (int)atomic_load_explicit(&heap->oldMarkingActive,
                                  memory_order_relaxed),
        (int)atomic_load_explicit(&heap->oldGroupEvacActive,
                                  memory_order_relaxed),
        (int)atomic_load_explicit(&heap->oldGroupSnapYoungConsumed,
                                  memory_order_relaxed));
}

static bool verifyIsValidTargetObjectStart(HelixHeap *heap, uint32_t dstR,
                                           HelixRegionState dstSt,
                                           uintptr_t val) {
    if ((val & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return false;
    }
    if (dstSt == HELIX_REGION_HUMONGOUS_START) {
        return val == HelixRegion_Base(heap->heapBase, heap->regionShift, dstR);
    }
    HelixRegion *dr = &heap->regions[dstR];
    if (atomic_load_explicit(&dr->bitmapState, memory_order_acquire) ==
        HELIX_BM_FULL) {
        return HelixBitmap_Test(&heap->allocBitmap,
                                HelixHeap_GranuleIndex(heap, val));
    }
    return HelixHeap_FindObjectContainingSTW(heap, val) == (Object *)val;
}

static void verifyEnqueueReachable(VerifyGraphCtx *gctx, Object *obj,
                                   bool strictExact) {
    HelixHeap *heap = gctx->heap;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return;
    }
    const char *pName = verifyPhaseName(gctx->phase);
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        if (strictExact) {
            verifyFail(pName, "unaligned reachable object", addr, 0U);
        }
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= gctx->committed) {
        if (strictExact) {
            verifyFail(pName, "reachable object outside committedRegions", addr,
                       rIdx);
        }
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        if (strictExact) {
            verifyFail(pName, "reachable object in inactive/cont region", addr,
                       (uintptr_t)st);
        }
        return;
    }
    bool inVerifiedCSet = (gctx->csetTag != HELIX_CSET_NONE &&
                           heap->csetTable[rIdx] == gctx->csetTag);
    if (inVerifiedCSet &&
        !HelixRegion_IsPinnedForDomain(r, gctx->pinDomainMask)) {
        if (strictExact) {
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            char clsName[96];
            formatRttiClassName((h != 0U && !HelixObject_IsForwardedWord(h))
                                    ? HelixObject_RttiFromHeader(h)
                                    : NULL,
                                clsName, sizeof(clsName));
            fprintf(stderr,
                    "[Helix GC|VERIFY ROOT DIAG] seed=%s obj=0x%llx cls=%s "
                    "rIdx=%u st=%d cset=%u permPin=%u cycPin=%u bm=%u h=0x%llx "
                    "youngGc=%llu oldGc=%llu\n",
                    gctx->seedSource ? gctx->seedSource : "?",
                    (unsigned long long)addr, clsName, rIdx, (int)st,
                    (unsigned)heap->csetTable[rIdx],
                    (unsigned)atomic_load_explicit(&r->permanentPinCount,
                                                   memory_order_relaxed),
                    (unsigned)atomic_load_explicit(&r->cyclePinned,
                                                   memory_order_relaxed),
                    (unsigned)atomic_load_explicit(&r->bitmapState,
                                                   memory_order_relaxed),
                    (unsigned long long)h,
                    (unsigned long long)atomic_load_explicit(
                        &heap->youngGcCount, memory_order_relaxed),
                    (unsigned long long)atomic_load_explicit(
                        &heap->oldGcCount, memory_order_relaxed));
            verifyFail(pName, "reachable object in unpinned dying CSet region",
                       addr, rIdx);
        }
        return;
    }
    if (gctx->phase == HELIX_VERIFY_FINISH_YOUNG &&
        heap->csetTable[rIdx] == HELIX_CSET_YOUNG_EAGER_LEAF && strictExact) {
        uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
        uint32_t span = HelixHeap_SpanLength(heap, headId);
        HelixRegion *head = &heap->regions[headId];
        bool spanPinned = false;
        for (uint32_t k = 0U; k < span && headId + k < gctx->committed; k++) {
            if (HelixRegion_IsPinned(&heap->regions[headId + k])) {
                spanPinned = true;
                break;
            }
        }
        if (!spanPinned &&
            !HelixRegion_HasFlag(head, HELIX_REGION_FLAG_LEAF_HIT)) {
            verifyFail(pName,
                       "reachable object in HELIX_CSET_YOUNG_EAGER_LEAF "
                       "missing span-head LEAF_HIT",
                       addr, headId);
        }
    }
    // Intentionally excludes `HELIX_CSET_YOUNG_PINNED_LATCHED (5)`: latched
    // regions are conservatively preserved at Finish-Young even when unmarked
    // in `youngPinLiveBitmap`.
    if (gctx->phase == HELIX_VERIFY_FINISH_YOUNG &&
        heap->csetTable[rIdx] == HELIX_CSET_YOUNG_PINNED &&
        !HelixRegion_IsTransientOrCyclePinned(r, HELIX_CYCLE_PIN_YOUNG) &&
        strictExact) {
        size_t pg = HelixHeap_GranuleIndex(heap, addr);
        if (!HelixBitmap_Test(&heap->youngPinLiveBitmap, pg)) {
            verifyFail(pName,
                       "reachable object in HELIX_CSET_YOUNG_PINNED missing "
                       "from youngPinLiveBitmap",
                       addr, rIdx);
        }
    }
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (addr >= top) {
        if (strictExact) {
            verifyFail(pName, "reachable object at or above region top", addr,
                       top);
        }
        return;
    }
    size_t g = HelixHeap_GranuleIndex(heap, addr);
    if (g >= gctx->visitedGranules) {
        return;
    }
    if (!strictExact) {
        // Conservative root filter (OS stacks / registers / raw C sections):
        // - Always require a valid object start (rejects arbitrary integers or
        //   ASCII values in static/stack words without mutating bitmaps).
        // - When `oldBmValid == true`, skip dead pre-TAMS corpses (`live ==
        // 0`).
        // - When `oldBmValid == false && oldReclaimedEver == true` (co-running
        //   Young GC during Old Phase 1 Mark):
        //   - For exact global/static root sections (`isExactSection`), STILL
        //     trace pre-TAMS Old objects so the entire live Old graph (cards,
        //     `OLD_LEAF` purity, Young refs) remains verified mid-OldMark!
        //   - For stack/register/Zone conservative words, skip only pre-TAMS
        //     (`addr < tams`) stack residue while still tracing all post-TAMS
        //     allocate-black objects (`addr >= tams`, including Old
        //     promotions).
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        if (gctx->oldBmValid) {
            if (addr < tams && !HelixBitmap_Test(&heap->liveBitmap, g)) {
                return;
            }
        } else if (gctx->oldReclaimedEver && !gctx->inExactRootSection &&
                   addr < tams) {
            return;
        }
        if (!verifyIsValidTargetObjectStart(heap, rIdx, st, addr)) {
            return;
        }
    }

    uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
    if (h == 0U) {
        if (strictExact) {
            verifyFail(pName, "reachable object has zeroed header", addr, rIdx);
        }
        return;
    }
    bool otherDomainEvacActive =
        (gctx->phase == HELIX_VERIFY_FINISH_YOUNG &&
         atomic_load_explicit(&heap->oldGroupEvacActive,
                              memory_order_relaxed)) ||
        (gctx->phase == HELIX_VERIFY_FINISH_GROUP &&
         atomic_load_explicit(&heap->youngGcActive, memory_order_relaxed));
    if (HelixObject_IsForwardedWord(h)) {
        if (strictExact && (!otherDomainEvacActive || inVerifiedCSet)) {
            verifyFail(pName, "reachable object is unupdated 0b11 shell", addr,
                       h);
        }
        if (otherDomainEvacActive && !inVerifiedCSet) {
            Object *fwd = HelixObject_ResolveForwarded(obj);
            if (fwd != obj) {
                verifyEnqueueReachable(gctx, fwd, strictExact);
            }
        }
        return;
    }

    uint64_t bit = 1ULL << (g & 63U);
    if ((gctx->visitedWords[g >> 6] & bit) != 0ULL) {
        return;
    }
    gctx->visitedWords[g >> 6] |= bit;

    if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
        Rtti *rtti = HelixObject_RttiFromHeader(h);
        if (!HelixObject_IsPointerFree(rtti)) {
            verifyFail(pName, "pointer-bearing object inside LEAF region", rIdx,
                       addr);
        }
        return;
    }
    verifyGraphStackPush(gctx, obj);
}

static void verifyConservativeRootCb(HelixHeap *heap, Object *obj,
                                     void *rawCtx) {
    (void)heap;
    verifyEnqueueReachable((VerifyGraphCtx *)rawCtx, obj, false);
}

static void verifySlotVisitor(HelixHeap *heap, void *slot, bool isWideSlot,
                              Object *owner, void *rawCtx) {
    VerifyGraphCtx *gctx = (VerifyGraphCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWideSlot, memory_order_relaxed);
    if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
        return;
    }
    const char *pName = verifyPhaseName(gctx->phase);
    uint32_t dstR = HelixHeap_RegionIndex(heap, val);
    if (dstR >= gctx->committed) {
        verifyFail(pName, "target outside committedRegions", (uintptr_t)owner,
                   val);
    }
    HelixRegion *dr = &heap->regions[dstR];
    HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
        &dr->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(dstSt) || dstSt == HELIX_REGION_RESERVED ||
        dstSt == HELIX_REGION_HUMONGOUS_CONT) {
        verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                            dstSt, 0U);
        verifyFail(pName, "dangling ref into FREE/RECLAIMING region",
                   (uintptr_t)owner, val);
    }
    bool targetInVerifiedCSet = (gctx->csetTag != HELIX_CSET_NONE &&
                                 heap->csetTable[dstR] == gctx->csetTag);
    if (targetInVerifiedCSet &&
        !HelixRegion_IsPinnedForDomain(dr, gctx->pinDomainMask)) {
        verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                            dstSt, 0U);
        verifyFail(pName, "dangling ref into unpinned dying CSet region",
                   (uintptr_t)owner, val);
    }
    uintptr_t dstTop = atomic_load_explicit(&dr->top, memory_order_relaxed);
    if (val >= dstTop ||
        !verifyIsValidTargetObjectStart(heap, dstR, dstSt, val)) {
        uintptr_t th =
            (val < dstTop) ? HelixObject_LoadHeaderRelaxed((Object *)val) : 0U;
        verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                            dstSt, th);
        verifyFail(pName, "dangling ref to unallocated/interior address",
                   (uintptr_t)owner, val);
    }
    uintptr_t th = HelixObject_LoadHeaderRelaxed((Object *)val);
    if (th == 0U) {
        verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                            dstSt, th);
        verifyFail(pName, "target object has zeroed header", (uintptr_t)owner,
                   val);
    }
    bool otherDomainEvacActive =
        (gctx->phase == HELIX_VERIFY_FINISH_YOUNG &&
         atomic_load_explicit(&heap->oldGroupEvacActive,
                              memory_order_relaxed)) ||
        (gctx->phase == HELIX_VERIFY_FINISH_GROUP &&
         atomic_load_explicit(&heap->youngGcActive, memory_order_relaxed));
    if (HelixObject_IsForwardedWord(th) &&
        (!otherDomainEvacActive || targetInVerifiedCSet)) {
        verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                            dstSt, th);
        verifyFail(pName, "unupdated ref still points to forwarded 0b11 shell",
                   (uintptr_t)owner, val);
    }
    if (gctx->checkOldToYoungCards &&
        (gctx->srcState == HELIX_REGION_OLD || gctx->srcYoungPinTenuring) &&
        !gctx->srcIsLeaf &&
        (isYoungRegionState(dstSt) ||
         HelixRegion_HasFlag(dr, HELIX_REGION_FLAG_YOUNG_EAGER))) {
        size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
        bool dirty = (heap->cardTable[srcCard] != HELIX_CARD_CLEAN);
        if (!dirty &&
            atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_acquire) &&
            !atomic_load_explicit(&heap->oldGroupSnapYoungConsumed,
                                  memory_order_acquire) &&
            HelixHeap_HasOldMetadata(heap) &&
            heap->oldGroupCardSnapshot != NULL) {
            dirty = (heap->oldGroupCardSnapshot[srcCard] != HELIX_CARD_CLEAN);
        }
        if (!dirty &&
            atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_acquire) &&
            HelixHeap_HasOldMetadata(heap) &&
            heap->oldGroupDrainCards != NULL) {
            dirty = (heap->oldGroupDrainCards[srcCard] != HELIX_CARD_CLEAN);
        }
        if (!dirty) {
            if (!gctx->abortOnFail) {
                gctx->failed = true;
                gctx->failReason =
                    "missing Old->Young dirty card at Finish-Young";
                return;
            }
            verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                                dstSt, th);
            verifyFail(pName, "missing Old->Young dirty card at Finish-Young",
                       (uintptr_t)slot, val);
        }
    }
    verifyEnqueueReachable(gctx, (Object *)val, true);
}

static bool verifyReportFail(bool abortOnFail, const char **outReason,
                             const char *pName, const char *msg, uintptr_t a,
                             uintptr_t b) {
    if (outReason != NULL) {
        *outReason = msg;
    }
    if (abortOnFail) {
        verifyFail(pName, msg, a, b);
    }
    return false;
}

static bool
verifyActivePoolLocked(const HelixHeap *heap, const HelixActiveRegionPool *pool,
                       uint32_t committed, HelixRegionState expectState,
                       uint32_t requireFlags, uint32_t forbidFlags,
                       const char **outErr, uintptr_t *outA, uintptr_t *outB) {
    for (uint32_t s = 0U; s < HELIX_ACTIVE_REGION_STRIPES; s++) {
        uint32_t rId =
            atomic_load_explicit(&pool->slots[s], memory_order_relaxed);
        if (rId == UINT32_MAX) {
            continue;
        }
        if (rId >= committed) {
            *outErr = "active pool slot regionId >= committedRegions";
            *outA = rId;
            *outB = committed;
            return false;
        }
        const HelixRegion *r = &heap->regions[rId];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != expectState) {
            *outErr = "active pool slot points to unexpected/inactive state";
            *outA = rId;
            *outB = (uintptr_t)st;
            return false;
        }
        uint32_t flags =
            atomic_load_explicit(&r->regionFlags, memory_order_relaxed);
        if ((flags & requireFlags) != requireFlags ||
            (flags & forbidFlags) != 0U) {
            *outErr = "active pool slot region flags mismatch";
            *outA = rId;
            *outB = flags;
            return false;
        }
    }
    return true;
}

static bool verifyMediumPoolLocked(const HelixHeap *heap,
                                   const HelixMediumSuperPool *pool,
                                   uint32_t committed, bool expectLeaf,
                                   const char **outErr, uintptr_t *outA,
                                   uintptr_t *outB) {
    for (uint32_t s = 0U; s < HELIX_MEDIUM_POOL_SLOTS; s++) {
        uint32_t headId =
            atomic_load_explicit(&pool->slots[s].headId, memory_order_relaxed);
        if (headId == UINT32_MAX) {
            continue;
        }
        if (headId >= committed ||
            headId + HELIX_MEDIUM_SUPER_SPAN > committed) {
            *outErr = "activeMediumPool slot headId out of committed range";
            *outA = headId;
            *outB = committed;
            return false;
        }
        const HelixRegion *r = &heap->regions[headId];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_OLD ||
            !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD) ||
            HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF) != expectLeaf) {
            *outErr = "activeMediumPool slot points to invalid super-head";
            *outA = headId;
            *outB = (uintptr_t)st;
            return false;
        }
    }
    return true;
}

HELIX_COLD bool HelixVerify_CheckSTWEx(HelixHeap *heap, HelixVerifyPhase phase,
                                       uint8_t csetTag, uint8_t pinDomainMask,
                                       bool abortOnFail,
                                       const char **outReason) {
    if (outReason != NULL) {
        *outReason = NULL;
    }
    const char *pName = verifyPhaseName(phase);

    // 1. Full Region state-count conservation, FREE/RECLAIMING orphan &
    //    metadata residue scan, summary bitmap parity, decayWheel consistency,
    //    active pool / recycledGap integrity, and post-Full-STW reclamation
    //    assertions — all evaluated atomically under `regionLock` against the
    //    reloaded `committed` snapshot.
    const char *regErr = NULL;
    uintptr_t regErrA = 0U;
    uintptr_t regErrB = 0U;
    uint32_t committed = 0U;
    mutex_lock(&heap->regionLock);
    committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_acquire);
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t freeBits = 0U;
    uint32_t hotBits = 0U;
    uint32_t muzzyBits = 0U;
    uint32_t cleanBits = 0U;
    uint32_t hotMagIds[HELIX_HOT_FREE_MAG_CAP];
    uint32_t hotMagOccupied = 0U;

    // 1a. Free-bitmap disjointness, committed-range bounds, and tail zeroing.
    for (uint32_t w = 0U; w < heap->freeBitmapWords && regErr == NULL; w++) {
        uint64_t h = heap->freeHotBitmap[w];
        uint64_t m = heap->freeMuzzyBitmap[w];
        uint64_t c = heap->freeColdBitmap[w];
        if ((h & (c | m)) != 0ULL) {
            regErr = "region present in both freeHot and freeCold";
            regErrA = w;
            regErrB = (uintptr_t)(h & (c | m));
            break;
        }
        if ((m & ~c) != 0ULL) {
            regErr = "freeMuzzyBitmap bit missing from freeColdBitmap";
            regErrA = w;
            regErrB = (uintptr_t)(m & ~c);
            break;
        }
        uint64_t u = h | c;
        if (w >= wordLimit) {
            if (u != 0ULL) {
                regErr = "stray free bitmap bit beyond committedRegions words";
                regErrA = w;
                regErrB = (uintptr_t)u;
                break;
            }
            continue;
        }
        hotBits += (uint32_t)HelixSwar_Popcount64(h);
        muzzyBits += (uint32_t)HelixSwar_Popcount64(m);
        cleanBits += (uint32_t)HelixSwar_Popcount64(c & ~m);
        while (u != 0ULL) {
            uint32_t rId = (w << 6) + (uint32_t)HelixSwar_Ctz64(u);
            u &= u - 1ULL;
            if (rId >= committed) {
                regErr = "free bitmap bit >= committedRegions";
                regErrA = rId;
                regErrB = committed;
                break;
            }
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[rId].state, memory_order_relaxed);
            if (st != HELIX_REGION_FREE) {
                regErr = "free bitmap bit has non-FREE state";
                regErrA = rId;
                regErrB = (uintptr_t)st;
                break;
            }
            freeBits++;
        }
    }

    // 1a2. Lock-free hot free-region magazine (`hotFreeMag`) STW integrity:
    //      zero in-flight poppers/drainers, every slot strictly `< committed`,
    //      `HELIX_REGION_FREE`, `DIRTY`, disjoint from `freeHot/freeCold`,
    //      duplicate-free, matching `hotFreeMag.count`, and empty at Full STW.
    if (regErr == NULL) {
        uint32_t magPoppers = atomic_load_explicit(
            &heap->hotFreeMag.activePoppers, memory_order_acquire);
        uint32_t magDraining = atomic_load_explicit(&heap->hotFreeMag.draining,
                                                    memory_order_acquire);
        uint32_t magReported =
            atomic_load_explicit(&heap->hotFreeMag.count, memory_order_acquire);
        if (magPoppers != 0U || magDraining != 0U) {
            regErr = "hotFreeMag activePoppers or draining != 0 at STW";
            regErrA = magPoppers;
            regErrB = magDraining;
        }
        for (uint32_t s = 0U; s < HELIX_HOT_FREE_MAG_CAP && regErr == NULL;
             s++) {
            uint32_t id = atomic_load_explicit(&heap->hotFreeMag.slots[s],
                                               memory_order_acquire);
            if (id == UINT32_MAX) {
                continue;
            }
            if (id >= committed) {
                regErr = "hotFreeMag slot id >= committedRegions";
                regErrA = id;
                regErrB = committed;
                break;
            }
            uint32_t w = id >> 6;
            uint64_t bit = 1ULL << (id & 63U);
            if (((heap->freeHotBitmap[w] | heap->freeColdBitmap[w]) & bit) !=
                0ULL) {
                regErr = "hotFreeMag slot also set in freeHot/freeCold bitmap";
                regErrA = id;
                regErrB = s;
                break;
            }
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[id].state, memory_order_relaxed);
            if (st != HELIX_REGION_FREE ||
                heap->regions[id].decayState != HELIX_REGION_DECAY_DIRTY) {
                regErr = "hotFreeMag slot is not FREE+DIRTY";
                regErrA = id;
                regErrB = (uintptr_t)st;
                break;
            }
            for (uint32_t p = 0U; p < hotMagOccupied; p++) {
                if (hotMagIds[p] == id) {
                    regErr = "duplicate region id in hotFreeMag";
                    regErrA = id;
                    regErrB = s;
                    break;
                }
            }
            if (regErr == NULL) {
                hotMagIds[hotMagOccupied++] = id;
            }
        }
        if (regErr == NULL && hotMagOccupied != magReported) {
            regErr = "hotFreeMag.count != occupied slot count";
            regErrA = magReported;
            regErrB = hotMagOccupied;
        } else if (regErr == NULL && heap->numaNodeCount <= 1U) {
            uint32_t magHead = atomic_load_explicit(&heap->hotFreeMag.head,
                                                    memory_order_acquire);
            uint32_t magTail = atomic_load_explicit(&heap->hotFreeMag.tail,
                                                    memory_order_acquire);
            uint32_t ringSpan = magTail - magHead;
            if (ringSpan != magReported) {
                regErr = "hotFreeMag single-NUMA (tail - head) != count";
                regErrA = ringSpan;
                regErrB = magReported;
            } else {
                for (uint32_t k = 0U; k < ringSpan; k++) {
                    uint32_t s = (magHead + k) & HELIX_HOT_FREE_MAG_MASK;
                    if (atomic_load_explicit(&heap->hotFreeMag.slots[s],
                                             memory_order_acquire) ==
                        UINT32_MAX) {
                        regErr = "hotFreeMag single-NUMA active ring slot is "
                                 "empty";
                        regErrA = s;
                        regErrB = magHead;
                        break;
                    }
                }
            }
        }
        if (regErr == NULL && phase == HELIX_VERIFY_FULL_STW &&
            hotMagOccupied != 0U) {
            regErr = "Full STW left non-empty hotFreeMag";
            regErrA = hotMagOccupied;
            regErrB = 0U;
        }
    }

    // 1b. Tail hygiene on scannableRegionBitmap & youngRegionBitmap above
    //     `committedRegions` (no stale bits left behind after tail shrink).
    if (regErr == NULL) {
        uint32_t remBits = committed & 63U;
        uint64_t tailMask = (remBits == 0U) ? 0ULL : (~0ULL << remBits);
        for (uint32_t w = (remBits == 0U) ? wordLimit : (wordLimit - 1U);
             w < heap->freeBitmapWords; w++) {
            uint64_t checkMask = (w < wordLimit) ? tailMask : ~0ULL;
            uint64_t sb = atomic_load_explicit(&heap->scannableRegionBitmap[w],
                                               memory_order_relaxed) &
                          checkMask;
            uint64_t yb = atomic_load_explicit(&heap->youngRegionBitmap[w],
                                               memory_order_relaxed) &
                          checkMask;
            uint64_t ob = (heap->oldRegionBitmap != NULL)
                              ? (atomic_load_explicit(&heap->oldRegionBitmap[w],
                                                      memory_order_relaxed) &
                                 checkMask)
                              : 0ULL;
            uint64_t rb =
                (heap->rawPtrRegionBitmap != NULL)
                    ? (atomic_load_explicit(&heap->rawPtrRegionBitmap[w],
                                            memory_order_relaxed) &
                       checkMask)
                    : 0ULL;
            uint64_t eb =
                (heap->youngEagerLeafBitmap != NULL)
                    ? (atomic_load_explicit(&heap->youngEagerLeafBitmap[w],
                                            memory_order_relaxed) &
                       checkMask)
                    : 0ULL;
            if (sb != 0ULL || yb != 0ULL || ob != 0ULL || rb != 0ULL ||
                eb != 0ULL) {
                regErr = "stale summary bitmap bit >= committedRegions";
                regErrA = w;
                regErrB = (uintptr_t)(sb | yb | ob | rb | eb);
                break;
            }
        }
    }

    // 1c. Exhaustive O(committed) Region state partition, FREE/RECLAIMING
    //     orphan & metadata residue scan, summary bitmap parity, humongous
    //     span contiguity, and Full-STW post-reclamation invariants.
    uint32_t cntFree = 0U;
    uint32_t cntYoung = 0U;
    uint32_t cntOld = 0U;
    uint32_t cntHum = 0U;
    uint32_t cntReserved = 0U;
    uint32_t cntReclaiming = 0U;
    uint32_t cntYoungEager = 0U;
    uint32_t wheelScheduledSeen = 0U;
    uint32_t activeHumStart = 0U;
    uint32_t activeHumEnd = 0U;
    bool activeHumLeaf = false;
    bool activeHumYoungEager = false;
    const uint32_t freeForbiddenFlags =
        HELIX_REGION_FLAG_LEAF | HELIX_REGION_FLAG_LEAF_HIT |
        HELIX_REGION_FLAG_HAS_FORWARDED | HELIX_REGION_FLAG_SUPER_HEAD |
        HELIX_REGION_FLAG_SUPER_CONT | HELIX_REGION_FLAG_RAW_PTR |
        HELIX_REGION_FLAG_YOUNG_FULL_SCAN | HELIX_REGION_FLAG_NUMA_INTERLEAVED |
        HELIX_REGION_FLAG_YOUNG_EAGER | HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN |
        HELIX_REGION_FLAG_YOUNG_PIN_TENURING |
        HELIX_REGION_FLAG_UNCOMPACTED_SURV |
        HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY;

    for (uint32_t rId = 0U; rId < committed && regErr == NULL; rId++) {
        HelixRegion *r = &heap->regions[rId];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rId);
        uintptr_t regEnd = base + heap->regionSize;
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        uint32_t w = rId >> 6;
        uint64_t bit = 1ULL << (rId & 63U);
        bool inHot = (heap->freeHotBitmap[w] & bit) != 0ULL;
        bool inMuzzy = (heap->freeMuzzyBitmap[w] & bit) != 0ULL;
        bool inCold = (heap->freeColdBitmap[w] & bit) != 0ULL;
        bool inHotMag = false;
        for (uint32_t m = 0U; m < hotMagOccupied; m++) {
            if (hotMagIds[m] == rId) {
                inHotMag = true;
                break;
            }
        }
        bool inFreeBm = inHot || inCold || inHotMag;
        bool inScanBm = (atomic_load_explicit(&heap->scannableRegionBitmap[w],
                                              memory_order_relaxed) &
                         bit) != 0ULL;
        bool inYoungBm = (atomic_load_explicit(&heap->youngRegionBitmap[w],
                                               memory_order_relaxed) &
                          bit) != 0ULL;
        bool inOldBm = (heap->oldRegionBitmap != NULL) &&
                       ((atomic_load_explicit(&heap->oldRegionBitmap[w],
                                              memory_order_relaxed) &
                         bit) != 0ULL);
        bool inRawPtrBm = (heap->rawPtrRegionBitmap != NULL) &&
                          ((atomic_load_explicit(&heap->rawPtrRegionBitmap[w],
                                                 memory_order_relaxed) &
                            bit) != 0ULL);
        bool inYoungEagerBm =
            (heap->youngEagerLeafBitmap != NULL) &&
            ((atomic_load_explicit(&heap->youngEagerLeafBitmap[w],
                                   memory_order_relaxed) &
              bit) != 0ULL);
        if (heap->oldRegionBitmap != NULL &&
            inOldBm != (st == HELIX_REGION_OLD)) {
            regErr = "oldRegionBitmap parity mismatch with HELIX_REGION_OLD";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }
        uint32_t flags =
            atomic_load_explicit(&r->regionFlags, memory_order_relaxed);
        bool expectRawPtrBm = !HelixRegion_IsInactiveState(st) &&
                              ((flags & HELIX_REGION_FLAG_RAW_PTR) != 0U);
        if (heap->rawPtrRegionBitmap != NULL && inRawPtrBm != expectRawPtrBm) {
            regErr = "rawPtrRegionBitmap parity mismatch with state/RAW_PTR";
            regErrA = rId;
            regErrB = flags;
            break;
        }
        bool expectYoungEagerBm =
            !HelixRegion_IsInactiveState(st) &&
            ((flags & HELIX_REGION_FLAG_YOUNG_EAGER) != 0U);
        if (heap->youngEagerLeafBitmap != NULL &&
            inYoungEagerBm != expectYoungEagerBm) {
            regErr =
                "youngEagerLeafBitmap parity mismatch with state/YOUNG_EAGER";
            regErrA = rId;
            regErrB = flags;
            break;
        }
        if (expectYoungEagerBm) {
            cntYoungEager++;
            bool validEagerKind =
                ((flags & HELIX_REGION_FLAG_LEAF) != 0U) &&
                ((st == HELIX_REGION_OLD &&
                  (flags & (HELIX_REGION_FLAG_SUPER_HEAD |
                            HELIX_REGION_FLAG_SUPER_CONT)) != 0U) ||
                 st == HELIX_REGION_HUMONGOUS_START ||
                 st == HELIX_REGION_HUMONGOUS_CONT);
            if (!validEagerKind) {
                regErr = "YOUNG_EAGER flag set on non-leaf/non-large region";
                regErrA = rId;
                regErrB = flags;
                break;
            }
            if (phase == HELIX_VERIFY_FULL_STW ||
                atomic_load_explicit(&heap->oldGcActive,
                                     memory_order_acquire)) {
                regErr = "YOUNG_EAGER flag active during Old GC or Full STW";
                regErrA = rId;
                regErrB = flags;
                break;
            }
        }
        uint8_t cset = heap->csetTable[rId];

        if (rId < activeHumEnd && st != HELIX_REGION_HUMONGOUS_CONT) {
            regErr = "truncated HUMONGOUS span (non-CONT inside span)";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }
        if ((flags & HELIX_REGION_FLAG_YOUNG_FULL_SCAN) != 0U) {
            regErr = "leaked HELIX_REGION_FLAG_YOUNG_FULL_SCAN outside Young "
                     "card scan";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }
        if ((flags & HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN) != 0U) {
            regErr = "leaked HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN outside "
                     "Init-Young STW";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }
        if ((flags & HELIX_REGION_FLAG_YOUNG_PIN_TENURING) != 0U &&
            !(phase == HELIX_VERIFY_FINISH_YOUNG &&
              (cset == HELIX_CSET_NONE || HelixHeap_IsYoungPinnedCSet(cset)) &&
              (flags & HELIX_REGION_FLAG_LEAF) == 0U &&
              isYoungRegionState(st))) {
            regErr = "leaked HELIX_REGION_FLAG_YOUNG_PIN_TENURING outside "
                     "Finish-Young traced non-leaf region";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }
        if ((flags & HELIX_REGION_FLAG_UNCOMPACTED_SURV) != 0U &&
            st != HELIX_REGION_YOUNG_SURVIVOR) {
            regErr = "leaked HELIX_REGION_FLAG_UNCOMPACTED_SURV outside "
                     "HELIX_REGION_YOUNG_SURVIVOR";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }
        if (phase == HELIX_VERIFY_FINISH_YOUNG &&
            HelixHeap_IsYoungPinnedCSet(cset) &&
            (flags & HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY) == 0U) {
            regErr = "active YOUNG_PINNED region missing "
                     "HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY";
            regErrA = rId;
            regErrB = (uintptr_t)cset;
            break;
        }
        if (heap->youngPinLiveBitmap.words != NULL &&
            st != HELIX_REGION_RECLAIMING &&
            (flags & HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY) == 0U &&
            !HelixHeap_IsYoungPinnedCSet(cset)) {
            size_t gStart = HelixHeap_GranuleIndex(heap, base);
            size_t gCount = heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
            size_t wStart = gStart >> 6;
            size_t wEnd = (gStart + gCount) >> 6;
            for (size_t yw = wStart; yw < wEnd; yw++) {
                uint64_t dirtyW = atomic_load_explicit(
                    &heap->youngPinLiveBitmap.words[yw], memory_order_relaxed);
                if (UNLIKELY(dirtyW != 0ULL)) {
                    regErr = "non-zero youngPinLiveBitmap word with "
                             "HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY clear";
                    regErrA = rId;
                    regErrB = (uintptr_t)yw;
                    break;
                }
            }
            if (regErr != NULL) {
                break;
            }
        }

        switch (st) {
        case HELIX_REGION_FREE:
            cntFree++;
            if (!inFreeBm) {
                regErr = "orphaned FREE region missing from free bitmaps";
                regErrA = rId;
                regErrB = (uintptr_t)r->decayState;
            } else if (inScanBm || inYoungBm) {
                regErr = "FREE region still set in scannable/young bitmap";
                regErrA = rId;
                regErrB =
                    (uintptr_t)((inScanBm ? 1U : 0U) | (inYoungBm ? 2U : 0U));
            } else if (top != base || tams != base ||
                       atomic_load_explicit(&r->liveBytes,
                                            memory_order_relaxed) != 0U ||
                       atomic_load_explicit(&r->permanentPinCount,
                                            memory_order_relaxed) != 0U ||
                       atomic_load_explicit(&r->transientPinCount,
                                            memory_order_relaxed) != 0U ||
                       atomic_load_explicit(&r->cyclePinned,
                                            memory_order_relaxed) != 0U ||
                       atomic_load_explicit(&r->groupId,
                                            memory_order_relaxed) != -1 ||
                       cset != HELIX_CSET_NONE ||
                       (flags & freeForbiddenFlags) != 0U) {
                regErr = "FREE region has uncleared metadata/pin/CSet residue";
                regErrA = rId;
                regErrB = (uintptr_t)flags;
            } else if (inMuzzy !=
                       (inCold && r->decayState == HELIX_REGION_DECAY_MUZZY)) {
                regErr = "FREE region freeMuzzyBitmap/decayState mismatch";
                regErrA = rId;
                regErrB = (uintptr_t)r->decayState;
            }
            break;
        case HELIX_REGION_RECLAIMING:
            cntReclaiming++;
            if (inFreeBm || inScanBm || inYoungBm || cset != HELIX_CSET_NONE) {
                regErr = "RECLAIMING region still marked in bitmap or CSet";
                regErrA = rId;
                regErrB = (uintptr_t)cset;
            }
            break;
        case HELIX_REGION_RESERVED:
            cntReserved++;
            if (inFreeBm || inScanBm || inYoungBm || cset != HELIX_CSET_NONE) {
                regErr = "RESERVED region marked in bitmap or CSet";
                regErrA = rId;
                regErrB = (uintptr_t)cset;
            }
            break;
        case HELIX_REGION_YOUNG:
        case HELIX_REGION_YOUNG_SURVIVOR:
            cntYoung++;
            if (inFreeBm || !inYoungBm ||
                inScanBm != ((flags & HELIX_REGION_FLAG_LEAF) == 0U)) {
                regErr = "YOUNG region summary/free bitmap parity mismatch";
                regErrA = rId;
                regErrB = (uintptr_t)st;
            } else if (top < base || top > regEnd) {
                regErr = "YOUNG region top out of bounds";
                regErrA = rId;
                regErrB = top;
            }
            break;
        case HELIX_REGION_OLD:
            cntOld++;
            if (inFreeBm || inYoungBm ||
                inScanBm != ((flags & HELIX_REGION_FLAG_LEAF) == 0U)) {
                regErr = "OLD region summary/free bitmap parity mismatch";
                regErrA = rId;
                regErrB = flags;
            } else if (top < base || top > regEnd) {
                regErr = "OLD region top out of bounds";
                regErrA = rId;
                regErrB = top;
            }
            break;
        case HELIX_REGION_HUMONGOUS_START:
            cntHum++;
            if (inFreeBm || inYoungBm ||
                inScanBm != ((flags & HELIX_REGION_FLAG_LEAF) == 0U)) {
                regErr = "HUMONGOUS_START bitmap parity mismatch";
                regErrA = rId;
                regErrB = flags;
            } else if (r->humongousSpan < 1U ||
                       r->humongousSpan > committed - rId) {
                regErr = "HUMONGOUS_START invalid humongousSpan";
                regErrA = rId;
                regErrB = r->humongousSpan;
            } else {
                activeHumStart = rId;
                activeHumEnd = rId + r->humongousSpan;
                activeHumLeaf = (flags & HELIX_REGION_FLAG_LEAF) != 0U;
                activeHumYoungEager =
                    (flags & HELIX_REGION_FLAG_YOUNG_EAGER) != 0U;
            }
            break;
        case HELIX_REGION_HUMONGOUS_CONT:
            cntHum++;
            if (rId >= activeHumEnd) {
                regErr = "orphaned HUMONGOUS_CONT without HUMONGOUS_START";
                regErrA = rId;
                regErrB = activeHumEnd;
            } else if (r->humongousSpan != (rId - activeHumStart)) {
                regErr = "HUMONGOUS_CONT humongousSpan offset mismatch";
                regErrA = rId;
                regErrB = r->humongousSpan;
            } else if (((flags & HELIX_REGION_FLAG_LEAF) != 0U) !=
                       activeHumLeaf) {
                regErr = "HUMONGOUS_CONT LEAF flag differs from START";
                regErrA = rId;
                regErrB = flags;
            } else if (((flags & HELIX_REGION_FLAG_YOUNG_EAGER) != 0U) !=
                       activeHumYoungEager) {
                regErr = "HUMONGOUS_CONT YOUNG_EAGER flag differs from START";
                regErrA = rId;
                regErrB = flags;
            } else if (inFreeBm || inYoungBm ||
                       inScanBm != ((flags & HELIX_REGION_FLAG_LEAF) == 0U)) {
                regErr = "HUMONGOUS_CONT bitmap parity mismatch";
                regErrA = rId;
                regErrB = flags;
            }
            break;
        default:
            regErr = "invalid HelixRegionState enum value";
            regErrA = rId;
            regErrB = (uintptr_t)st;
            break;
        }

        if (regErr == NULL && heap->decayWheel.nodes != NULL &&
            HelixDecayWheel_IsScheduled(&heap->decayWheel, rId)) {
            if (st != HELIX_REGION_FREE || !inHot) {
                regErr = "decayWheel scheduled non-FREE or non-hot region";
                regErrA = rId;
                regErrB = (uintptr_t)st;
                break;
            }
            wheelScheduledSeen++;
        }

        if (regErr == NULL && phase == HELIX_VERIFY_FULL_STW) {
            if (cset != HELIX_CSET_NONE) {
                regErr = "Full STW left non-NONE csetTable entry";
                regErrA = rId;
                regErrB = cset;
            } else if (!HelixRegion_IsInactiveState(st)) {
                if (atomic_load_explicit(&r->cyclePinned,
                                         memory_order_relaxed) != 0U) {
                    regErr = "Full STW left cyclePinned != 0 on active region";
                    regErrA = rId;
                    regErrB = atomic_load_explicit(&r->cyclePinned,
                                                   memory_order_relaxed);
                } else if ((flags & HELIX_REGION_FLAG_HAS_FORWARDED) != 0U) {
                    regErr = "Full STW left HAS_FORWARDED flag on region";
                    regErrA = rId;
                    regErrB = flags;
                } else if ((flags & HELIX_REGION_FLAG_LEAF_HIT) != 0U) {
                    regErr = "Full STW left LEAF_HIT flag on region";
                    regErrA = rId;
                    regErrB = flags;
                } else if (st == HELIX_REGION_HUMONGOUS_START && top > base &&
                           !HelixBitmap_Test(
                               &heap->liveBitmap,
                               HelixHeap_GranuleIndex(heap, base))) {
                    regErr = "Full STW failed to reclaim dead HUMONGOUS region";
                    regErrA = rId;
                    regErrB = top;
                }
            }
        }
    }

    // 1d. Conservation of state counts vs committedRegions & atomic counters,
    //     quarantine/RECLAIMING orphan check, decayWheel scheduledCount match,
    //     active pool slot integrity, and recycledGaps integrity.
    if (regErr == NULL) {
        uint32_t totalStates =
            cntFree + cntYoung + cntOld + cntHum + cntReserved + cntReclaiming;
        uint32_t freeCnt =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        uint32_t youngCnt =
            atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
        uint32_t oldCnt =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed);
        uint32_t humCnt = atomic_load_explicit(&heap->humongousRegionCount,
                                               memory_order_relaxed);
        uint32_t youngEagerCnt = atomic_load_explicit(
            &heap->youngEagerLeafRegionCount, memory_order_relaxed);
        uint32_t emId = atomic_load_explicit(&heap->emergencyRegionId,
                                             memory_order_acquire);
        uint32_t emPresent = (emId != UINT32_MAX) ? 1U : 0U;
        uint32_t resInFlight = atomic_load_explicit(
            &heap->reservedRefillInFlight, memory_order_acquire);
        uint32_t stealsInFlight = atomic_load_explicit(
            &heap->reclaimStealsInFlight, memory_order_acquire);
        uint32_t expectedReclaiming = heap->quarantineCount +
                                      heap->reclaimingDeferredCount +
                                      heap->reclaimingTransientCount;

        if (totalStates != committed) {
            regErr = "region state partition sum != committedRegions";
            regErrA = totalStates;
            regErrB = committed;
        } else if ((freeBits + hotMagOccupied) != freeCnt ||
                   cntFree != freeCnt) {
            regErr = "freeRegionCount != "
                     "(popcount(freeHot|freeCold)+hotMag)/cntFree";
            regErrA = freeCnt;
            regErrB =
                (cntFree != freeCnt) ? cntFree : (freeBits + hotMagOccupied);
        } else if (cntYoung != youngCnt) {
            regErr = "youngRegionCount != scanned YOUNG+SURVIVOR count";
            regErrA = youngCnt;
            regErrB = cntYoung;
        } else if (cntOld != oldCnt) {
            regErr = "oldRegionCount != scanned OLD count";
            regErrA = oldCnt;
            regErrB = cntOld;
        } else if (cntHum != humCnt) {
            regErr = "humongousRegionCount != scanned HUMONGOUS count";
            regErrA = humCnt;
            regErrB = cntHum;
        } else if (cntYoungEager != youngEagerCnt) {
            regErr = "youngEagerLeafRegionCount != scanned YOUNG_EAGER count";
            regErrA = youngEagerCnt;
            regErrB = cntYoungEager;
        } else if (emPresent != 0U &&
                   (emId >= committed ||
                    (HelixRegionState)atomic_load_explicit(
                        &heap->regions[emId].state, memory_order_relaxed) !=
                        HELIX_REGION_RESERVED)) {
            regErr = "emergencyRegionId out of range or not RESERVED";
            regErrA = emId;
            regErrB = committed;
        } else if (cntReserved < emPresent ||
                   cntReserved > emPresent + resInFlight ||
                   (phase == HELIX_VERIFY_FULL_STW &&
                    (resInFlight != 0U || cntReserved != emPresent))) {
            regErr = "orphaned RESERVED region count mismatch";
            regErrA = cntReserved;
            regErrB = emPresent;
        } else if (cntReclaiming != expectedReclaiming) {
            regErr = "orphaned RECLAIMING region count mismatch";
            regErrA = cntReclaiming;
            regErrB = expectedReclaiming;
        } else if (heap->decayWheel.nodes != NULL &&
                   (wheelScheduledSeen != heap->decayWheel.scheduledCount ||
                    wheelScheduledSeen > hotBits)) {
            regErr = "decayWheel scheduledCount mismatch";
            regErrA = wheelScheduledSeen;
            regErrB = heap->decayWheel.scheduledCount;
        } else if (stealsInFlight != 0U) {
            regErr = "reclaimStealsInFlight != 0 at STW safepoint";
            regErrA = stealsInFlight;
            regErrB = 0U;
        } else if ((uint64_t)heap->reclaimYoungQueuedCount +
                       (uint64_t)heap->reclaimOldQueuedCount >
                   (uint64_t)heap->reclaimingDeferredCount) {
            regErr = "reclaimQueuedTotal > reclaimingDeferredCount";
            regErrA = (uint64_t)heap->reclaimYoungQueuedCount +
                      (uint64_t)heap->reclaimOldQueuedCount;
            regErrB = heap->reclaimingDeferredCount;
        } else if (phase == HELIX_VERIFY_FULL_STW &&
                   (heap->reclaimingDeferredCount != 0U ||
                    heap->reclaimYoungQueuedCount != 0U ||
                    heap->reclaimOldQueuedCount != 0U ||
                    heap->quarantineCount >
                        atomic_load_explicit(&heap->quarantineCap,
                                             memory_order_acquire))) {
            regErr = "Full STW left deferred reclaim or quarantine > cap";
            regErrA = heap->quarantineCount;
            regErrB = heap->reclaimingDeferredCount;
        } else if (atomic_load_explicit(&heap->freeMuzzyRegionCount,
                                        memory_order_acquire) != muzzyBits) {
            regErr = "freeMuzzyRegionCount disagrees with freeMuzzyBitmap";
            regErrA = atomic_load_explicit(&heap->freeMuzzyRegionCount,
                                           memory_order_acquire);
            regErrB = muzzyBits;
        } else if (atomic_load_explicit(&heap->freeCleanRegionCount,
                                        memory_order_acquire) != cleanBits) {
            regErr = "freeCleanRegionCount disagrees with freeCold&~freeMuzzy";
            regErrA = atomic_load_explicit(&heap->freeCleanRegionCount,
                                           memory_order_acquire);
            regErrB = cleanBits;
        }
    }

    // 1d2. Queued reclaim list integrity (bounds, RECLAIMING state, acyclic,
    // cross-list uniqueness, and exact per-queue count match).
    if (regErr == NULL && heap->reclaimNext != NULL) {
        size_t seenWords = ((size_t)committed + 63U) >> 6;
        uint64_t seenStack[64];
        uint64_t *seenBits = NULL;
        if (seenWords <= 64U) {
            memset(seenStack, 0, seenWords * sizeof(uint64_t));
            seenBits = seenStack;
        } else {
            seenBits = (uint64_t *)HelixFootprint_Calloc(
                HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, seenWords,
                sizeof(uint64_t));
            if (seenBits == NULL) {
                regErr = "reclaim verify bitmap OOM";
                regErrA = committed;
                regErrB = seenWords;
            }
        }
        uint32_t heads[2] = {heap->reclaimYoungHead, heap->reclaimOldHead};
        uint32_t expectedCnt[2] = {heap->reclaimYoungQueuedCount,
                                   heap->reclaimOldQueuedCount};
        for (uint32_t q = 0U; q < 2U && regErr == NULL; q++) {
            uint32_t walkedQ = 0U;
            uint32_t cur = heads[q];
            while (cur != HELIX_RECLAIM_LIST_END) {
                if (cur >= committed || walkedQ >= committed) {
                    regErr = "reclaim queue out-of-bounds or cycle";
                    regErrA = cur;
                    regErrB = walkedQ;
                    break;
                }
                uint64_t mask = 1ULL << (cur & 63U);
                if ((seenBits[cur >> 6] & mask) != 0ULL) {
                    regErr = "duplicate region across reclaim queues";
                    regErrA = cur;
                    regErrB = q;
                    break;
                }
                seenBits[cur >> 6] |= mask;
                HelixRegionState qst = (HelixRegionState)atomic_load_explicit(
                    &heap->regions[cur].state, memory_order_relaxed);
                if (qst != HELIX_REGION_RECLAIMING) {
                    regErr = "queued reclaim region not in RECLAIMING state";
                    regErrA = cur;
                    regErrB = (uintptr_t)qst;
                    break;
                }
                cur = heap->reclaimNext[cur];
                walkedQ++;
            }
            if (regErr == NULL && walkedQ != expectedCnt[q]) {
                regErr = "reclaim queue walk count != expected queue count";
                regErrA = walkedQ;
                regErrB = expectedCnt[q];
            }
        }
        if (seenBits != NULL && seenBits != seenStack) {
            HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, seenBits,
                                seenWords * sizeof(uint64_t));
        }
    } else if (regErr == NULL &&
               (heap->reclaimYoungHead != HELIX_RECLAIM_LIST_END ||
                heap->reclaimOldHead != HELIX_RECLAIM_LIST_END ||
                heap->reclaimYoungQueuedCount != 0U ||
                heap->reclaimOldQueuedCount != 0U)) {
        regErr = "reclaimNext NULL with non-empty reclaim queue";
        regErrA = heap->reclaimYoungQueuedCount;
        regErrB = heap->reclaimOldQueuedCount;
    }

    // 1e. Quarantine ring integrity (bounds, RECLAIMING state, uniqueness).
    if (regErr == NULL) {
        for (uint32_t qi = 0U; qi < heap->quarantineCount; qi++) {
            uint32_t slotIdx =
                (heap->quarantineHead + qi) % HELIX_QUARANTINE_MAX_CAP;
            uint32_t qrId = heap->quarantineRing[slotIdx];
            if (qrId >= committed) {
                regErr = "quarantined regionId >= committed";
                regErrA = qrId;
                regErrB = committed;
                break;
            }
            HelixRegionState qst = (HelixRegionState)atomic_load_explicit(
                &heap->regions[qrId].state, memory_order_relaxed);
            if (qst != HELIX_REGION_RECLAIMING) {
                regErr = "quarantined region not in RECLAIMING state";
                regErrA = qrId;
                regErrB = (uintptr_t)qst;
                break;
            }
            for (uint32_t qj = qi + 1U; qj < heap->quarantineCount; qj++) {
                uint32_t otherIdx =
                    (heap->quarantineHead + qj) % HELIX_QUARANTINE_MAX_CAP;
                if (heap->quarantineRing[otherIdx] == qrId) {
                    regErr = "duplicate regionId inside quarantineRing";
                    regErrA = qrId;
                    regErrB = qj;
                    break;
                }
            }
            if (regErr != NULL) {
                break;
            }
        }
    }

    // 1e2. 64-card Old delta bundle conservative superset soundness:
    //      For every active non-inactive region, any non-zero card in
    //      `oldDeltaCards` (or `oldGroupDeltaSnap`) MUST have its 64-card
    //      summary bit set in `oldDeltaBundle` (or `oldGroupDeltaBundleSnap`).
    if (regErr == NULL && HelixHeap_HasOldMetadata(heap)) {
        const uint32_t cprShift = heap->regionShift - HELIX_CARD_SHIFT;
        const size_t cardsPerReg = (size_t)1U << cprShift;
        for (uint32_t rId = 0U; rId < committed && regErr == NULL; rId++) {
            HelixRegionState rst = (HelixRegionState)atomic_load_explicit(
                &heap->regions[rId].state, memory_order_relaxed);
            if (HelixRegion_IsInactiveState(rst) &&
                (cntReclaiming > 0U || phase != HELIX_VERIFY_FULL_STW)) {
                continue;
            }
            size_t rStartC = (size_t)rId << cprShift;
            size_t rEndC = rStartC + cardsPerReg;
            if (heap->oldDeltaCards != NULL &&
                heap->oldDeltaBundle.words != NULL) {
                for (size_t c = rStartC; c < rEndC;) {
                    c = HelixSimd_FindNextDirtyCard(heap->oldDeltaCards, c,
                                                    rEndC);
                    if (c >= rEndC) {
                        break;
                    }
                    if (!HelixBitmap_Test(&heap->oldDeltaBundle, c >> 6)) {
                        regErr =
                            "dirty oldDeltaCards missing oldDeltaBundle bit";
                        regErrA = (uint32_t)rId;
                        regErrB = c;
                        break;
                    }
                    c = (c & ~(size_t)63U) + 64U;
                }
            }
            if (regErr == NULL && heap->oldGroupDeltaSnap != NULL &&
                heap->oldGroupDeltaBundleSnap.words != NULL) {
                for (size_t c = rStartC; c < rEndC;) {
                    c = HelixSimd_FindNextDirtyCard(heap->oldGroupDeltaSnap, c,
                                                    rEndC);
                    if (c >= rEndC) {
                        break;
                    }
                    if (!HelixBitmap_Test(&heap->oldGroupDeltaBundleSnap,
                                          c >> 6)) {
                        regErr = "dirty oldGroupDeltaSnap missing "
                                 "oldGroupDeltaBundleSnap bit";
                        regErrA = (uint32_t)rId;
                        regErrB = c;
                        break;
                    }
                    c = (c & ~(size_t)63U) + 64U;
                }
            }
        }
    }

    // 1e3. Full-STW Green Tea exit hygiene: `oldSpanRing` must be empty,
    //      `scannedBitmap` must be completely zeroed across `[0,
    //      committedGranules)`, and every committed `spanQueueState` slot must
    //      be `IDLE`.
    if (regErr == NULL && phase == HELIX_VERIFY_FULL_STW &&
        HelixHeap_HasOldMetadata(heap)) {
        size_t dirtyScannedG = 0U;
        if (heap->oldSpanRing != NULL &&
            !HelixSpanRingPool_IsEmpty(heap->oldSpanRing)) {
            regErr = "Full STW left non-empty oldSpanRing";
            regErrA = committed;
            regErrB = HelixSpanRingPool_EstimateWorkUnits(heap->oldSpanRing);
        } else if (heap->scannedBitmap.words != NULL &&
                   HelixBitmap_FindNextSet(&heap->scannedBitmap, 0U,
                                           HelixHeap_CommittedGranules(heap),
                                           &dirtyScannedG)) {
            regErr = "Full STW left non-zero bit in scannedBitmap";
            regErrA =
                (uint32_t)(dirtyScannedG >>
                           (heap->regionShift - HELIX_ALLOC_ALIGNMENT_SHIFT));
            regErrB = dirtyScannedG;
        } else if (heap->spanQueueState != NULL) {
            size_t cSpans = HelixHeap_CommittedSpans(heap);
            for (size_t s = 0U; s < cSpans; s++) {
                uint16_t stWord = atomic_load_explicit(&heap->spanQueueState[s],
                                                       memory_order_relaxed);
                if (stWord != HELIX_SPAN_STATE_IDLE) {
                    regErr = "Full STW left non-IDLE spanQueueState entry";
                    regErrA = (uint32_t)s;
                    regErrB = stWord;
                    break;
                }
            }
        }
    }

    // 1f. Active region pool slot & recycledGap hygiene (no dangling/unreturned
    //     slots pointing into FREE/RECLAIMING/RESERVED or beyond committed).
    if (regErr == NULL) {
        (void)(verifyActivePoolLocked(
                   heap, &heap->activeYoungPool, committed, HELIX_REGION_YOUNG,
                   0U, HELIX_REGION_FLAG_RAW_PTR | HELIX_REGION_FLAG_LEAF,
                   &regErr, &regErrA, &regErrB) &&
               verifyActivePoolLocked(
                   heap, &heap->activeYoungLeafPool, committed,
                   HELIX_REGION_YOUNG, HELIX_REGION_FLAG_LEAF,
                   HELIX_REGION_FLAG_RAW_PTR, &regErr, &regErrA, &regErrB) &&
               verifyActivePoolLocked(
                   heap, &heap->activeRawPtrPool, committed, HELIX_REGION_YOUNG,
                   HELIX_REGION_FLAG_RAW_PTR, HELIX_REGION_FLAG_LEAF, &regErr,
                   &regErrA, &regErrB) &&
               verifyActivePoolLocked(
                   heap, &heap->activeOldCopyPool, committed, HELIX_REGION_OLD,
                   0U, HELIX_REGION_FLAG_LEAF, &regErr, &regErrA, &regErrB) &&
               verifyActivePoolLocked(heap, &heap->activeOldLeafCopyPool,
                                      committed, HELIX_REGION_OLD,
                                      HELIX_REGION_FLAG_LEAF, 0U, &regErr,
                                      &regErrA, &regErrB) &&
               verifyActivePoolLocked(heap, &heap->activeSurvivorCopyPool,
                                      committed, HELIX_REGION_YOUNG_SURVIVOR,
                                      0U, 0U, &regErr, &regErrA, &regErrB) &&
               verifyActivePoolLocked(heap, &heap->activePinnedPool, committed,
                                      HELIX_REGION_OLD, 0U, 0U, &regErr,
                                      &regErrA, &regErrB) &&
               verifyMediumPoolLocked(heap, &heap->activeMediumPool, committed,
                                      false, &regErr, &regErrA, &regErrB) &&
               verifyMediumPoolLocked(heap, &heap->activeMediumLeafPool,
                                      committed, true, &regErr, &regErrA,
                                      &regErrB));
    }
    if (regErr == NULL) {
        for (uint32_t age = 0U; age < HELIX_MAX_PROMOTION_AGE; age++) {
            uint32_t sId = atomic_load_explicit(&heap->activeSurvivorByAge[age],
                                                memory_order_relaxed);
            if (sId == UINT32_MAX) {
                continue;
            }
            if (sId >= committed ||
                (HelixRegionState)atomic_load_explicit(
                    &heap->regions[sId].state, memory_order_relaxed) !=
                    HELIX_REGION_YOUNG_SURVIVOR) {
                regErr = "activeSurvivorByAge slot invalid or non-SURVIVOR";
                regErrA = age;
                regErrB = sId;
                break;
            }
        }
    }
    if (regErr == NULL) {
        if (heap->recycledGapCount > heap->recycledGapCapacity) {
            regErr = "recycledGapCount > recycledGapCapacity";
            regErrA = heap->recycledGapCount;
            regErrB = heap->recycledGapCapacity;
        }
        for (uint32_t gi = 0U; gi < heap->recycledGapCount && regErr == NULL;
             gi++) {
            uint32_t gR = heap->recycledGaps[gi].regionId;
            uintptr_t gCur = heap->recycledGaps[gi].cursor;
            uintptr_t gEnd = heap->recycledGaps[gi].end;
            if (gR >= committed) {
                regErr = "recycledGap regionId >= committed";
                regErrA = gR;
                regErrB = committed;
                break;
            }
            HelixRegionState gst = (HelixRegionState)atomic_load_explicit(
                &heap->regions[gR].state, memory_order_relaxed);
            uintptr_t gBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, gR);
            if (HelixRegion_IsInactiveState(gst) || gCur < gBase ||
                gCur > gEnd || gEnd > gBase + heap->regionSize) {
                regErr = "recycledGap points to inactive region or bad bounds";
                regErrA = gR;
                regErrB = gCur;
                break;
            }
        }
    }
    mutex_unlock(&heap->regionLock);
    if (regErr != NULL) {
        return verifyReportFail(abortOnFail, outReason, pName, regErr, regErrA,
                                regErrB);
    }

    // 1g. Post-Full-STW global phase & bitmap reclamation invariants.
    if (phase == HELIX_VERIFY_FULL_STW) {
        if (!atomic_load_explicit(&heap->oldLiveBitmapValid,
                                  memory_order_relaxed) ||
            !atomic_load_explicit(&heap->oldReclaimedEver,
                                  memory_order_relaxed)) {
            return verifyReportFail(
                abortOnFail, outReason, pName,
                "Full STW failed to publish "
                "oldLiveBitmapValid/oldReclaimedEver",
                (uintptr_t)atomic_load_explicit(&heap->oldLiveBitmapValid,
                                                memory_order_relaxed),
                (uintptr_t)atomic_load_explicit(&heap->oldReclaimedEver,
                                                memory_order_relaxed));
        }
        if (atomic_load_explicit(&heap->youngGcActive, memory_order_relaxed) ||
            atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed) ||
            atomic_load_explicit(&heap->oldMarkingActive,
                                 memory_order_relaxed) ||
            atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_relaxed)) {
            return verifyReportFail(
                abortOnFail, outReason, pName,
                "Full STW left concurrent GC active flag set", 0U, 0U);
        }
        if (atomic_load_explicit(&heap->specialPendingHead,
                                 memory_order_acquire) != NULL) {
            return verifyReportFail(
                abortOnFail, outReason, pName,
                "Full STW left undrained specialPendingHead chunks", 0U, 0U);
        }
    }

    // 2. Active copier stripe quiescence check at Finish-Young / Finish-Group.
    if (phase == HELIX_VERIFY_FINISH_YOUNG ||
        phase == HELIX_VERIFY_FINISH_GROUP) {
        uint32_t dom = (phase == HELIX_VERIFY_FINISH_YOUNG)
                           ? HELIX_EVAC_DOMAIN_YOUNG
                           : HELIX_EVAC_DOMAIN_OLD;
        for (uint32_t s = 0U; s < HELIX_EVAC_COPIER_STRIPES; s++) {
            int32_t cnt = atomic_load_explicit(
                &heap->evacCopierStripes[dom][s].count, memory_order_relaxed);
            if (cnt != 0) {
                return verifyReportFail(
                    abortOnFail, outReason, pName,
                    "leaked evacCopierStripes count != 0 in STW", dom,
                    (uintptr_t)cnt);
            }
        }
    }

    // 3. Full `specialObjects` ([0..specialOldPrefix) AND Young/new tail),
    //    `specialObjectHash` bounds, RAW_PTR CSet pinning, and
    //    `weakSlotRegions` consistency.
    bool youngGcActive =
        atomic_load_explicit(&heap->youngGcActive, memory_order_acquire);
    bool oldGroupEvacActive =
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    bool otherDomainEvacActive =
        (phase == HELIX_VERIFY_FINISH_YOUNG && oldGroupEvacActive) ||
        (phase == HELIX_VERIFY_FINISH_GROUP && youngGcActive);

    if (phase != HELIX_VERIFY_FULL_STW) {
        HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
    }
    HelixHeap_DrainPendingSpecialChunks(heap);
    const char *specErr = NULL;
    uintptr_t specErrA = 0U;
    uintptr_t specErrB = 0U;
    helix_mutex_lock(&heap->specialObjectsLock);
    if (heap->specialOldPrefix > heap->specialObjectCount ||
        heap->specialObjectCount > heap->specialObjectCap) {
        specErr = "specialOldPrefix/specialObjectCount bounds violated";
        specErrA = (uintptr_t)heap->specialOldPrefix;
        specErrB = (uintptr_t)heap->specialObjectCount;
    } else if (heap->specialObjectHashSynced != SIZE_MAX &&
               heap->specialObjectHashSynced > heap->specialObjectCount) {
        specErr = "specialObjectHashSynced > specialObjectCount";
        specErrA = (uintptr_t)heap->specialObjectHashSynced;
        specErrB = (uintptr_t)heap->specialObjectCount;
    } else if (heap->specialObjectHash != NULL &&
               heap->specialObjectHashCap > 0U) {
        if ((heap->specialObjectHashCap & (heap->specialObjectHashCap - 1U)) !=
            0U) {
            specErr = "specialObjectHashCap is not a power of 2";
            specErrA = (uintptr_t)heap->specialObjectHashCap;
            specErrB = 0U;
        } else if (heap->specialObjectHashSynced != SIZE_MAX) {
            for (size_t s = 0U; s < heap->specialObjectHashCap; s++) {
                uint32_t slot = heap->specialObjectHash[s];
                if (slot != 0U && slot != UINT32_MAX &&
                    (size_t)(slot - 1U) >= heap->specialObjectCount) {
                    specErr =
                        "dangling out-of-range index in specialObjectHash";
                    specErrA = (uintptr_t)s;
                    specErrB = (uintptr_t)slot;
                    break;
                }
            }
        }
    }
    if (specErr == NULL) {
        for (size_t i = 0U; i < heap->specialObjectCount; i++) {
            Object *sp = heap->specialObjects[i].obj;
            uintptr_t spAddr = (uintptr_t)sp;
            if (sp == NULL || !HelixHeap_ContainsPtr(heap, sp) ||
                (spAddr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
                specErr = (i < heap->specialOldPrefix)
                              ? "invalid obj inside specialOldPrefix"
                              : "invalid obj inside specialObjects tail";
                specErrA = (uintptr_t)i;
                specErrB = spAddr;
                break;
            }
            uint32_t spR = HelixHeap_RegionIndex(heap, spAddr);
            if (spR >= committed) {
                specErr = "specialObjects entry regionId >= committed";
                specErrA = (uintptr_t)i;
                specErrB = spR;
                break;
            }
            HelixRegion *sr = &heap->regions[spR];
            HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
                &sr->state, memory_order_relaxed);
            uintptr_t spTop =
                atomic_load_explicit(&sr->top, memory_order_acquire);
            if (HelixRegion_IsInactiveState(spSt) || spAddr >= spTop) {
                specErr = (i < heap->specialOldPrefix)
                              ? "Inactive/past-top obj inside specialOldPrefix"
                              : "Inactive/past-top obj inside specialObjects";
                specErrA = (uintptr_t)i;
                specErrB = (uintptr_t)spSt;
                break;
            }
            if (i < heap->specialOldPrefix && isYoungRegionState(spSt)) {
                specErr = "Young/Inactive obj inside specialOldPrefix";
                specErrA = (uintptr_t)i;
                specErrB = (uintptr_t)spSt;
                break;
            }
            if (csetTag != HELIX_CSET_NONE && heap->csetTable[spR] == csetTag &&
                !HelixRegion_IsPinnedForDomain(sr, pinDomainMask)) {
                specErr = "specialObjects entry dangling in unpinned CSet";
                specErrA = (uintptr_t)i;
                specErrB = spR;
                break;
            }
            Object *inspectObj = sp;
            uintptr_t inspectAddr = spAddr;
            uintptr_t inspectTop = spTop;
            uintptr_t sh = HelixObject_LoadHeaderAcquire(sp);
            if (HelixObject_IsForwardedWord(sh) && otherDomainEvacActive &&
                (csetTag == HELIX_CSET_NONE ||
                 heap->csetTable[spR] != csetTag)) {
                Object *resolved =
                    HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(sh));
                uintptr_t rAddr = (uintptr_t)resolved;
                if (resolved == NULL ||
                    !HelixHeap_ContainsPtr(heap, resolved) ||
                    (rAddr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
                    specErr =
                        "specialObjects cross-domain forwarded copy invalid";
                    specErrA = (uintptr_t)i;
                    specErrB = rAddr;
                    break;
                }
                uint32_t resR = HelixHeap_RegionIndex(heap, rAddr);
                if (resR >= committed) {
                    specErr = "specialObjects cross-domain copy >= committed";
                    specErrA = (uintptr_t)i;
                    specErrB = resR;
                    break;
                }
                HelixRegion *resReg = &heap->regions[resR];
                HelixRegionState resSt = (HelixRegionState)atomic_load_explicit(
                    &resReg->state, memory_order_relaxed);
                uintptr_t resTop =
                    atomic_load_explicit(&resReg->top, memory_order_acquire);
                if (HelixRegion_IsInactiveState(resSt) || rAddr >= resTop) {
                    specErr =
                        "specialObjects cross-domain copy inactive/past-top";
                    specErrA = (uintptr_t)i;
                    specErrB = rAddr;
                    break;
                }
                sh = HelixObject_LoadHeaderAcquire(resolved);
                inspectObj = resolved;
                inspectAddr = rAddr;
                inspectTop = resTop;
            }
            if (sh == 0U || HelixObject_IsForwardedWord(sh)) {
                specErr = "specialObjects entry has zero or forwarded header";
                specErrA = (uintptr_t)i;
                specErrB = sh;
                break;
            }
            Rtti *sRtti = HelixObject_RttiFromHeader(sh);
            if (sRtti == NULL || !HelixObject_IsSpecialTracked(sRtti)) {
                specErr = "specialObjects entry is not special-tracked RTTI";
                specErrA = (uintptr_t)i;
                specErrB = (uintptr_t)sRtti;
                break;
            }
            if (csetTag != HELIX_CSET_NONE &&
                HelixObject_HasRawPtrFields(sRtti)) {
                const int32_t *offs = sRtti->refFieldOffsets;
                if (sRtti->size < (int32_t)sizeof(ObjectHeader)) {
                    specErr = "invalid RAW_PTR RTTI size";
                    specErrA = inspectAddr;
                    specErrB = (uintptr_t)sRtti->size;
                    break;
                }
                if (offs != NULL) {
                    int k = 0;
                    while (k < 4096 && offs[k] != LAST_FIELD_OFFSET) {
                        k++;
                    }
                    if (k >= 4096) {
                        specErr = "unterminated refFieldOffsets section 1";
                        specErrA = inspectAddr;
                        specErrB = (uintptr_t)k;
                        break;
                    }
                    k++;
                    for (; k < 4096 && offs[k] != LAST_FIELD_OFFSET; k++) {
                        if (offs[k] < (int32_t)sizeof(ObjectHeader) ||
                            (size_t)offs[k] + sizeof(uintptr_t) >
                                (size_t)sRtti->size ||
                            inspectAddr + (size_t)offs[k] + sizeof(uintptr_t) >
                                inspectTop) {
                            specErr = "out-of-bounds RAW_PTR field offset";
                            specErrA = inspectAddr;
                            specErrB = (uintptr_t)offs[k];
                            break;
                        }
                        uintptr_t rawVal = 0U;
                        memcpy(&rawVal, (const uint8_t *)inspectObj + offs[k],
                               sizeof(rawVal));
                        if (rawVal != 0U &&
                            HelixHeap_ContainsAddr(heap, rawVal)) {
                            uint32_t dstR = HelixHeap_RegionIndex(heap, rawVal);
                            if (dstR < committed &&
                                heap->csetTable[dstR] == csetTag &&
                                rawVal < atomic_load_explicit(
                                             &heap->regions[dstR].top,
                                             memory_order_acquire) &&
                                !HelixRegion_IsPinnedForDomain(
                                    &heap->regions[dstR], pinDomainMask)) {
                                specErr =
                                    "RAW_PTR targets unpinned CSet region";
                                specErrA = inspectAddr;
                                specErrB = rawVal;
                                if (abortOnFail) {
                                    uint32_t ownR = HelixHeap_RegionIndex(
                                        heap, inspectAddr);
                                    if (ownR < committed) {
                                        HelixRegion *ownReg =
                                            &heap->regions[ownR];
                                        HelixRegion *dstReg =
                                            &heap->regions[dstR];
                                        char entryCls[96];
                                        formatRttiClassName(sRtti, entryCls,
                                                            sizeof(entryCls));
                                        size_t ownG = HelixHeap_GranuleIndex(
                                            heap, inspectAddr);
                                        int ownLive =
                                            (HelixHeap_HasOldMetadata(heap) &&
                                             heap->liveBitmap.words != NULL &&
                                             HelixBitmap_Test(&heap->liveBitmap,
                                                              ownG))
                                                ? 1
                                                : 0;
                                        fprintf(
                                            stderr,
                                            "[Helix GC|VERIFY RAW_PTR DIAG] "
                                            "specIdx=%zu/%zu oldPrefix=%zu "
                                            "entryObj=0x%llx inspectObj=0x%llx "
                                            "entryCls=%s ownR=%u ownSt=%d "
                                            "ownFlags=0x%x ownTams=0x%llx "
                                            "ownLive=%d ownAlloc=%d "
                                            "oldBmValid=%d oldMark=%d -> "
                                            "rawVal=0x%llx dstR=%u dstSt=%d "
                                            "dstFlags=0x%x dstCycPin=%u "
                                            "dstPermPin=%u dstTransPin=%u\n",
                                            i, heap->specialObjectCount,
                                            heap->specialOldPrefix,
                                            (unsigned long long)spAddr,
                                            (unsigned long long)inspectAddr,
                                            entryCls, ownR,
                                            (int)atomic_load_explicit(
                                                &ownReg->state,
                                                memory_order_relaxed),
                                            (unsigned)atomic_load_explicit(
                                                &ownReg->regionFlags,
                                                memory_order_relaxed),
                                            (unsigned long long)
                                                atomic_load_explicit(
                                                    &ownReg->tams,
                                                    memory_order_relaxed),
                                            ownLive,
                                            (heap->allocBitmap.words != NULL &&
                                             HelixBitmap_Test(
                                                 &heap->allocBitmap, ownG))
                                                ? 1
                                                : 0,
                                            atomic_load_explicit(
                                                &heap->oldLiveBitmapValid,
                                                memory_order_relaxed)
                                                ? 1
                                                : 0,
                                            atomic_load_explicit(
                                                &heap->oldMarkingActive,
                                                memory_order_relaxed)
                                                ? 1
                                                : 0,
                                            (unsigned long long)rawVal, dstR,
                                            (int)atomic_load_explicit(
                                                &dstReg->state,
                                                memory_order_relaxed),
                                            (unsigned)atomic_load_explicit(
                                                &dstReg->regionFlags,
                                                memory_order_relaxed),
                                            (unsigned)atomic_load_explicit(
                                                &dstReg->cyclePinned,
                                                memory_order_relaxed),
                                            (unsigned)atomic_load_explicit(
                                                &dstReg->permanentPinCount,
                                                memory_order_relaxed),
                                            (unsigned)atomic_load_explicit(
                                                &dstReg->transientPinCount,
                                                memory_order_relaxed));
                                        fflush(stderr);
                                    }
                                }
                                break;
                            }
                        }
                    }
                    if (specErr == NULL && k >= 4096) {
                        specErr = "unterminated refFieldOffsets section 2";
                        specErrA = inspectAddr;
                        specErrB = (uintptr_t)k;
                        break;
                    }
                    if (specErr != NULL) {
                        break;
                    }
                }
            }
        }
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
    if (specErr != NULL) {
        return verifyReportFail(abortOnFail, outReason, pName, specErr,
                                specErrA, specErrB);
    }

    // 3b. `weakSlotRegions` structural & liveness consistency (synchronized
    //     under `weakSlotsLock` against Unmanaged/FFI register/unregister).
    const char *weakErr = NULL;
    uintptr_t weakErrA = 0U;
    uintptr_t weakErrB = 0U;
    while (atomic_flag_test_and_set_explicit(&heap->weakSlotsLock,
                                             memory_order_acquire)) {
    }
    if (heap->weakSlotRegionCount > heap->weakSlotRegionCap) {
        weakErr = "weakSlotRegionCount > weakSlotRegionCap";
        weakErrA = (uintptr_t)heap->weakSlotRegionCount;
        weakErrB = (uintptr_t)heap->weakSlotRegionCap;
    }
    for (size_t wr = 0U; weakErr == NULL && wr < heap->weakSlotRegionCount;
         wr++) {
        void **wSlots = heap->weakSlotRegions[wr].slots;
        size_t wCount = heap->weakSlotRegions[wr].count;
        if (wCount > 0U && wSlots == NULL) {
            weakErr = "NULL slots in non-empty weakSlotRegion";
            weakErrA = (uintptr_t)wr;
            weakErrB = (uintptr_t)wCount;
            break;
        }
        for (size_t wi = 0U; wi < wCount; wi++) {
            uintptr_t wv =
                (uintptr_t)__atomic_load_n(&wSlots[wi], __ATOMIC_ACQUIRE);
            if (wv == 0U || !HelixHeap_ContainsAddr(heap, wv)) {
                continue;
            }
            if ((wv & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
                weakErr = "unaligned heap pointer in WeakSlot";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wv;
                break;
            }
            uint32_t wR = HelixHeap_RegionIndex(heap, wv);
            if (wR >= committed) {
                weakErr = "WeakSlot points >= committedRegions";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wR;
                break;
            }
            HelixRegion *wReg = &heap->regions[wR];
            HelixRegionState wSt = (HelixRegionState)atomic_load_explicit(
                &wReg->state, memory_order_relaxed);
            uintptr_t wTop =
                atomic_load_explicit(&wReg->top, memory_order_acquire);
            if (HelixRegion_IsInactiveState(wSt) || wv >= wTop) {
                weakErr = "WeakSlot dangling into inactive region or past top";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wv;
                break;
            }
            if (csetTag != HELIX_CSET_NONE && heap->csetTable[wR] == csetTag &&
                !HelixRegion_IsPinnedForDomain(wReg, pinDomainMask)) {
                weakErr = "WeakSlot dangling in unpinned CSet region";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wv;
                break;
            }
            if (phase == HELIX_VERIFY_FINISH_YOUNG &&
                heap->csetTable[wR] == HELIX_CSET_YOUNG_EAGER_LEAF) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, wR);
                uint32_t span = HelixHeap_SpanLength(heap, headId);
                if (!HelixHeap_IsYoungEagerSpanPinned(heap, headId, span,
                                                      memory_order_relaxed) &&
                    !HelixRegion_HasFlag(&heap->regions[headId],
                                         HELIX_REGION_FLAG_LEAF_HIT)) {
                    weakErr = "WeakSlot dangling into dead YOUNG_EAGER_LEAF "
                              "span";
                    weakErrA = (uintptr_t)&wSlots[wi];
                    weakErrB = wv;
                    break;
                }
            }
            if (phase == HELIX_VERIFY_FINISH_YOUNG &&
                heap->csetTable[wR] == HELIX_CSET_YOUNG_PINNED &&
                !HelixRegion_IsTransientOrCyclePinned(wReg,
                                                      HELIX_CYCLE_PIN_YOUNG) &&
                !HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                  HelixHeap_GranuleIndex(heap, wv))) {
                weakErr = "WeakSlot dangling into dead YOUNG_PINNED object";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wv;
                break;
            }
            if (phase == HELIX_VERIFY_FINISH_YOUNG &&
                heap->csetTable[wR] == HELIX_CSET_NONE &&
                isYoungRegionState(wSt) &&
                atomic_load_explicit(&wReg->bitmapState,
                                     memory_order_acquire) == HELIX_BM_FULL &&
                !HelixBitmap_Test(&heap->allocBitmap,
                                  HelixHeap_GranuleIndex(heap, wv))) {
                weakErr = "WeakSlot dangling into pruned Young object";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wv;
                break;
            }
            uintptr_t wh = HelixObject_LoadHeaderAcquire((Object *)wv);
            if (HelixObject_IsForwardedWord(wh) && otherDomainEvacActive &&
                (csetTag == HELIX_CSET_NONE ||
                 heap->csetTable[wR] != csetTag)) {
                Object *wRes =
                    HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(wh));
                uintptr_t wrAddr = (uintptr_t)wRes;
                if (wRes == NULL || !HelixHeap_ContainsPtr(heap, wRes) ||
                    (wrAddr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
                    weakErr = "WeakSlot cross-domain forwarded copy invalid";
                    weakErrA = (uintptr_t)&wSlots[wi];
                    weakErrB = wrAddr;
                    break;
                }
                uint32_t wrRegIdx = HelixHeap_RegionIndex(heap, wrAddr);
                if (wrRegIdx >= committed) {
                    weakErr = "WeakSlot cross-domain copy >= committed";
                    weakErrA = (uintptr_t)&wSlots[wi];
                    weakErrB = wrRegIdx;
                    break;
                }
                HelixRegion *wrReg = &heap->regions[wrRegIdx];
                HelixRegionState wrSt = (HelixRegionState)atomic_load_explicit(
                    &wrReg->state, memory_order_relaxed);
                uintptr_t wrTop =
                    atomic_load_explicit(&wrReg->top, memory_order_acquire);
                if (HelixRegion_IsInactiveState(wrSt) || wrAddr >= wrTop) {
                    weakErr = "WeakSlot cross-domain copy inactive/past-top";
                    weakErrA = (uintptr_t)&wSlots[wi];
                    weakErrB = wrAddr;
                    break;
                }
                wh = HelixObject_LoadHeaderAcquire(wRes);
            }
            if (wh == 0U || HelixObject_IsForwardedWord(wh)) {
                weakErr = "WeakSlot target has zero or forwarded header";
                weakErrA = (uintptr_t)&wSlots[wi];
                weakErrB = wh;
                break;
            }
        }
    }
    atomic_flag_clear_explicit(&heap->weakSlotsLock, memory_order_release);
    if (weakErr != NULL) {
        return verifyReportFail(abortOnFail, outReason, pName, weakErr,
                                weakErrA, weakErrB);
    }

    // 3b. Bitmap-segmented movable `StableRef[T]` registry integrity.
    const char *srErr = NULL;
    uintptr_t srErrA = 0U;
    uintptr_t srErrB = 0U;
    for (HelixStableRefBlock *blk =
             atomic_load_explicit(&heap->stableRefs.head, memory_order_acquire);
         blk != NULL && srErr == NULL;
         blk = atomic_load_explicit(&blk->next, memory_order_relaxed)) {
        if (blk->magic != HELIX_STABLE_REF_MAGIC) {
            srErr = "StableRefBlock corrupted magic";
            srErrA = (uintptr_t)blk;
            srErrB = (uintptr_t)blk->magic;
            break;
        }
        uint64_t claimed =
            atomic_load_explicit(&blk->claimedMask, memory_order_acquire);
        uint64_t active =
            atomic_load_explicit(&blk->activeMask, memory_order_acquire);
        if ((active & ~claimed) != 0ULL) {
            srErr = "StableRefBlock activeMask not subset of claimedMask";
            srErrA = (uintptr_t)active;
            srErrB = (uintptr_t)claimed;
            break;
        }
        while (active != 0ULL) {
            uint32_t sIdx = (uint32_t)HelixSwar_Ctz64(active);
            active = HelixSwar_ClearLowestBit64(active);
            uintptr_t sv =
                atomic_load_explicit(&blk->slots[sIdx], memory_order_acquire);
            if (sv == 0U) {
                srErr = "Active StableRef slot contains NULL";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = (uintptr_t)sIdx;
                break;
            }
            if (!HelixHeap_ContainsAddr(heap, sv)) {
                continue; // Static/immortal non-heap object
            }
            if ((sv & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
                srErr = "Unaligned heap pointer in StableRef slot";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sv;
                break;
            }
            uint32_t sR = HelixHeap_RegionIndex(heap, sv);
            if (sR >= committed) {
                srErr = "StableRef points >= committedRegions";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sR;
                break;
            }
            HelixRegion *sReg = &heap->regions[sR];
            HelixRegionState sSt = (HelixRegionState)atomic_load_explicit(
                &sReg->state, memory_order_relaxed);
            uintptr_t sTop =
                atomic_load_explicit(&sReg->top, memory_order_acquire);
            if (HelixRegion_IsInactiveState(sSt) || sv >= sTop) {
                srErr = "StableRef dangling into inactive region or past top";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sv;
                break;
            }
            if (csetTag != HELIX_CSET_NONE && heap->csetTable[sR] == csetTag &&
                !HelixRegion_IsPinnedForDomain(sReg, pinDomainMask)) {
                srErr = "StableRef dangling in unpinned CSet region";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sv;
                break;
            }
            if (phase == HELIX_VERIFY_FINISH_YOUNG &&
                heap->csetTable[sR] == HELIX_CSET_YOUNG_EAGER_LEAF) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, sR);
                uint32_t span = HelixHeap_SpanLength(heap, headId);
                if (!HelixHeap_IsYoungEagerSpanPinned(heap, headId, span,
                                                      memory_order_relaxed) &&
                    !HelixRegion_HasFlag(&heap->regions[headId],
                                         HELIX_REGION_FLAG_LEAF_HIT)) {
                    srErr = "StableRef missing LEAF_HIT on YOUNG_EAGER_LEAF "
                            "span";
                    srErrA = (uintptr_t)&blk->slots[sIdx];
                    srErrB = sv;
                    break;
                }
            }
            if (phase == HELIX_VERIFY_FINISH_YOUNG &&
                heap->csetTable[sR] == HELIX_CSET_YOUNG_PINNED &&
                !HelixRegion_IsTransientOrCyclePinned(sReg,
                                                      HELIX_CYCLE_PIN_YOUNG) &&
                !HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                  HelixHeap_GranuleIndex(heap, sv))) {
                srErr = "StableRef missing youngPinLiveBitmap on YOUNG_PINNED";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sv;
                break;
            }
            if (phase == HELIX_VERIFY_FINISH_YOUNG &&
                heap->csetTable[sR] == HELIX_CSET_NONE &&
                isYoungRegionState(sSt) &&
                atomic_load_explicit(&sReg->bitmapState,
                                     memory_order_acquire) == HELIX_BM_FULL &&
                !HelixBitmap_Test(&heap->allocBitmap,
                                  HelixHeap_GranuleIndex(heap, sv))) {
                srErr = "StableRef dangling into pruned Young object";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sv;
                break;
            }
            uintptr_t sh = HelixObject_LoadHeaderAcquire((Object *)sv);
            if (HelixObject_IsForwardedWord(sh) && otherDomainEvacActive &&
                (csetTag == HELIX_CSET_NONE ||
                 heap->csetTable[sR] != csetTag)) {
                Object *sRes =
                    HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(sh));
                uintptr_t srAddr = (uintptr_t)sRes;
                if (sRes == NULL || !HelixHeap_ContainsPtr(heap, sRes) ||
                    (srAddr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
                    srErr = "StableRef cross-domain forwarded copy invalid";
                    srErrA = (uintptr_t)&blk->slots[sIdx];
                    srErrB = srAddr;
                    break;
                }
                sh = HelixObject_LoadHeaderAcquire(sRes);
            }
            if (sh == 0U || HelixObject_IsForwardedWord(sh)) {
                srErr = "StableRef target has zero or forwarded header";
                srErrA = (uintptr_t)&blk->slots[sIdx];
                srErrB = sh;
                break;
            }
        }
    }
    if (srErr != NULL) {
        return verifyReportFail(abortOnFail, outReason, pName, srErr, srErrA,
                                srErrB);
    }

    // 4. Region-level 4x Medium Super-Region descriptor integrity.
    bool oldBmValid =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_relaxed);
    bool oldReclaimedEver =
        atomic_load_explicit(&heap->oldReclaimedEver, memory_order_relaxed);

    for (uint32_t rIdx = 0U; rIdx < committed; rIdx++) {
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD)) {
            uint32_t span = r->humongousSpan;
            if (st != HELIX_REGION_OLD ||
                HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT) ||
                span != HELIX_MEDIUM_SUPER_SPAN || rIdx + span > committed) {
                return verifyReportFail(abortOnFail, outReason, pName,
                                        "malformed 4x Medium Super-Region head",
                                        rIdx, span);
            }
            bool headLeaf = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
            uint8_t headCset = heap->csetTable[rIdx];
            int8_t headGrp =
                atomic_load_explicit(&r->groupId, memory_order_relaxed);
            for (uint32_t k = 1U; k < span; k++) {
                HelixRegion *rk = &heap->regions[rIdx + k];
                HelixRegionState kst = (HelixRegionState)atomic_load_explicit(
                    &rk->state, memory_order_relaxed);
                if (kst != HELIX_REGION_OLD ||
                    !HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_SUPER_CONT) ||
                    HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_SUPER_HEAD) ||
                    rk->humongousSpan != k ||
                    HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_LEAF) !=
                        headLeaf ||
                    heap->csetTable[rIdx + k] != headCset) {
                    return verifyReportFail(
                        abortOnFail, outReason, pName,
                        "broken 4x Medium Super-Region cont", rIdx, k);
                }
                if (atomic_load_explicit(&rk->groupId, memory_order_relaxed) !=
                    headGrp) {
                    return verifyReportFail(
                        abortOnFail, outReason, pName,
                        "mismatched groupId in 4x Super-Region", rIdx, k);
                }
            }
        } else if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_CONT)) {
            uint32_t headId = HelixHeap_SuperHeadId(heap, rIdx);
            if (st != HELIX_REGION_OLD || headId >= rIdx ||
                (rIdx - headId) >= HELIX_MEDIUM_SUPER_SPAN ||
                heap->regions[headId].humongousSpan !=
                    HELIX_MEDIUM_SUPER_SPAN ||
                atomic_load_explicit(&heap->regions[headId].state,
                                     memory_order_relaxed) !=
                    HELIX_REGION_OLD ||
                !HelixRegion_HasFlag(&heap->regions[headId],
                                     HELIX_REGION_FLAG_SUPER_HEAD)) {
                return verifyReportFail(abortOnFail, outReason, pName,
                                        "orphaned 4x Medium Super-Region cont",
                                        rIdx, headId);
            }
        }
    }

    // 5. Independent root-reachable live reference graph, OLD_LEAF purity,
    //    object-start integrity, forwarding cleanup, and Old->Young card check.
    //    Uses a transient local visited bitmap (never touching `scannedBitmap`,
    //    which may be in active use by a co-running Old Phase 1 Mark).
    size_t committedGranules = HelixHeap_CommittedGranules(heap);
    VerifyGraphCtx gctx;
    verifyGraphInit(&gctx, heap, phase, csetTag, pinDomainMask, committed,
                    committedGranules, oldBmValid, oldReclaimedEver,
                    abortOnFail);

    HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
    // 5a. Seed from exact managed TLS GC slots (`strictExact = true`).
    gctx.seedSource = "tlsSlot";
    HelixMutatorThreads_ForEach(mt) {
        if (atomic_load_explicit(&mt->inHost, memory_order_acquire)) {
            continue;
        }
        for (int ti = 0; ti < 3; ti++) {
            if (mt->tlsSlots[ti] != NULL) {
                uintptr_t val = *(uintptr_t *)mt->tlsSlots[ti];
                if (val != 0U && HelixHeap_ContainsAddr(heap, val)) {
                    verifyEnqueueReachable(&gctx, (Object *)val, true);
                }
            }
        }
    }
    // 5a-2. Seed exact static/global/dynamic root sections (`__sn_globals`,
    //       `runtimeClassPool`, `GCHooks`, small exact `customRoots`) BEFORE
    //       conservative stack/Zone scanning so live Old objects stay verified
    //       even during co-running Young GCs in Old Phase 1 Mark.
    gctx.seedSource = "exactSection";
    gctx.inExactRootSection = true;
    HelixRoots_ScanExactRootsSTW(heap, verifyConservativeRootCb, &gctx);
    gctx.inExactRootSection = false;
    // 5b. Seed from conservative root ranges (`customRoots` including Zone
    //     buffers, `GCHooks`, and active OS thread stacks & registers;
    //     deduplicated via `visitedWords` and filtered against uninitialized
    //     stack residue / dead pre-TAMS words). Every precise slot traversed
    //     inside reachable objects below is verified strictly (`strictExact`).
    gctx.seedSource = "conservRoot";
    HelixRoots_ScanAll(heap, /*pinRegions=*/false, HELIX_ROOT_FILTER_ALL, -1,
                       verifyConservativeRootCb, &gctx);

    // 5c. Drain transitive closure of every reachable surviving object
    //     (precise slots + conservative raw fields + live ObjectTracer VT
    //     stacks).
    gctx.seedSource = "heapSlot";
    while (gctx.count > 0U && !gctx.failed) {
        Object *obj = gctx.stack[--gctx.count];
        uintptr_t addr = (uintptr_t)obj;
        uint32_t srcR = HelixHeap_RegionIndex(heap, addr);
        HelixRegion *sr = &heap->regions[srcR];
        gctx.srcState = (HelixRegionState)atomic_load_explicit(
            &sr->state, memory_order_relaxed);
        gctx.srcIsLeaf = HelixRegion_HasFlag(sr, HELIX_REGION_FLAG_LEAF);
        gctx.srcYoungPinTenuring =
            HelixRegion_HasFlag(sr, HELIX_REGION_FLAG_YOUNG_PIN_TENURING);
        visitObjectPreciseSlotsRange(heap, obj, 0U, UINTPTR_MAX, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     verifySlotVisitor, &gctx);
        if (gctx.failed) {
            break;
        }
        helix_scanObjectConservativeFields(
            heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/true,
            /*skipAboveTams=*/false, HELIX_ROOT_FILTER_ALL, -1,
            verifyConservativeRootCb, &gctx);
    }

    if (gctx.failed) {
        const char *reason = gctx.failReason;
        verifyGraphDestroy(&gctx);
        return verifyReportFail(abortOnFail, outReason, pName, reason, 0U, 0U);
    }

    verifyGraphDestroy(&gctx);
    atomic_fetch_add_explicit(&heap->verifyPasses, 1ULL, memory_order_relaxed);
    return true;
}

void HelixVerify_CheckSTW(HelixHeap *heap, HelixVerifyPhase phase,
                          uint8_t csetTag, uint8_t pinDomainMask) {
    if (LIKELY(!atomic_load_explicit(&heap->verifyEnabled,
                                     memory_order_relaxed))) {
        return;
    }
    (void)HelixVerify_CheckSTWEx(heap, phase, csetTag, pinDomainMask, true,
                                 NULL);
}

// =============================================================================
// Zero-Extra-RAM Final-Mark Shadow Checkmark Verifier (`GC_HELIX_CHECKMARK=1`)
// =============================================================================
// Reuses idle `heap->scannedBitmap` strictly inside Final-Mark STW (after
// Green Tea Phase 1 + SATB + VT tracing complete) to verify full transitive
// closure: every reachable pre-TAMS object MUST have `liveBitmap == 1`.
typedef struct CheckmarkCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool abortOnFail;
    bool failed;
    uintptr_t badObj;
    const char *curVia;
    Object *curParent;
    Object *inlineStack[1024];
    Object **stack;
    size_t count;
    size_t cap;
} CheckmarkCtx;

static void checkmarkInit(CheckmarkCtx *cctx, HelixHeap *heap,
                          uint32_t committed, bool abortOnFail) {
    cctx->heap = heap;
    cctx->committed = committed;
    cctx->abortOnFail = abortOnFail;
    cctx->failed = false;
    cctx->badObj = 0U;
    cctx->curVia = "init";
    cctx->curParent = NULL;
    cctx->stack = cctx->inlineStack;
    cctx->count = 0U;
    cctx->cap = 1024U;
}

static void checkmarkDestroy(CheckmarkCtx *cctx) {
    if (cctx->stack != NULL && cctx->stack != cctx->inlineStack) {
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, cctx->stack,
                            cctx->cap * sizeof(Object *));
    }
    cctx->stack = cctx->inlineStack;
    cctx->count = 0U;
    cctx->cap = 1024U;
}

static void checkmarkPush(CheckmarkCtx *cctx, Object *obj) {
    if (UNLIKELY(cctx->count == cctx->cap)) {
        size_t newCap = cctx->cap * 2U;
        Object **grown = (Object **)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, newCap * sizeof(Object *));
        if (grown == NULL) {
            abort();
        }
        memcpy(grown, cctx->stack, cctx->count * sizeof(Object *));
        if (cctx->stack != cctx->inlineStack) {
            HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, cctx->stack,
                                cctx->cap * sizeof(Object *));
        }
        cctx->stack = grown;
        cctx->cap = newCap;
    }
    cctx->stack[cctx->count++] = obj;
}

static void formatRttiClassName(const Rtti *rtti, char *buf, size_t bufCap) {
    if (bufCap == 0U) {
        return;
    }
    if (rtti == NULL) {
        snprintf(buf, bufCap, "<null-rtti>");
        return;
    }
    const StringObject *name = rtti->rt.name;
    if (name != NULL && name->value != NULL && name->count > 0 &&
        name->offset >= 0 && name->value->length >= 0 &&
        (size_t)name->offset + (size_t)name->count <=
            (size_t)name->value->length) {
        size_t outLen = (size_t)name->count;
        if (outLen >= bufCap) {
            outLen = bufCap - 1U;
        }
        if (name->coder == STRING_CODER_LATIN1) {
            const uint8_t *bytes = ((const ByteArray *)name->value)->values;
            for (size_t i = 0U; i < outLen; i++) {
                uint8_t ch = bytes[(size_t)name->offset + i];
                buf[i] = (ch >= 0x20U && ch <= 0x7EU) ? (char)ch : '?';
            }
        } else {
            const uint16_t *chars = ((const CharArray *)name->value)->values;
            for (size_t i = 0U; i < outLen; i++) {
                uint16_t ch = chars[(size_t)name->offset + i];
                buf[i] = (ch >= 0x20U && ch <= 0x7EU) ? (char)ch : '?';
            }
        }
        buf[outLen] = '\0';
        return;
    }
    snprintf(buf, bufCap, "rtti@0x%llx", (unsigned long long)(uintptr_t)rtti);
}

static void checkmarkMarkObject(CheckmarkCtx *cctx, Object *obj,
                                bool verifiedStart) {
    if (cctx->failed || obj == NULL || !HelixHeap_ContainsPtr(cctx->heap, obj))
        return;
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U)
        return;
    uint32_t rIdx = HelixHeap_RegionIndex(cctx->heap, addr);
    if (rIdx >= cctx->committed)
        return;
    HelixRegion *r = &cctx->heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        return;
    }
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (addr >= top) {
        return;
    }
    if (!verifiedStart) {
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base = HelixRegion_Base(cctx->heap->heapBase,
                                              cctx->heap->regionShift, rIdx);
            if (addr != base) {
                return;
            }
        } else if (!HelixHeap_IsValidRetiredObjectStart(cctx->heap, rIdx,
                                                        obj)) {
            return;
        }
    }
    size_t g = HelixHeap_GranuleIndex(cctx->heap, addr);
    if (!HelixBitmap_SetAtomic(&cctx->heap->scannedBitmap, g)) {
        return; // Already visited in shadow checkmark pass
    }

    uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
    if (addr < tams && !HelixBitmap_Test(&cctx->heap->liveBitmap, g)) {
        cctx->failed = true;
        cctx->badObj = addr;
        if (cctx->abortOnFail) {
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            char clsName[96];
            formatRttiClassName((h != 0U && !HelixObject_IsForwardedWord(h))
                                    ? HelixObject_RttiFromHeader(h)
                                    : NULL,
                                clsName, sizeof(clsName));
            char parentCls[96];
            parentCls[0] = '\0';
            uint32_t pRIdx = 0U;
            int pSt = -1;
            uintptr_t pTams = 0U;
            int pLive = -1;
            if (cctx->curParent != NULL &&
                HelixHeap_ContainsPtr(cctx->heap, cctx->curParent)) {
                uintptr_t ph = HelixObject_LoadHeaderRelaxed(cctx->curParent);
                formatRttiClassName(
                    (ph != 0U && !HelixObject_IsForwardedWord(ph))
                        ? HelixObject_RttiFromHeader(ph)
                        : NULL,
                    parentCls, sizeof(parentCls));
                pRIdx = HelixHeap_RegionIndex(cctx->heap,
                                              (uintptr_t)cctx->curParent);
                if (pRIdx < cctx->committed) {
                    HelixRegion *pr = &cctx->heap->regions[pRIdx];
                    pSt = (int)atomic_load_explicit(&pr->state,
                                                    memory_order_relaxed);
                    pTams =
                        atomic_load_explicit(&pr->tams, memory_order_relaxed);
                    pLive = (HelixHeap_HasOldMetadata(cctx->heap) &&
                             cctx->heap->liveBitmap.words != NULL &&
                             HelixBitmap_Test(
                                 &cctx->heap->liveBitmap,
                                 HelixHeap_GranuleIndex(
                                     cctx->heap, (uintptr_t)cctx->curParent)))
                                ? 1
                                : 0;
                }
            }
            fprintf(stderr,
                    "[Helix GC|CHECKMARK FAILURE] Missed pre-TAMS live object "
                    "obj=0x%llx region=%u state=%d flags=0x%x tams=0x%llx "
                    "class=%s (via=%s parent=0x%llx pCls=%s pR=%u pSt=%d "
                    "pTams=0x%llx pLive=%d)\n",
                    (unsigned long long)addr, rIdx, (int)st,
                    atomic_load_explicit(&r->regionFlags, memory_order_relaxed),
                    (unsigned long long)tams, clsName,
                    cctx->curVia ? cctx->curVia : "?",
                    (unsigned long long)(uintptr_t)cctx->curParent, parentCls,
                    pRIdx, pSt, (unsigned long long)pTams, pLive);
            fflush(stderr);
            abort();
        }
        return;
    }

    uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
    if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
        return;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF) &&
        !HelixObject_IsPointerFree(rtti)) {
        cctx->failed = true;
        cctx->badObj = addr;
        if (cctx->abortOnFail) {
            verifyFail("Checkmark", "pointer-bearing object inside LEAF region",
                       rIdx, addr);
        }
        return;
    }
    if (!HelixObject_IsPointerFree(rtti)) {
        checkmarkPush(cctx, obj);
    }
}

static void checkmarkSlotVisitor(HelixHeap *heap, void *slot, bool isWide,
                                 Object *owner, void *rawCtx) {
    (void)owner;
    CheckmarkCtx *cctx = (CheckmarkCtx *)rawCtx;
    if (cctx->failed) {
        return;
    }
    uintptr_t val = HelixSlot_Load(slot, isWide, memory_order_relaxed);
    if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
        return;
    }
    checkmarkMarkObject(cctx, (Object *)val, false);
}

static void checkmarkRootCb(HelixHeap *heap, Object *obj, void *rawCtx) {
    (void)heap;
    CheckmarkCtx *cctx = (CheckmarkCtx *)rawCtx;
    if (!cctx->failed) {
        checkmarkMarkObject(cctx, obj, true);
    }
}

typedef bool (*HelixAnchorObjCallback)(Object *obj, uintptr_t header,
                                       size_t sizeBytes, void *ctx);

// Walk every allocated object with address in `[preEnd, top)` inside an
// unmaterialized (`HELIX_BM_ANCHORS_ONLY`) Young/Survivor region by stepping
// linearly from each 512B slice anchor bit. Shared by both Shadow Checkmark
// (`GC_HELIX_CHECKMARK=1`) and RTTI Heap Histogram (`GC_HELIX_HISTOGRAM=1`).
static void walkAnchorOnlyPostTamsObjects(HelixHeap *heap, uintptr_t base,
                                          uintptr_t preEnd, uintptr_t top,
                                          HelixAnchorObjCallback cb,
                                          void *ctx) {
    size_t gMin = HelixHeap_GranuleIndex(heap, base);
    size_t gStart = HelixHeap_GranuleIndex(heap, preEnd);
    size_t gEnd = HelixHeap_GranuleIndex(heap, top);
    size_t anchor = 0U;
    if (gStart > gMin && HelixBitmap_FindPrevSet(&heap->allocBitmap, gMin,
                                                 gStart - 1U, &anchor)) {
        size_t nextAnchor = gEnd;
        (void)HelixBitmap_FindNextSet(&heap->allocBitmap, gStart, gEnd,
                                      &nextAnchor);
        uintptr_t sliceEnd = HelixHeap_AddrForGranule(heap, nextAnchor);
        if (sliceEnd > top) {
            sliceEnd = top;
        }
        uintptr_t cur = HelixHeap_AddrForGranule(heap, anchor);
        while (cur < sliceEnd) {
            Object *curObj = (Object *)cur;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
            if (h == 0U) {
                break;
            }
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd = HelixObject_ForwardedAddr(h);
                if (!HelixHeap_ContainsPtr(heap, fwd)) {
                    break;
                }
                uintptr_t fh = HelixObject_LoadHeaderRelaxed(fwd);
                if (fh == 0U || HelixObject_IsForwardedWord(fh)) {
                    break;
                }
                size_t fsz = HelixObject_SizeFromHeader(fwd, fh);
                if (fsz < sizeof(ObjectHeader)) {
                    break;
                }
                cur += fsz;
                continue;
            }
            size_t sz = HelixObject_SizeFromHeader(curObj, h);
            if (sz < sizeof(ObjectHeader)) {
                break;
            }
            if (cur >= preEnd && !cb(curObj, h, sz, ctx)) {
                return;
            }
            cur += sz;
        }
    }
    size_t gCur = gStart;
    while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd, &anchor)) {
        size_t nextAnchor = gEnd;
        (void)HelixBitmap_FindNextSet(&heap->allocBitmap, anchor + 1U, gEnd,
                                      &nextAnchor);
        uintptr_t sliceEnd = HelixHeap_AddrForGranule(heap, nextAnchor);
        if (sliceEnd > top) {
            sliceEnd = top;
        }
        uintptr_t cur = HelixHeap_AddrForGranule(heap, anchor);
        while (cur < sliceEnd) {
            Object *curObj = (Object *)cur;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
            if (h == 0U) {
                break;
            }
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd = HelixObject_ForwardedAddr(h);
                if (!HelixHeap_ContainsPtr(heap, fwd)) {
                    break;
                }
                uintptr_t fh = HelixObject_LoadHeaderRelaxed(fwd);
                if (fh == 0U || HelixObject_IsForwardedWord(fh)) {
                    break;
                }
                size_t fsz = HelixObject_SizeFromHeader(fwd, fh);
                if (fsz < sizeof(ObjectHeader)) {
                    break;
                }
                cur += fsz;
                continue;
            }
            size_t sz = HelixObject_SizeFromHeader(curObj, h);
            if (sz < sizeof(ObjectHeader)) {
                break;
            }
            if (cur >= preEnd && !cb(curObj, h, sz, ctx)) {
                return;
            }
            cur += sz;
        }
        gCur = nextAnchor;
    }
}

static bool checkmarkAnchorCb(Object *obj, uintptr_t header, size_t sizeBytes,
                              void *rawCtx) {
    (void)header;
    (void)sizeBytes;
    CheckmarkCtx *cctx = (CheckmarkCtx *)rawCtx;
    if (cctx->failed) {
        return false;
    }
    checkmarkMarkObject(cctx, obj, true);
    return !cctx->failed;
}

static void checkmarkRecordInitRootCb(HelixHeap *heap, Object *obj,
                                      void *rawCtx) {
    (void)rawCtx;
    if (heap == NULL || obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return;
    }
    uintptr_t addr = (uintptr_t)obj;
    if ((addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return;
    }
    if (heap->checkmarkInitRootCount > 0U &&
        heap->checkmarkInitRoots[heap->checkmarkInitRootCount - 1U] == addr) {
        return;
    }
    if (heap->checkmarkInitRootCount >= heap->checkmarkInitRootCap) {
        size_t newCap = heap->checkmarkInitRootCap == 0U
                            ? 256U
                            : heap->checkmarkInitRootCap * 2U;
        uintptr_t *next = (uintptr_t *)HelixFootprint_Realloc(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, heap->checkmarkInitRoots,
            heap->checkmarkInitRootCap * sizeof(uintptr_t),
            newCap * sizeof(uintptr_t));
        if (next == NULL) {
            fprintf(stderr,
                    "[Helix GC|CHECKMARK FATAL] OOM growing t=0 root snapshot "
                    "to %zu entries\n",
                    newCap);
            fflush(stderr);
            abort();
        }
        heap->checkmarkInitRoots = next;
        heap->checkmarkInitRootCap = newCap;
    }
    heap->checkmarkInitRoots[heap->checkmarkInitRootCount++] = addr;
}

void HelixVerify_CheckmarkRecordInitRootsSTW(HelixHeap *heap) {
    if (LIKELY(heap == NULL || !atomic_load_explicit(&heap->checkmarkEnabled,
                                                     memory_order_relaxed))) {
        return;
    }
    heap->checkmarkInitRootCount = 0U;
    HelixRoots_ScanAll(heap, /*pinRegions=*/false, HELIX_ROOT_FILTER_ALL, -1,
                       checkmarkRecordInitRootCb, NULL);
    HelixStableRef_VisitRootsSTW(heap, checkmarkRecordInitRootCb, NULL);
}

typedef struct CheckmarkPostInitCtx {
    uintptr_t *sortedRoots;
    size_t count;
} CheckmarkPostInitCtx;

// Zero-allocation, non-recursive O(N log N) in-place heapsort for STW use
// (avoids glibc `qsort`'s internal `malloc` while mutators are paused).
static void sortUintptrHeapsort(uintptr_t *a, size_t n) {
    if (n < 2U) {
        return;
    }
    for (size_t start = n / 2U; start > 0U;) {
        start--;
        size_t root = start;
        for (;;) {
            size_t child = root * 2U + 1U;
            if (child >= n) {
                break;
            }
            if (child + 1U < n && a[child] < a[child + 1U]) {
                child++;
            }
            if (a[root] < a[child]) {
                uintptr_t tmp = a[root];
                a[root] = a[child];
                a[child] = tmp;
                root = child;
            } else {
                break;
            }
        }
    }
    for (size_t end = n - 1U; end > 0U; end--) {
        uintptr_t tmp = a[end];
        a[end] = a[0];
        a[0] = tmp;
        size_t root = 0U;
        for (;;) {
            size_t child = root * 2U + 1U;
            if (child >= end) {
                break;
            }
            if (child + 1U < end && a[child] < a[child + 1U]) {
                child++;
            }
            if (a[root] < a[child]) {
                uintptr_t s = a[root];
                a[root] = a[child];
                a[child] = s;
                root = child;
            } else {
                break;
            }
        }
    }
}

static void checkmarkPostInitRootCb(HelixHeap *heap, Object *obj,
                                    void *rawCtx) {
    (void)heap;
    CheckmarkPostInitCtx *pctx = (CheckmarkPostInitCtx *)rawCtx;
    if (obj == NULL || pctx->count == 0U) {
        return;
    }
    uintptr_t target = (uintptr_t)obj;
    if ((target & (uintptr_t)1U) != 0U) {
        return;
    }
    size_t lo = 0U;
    size_t hi = pctx->count;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        uintptr_t cur = pctx->sortedRoots[mid] & ~(uintptr_t)1U;
        if (cur == target) {
            // Every recorded root is `HELIX_ALLOC_ALIGNMENT`-aligned, so bit 0
            // is guaranteed free for zero-allocation in-place marking.
            pctx->sortedRoots[mid] = cur | (uintptr_t)1U;
            return;
        }
        if (cur < target) {
            lo = mid + 1U;
        } else {
            hi = mid;
        }
    }
}

void HelixVerify_CheckmarkFilterPostInitRootsSTW(HelixHeap *heap) {
    if (LIKELY(heap == NULL ||
               !atomic_load_explicit(&heap->checkmarkEnabled,
                                     memory_order_relaxed) ||
               heap->checkmarkInitRootCount == 0U)) {
        return;
    }
    sortUintptrHeapsort(heap->checkmarkInitRoots, heap->checkmarkInitRootCount);
    size_t uniqueCount = 0U;
    for (size_t i = 0U; i < heap->checkmarkInitRootCount; i++) {
        uintptr_t v = heap->checkmarkInitRoots[i] & ~(uintptr_t)1U;
        if (uniqueCount == 0U ||
            v != heap->checkmarkInitRoots[uniqueCount - 1U]) {
            heap->checkmarkInitRoots[uniqueCount++] = v;
        }
    }
    heap->checkmarkInitRootCount = uniqueCount;

    CheckmarkPostInitCtx pctx = {
        .sortedRoots = heap->checkmarkInitRoots,
        .count = uniqueCount,
    };
    HelixRoots_ScanAll(heap, /*pinRegions=*/false, HELIX_ROOT_FILTER_ALL, -1,
                       checkmarkPostInitRootCb, &pctx);
    HelixStableRef_VisitRootsSTW(heap, checkmarkPostInitRootCb, &pctx);

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    size_t kept = 0U;
    for (size_t i = 0U; i < uniqueCount; i++) {
        uintptr_t raw = heap->checkmarkInitRoots[i];
        if ((raw & (uintptr_t)1U) == 0U) {
            // Mutated during Init-Old-Mark STW while all Managed execution was
            // stopped: strictly a transient C scratch word below a frozen Scala
            // frame on an `Unmanaged` thread executing `@blocking` FFI / Admit.
            continue;
        }
        uintptr_t addr = raw & ~(uintptr_t)1U;
        heap->checkmarkInitRoots[kept++] = addr;
        if (HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL &&
            HelixHeap_ContainsAddr(heap, addr)) {
            uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
            if (rIdx < committed) {
                HelixRegion *r = &heap->regions[rIdx];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                uintptr_t top =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                uintptr_t tams =
                    atomic_load_explicit(&r->tams, memory_order_relaxed);
                if ((st == HELIX_REGION_OLD ||
                     st == HELIX_REGION_HUMONGOUS_START) &&
                    addr < top && addr < tams &&
                    atomic_load_explicit(&r->bitmapState,
                                         memory_order_acquire) ==
                        HELIX_BM_FULL) {
                    size_t g = HelixHeap_GranuleIndex(heap, addr);
                    if (!HelixBitmap_Test(&heap->liveBitmap, g)) {
                        uintptr_t h =
                            HelixObject_LoadHeaderRelaxed((const Object *)addr);
                        if (h == 0U || HelixObject_IsForwardedWord(h)) {
                            continue;
                        }
                        char clsName[96];
                        formatRttiClassName(HelixObject_RttiFromHeader(h),
                                            clsName, sizeof(clsName));
                        fprintf(stderr,
                                "[Helix GC|CHECKMARK INIT FAILURE] Stable t=0 "
                                "BM_FULL root missed by ScanOldMarkRootsSTW "
                                "obj=0x%llx region=%u state=%d flags=0x%x "
                                "tams=0x%llx class=%s\n",
                                (unsigned long long)addr, rIdx, (int)st,
                                (unsigned)atomic_load_explicit(
                                    &r->regionFlags, memory_order_relaxed),
                                (unsigned long long)tams, clsName);
                        fflush(stderr);
                        abort();
                    }
                }
            }
        }
    }
    heap->checkmarkInitRootCount = kept;
}

bool HelixVerify_CheckmarkFinalMarkSTWEx(HelixHeap *heap, bool abortOnFail,
                                         uintptr_t *outBadObj) {
    if (outBadObj != NULL) {
        *outBadObj = 0U;
    }
    if (heap == NULL || !HelixHeap_HasOldMetadata(heap) ||
        heap->scannedBitmap.words == NULL || heap->liveBitmap.words == NULL) {
        return true;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    size_t committedGranules = HelixHeap_CommittedGranules(heap);
    // Reuse idle `heap->scannedBitmap` (0 extra RAM) as shadow checkmark map.
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0U, committedGranules);

    CheckmarkCtx cctx;
    checkmarkInit(&cctx, heap, committed, abortOnFail);

    // 1. Seed ONLY from true independent root sets (NEVER self-seed from
    //    `heap->liveBitmap`, which is the artifact under test!):
    //    (a) Exact live roots at Final-Mark STW: 3 managed TLS GC slots of
    //        every non-host mutator thread plus exact `customRoots` (wide +
    //        32-bit compressed, excluding `HELIX_ROOT_FLAG_ZONE_ARENA` C-heap
    //        arenas and conservative `GCHooks` dynamic roots, which are
    //        captured conservatively at t=0 in `checkmarkInitRoots` with no
    //        conservative OS thread stack scan at t=1).
    //    (b) Independent Init-Old-Mark t=0 Yuasa SATB snapshot
    //        (`heap->checkmarkInitRoots[]`: conservative OS thread stacks,
    //        saved registers, TLS, customRoots, and GCHooks captured at t=0),
    //        filtering out Young regions reclaimed/reused during Phase 1
    //        (`tams == base => addr >= tams`) or scrubbed forwarded shells.
    HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
    cctx.curVia = "exactRoot";
    cctx.curParent = NULL;
    HelixRoots_ScanExactRootsSTW(heap, checkmarkRootCb, &cctx);
    cctx.curVia = "initRoot";
    cctx.curParent = NULL;
    for (size_t i = 0U; i < heap->checkmarkInitRootCount && !cctx.failed; i++) {
        uintptr_t addr = heap->checkmarkInitRoots[i];
        if (!HelixHeap_ContainsAddr(heap, addr)) {
            continue;
        }
        uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
        if (rIdx >= committed) {
            continue;
        }
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        if (addr >= top || addr >= tams) {
            continue;
        }
        if (st == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            if (addr != base) {
                continue;
            }
        } else if (HelixHeap_FindObjectContainingSTW(heap, addr) !=
                   (Object *)addr) {
            continue;
        }
        checkmarkMarkObject(&cctx, (Object *)addr, true);
    }
    heap->checkmarkInitRootCount = 0U;

    // 2. Seed from every post-TAMS allocate-black object (`addr >= tams`,
    //    implicit SATB roots), including unmaterialized `ANCHORS_ONLY` Young
    //    regions so newly allocated `SuspendedStacks` (`ObjectTracer`) and
    //    conservative-field objects are pushed onto `cctx.stack` for full
    //    transitive scanning.
    cctx.curVia = "postTamsSeed";
    cctx.curParent = NULL;
    for (uint32_t rIdx = 0U; rIdx < committed && !cctx.failed; rIdx++) {
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        if (top <= base) {
            continue;
        }
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        if (st == HELIX_REGION_HUMONGOUS_START) {
            if (base >= tams) {
                checkmarkMarkObject(&cctx, (Object *)base, true);
            }
            continue;
        }

        uintptr_t preEnd = top < tams ? top : tams;
        if (preEnd < base) {
            preEnd = base;
        }
        if (preEnd < top && !cctx.failed) {
            uint8_t bmState =
                atomic_load_explicit(&r->bitmapState, memory_order_acquire);
            if (bmState != HELIX_BM_FULL) {
                walkAnchorOnlyPostTamsObjects(heap, base, preEnd, top,
                                              checkmarkAnchorCb, &cctx);
            } else {
                size_t gCur = HelixHeap_GranuleIndex(heap, preEnd);
                size_t gEnd = HelixHeap_GranuleIndex(heap, top);
                size_t found = 0U;
                while (!cctx.failed &&
                       HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                               &found)) {
                    Object *obj =
                        (Object *)HelixHeap_AddrForGranule(heap, found);
                    checkmarkMarkObject(&cctx, obj, true);
                    gCur = found + 1U;
                }
            }
        }
    }

    // 3. Drain transitive strong closure (including conservative fields &
    //    live ObjectTracer virtual-thread stacks, unconditionally bypassing
    //    `oldMarkScannedHandle` skip caches).
    while (!cctx.failed && cctx.count > 0U) {
        Object *obj = cctx.stack[--cctx.count];
        uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
        if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
            continue;
        }
        Rtti *rtti = HelixObject_RttiFromHeader(h);
        bool objIncludeSoft =
            !helix_shouldDeferReferenceKind(heap, Rtti_ReferenceKind(rtti));
        cctx.curParent = obj;
        cctx.curVia = "preciseSlot";
        visitObjectPreciseSlotsRange(heap, obj, 0U, UINTPTR_MAX, objIncludeSoft,
                                     HELIX_VISIT_STRONG, checkmarkSlotVisitor,
                                     &cctx);
        if (!cctx.failed) {
            cctx.curVia = "conservativeOrTracer";
            helix_scanObjectConservativeFields(
                heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/true,
                /*skipAboveTams=*/false, HELIX_ROOT_FILTER_ALL, -1,
                checkmarkRootCb, &cctx);
        }
        if (!cctx.failed) {
            cctx.curVia = "deferredRoot";
            HelixDeferredRoots_Visit(heap, obj, checkmarkRootCb, &cctx);
        }
    }

    bool ok = !cctx.failed;
    if (outBadObj != NULL) {
        *outBadObj = cctx.badObj;
    }
    checkmarkDestroy(&cctx);
    // Leave `scannedBitmap` clean after shadow checkmark completes.
    HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, 0U, committedGranules);
    if (ok) {
        atomic_fetch_add_explicit(&heap->checkmarkPasses, 1ULL,
                                  memory_order_relaxed);
    }
    return ok;
}

void HelixVerify_CheckmarkFinalMarkSTW(HelixHeap *heap) {
    if (LIKELY(heap == NULL || !atomic_load_explicit(&heap->checkmarkEnabled,
                                                     memory_order_relaxed))) {
        return;
    }
    (void)HelixVerify_CheckmarkFinalMarkSTWEx(heap, /*abortOnFail=*/true, NULL);
}

// =============================================================================
// Opt-In Per-Class RTTI Live Heap Histogram (`GC_HELIX_HISTOGRAM=1`)
// =============================================================================
typedef struct HelixRttiHistEntry {
    const Rtti *rtti;
    uint64_t count;
    uint64_t bytes;
} HelixRttiHistEntry;

typedef struct HelixRttiHistTable {
    HelixRttiHistEntry *entries;
    size_t cap;
    size_t used;
    uint64_t totalCount;
    uint64_t totalBytes;
} HelixRttiHistTable;

static size_t histHashPtr(const Rtti *rtti) {
    uint64_t x = (uint64_t)(uintptr_t)rtti;
    x ^= x >> 33;
    x *= 0xFF51AFD7ED558CCDULL;
    x ^= x >> 33;
    return (size_t)x;
}

static bool histGrow(HelixRttiHistTable *tbl, size_t newCap) {
    HelixRttiHistEntry *next = (HelixRttiHistEntry *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, newCap, sizeof(HelixRttiHistEntry));
    if (next == NULL) {
        return false;
    }
    size_t mask = newCap - 1U;
    for (size_t i = 0U; i < tbl->cap; i++) {
        if (tbl->entries[i].rtti == NULL) {
            continue;
        }
        size_t idx = histHashPtr(tbl->entries[i].rtti) & mask;
        while (next[idx].rtti != NULL) {
            idx = (idx + 1U) & mask;
        }
        next[idx] = tbl->entries[i];
    }
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, tbl->entries,
                        tbl->cap * sizeof(HelixRttiHistEntry));
    tbl->entries = next;
    tbl->cap = newCap;
    return true;
}

static void histRecord(HelixRttiHistTable *tbl, const Rtti *rtti,
                       size_t sizeBytes) {
    if (rtti == NULL) {
        return;
    }
    size_t mask = tbl->cap - 1U;
    size_t idx = histHashPtr(rtti) & mask;
    while (tbl->entries[idx].rtti != NULL && tbl->entries[idx].rtti != rtti) {
        idx = (idx + 1U) & mask;
    }
    if (tbl->entries[idx].rtti == NULL) {
        if (UNLIKELY((tbl->used + 1U) * 10U >= tbl->cap * 7U)) {
            if (!histGrow(tbl, tbl->cap * 2U)) {
                return;
            }
            mask = tbl->cap - 1U;
            idx = histHashPtr(rtti) & mask;
            while (tbl->entries[idx].rtti != NULL &&
                   tbl->entries[idx].rtti != rtti) {
                idx = (idx + 1U) & mask;
            }
        }
        tbl->entries[idx].rtti = rtti;
        tbl->used++;
    }
    tbl->entries[idx].count++;
    tbl->entries[idx].bytes += (uint64_t)sizeBytes;
    tbl->totalCount++;
    tbl->totalBytes += (uint64_t)sizeBytes;
}

static void histRecordObj(HelixRttiHistTable *tbl, Object *obj) {
    uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
    if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
        return;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    size_t sz = HelixObject_SizeFromHeader(obj, h);
    histRecord(tbl, rtti, sz);
}

static bool histAnchorCb(Object *obj, uintptr_t header, size_t sizeBytes,
                         void *rawCtx) {
    (void)obj;
    if (UNLIKELY(header == 0U || HelixObject_IsForwardedWord(header))) {
        return true;
    }
    histRecord((HelixRttiHistTable *)rawCtx, HelixObject_RttiFromHeader(header),
               sizeBytes);
    return true;
}

static int histCompareDesc(const void *a, const void *b) {
    const HelixRttiHistEntry *ea = (const HelixRttiHistEntry *)a;
    const HelixRttiHistEntry *eb = (const HelixRttiHistEntry *)b;
    if (ea->bytes != eb->bytes) {
        return (ea->bytes < eb->bytes) ? 1 : -1;
    }
    if (ea->count != eb->count) {
        return (ea->count < eb->count) ? 1 : -1;
    }
    uintptr_t pa = (uintptr_t)ea->rtti;
    uintptr_t pb = (uintptr_t)eb->rtti;
    return (pa < pb) ? -1 : ((pa > pb) ? 1 : 0);
}

void HelixVerify_PrintRttiHistogramSTW(HelixHeap *heap, const char *phaseName) {
    if (UNLIKELY(heap == NULL)) {
        return;
    }
    uint32_t topN =
        atomic_load_explicit(&heap->histogramTopN, memory_order_relaxed);
    if (LIKELY(topN == 0U)) {
        return;
    }

    HelixRttiHistTable tbl = {0};
    tbl.cap = 1024U;
    tbl.entries = (HelixRttiHistEntry *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, tbl.cap,
        sizeof(HelixRttiHistEntry));
    if (tbl.entries == NULL) {
        return;
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    for (uint32_t rIdx = 0U; rIdx < committed; rIdx++) {
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        if (top <= base) {
            continue;
        }
        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        if (st == HELIX_REGION_HUMONGOUS_START) {
            Object *hObj = (Object *)base;
            size_t hg = HelixHeap_GranuleIndex(heap, base);
            if (base >= tams || HelixBitmap_Test(&heap->liveBitmap, hg)) {
                histRecordObj(&tbl, hObj);
            }
            continue;
        }

        uintptr_t preEnd = top < tams ? top : tams;
        if (preEnd < base) {
            preEnd = base;
        }
        if (preEnd > base) {
            size_t gCur = HelixHeap_GranuleIndex(heap, base);
            size_t gPreEnd = HelixHeap_GranuleIndex(heap, preEnd);
            size_t found = 0U;
            while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gPreEnd,
                                           &found)) {
                histRecordObj(&tbl,
                              (Object *)HelixHeap_AddrForGranule(heap, found));
                gCur = found + 1U;
            }
        }

        if (preEnd < top) {
            uint8_t bmState =
                atomic_load_explicit(&r->bitmapState, memory_order_acquire);
            if (bmState == HELIX_BM_FULL) {
                size_t gCur = HelixHeap_GranuleIndex(heap, preEnd);
                size_t gEnd = HelixHeap_GranuleIndex(heap, top);
                size_t found = 0U;
                while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                               &found)) {
                    histRecordObj(
                        &tbl, (Object *)HelixHeap_AddrForGranule(heap, found));
                    gCur = found + 1U;
                }
            } else {
                walkAnchorOnlyPostTamsObjects(heap, base, preEnd, top,
                                              histAnchorCb, &tbl);
            }
        }
    }

    HelixRttiHistEntry *dense = NULL;
    if (tbl.used > 0U) {
        dense = (HelixRttiHistEntry *)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, tbl.used * sizeof(*dense));
    }
    if (dense != NULL) {
        size_t n = 0U;
        for (size_t i = 0U; i < tbl.cap; i++) {
            if (tbl.entries[i].rtti != NULL) {
                dense[n++] = tbl.entries[i];
            }
        }
        qsort(dense, n, sizeof(*dense), histCompareDesc);
        size_t show = n < (size_t)topN ? n : (size_t)topN;
        fprintf(stderr,
                "[Helix GC|HISTOGRAM %s] classes=%zu liveObjs=%llu "
                "liveBytes=%llu (top %zu)\n",
                phaseName != NULL ? phaseName : "STW", n,
                (unsigned long long)tbl.totalCount,
                (unsigned long long)tbl.totalBytes, show);
        for (size_t i = 0U; i < show; i++) {
            char name[96];
            formatRttiClassName(dense[i].rtti, name, sizeof(name));
            double pct =
                tbl.totalBytes > 0ULL
                    ? (100.0 * (double)dense[i].bytes / (double)tbl.totalBytes)
                    : 0.0;
            fprintf(stderr, "  #%2zu %10llu objs %12llu B (%5.1f%%)  %s\n",
                    i + 1U, (unsigned long long)dense[i].count,
                    (unsigned long long)dense[i].bytes, pct, name);
        }
        fflush(stderr);
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, dense,
                            tbl.used * sizeof(*dense));
        atomic_fetch_add_explicit(&heap->histogramPrints, 1ULL,
                                  memory_order_relaxed);
    }
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, tbl.entries,
                        tbl.cap * sizeof(HelixRttiHistEntry));
}

// =============================================================================
// Unique-Stack Deduplicating Stress Mode (`GC_HELIX_STRESS=unique_stack`)
// =============================================================================
static inline uint64_t verifyFnvMix64(uint64_t h, uintptr_t v) {
    h ^= (uint64_t)v;
    h *= 1099511628211ULL;
    return h;
}

NOINLINE NO_SANITIZE uint64_t
HelixVerify_HashCurrentStack(uint32_t maxFrames, uintptr_t callerSite) {
    if (maxFrames == 0U) {
        maxFrames = 1U;
    } else if (maxFrames > 16U) {
        maxFrames = 16U;
    }
    uint64_t h = 14695981039346656037ULL;
    if (callerSite != 0U) {
        h = verifyFnvMix64(h, callerSite);
    }
#if defined(_MSC_VER)
    h = verifyFnvMix64(h, (uintptr_t)_ReturnAddress());
#elif defined(__GNUC__) || defined(__clang__)
    h = verifyFnvMix64(h, (uintptr_t)__builtin_return_address(0));
#if defined(__aarch64__) || defined(__APPLE__) || !defined(__OPTIMIZE__)
    // Walk the ABI-guaranteed `{nextFp, retAddr}` chain on ARM64 / Apple
    // Darwin / unoptimized builds; on Linux x86_64 `-O2` where
    // `-fomit-frame-pointer` may repurpose `rbp`, rely on the caller-supplied
    // `callerSite` from `scalanative_GC_yield` instead of reading arbitrary
    // stack words.
    MutatorThread *self = HelixMutatorThread_Current();
    uintptr_t highBound = (self != NULL && self->stackBottom != NULL)
                              ? (uintptr_t)self->stackBottom
                              : (uintptr_t)currentThreadInfo.stackBottom;
    uintptr_t fp = (uintptr_t)__builtin_frame_address(0);
    if (fp != 0U && highBound > fp && (highBound - fp) <= (8U << 20)) {
        uintptr_t maxWalk = fp + (256U << 10);
        if (highBound > maxWalk) {
            highBound = maxWalk;
        }
        uintptr_t minFp = fp;
        for (uint32_t f = 0U; f < maxFrames; f++) {
            if (fp < minFp || fp > highBound ||
                (highBound - fp) < (2U * sizeof(uintptr_t)) ||
                (fp & (sizeof(uintptr_t) - 1U)) != 0U) {
                break;
            }
            uintptr_t pair[2];
            HELIX_NOSAN_LOAD_WORDS(pair, (const void *)fp, 2U);
            uintptr_t nextFp = pair[0];
            uintptr_t retAddr = pair[1];
            if (retAddr < 4096U || (retAddr >= fp && retAddr <= highBound)) {
                break;
            }
            h = verifyFnvMix64(h, retAddr);
            if (nextFp <= fp || (nextFp - fp) > 65536U) {
                break;
            }
            minFp = fp + 1U;
            fp = nextFp;
        }
    }
#endif
#else
    uintptr_t spHint = (uintptr_t)&maxFrames;
    h = verifyFnvMix64(h, spHint >> 4);
#endif
    return h == 0ULL ? 1ULL : h;
}

bool HelixVerify_RecordStackFingerprint(HelixHeap *heap, uint64_t fingerprint) {
    if (heap == NULL ||
        atomic_load_explicit(&heap->stressMode, memory_order_acquire) !=
            (uint8_t)HELIX_STRESS_UNIQUE_STACK) {
        return false;
    }
    _Atomic(uint64_t) *table = (_Atomic(uint64_t) *)atomic_load_explicit(
        &heap->stressUniqueTable, memory_order_acquire);
    if (table == NULL) {
        return false;
    }
    if (fingerprint == 0ULL) {
        fingerprint = 1ULL;
    }
    uint32_t mask = HELIX_STRESS_UNIQUE_CAP - 1U;
    uint32_t idx = (uint32_t)((fingerprint ^ (fingerprint >> 32)) & mask);
    for (uint32_t p = 0U; p < HELIX_STRESS_UNIQUE_MAX_PROBE; p++) {
        uint32_t slot = (idx + p) & mask;
        uint64_t cur = atomic_load_explicit(&table[slot], memory_order_relaxed);
        if (cur == fingerprint) {
            atomic_fetch_add_explicit(&heap->stressUniqueSkipped, 1ULL,
                                      memory_order_relaxed);
            return false;
        }
        if (cur == 0ULL) {
            uint64_t expected = 0ULL;
            if (atomic_compare_exchange_strong_explicit(
                    &table[slot], &expected, fingerprint, memory_order_acq_rel,
                    memory_order_relaxed)) {
                atomic_fetch_add_explicit(&heap->stressUniqueOccupied, 1U,
                                          memory_order_relaxed);
                return true;
            }
            if (expected == fingerprint) {
                atomic_fetch_add_explicit(&heap->stressUniqueSkipped, 1ULL,
                                          memory_order_relaxed);
                return false;
            }
        }
    }
    // Probe window saturated: treat as seen without blocking or malloc.
    atomic_fetch_add_explicit(&heap->stressUniqueSkipped, 1ULL,
                              memory_order_relaxed);
    return false;
}

SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, bool, g_inStressSafepoint,
                       false);
#define g_inStressSafepoint SN_THREAD_LOCAL(g_inStressSafepoint)

NOINLINE void HelixVerify_OnSafepointSlow(HelixHeap *heap,
                                          uintptr_t callerSite) {
    if (heap == NULL || UNLIKELY(!heap->initialized) || g_inStressSafepoint) {
        return;
    }
    if (atomic_load_explicit(&heap->stressMode, memory_order_acquire) !=
        (uint8_t)HELIX_STRESS_UNIQUE_STACK) {
        return;
    }
    MutatorThread *self = HelixMutatorThread_Current();
    if (self == NULL ||
        atomic_load_explicit(&self->state, memory_order_relaxed) !=
            GC_MutatorThreadState_Managed) {
        return;
    }
    g_inStressSafepoint = true;
    uint64_t fp = HelixVerify_HashCurrentStack(16U, callerSite);
    if (HelixVerify_RecordStackFingerprint(heap, fp)) {
        uint64_t trig = atomic_fetch_add_explicit(&heap->stressUniqueTriggers,
                                                  1ULL, memory_order_relaxed) +
                        1ULL;
        bool wantOld = ((trig & 3ULL) == 0ULL);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        // Never spawn threads or block on `bgLock` during lazy coordinator
        // init from an arbitrary yieldpoint: if the background coordinator is
        // already running (started eagerly by `SetStressMode` or first GC) and
        // no STW is pending, request async GC (locks `bgLock` briefly);
        // otherwise yield safely.
        if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                  memory_order_acquire) &&
            atomic_load_explicit(&heap->bgInitState, memory_order_acquire) ==
                HELIX_BG_RUNNING) {
            HelixHeap_RequestAsyncGC(heap, true, wantOld);
        }
#else
        if (!atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
            (void)HelixCollector_CollectYoung(heap, true);
            if (wantOld) {
                (void)HelixCollector_CollectOld(heap, true);
            }
        }
#endif
    }
    g_inStressSafepoint = false;
}

void HelixVerify_SetExplainRegion(HelixHeap *heap, uint32_t regionId) {
    if (heap == NULL) {
        return;
    }
    if (regionId >= heap->maxRegions) {
        regionId = UINT32_MAX;
    }
    atomic_store_explicit(&heap->explainRegionId, regionId,
                          memory_order_release);
}

#if defined(SCALANATIVE_GC_HELIX_NO_MMU)

void HelixVerify_MaybeExplainConfiguredRegionSTW(HelixHeap *heap,
                                                 const char *phaseName) {
    (void)heap;
    (void)phaseName;
}

size_t HelixVerify_ExplainRetention(HelixHeap *heap, const void *targetAddr,
                                    size_t targetSize, char *outBuf,
                                    size_t outBufSize) {
    (void)heap;
    (void)targetAddr;
    (void)targetSize;
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    return 0U;
}

size_t HelixVerify_ExplainRegionRetention(HelixHeap *heap, uint32_t regionId,
                                          char *outBuf, size_t outBufSize) {
    (void)heap;
    (void)regionId;
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    return 0U;
}

#else

// =============================================================================
// On-Demand Retention & Pin Forensics Explainer
// =============================================================================
#define HELIX_EXPLAIN_MAX_HITS_PRINTED 24U

typedef struct ExplainRetentionCtx {
    HelixHeap *heap;
    uint32_t committed;
    uintptr_t targetLo;
    uintptr_t targetHi;
    uintptr_t objLo;
    uintptr_t objHi;
    Object *targetObj;
    Object *curParent;
    char *buf;
    size_t cap;
    size_t len;
    size_t hitCount;
    size_t printedHits;
} ExplainRetentionCtx;

static void explainAppendf(ExplainRetentionCtx *ectx, const char *fmt, ...) {
    if (ectx->buf == NULL || ectx->cap == 0U || ectx->len + 1U >= ectx->cap) {
        return;
    }
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(ectx->buf + ectx->len, ectx->cap - ectx->len, fmt, ap);
    va_end(ap);
    if (n > 0) {
        size_t adv = (size_t)n;
        if (ectx->len + adv >= ectx->cap) {
            ectx->len = ectx->cap - 1U;
        } else {
            ectx->len += adv;
        }
    }
}

static const char *explainRegionStateName(HelixRegionState st) {
    switch (st) {
    case HELIX_REGION_FREE:
        return "FREE";
    case HELIX_REGION_YOUNG:
        return "YOUNG";
    case HELIX_REGION_YOUNG_SURVIVOR:
        return "YOUNG_SURVIVOR";
    case HELIX_REGION_OLD:
        return "OLD";
    case HELIX_REGION_HUMONGOUS_START:
        return "HUMONGOUS_START";
    case HELIX_REGION_HUMONGOUS_CONT:
        return "HUMONGOUS_CONT";
    case HELIX_REGION_RECLAIMING:
        return "RECLAIMING";
    case HELIX_REGION_RESERVED:
        return "RESERVED";
    default:
        return "UNKNOWN";
    }
}

static inline bool explainMatchesAddr(const ExplainRetentionCtx *ectx,
                                      uintptr_t addr) {
    if (addr >= ectx->targetLo && addr < ectx->targetHi) {
        return true;
    }
    if (ectx->objHi > ectx->objLo && addr >= ectx->objLo &&
        addr < ectx->objHi) {
        return true;
    }
    return false;
}

static bool explainIsAsanPoisoned(uintptr_t slotAddr) {
#if HELIX_ASAN_ACTIVE
    return slotAddr != 0U &&
           __asan_address_is_poisoned((const void *)slotAddr) != 0;
#else
    (void)slotAddr;
    return false;
#endif
}

static NOINLINE void explainRecordRootHit(ExplainRetentionCtx *ectx,
                                          const char *kind, uint32_t threadIdx,
                                          uintptr_t slotAddr,
                                          uintptr_t stackBase, uintptr_t val,
                                          bool checkStackRedzone) {
    ectx->hitCount++;
    if (ectx->printedHits >= HELIX_EXPLAIN_MAX_HITS_PRINTED) {
        return;
    }
    ectx->printedHits++;
    bool redzone = checkStackRedzone && explainIsAsanPoisoned(slotAddr);
    uintptr_t refBase =
        ectx->objHi > ectx->objLo ? ectx->objLo : ectx->targetLo;
    unsigned long long interiorOff =
        val >= refBase ? (unsigned long long)(val - refBase) : 0ULL;
    if (threadIdx != UINT32_MAX) {
        unsigned long long spOff =
            slotAddr >= stackBase ? (unsigned long long)(slotAddr - stackBase)
                                  : 0ULL;
        explainAppendf(
            ectx,
            "  [HIT #%zu] %s thread#%u slot=0x%llx (+0x%llx) -> ptr=0x%llx%s"
            "%s\n",
            ectx->hitCount, kind, (unsigned)threadIdx,
            (unsigned long long)slotAddr, spOff, (unsigned long long)val,
            interiorOff > 0ULL ? " (interior)" : "",
            redzone ? " [ASAN_STACK_REDZONE]" : "");
    } else {
        explainAppendf(ectx, "  [HIT #%zu] %s slot=0x%llx -> ptr=0x%llx%s%s\n",
                       ectx->hitCount, kind, (unsigned long long)slotAddr,
                       (unsigned long long)val,
                       interiorOff > 0ULL ? " (interior)" : "",
                       redzone ? " [ASAN_POISONED]" : "");
    }
}

static NOINLINE NO_SANITIZE void
explainScanConservativeRange(ExplainRetentionCtx *ectx, const char *kind,
                             uint32_t threadIdx, uintptr_t lo, uintptr_t hi,
                             size_t stride, bool checkStackRedzone,
                             bool checkCompressedHalves) {
    if (hi <= lo || stride == 0U) {
        return;
    }
#ifndef SCALANATIVE_HELIX_COMPRESSED_REFS
    (void)checkCompressedHalves;
#endif
    for (uintptr_t cur = lo; cur + sizeof(uintptr_t) <= hi; cur += stride) {
        uintptr_t val = 0U;
        HELIX_NOSAN_COPY_BYTES(&val, (const void *)cur, sizeof(uintptr_t));
        if (explainMatchesAddr(ectx, val)) {
            explainRecordRootHit(ectx, kind, threadIdx, cur, lo, val,
                                 checkStackRedzone);
        }
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
        if (checkCompressedHalves) {
            const uintptr_t decBase = scalanative_GC_helix_heap_decode_base;
            uint32_t lo32 = (uint32_t)val;
            uint32_t hi32 = (uint32_t)(val >> 32U);
            if (lo32 >= HELIX_COMPRESSED_HEAP_MIN_ENC &&
                lo32 < HELIX_COMPRESSED_STATIC_TAG) {
                uintptr_t d0 =
                    decBase + ((uintptr_t)lo32 << HELIX_COMPRESSED_SHIFT);
                if (explainMatchesAddr(ectx, d0)) {
                    explainRecordRootHit(ectx, kind, threadIdx, cur, lo, d0,
                                         false);
                }
            }
            if (hi32 >= HELIX_COMPRESSED_HEAP_MIN_ENC &&
                hi32 < HELIX_COMPRESSED_STATIC_TAG) {
                uintptr_t d1 =
                    decBase + ((uintptr_t)hi32 << HELIX_COMPRESSED_SHIFT);
                if (explainMatchesAddr(ectx, d1)) {
                    explainRecordRootHit(ectx, kind, threadIdx, cur + 4U, lo,
                                         d1, false);
                }
            }
        }
#endif
    }
}

static NO_SANITIZE void explainDynamicRootAdapter(void *rawCtx, void *low,
                                                  void *high) {
    ExplainRetentionCtx *ectx = (ExplainRetentionCtx *)rawCtx;
    if (high <= low) {
        return;
    }
    const uintptr_t alignMask = ~(sizeof(uintptr_t) - 1U);
    uintptr_t lo = (uintptr_t)low & alignMask;
    uintptr_t hi = (uintptr_t)high & alignMask;
    explainScanConservativeRange(ectx, "ROOT_DYNAMIC_HOOK", UINT32_MAX, lo, hi,
                                 sizeof(uintptr_t), false, false);
}

static void explainStableRefCb(HelixHeap *heap, Object *obj, void *rawCtx) {
    (void)heap;
    ExplainRetentionCtx *ectx = (ExplainRetentionCtx *)rawCtx;
    uintptr_t val = (uintptr_t)obj;
    if (explainMatchesAddr(ectx, val)) {
        explainRecordRootHit(ectx, "ROOT_STABLE_REF", UINT32_MAX, 0U, 0U, val,
                             false);
    }
}

static void explainHeapSlotVisitor(HelixHeap *heap, void *slot, bool isWideSlot,
                                   Object *owner, void *rawCtx) {
    ExplainRetentionCtx *ectx = (ExplainRetentionCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWideSlot, memory_order_relaxed);
    if (val == 0U || !explainMatchesAddr(ectx, val)) {
        return;
    }
    ectx->hitCount++;
    if (ectx->printedHits >= HELIX_EXPLAIN_MAX_HITS_PRINTED) {
        return;
    }
    ectx->printedHits++;
    uint32_t srcR = HelixHeap_RegionIndex(heap, (uintptr_t)owner);
    HelixRegion *sr = &heap->regions[srcR];
    HelixRegionState srcSt = (HelixRegionState)atomic_load_explicit(
        &sr->state, memory_order_relaxed);
    uintptr_t oh = HelixObject_LoadHeaderRelaxed(owner);
    Rtti *rtti = (oh != 0U && !HelixObject_IsForwardedWord(oh))
                     ? HelixObject_RttiFromHeader(oh)
                     : NULL;
    char clsName[96];
    formatRttiClassName(rtti, clsName, sizeof(clsName));
    unsigned long long slotOff =
        (uintptr_t)slot >= (uintptr_t)owner
            ? (unsigned long long)((uintptr_t)slot - (uintptr_t)owner)
            : 0ULL;
    uintptr_t tams = atomic_load_explicit(&sr->tams, memory_order_relaxed);
    bool parentLive =
        ((uintptr_t)owner >= tams) ||
        (HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL &&
         HelixBitmap_Test(&heap->liveBitmap,
                          HelixHeap_GranuleIndex(heap, (uintptr_t)owner)));
    explainAppendf(
        ectx,
        "  [HIT #%zu] HEAP_REF parent=0x%llx (region=%u %s, class=%s, "
        "fieldOff=+%llu, markedOrPostTams=%d) -> 0x%llx\n",
        ectx->hitCount, (unsigned long long)(uintptr_t)owner, (unsigned)srcR,
        explainRegionStateName(srcSt), clsName, slotOff, parentLive ? 1 : 0,
        (unsigned long long)val);
}

static void explainSpecialConservativeCb(HelixHeap *heap, Object *target,
                                         void *rawCtx) {
    ExplainRetentionCtx *ectx = (ExplainRetentionCtx *)rawCtx;
    uintptr_t val = (uintptr_t)target;
    if (val == 0U || !explainMatchesAddr(ectx, val)) {
        return;
    }
    Object *owner = ectx->curParent;
    if (owner == NULL || owner == ectx->targetObj) {
        return;
    }
    ectx->hitCount++;
    if (ectx->printedHits >= HELIX_EXPLAIN_MAX_HITS_PRINTED) {
        return;
    }
    ectx->printedHits++;
    uint32_t srcR = HelixHeap_RegionIndex(heap, (uintptr_t)owner);
    HelixRegion *sr = &heap->regions[srcR];
    HelixRegionState srcSt = (HelixRegionState)atomic_load_explicit(
        &sr->state, memory_order_relaxed);
    uintptr_t oh = HelixObject_LoadHeaderRelaxed(owner);
    Rtti *rtti = (oh != 0U && !HelixObject_IsForwardedWord(oh))
                     ? HelixObject_RttiFromHeader(oh)
                     : NULL;
    char clsName[96];
    formatRttiClassName(rtti, clsName, sizeof(clsName));
    explainAppendf(
        ectx,
        "  [HIT #%zu] HEAP_SPECIAL_OR_VT_STACK owner=0x%llx (region=%u %s, "
        "class=%s) -> 0x%llx\n",
        ectx->hitCount, (unsigned long long)(uintptr_t)owner, (unsigned)srcR,
        explainRegionStateName(srcSt), clsName, (unsigned long long)val);
}

static void explainInspectParentObject(ExplainRetentionCtx *ectx, Object *obj) {
    if (obj == NULL || obj == ectx->targetObj) {
        return;
    }
    uintptr_t addr = (uintptr_t)obj;
    if (addr >= ectx->targetLo && addr < ectx->targetHi) {
        return;
    }
    uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
    if (h == 0U || HelixObject_IsForwardedWord(h)) {
        return;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (HelixObject_IsPointerFree(rtti) &&
        !HelixObject_IsSpecialTracked(rtti)) {
        return;
    }
    ectx->curParent = obj;
    visitObjectPreciseSlotsRange(ectx->heap, obj, 0U, UINTPTR_MAX, true,
                                 HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                 explainHeapSlotVisitor, ectx);
    helix_scanObjectConservativeFields(
        ectx->heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/true,
        /*skipAboveTams=*/false, HELIX_ROOT_FILTER_ALL, -1,
        explainSpecialConservativeCb, ectx);
    ectx->curParent = NULL;
}

static bool explainAnchorParentCb(Object *obj, uintptr_t header,
                                  size_t sizeBytes, void *rawCtx) {
    (void)sizeBytes;
    if (header != 0U && !HelixObject_IsForwardedWord(header)) {
        explainInspectParentObject((ExplainRetentionCtx *)rawCtx, obj);
    }
    return true;
}

#ifdef SN_ASAN
typedef struct ExplainAsanFakeCtx {
    ExplainRetentionCtx *ectx;
    uint32_t threadIdx;
} ExplainAsanFakeCtx;

static NOINLINE NO_SANITIZE void
explainAsanFakeFrameAdapter(void *rawCtx, void *low, void *high) {
    ExplainAsanFakeCtx *fctx = (ExplainAsanFakeCtx *)rawCtx;
    if (high <= low) {
        return;
    }
    uintptr_t cur = ((uintptr_t)low + (sizeof(uintptr_t) - 1U)) &
                    ~(uintptr_t)(sizeof(uintptr_t) - 1U);
    uintptr_t end = (uintptr_t)high & ~(uintptr_t)(sizeof(uintptr_t) - 1U);
    while (cur < end) {
        if (!__asan_address_is_poisoned((const void *)cur)) {
            explainScanConservativeRange(
                fctx->ectx, "ROOT_THREAD_ASAN_FAKESTACK", fctx->threadIdx, cur,
                cur + sizeof(uintptr_t), sizeof(uintptr_t), false, false);
        }
        cur += sizeof(uintptr_t);
    }
}

static NOINLINE NO_SANITIZE void
explainScanAsanFakeFrames(ExplainRetentionCtx *ectx, uint32_t threadIdx,
                          void *low, void *high, void *asanFakeStack) {
    if (asanFakeStack == NULL || high <= low) {
        return;
    }
    ExplainAsanFakeCtx fctx = {ectx, threadIdx};
    AsanFakeStack_scanFrames(explainAsanFakeFrameAdapter, &fctx, low, high,
                             asanFakeStack);
}
#endif

static HELIX_COLD
    size_t helixExplainRetentionSTW(HelixHeap *heap, uintptr_t queryLo,
                                    size_t querySize, const char *phaseLabel,
                                    char *outBuf, size_t outBufSize) {
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uintptr_t commEnd =
        heap->heapBase + ((size_t)committed << heap->regionShift);
    ExplainRetentionCtx ectx;
    memset(&ectx, 0, sizeof(ectx));
    ectx.heap = heap;
    ectx.committed = committed;
    ectx.buf = outBuf;
    ectx.cap = outBufSize;

    if (queryLo < heap->heapBase || queryLo >= commEnd) {
        explainAppendf(&ectx,
                       "[Helix Forensics] addr=0x%llx is outside committed "
                       "heap [0x%llx..0x%llx)\n",
                       (unsigned long long)queryLo,
                       (unsigned long long)heap->heapBase,
                       (unsigned long long)commEnd);
        return 0U;
    }

    size_t effSize = querySize > 0U ? querySize : 1U;
    uintptr_t queryHi =
        (effSize > (size_t)(commEnd - queryLo)) ? commEnd : (queryLo + effSize);
    ectx.targetLo = queryLo;
    ectx.targetHi = queryHi;

    uint32_t rIdx = HelixHeap_RegionIndex(heap, queryLo);
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (st == HELIX_REGION_HUMONGOUS_CONT) {
        while (rIdx > 0U && atomic_load_explicit(&heap->regions[rIdx].state,
                                                 memory_order_relaxed) ==
                                HELIX_REGION_HUMONGOUS_CONT) {
            rIdx--;
        }
        r = &heap->regions[rIdx];
        st = (HelixRegionState)atomic_load_explicit(&r->state,
                                                    memory_order_relaxed);
    }

    uintptr_t rBase = HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t rTop = atomic_load_explicit(&r->top, memory_order_relaxed);
    uintptr_t rTams = atomic_load_explicit(&r->tams, memory_order_relaxed);
    uint32_t permPins = (uint32_t)atomic_load_explicit(&r->permanentPinCount,
                                                       memory_order_relaxed);
    uint32_t transPins =
        atomic_load_explicit(&r->transientPinCount, memory_order_relaxed);
    uint32_t cycPins =
        (uint32_t)atomic_load_explicit(&r->cyclePinned, memory_order_relaxed);
    uint32_t rFlags =
        atomic_load_explicit(&r->regionFlags, memory_order_relaxed);
    size_t liveBytes =
        atomic_load_explicit(&r->liveBytes, memory_order_relaxed);
    int32_t grpId = atomic_load_explicit(&r->groupId, memory_order_relaxed);
    uint8_t age = atomic_load_explicit(&r->age, memory_order_relaxed);

    if (querySize == 0U && !HelixRegion_IsInactiveState(st) &&
        st != HELIX_REGION_RESERVED && queryLo < rTop) {
        Object *containing = HelixHeap_FindObjectContainingSTW(heap, queryLo);
        if (containing != NULL) {
            uintptr_t oh = HelixObject_LoadHeaderRelaxed(containing);
            if (oh != 0U && !HelixObject_IsForwardedWord(oh)) {
                size_t osz = HelixObject_SizeFromHeader(containing, oh);
                ectx.targetObj = containing;
                ectx.objLo = (uintptr_t)containing;
                ectx.objHi = (uintptr_t)containing + osz;
            }
        }
    }

    explainAppendf(
        &ectx,
        "[Helix Forensics%s%s] target=[0x%llx..0x%llx) region=%u state=%s "
        "age=%u group=%d base=0x%llx top=0x%llx tams=0x%llx liveBytes=%zu "
        "pins=(perm=%u,transient=%u,cycle=0x%x) flags=0x%x\n",
        phaseLabel != NULL ? " " : "", phaseLabel != NULL ? phaseLabel : "",
        (unsigned long long)ectx.targetLo, (unsigned long long)ectx.targetHi,
        (unsigned)rIdx, explainRegionStateName(st), (unsigned)age, (int)grpId,
        (unsigned long long)rBase, (unsigned long long)rTop,
        (unsigned long long)rTams, liveBytes, permPins, transPins, cycPins,
        rFlags);

    if (ectx.targetObj != NULL) {
        uintptr_t oh = HelixObject_LoadHeaderRelaxed(ectx.targetObj);
        Rtti *ortti = HelixObject_RttiFromHeader(oh);
        char ocls[96];
        formatRttiClassName(ortti, ocls, sizeof(ocls));
        size_t og = HelixHeap_GranuleIndex(heap, ectx.objLo);
        int allocBit = (int)HelixBitmap_Test(&heap->allocBitmap, og);
        int liveBit =
            (HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL)
                ? (int)HelixBitmap_Test(&heap->liveBitmap, og)
                : 0;
        int pinBit = (int)HelixBitmap_Test(&heap->pinBitmap, og);
        explainAppendf(
            &ectx,
            "  object=0x%llx size=%llu class=%s bitmaps=(alloc=%d,live=%d,"
            "pin=%d,postTams=%d)\n",
            (unsigned long long)ectx.objLo,
            (unsigned long long)(ectx.objHi - ectx.objLo), ocls, allocBit,
            liveBit, pinBit, ectx.objLo >= rTams ? 1 : 0);
        if (pinBit != 0) {
            ectx.hitCount++;
            ectx.printedHits++;
            explainAppendf(
                &ectx,
                "  [HIT #%zu] PIN_BITMAP object=0x%llx is permanently pinned "
                "(Immortal / BlobArray)\n",
                ectx.hitCount, (unsigned long long)ectx.objLo);
        }
    }
    if (transPins > 0U) {
        ectx.hitCount++;
        ectx.printedHits++;
        explainAppendf(
            &ectx,
            "  [HIT #%zu] SCOPED_TRANSIENT_PIN region=%u has transientPinCount="
            "%u (active scalanative_GC_pin_scoped)\n",
            ectx.hitCount, (unsigned)rIdx, transPins);
    }

    // 1. Scan mutator thread stacks, saved registers, altStack, and TLS slots.
    uint32_t tIdx = 0U;
    HelixMutatorThreads_ForEach(thread) {
        if (!atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
            HelixThreadStackExtent extents[2];
            const void *regs = NULL;
            size_t regBytes = 0U;
            size_t regStride = sizeof(uintptr_t);
            void *altStack = NULL;
            size_t altBytes = 0U;
            int nExt = HelixRoots_GetThreadScanRanges(thread, extents, &regs,
                                                      &regBytes, &regStride,
                                                      &altStack, &altBytes);
#ifdef SN_ASAN
            void *asanFakeStack = HelixMutatorThread_LoadAsanFakeStack(thread);
#endif
            for (int i = 0; i < nExt; i++) {
                explainScanConservativeRange(&ectx, "ROOT_THREAD_STACK", tIdx,
                                             extents[i].lo, extents[i].hi,
                                             sizeof(uintptr_t), true, false);
#ifdef SN_ASAN
                explainScanAsanFakeFrames(&ectx, tIdx, (void *)extents[i].lo,
                                          (void *)extents[i].hi, asanFakeStack);
#endif
            }
            if (regs != NULL && regBytes >= sizeof(uintptr_t)) {
                explainScanConservativeRange(
                    &ectx, "ROOT_THREAD_REG", tIdx, (uintptr_t)regs,
                    (uintptr_t)regs + regBytes, regStride, false, false);
#ifdef SN_ASAN
                explainScanAsanFakeFrames(&ectx, tIdx, (void *)regs,
                                          (char *)regs + regBytes,
                                          asanFakeStack);
#endif
            }
            if (altStack != NULL && altBytes >= sizeof(uintptr_t)) {
                explainScanConservativeRange(&ectx, "ROOT_SIGNAL_ALTSTACK",
                                             tIdx, (uintptr_t)altStack,
                                             (uintptr_t)altStack + altBytes,
                                             sizeof(uintptr_t), false, false);
#ifdef SN_ASAN
                explainScanAsanFakeFrames(&ectx, tIdx, altStack,
                                          (char *)altStack + altBytes,
                                          asanFakeStack);
#endif
            }
            for (int s = 0; s < 3; s++) {
                if (thread->tlsSlots[s] != NULL) {
                    uintptr_t val = *(uintptr_t *)thread->tlsSlots[s];
                    if (explainMatchesAddr(&ectx, val)) {
                        explainRecordRootHit(&ectx, "ROOT_THREAD_TLS", tIdx,
                                             (uintptr_t)thread->tlsSlots[s],
                                             (uintptr_t)thread->tlsSlots[s],
                                             val, false);
                    }
                }
            }
        }
        tIdx++;
    }

    // 2. Scan customRoots (__sn_globals, runtimeClassPool, Zone, add_roots).
    const SNStaticSection *globalsSec = scalanative_static_globals_section();
    mutex_lock(&heap->customRoots.lock);
    for (HelixRootNode *it = heap->customRoots.head; it != NULL;
         it = it->next) {
        if (it->high <= it->low) {
            continue;
        }
        uintptr_t lo = (uintptr_t)it->low;
        uintptr_t hi = (uintptr_t)it->high;
        bool isGlobals =
            (globalsSec != NULL && lo >= (uintptr_t)globalsSec->start &&
             hi <= (uintptr_t)globalsSec->end);
        bool isZone = ((it->flags & HELIX_ROOT_FLAG_ZONE_ARENA) != 0U);
        const char *tag = isGlobals
                              ? "ROOT_STATIC_GLOBALS"
                              : (isZone ? "ROOT_ZONE_ARENA" : "ROOT_CUSTOM");
        explainScanConservativeRange(&ectx, tag, UINT32_MAX, lo, hi,
                                     sizeof(uintptr_t), false, !isGlobals);
    }
    mutex_unlock(&heap->customRoots.lock);

    // 3. Scan GCHooks dynamic roots & movable StableRef handles.
    GCHooks_scanDynamicRoots(explainDynamicRootAdapter, &ectx);
    HelixStableRef_VisitRootsSTW(heap, explainStableRefCb, &ectx);

    // 4. Scan active heap objects (precise slots + conservative/VT payloads).
    for (uint32_t i = 0U; i < committed; i++) {
        HelixRegion *sr = &heap->regions[i];
        HelixRegionState sst = (HelixRegionState)atomic_load_explicit(
            &sr->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(sst) || sst == HELIX_REGION_RESERVED ||
            sst == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
        uintptr_t top = atomic_load_explicit(&sr->top, memory_order_relaxed);
        if (top <= base) {
            continue;
        }
        if (sst == HELIX_REGION_HUMONGOUS_START) {
            uintptr_t tams =
                atomic_load_explicit(&sr->tams, memory_order_relaxed);
            size_t hg = HelixHeap_GranuleIndex(heap, base);
            bool liveOrFresh = (base >= tams) ||
                               !atomic_load_explicit(&heap->oldLiveBitmapValid,
                                                     memory_order_relaxed) ||
                               HelixBitmap_Test(&heap->liveBitmap, hg);
            if (liveOrFresh) {
                explainInspectParentObject(&ectx, (Object *)base);
            }
            continue;
        }
        uint8_t bmState =
            atomic_load_explicit(&sr->bitmapState, memory_order_acquire);
        uintptr_t tams = atomic_load_explicit(&sr->tams, memory_order_relaxed);
        bool filterDeadPreTams = atomic_load_explicit(&heap->oldLiveBitmapValid,
                                                      memory_order_relaxed) &&
                                 HelixHeap_HasOldMetadata(heap) &&
                                 heap->liveBitmap.words != NULL;
        if (bmState == HELIX_BM_FULL) {
            size_t gCur = HelixHeap_GranuleIndex(heap, base);
            size_t gEnd = HelixHeap_GranuleIndex(heap, top);
            size_t found = 0U;
            while (HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd,
                                           &found)) {
                uintptr_t objAddr = HelixHeap_AddrForGranule(heap, found);
                if (!filterDeadPreTams || objAddr >= tams ||
                    HelixBitmap_Test(&heap->liveBitmap, found)) {
                    explainInspectParentObject(&ectx, (Object *)objAddr);
                }
                gCur = found + 1U;
            }
        } else {
            uintptr_t preEnd = top < tams ? top : tams;
            if (preEnd < base) {
                preEnd = base;
            }
            if (preEnd > base) {
                const HelixBitmap *bm =
                    filterDeadPreTams ? &heap->liveBitmap : &heap->allocBitmap;
                if (bmState == HELIX_BM_ANCHORS_ONLY && !filterDeadPreTams) {
                    walkAnchorOnlyPostTamsObjects(heap, base, base, preEnd,
                                                  explainAnchorParentCb, &ectx);
                } else {
                    size_t gCur = HelixHeap_GranuleIndex(heap, base);
                    size_t gPre = HelixHeap_GranuleIndex(heap, preEnd);
                    size_t found = 0U;
                    while (HelixBitmap_FindNextSet(bm, gCur, gPre, &found)) {
                        explainInspectParentObject(
                            &ectx,
                            (Object *)HelixHeap_AddrForGranule(heap, found));
                        gCur = found + 1U;
                    }
                }
            }
            if (preEnd < top) {
                walkAnchorOnlyPostTamsObjects(heap, base, preEnd, top,
                                              explainAnchorParentCb, &ectx);
            }
        }
    }

    if (ectx.hitCount == 0U) {
        if (HelixRegion_IsInactiveState(st)) {
            explainAppendf(&ectx,
                           "  verdict: RECLAIMED (region=%u is already %s)\n",
                           (unsigned)rIdx, explainRegionStateName(st));
        } else {
            explainAppendf(
                &ectx,
                "  verdict: 0 retaining roots/pins/parents found "
                "(collectible on next evacuation/reclamation pass, or "
                "inspect collector CSet selection if region survived Full "
                "STW)\n");
        }
    } else if (ectx.hitCount > ectx.printedHits) {
        explainAppendf(&ectx, "  ... (%zu additional hit(s) omitted)\n",
                       ectx.hitCount - ectx.printedHits);
    }
    return ectx.hitCount;
}

void HelixVerify_MaybeExplainConfiguredRegionSTW(HelixHeap *heap,
                                                 const char *phaseName) {
    if (heap == NULL) {
        return;
    }
    uint32_t rId =
        atomic_load_explicit(&heap->explainRegionId, memory_order_relaxed);
    if (LIKELY(rId == UINT32_MAX)) {
        return;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    if (rId >= committed) {
        return;
    }
    HelixRegionState st = (HelixRegionState)atomic_load_explicit(
        &heap->regions[rId].state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED) {
        return;
    }
    char report[4096];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rId);
    (void)helixExplainRetentionSTW(heap, base, heap->regionSize, phaseName,
                                   report, sizeof(report));
    fputs(report, stderr);
    fflush(stderr);
}

typedef struct ExplainCallArgs {
    HelixHeap *heap;
    uintptr_t queryLo;
    size_t querySize;
    char *outBuf;
    size_t outBufSize;
    bool callerManaged;
} ExplainCallArgs;

static size_t explainRunWithWorldStopped(ExplainCallArgs *args) {
    HelixSynchronizer_AcquireBlocking(args->callerManaged);
    size_t hits =
        helixExplainRetentionSTW(args->heap, args->queryLo, args->querySize,
                                 NULL, args->outBuf, args->outBufSize);
    HelixSynchronizer_Release(args->callerManaged);
    return hits;
}

static NOINLINE NO_SANITIZE size_t
explainEnterMutatorBody(MutatorThread *self, ExplainCallArgs *args) {
    intptr_t frameTop = HELIX_CURRENT_FRAME_ADDRESS();
    HelixMutatorThread_CaptureAsanFakeStack(self);
    atomic_store_explicit(&self->gcEntryStackTop, frameTop,
                          memory_order_release);
    size_t hits = explainRunWithWorldStopped(args);
    atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_release);
    return hits;
}

static NOINLINE size_t explainDispatch(HelixHeap *heap, uintptr_t queryLo,
                                       size_t querySize, char *outBuf,
                                       size_t outBufSize) {
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    if (heap == NULL || !heap->initialized || queryLo == 0U) {
        return 0U;
    }
    MutatorThread *self = currentMutatorThread;
    bool callerManaged =
        (self != NULL &&
         atomic_load_explicit(&self->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed);
    ExplainCallArgs args = {heap,   queryLo,    querySize,
                            outBuf, outBufSize, callerManaged};
    if (!callerManaged || atomic_load_explicit(&self->gcEntryStackTop,
                                               memory_order_relaxed) != 0) {
        return explainRunWithWorldStopped(&args);
    }
    SpillCalleeSavedRegisters();
    RegistersCapture(self->gcEntryRegisters);
    size_t hits = explainEnterMutatorBody(self, &args);
    memset(&self->gcEntryRegisters, 0, sizeof(self->gcEntryRegisters));
    return hits;
}

NOINLINE size_t HelixVerify_ExplainRetention(HelixHeap *heap,
                                             const void *targetAddr,
                                             size_t targetSize, char *outBuf,
                                             size_t outBufSize) {
    return explainDispatch(heap, (uintptr_t)targetAddr, targetSize, outBuf,
                           outBufSize);
}

NOINLINE size_t HelixVerify_ExplainRegionRetention(HelixHeap *heap,
                                                   uint32_t regionId,
                                                   char *outBuf,
                                                   size_t outBufSize) {
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    if (heap == NULL || !heap->initialized ||
        regionId >= HelixHeap_CommittedRegions(heap)) {
        return 0U;
    }
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    return explainDispatch(heap, base, heap->regionSize, outBuf, outBufSize);
}

#endif // !defined(SCALANATIVE_GC_HELIX_NO_MMU)

#endif // defined(SCALANATIVE_GC_HELIX)

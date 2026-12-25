#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixVerify.h"
#include "HelixCollectorInternal.h"
#include "HelixHeapInternal.h"
#include "HelixRoots.h"
#include "shared/Log.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include <sys/mman.h>
#endif

static bool verifyParseBoolEnv(const char *name) {
    const char *v = getenv(name);
    if (v == NULL || v[0] == '\0') {
        return false;
    }
    return strcmp(v, "1") == 0 || strcmp(v, "true") == 0 ||
           strcmp(v, "TRUE") == 0 || strcmp(v, "yes") == 0;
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

void HelixVerify_InitFromEnv(HelixHeap *heap) {
    uint32_t qCap =
        verifyParseU32Env("GC_HELIX_QUARANTINE", HELIX_QUARANTINE_MAX_CAP);
    uint32_t histTop = verifyParseU32Env("GC_HELIX_HISTOGRAM_TOP", 128U);
    if (histTop == 0U && verifyParseBoolEnv("GC_HELIX_HISTOGRAM")) {
        histTop = 20U;
    }
    atomic_init(&heap->verifyEnabled, verifyParseBoolEnv("GC_HELIX_VERIFY"));
    atomic_init(&heap->checkmarkEnabled,
                verifyParseBoolEnv("GC_HELIX_CHECKMARK"));
    atomic_init(&heap->stressEvacEnabled,
                verifyParseBoolEnv("GC_HELIX_STRESS_EVAC"));
    atomic_init(&heap->raceJitterEnabled,
                verifyParseBoolEnv("GC_HELIX_RACE_JITTER"));
    atomic_init(&heap->quarantineCap, qCap);
    atomic_init(&heap->histogramTopN, histTop);
    atomic_init(&heap->quarantineProtNone,
                qCap > 0U && verifyParseBoolEnv("GC_HELIX_QUARANTINE_PROT"));
    heap->quarantineHead = 0U;
    heap->quarantineCount = 0U;
    heap->quarantineProtMask = 0U;
    memset(heap->quarantineRing, 0, sizeof(heap->quarantineRing));
    atomic_init(&heap->verifyPasses, 0ULL);
    atomic_init(&heap->checkmarkPasses, 0ULL);
    atomic_init(&heap->histogramPrints, 0ULL);
    atomic_init(&heap->quarantinePoisonedCount, 0ULL);
    atomic_init(&heap->racePointsHit, 0ULL);
    heap->checkmarkInitRoots = NULL;
    heap->checkmarkInitRootCount = 0U;
    heap->checkmarkInitRootCap = 0U;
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
        for (uint32_t k = 0U; k < count; k++) {
            uint32_t rId = ids[k];
            HelixRegion *r = &heap->regions[rId];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, rId);
        }
        atomic_fetch_add_explicit(&heap->freeRegionCount, count,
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
                mutex_unlock(&heap->regionLock);
                verifyProtectRegion(heap, rId, false);
                mutex_lock(&heap->regionLock);
            }
            HelixRegion *r = &heap->regions[rId];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, rId);
            atomic_fetch_add_explicit(&heap->freeRegionCount, 1U,
                                      memory_order_release);
        }
        mutex_unlock(&heap->regionLock);

        if (evictedId != UINT32_MAX) {
            if (evictedProt) {
                verifyProtectRegion(heap, evictedId, false);
            }
            mutex_lock(&heap->regionLock);
            HelixRegion *er = &heap->regions[evictedId];
            atomic_store_explicit(&er->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, evictedId);
            atomic_fetch_add_explicit(&heap->freeRegionCount, 1U,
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
    for (uint32_t i = 0U; i < n; i++) {
        uint32_t rId = drained[i];
        HelixRegion *r = &heap->regions[rId];
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        helixFreeBitmapAddLocked(heap, rId);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, n, memory_order_release);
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
    uint64_t n = atomic_fetch_add_explicit(&heap->racePointsHit, 1ULL,
                                           memory_order_relaxed) +
                 1ULL;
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
    bool checkOldToYoungCards;
    bool inExactRootSection;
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
                            bool oldReclaimedEver) {
    gctx->heap = heap;
    gctx->phase = phase;
    gctx->csetTag = csetTag;
    gctx->pinDomainMask = pinDomainMask;
    gctx->committed = committed;
    gctx->oldBmValid = oldBmValid;
    gctx->oldReclaimedEver = oldReclaimedEver;
    gctx->srcState = HELIX_REGION_FREE;
    gctx->srcIsLeaf = false;
    gctx->checkOldToYoungCards = (phase == HELIX_VERIFY_FINISH_YOUNG);
    gctx->inExactRootSection = false;
    gctx->seedSource = "none";
    size_t words = (committedGranules + 63U) >> 6;
    gctx->visitedWords =
        words > 0U ? (uint64_t *)calloc(words, sizeof(uint64_t)) : NULL;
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
        free(gctx->stack);
    }
    free(gctx->visitedWords);
    gctx->visitedWords = NULL;
    gctx->stack = gctx->inlineStack;
    gctx->count = 0U;
    gctx->cap = 1024U;
}

static void verifyGraphStackPush(VerifyGraphCtx *gctx, Object *obj) {
    if (UNLIKELY(gctx->count == gctx->cap)) {
        size_t newCap = gctx->cap * 2U;
        Object **grown = (Object **)malloc(newCap * sizeof(Object *));
        if (grown == NULL) {
            abort();
        }
        memcpy(grown, gctx->stack, gctx->count * sizeof(Object *));
        if (gctx->stack != gctx->inlineStack) {
            free(gctx->stack);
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
    int srcLive = (heap->liveBitmap.words != NULL && ownerInHeap)
                      ? (int)HelixBitmap_Test(
                            &heap->liveBitmap,
                            HelixHeap_GranuleIndex(heap, (uintptr_t)owner))
                      : -1;
    bool valInHeap = (val != 0U && HelixHeap_ContainsAddr(heap, val));
    int dstAlloc =
        valInHeap ? (int)HelixBitmap_Test(&heap->allocBitmap,
                                          HelixHeap_GranuleIndex(heap, val))
                  : -1;
    int dstLive = (heap->liveBitmap.words != NULL && valInHeap)
                      ? (int)HelixBitmap_Test(&heap->liveBitmap,
                                              HelixHeap_GranuleIndex(heap, val))
                      : -1;
    uint32_t p4Lim =
        (sr != NULL && heap->oldPhase4YoungLimitOff != NULL)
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
        "oldMark=%d oldGrp=%d\n",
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
        (slotInHeap && heap->oldDeltaCards != NULL)
            ? (unsigned)heap->oldDeltaCards[sCard]
            : 99U,
        (slotInHeap && heap->oldGroupCardSnapshot != NULL)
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
            verifyFail(pName, "pointer-bearing object inside OLD_LEAF region",
                       rIdx, addr);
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
    if (gctx->checkOldToYoungCards && gctx->srcState == HELIX_REGION_OLD &&
        !gctx->srcIsLeaf && isYoungRegionState(dstSt)) {
        size_t srcCard = HelixHeap_CardIndex(heap, (uintptr_t)slot);
        bool dirty = (heap->cardTable[srcCard] != HELIX_CARD_CLEAN);
        if (!dirty && heap->oldGroupCardSnapshot != NULL &&
            atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_relaxed)) {
            dirty = (heap->oldGroupCardSnapshot[srcCard] != HELIX_CARD_CLEAN);
        }
        if (!dirty && heap->oldGroupDrainCards != NULL &&
            atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_relaxed)) {
            dirty = (heap->oldGroupDrainCards[srcCard] != HELIX_CARD_CLEAN);
        }
        if (!dirty) {
            verifyPrintSlotDiag(heap, gctx, slot, isWideSlot, owner, val, dstR,
                                dstSt, th);
            verifyFail(pName, "missing Old->Young dirty card at Finish-Young",
                       (uintptr_t)slot, val);
        }
    }
    verifyEnqueueReachable(gctx, (Object *)val, true);
}

void HelixVerify_CheckSTW(HelixHeap *heap, HelixVerifyPhase phase,
                          uint8_t csetTag, uint8_t pinDomainMask) {
    if (LIKELY(!atomic_load_explicit(&heap->verifyEnabled,
                                     memory_order_relaxed))) {
        return;
    }
    const char *pName = verifyPhaseName(phase);
    uint32_t committed = HelixHeap_CommittedRegions(heap);

    // 1. Free-bitmap conservation & quarantine integrity.
    mutex_lock(&heap->regionLock);
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t freeBits = 0U;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t h = heap->freeHotBitmap[w];
        uint64_t c = heap->freeColdBitmap[w];
        if ((h & c) != 0ULL) {
            mutex_unlock(&heap->regionLock);
            verifyFail(pName, "region present in both freeHot and freeCold", w,
                       (uintptr_t)(h & c));
        }
        uint64_t u = h | c;
        while (u != 0ULL) {
            uint32_t rId = (w << 6) + (uint32_t)HelixSwar_Ctz64(u);
            u &= u - 1ULL;
            if (rId >= committed) {
                mutex_unlock(&heap->regionLock);
                verifyFail(pName, "free bitmap bit >= committedRegions", rId,
                           committed);
            }
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &heap->regions[rId].state, memory_order_relaxed);
            if (st != HELIX_REGION_FREE) {
                mutex_unlock(&heap->regionLock);
                verifyFail(pName, "free bitmap bit has non-FREE state", rId,
                           (uintptr_t)st);
            }
            freeBits++;
        }
    }
    uint32_t freeCnt =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    if (freeBits != freeCnt) {
        mutex_unlock(&heap->regionLock);
        verifyFail(pName, "freeRegionCount != popcount(freeHot|freeCold)",
                   freeCnt, freeBits);
    }
    for (uint32_t qi = 0U; qi < heap->quarantineCount; qi++) {
        uint32_t slotIdx =
            (heap->quarantineHead + qi) % HELIX_QUARANTINE_MAX_CAP;
        uint32_t qrId = heap->quarantineRing[slotIdx];
        if (qrId >= committed) {
            mutex_unlock(&heap->regionLock);
            verifyFail(pName, "quarantined regionId >= committed", qrId,
                       committed);
        }
        HelixRegionState qst = (HelixRegionState)atomic_load_explicit(
            &heap->regions[qrId].state, memory_order_relaxed);
        if (qst != HELIX_REGION_RECLAIMING) {
            mutex_unlock(&heap->regionLock);
            verifyFail(pName, "quarantined region not in RECLAIMING state",
                       qrId, (uintptr_t)qst);
        }
    }
    mutex_unlock(&heap->regionLock);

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
                verifyFail(pName, "leaked evacCopierStripes count != 0 in STW",
                           dom, (uintptr_t)cnt);
            }
        }
    }

    // 3. `specialOldPrefix` generational partition invariant.
    HelixHeap_DrainPendingSpecialChunks(heap);
    const char *specErr = NULL;
    uintptr_t specErrA = 0U;
    uintptr_t specErrB = 0U;
    helix_mutex_lock(&heap->specialObjectsLock);
    if (heap->specialOldPrefix > heap->specialObjectCount) {
        specErr = "specialOldPrefix > specialObjectCount";
        specErrA = (uintptr_t)heap->specialOldPrefix;
        specErrB = (uintptr_t)heap->specialObjectCount;
    } else {
        for (size_t i = 0U; i < heap->specialOldPrefix; i++) {
            Object *sp = heap->specialObjects[i].obj;
            if (sp == NULL || !HelixHeap_ContainsPtr(heap, sp)) {
                specErr = "invalid obj inside specialOldPrefix";
                specErrA = (uintptr_t)i;
                specErrB = (uintptr_t)sp;
                break;
            }
            uint32_t spR = HelixHeap_RegionIndex(heap, (uintptr_t)sp);
            HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
                &heap->regions[spR].state, memory_order_relaxed);
            if (HelixRegion_IsInactiveState(spSt) || isYoungRegionState(spSt)) {
                specErr = "Young/Inactive obj inside specialOldPrefix";
                specErrA = (uintptr_t)i;
                specErrB = (uintptr_t)spSt;
                break;
            }
        }
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
    if (specErr != NULL) {
        verifyFail(pName, specErr, specErrA, specErrB);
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
                verifyFail(pName, "malformed 4x Medium Super-Region head", rIdx,
                           span);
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
                    verifyFail(pName, "broken 4x Medium Super-Region cont",
                               rIdx, k);
                }
                if (atomic_load_explicit(&rk->groupId, memory_order_relaxed) !=
                    headGrp) {
                    verifyFail(pName, "mismatched groupId in 4x Super-Region",
                               rIdx, k);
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
                verifyFail(pName, "orphaned 4x Medium Super-Region cont", rIdx,
                           headId);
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
                    committedGranules, oldBmValid, oldReclaimedEver);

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
    while (gctx.count > 0U) {
        Object *obj = gctx.stack[--gctx.count];
        uintptr_t addr = (uintptr_t)obj;
        uint32_t srcR = HelixHeap_RegionIndex(heap, addr);
        HelixRegion *sr = &heap->regions[srcR];
        gctx.srcState = (HelixRegionState)atomic_load_explicit(
            &sr->state, memory_order_relaxed);
        gctx.srcIsLeaf = HelixRegion_HasFlag(sr, HELIX_REGION_FLAG_LEAF);
        visitObjectPreciseSlotsRange(heap, obj, 0U, UINTPTR_MAX, true,
                                     HELIX_VISIT_ALL_REFS_FOR_UPDATE,
                                     verifySlotVisitor, &gctx);
        helix_scanObjectConservativeFields(
            heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/true,
            /*skipAboveTams=*/false, HELIX_ROOT_FILTER_ALL, -1,
            verifyConservativeRootCb, &gctx);
    }

    verifyGraphDestroy(&gctx);
    atomic_fetch_add_explicit(&heap->verifyPasses, 1ULL, memory_order_relaxed);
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
    cctx->stack = cctx->inlineStack;
    cctx->count = 0U;
    cctx->cap = 1024U;
}

static void checkmarkDestroy(CheckmarkCtx *cctx) {
    if (cctx->stack != NULL && cctx->stack != cctx->inlineStack) {
        free(cctx->stack);
    }
    cctx->stack = cctx->inlineStack;
    cctx->count = 0U;
    cctx->cap = 1024U;
}

static void checkmarkPush(CheckmarkCtx *cctx, Object *obj) {
    if (UNLIKELY(cctx->count == cctx->cap)) {
        size_t newCap = cctx->cap * 2U;
        Object **grown = (Object **)malloc(newCap * sizeof(Object *));
        if (grown == NULL) {
            abort();
        }
        memcpy(grown, cctx->stack, cctx->count * sizeof(Object *));
        if (cctx->stack != cctx->inlineStack) {
            free(cctx->stack);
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
            fprintf(stderr,
                    "[Helix GC|CHECKMARK FAILURE] Missed pre-TAMS live object "
                    "obj=0x%llx region=%u state=%d flags=0x%x tams=0x%llx "
                    "class=%s\n",
                    (unsigned long long)addr, rIdx, (int)st,
                    atomic_load_explicit(&r->regionFlags, memory_order_relaxed),
                    (unsigned long long)tams, clsName);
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
            verifyFail("Checkmark", "pointer-bearing object inside OLD_LEAF",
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
        uintptr_t *next = (uintptr_t *)realloc(heap->checkmarkInitRoots,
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
}

bool HelixVerify_CheckmarkFinalMarkSTWEx(HelixHeap *heap, bool abortOnFail,
                                         uintptr_t *outBadObj) {
    if (outBadObj != NULL) {
        *outBadObj = 0U;
    }
    if (heap == NULL || heap->scannedBitmap.words == NULL ||
        heap->liveBitmap.words == NULL) {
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
    //        every non-host mutator thread, all `customRoots` (wide + 32-bit
    //        compressed), and `GCHooks` dynamic roots (no conservative OS
    //        thread stack scan at t=1, avoiding false positives from
    //        uninitialized stack residue / ASan redzones below Init-Old-Mark's
    //        SP holding dead pre-TAMS words).
    //    (b) Independent Init-Old-Mark t=0 Yuasa SATB snapshot
    //        (`heap->checkmarkInitRoots[]`: conservative OS thread stacks,
    //        saved registers, TLS, customRoots, and GCHooks captured at t=0),
    //        filtering out Young regions reclaimed/reused during Phase 1
    //        (`tams == base => addr >= tams`) or scrubbed forwarded shells.
    HelixHeap_FlushAllMutatorSpecialBufsSTW(heap);
    HelixRoots_ScanExactRootsSTW(heap, checkmarkRootCb, &cctx);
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
        visitObjectPreciseSlotsRange(heap, obj, 0U, UINTPTR_MAX, objIncludeSoft,
                                     HELIX_VISIT_STRONG, checkmarkSlotVisitor,
                                     &cctx);
        if (!cctx.failed) {
            helix_scanObjectConservativeFields(
                heap, obj, /*pinRegions=*/false, /*allowObjectTracer=*/true,
                /*skipAboveTams=*/false, HELIX_ROOT_FILTER_ALL, -1,
                checkmarkRootCb, &cctx);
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
    HelixRttiHistEntry *next =
        (HelixRttiHistEntry *)calloc(newCap, sizeof(HelixRttiHistEntry));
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
    free(tbl->entries);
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
    tbl.entries =
        (HelixRttiHistEntry *)calloc(tbl.cap, sizeof(HelixRttiHistEntry));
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
        dense = (HelixRttiHistEntry *)malloc(tbl.used * sizeof(*dense));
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
        free(dense);
        atomic_fetch_add_explicit(&heap->histogramPrints, 1ULL,
                                  memory_order_relaxed);
    }
    free(tbl.entries);
}

#endif // defined(SCALANATIVE_GC_HELIX)

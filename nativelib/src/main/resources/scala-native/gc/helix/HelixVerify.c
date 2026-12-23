#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixVerify.h"
#include "HelixCollectorInternal.h"
#include "HelixHeapInternal.h"
#include "shared/Log.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef _WIN32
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
    atomic_init(&heap->verifyEnabled, verifyParseBoolEnv("GC_HELIX_VERIFY"));
    atomic_init(&heap->stressEvacEnabled,
                verifyParseBoolEnv("GC_HELIX_STRESS_EVAC"));
    atomic_init(&heap->raceJitterEnabled,
                verifyParseBoolEnv("GC_HELIX_RACE_JITTER"));
    atomic_init(&heap->quarantineCap, qCap);
    atomic_init(&heap->quarantineProtNone,
                qCap > 0U && verifyParseBoolEnv("GC_HELIX_QUARANTINE_PROT"));
    heap->quarantineHead = 0U;
    heap->quarantineCount = 0U;
    heap->quarantineProtMask = 0U;
    memset(heap->quarantineRing, 0, sizeof(heap->quarantineRing));
    atomic_init(&heap->verifyPasses, 0ULL);
    atomic_init(&heap->quarantinePoisonedCount, 0ULL);
    atomic_init(&heap->racePointsHit, 0ULL);
}

void HelixVerify_SetEnabled(HelixHeap *heap, bool enabled) {
    atomic_store_explicit(&heap->verifyEnabled, enabled, memory_order_release);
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
#ifndef _WIN32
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
typedef struct VerifySlotCtx {
    HelixVerifyPhase phase;
    uint8_t csetTag;
    uint8_t pinDomainMask;
    uint32_t committed;
    HelixRegionState srcState;
    bool srcIsLeaf;
    bool checkOldToYoungCards;
} VerifySlotCtx;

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

static void verifySlotVisitor(HelixHeap *heap, void *slot, bool isWideSlot,
                              Object *owner, void *rawCtx) {
    VerifySlotCtx *vctx = (VerifySlotCtx *)rawCtx;
    uintptr_t val = HelixSlot_Load(slot, isWideSlot, memory_order_relaxed);
    if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
        return;
    }
    const char *pName = verifyPhaseName(vctx->phase);
    uint32_t dstR = HelixHeap_RegionIndex(heap, val);
    if (dstR >= vctx->committed) {
        verifyFail(pName, "target outside committedRegions", (uintptr_t)owner,
                   val);
    }
    HelixRegion *dr = &heap->regions[dstR];
    HelixRegionState dstSt = (HelixRegionState)atomic_load_explicit(
        &dr->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(dstSt)) {
        verifyFail(pName, "dangling ref into FREE/RECLAIMING region",
                   (uintptr_t)owner, val);
    }
    bool targetInVerifiedCSet = (vctx->csetTag != HELIX_CSET_NONE &&
                                 heap->csetTable[dstR] == vctx->csetTag);
    if (targetInVerifiedCSet &&
        !HelixRegion_IsPinnedForDomain(dr, vctx->pinDomainMask)) {
        verifyFail(pName, "dangling ref into unpinned dying CSet region",
                   (uintptr_t)owner, val);
    }
    uintptr_t th = HelixObject_LoadHeaderRelaxed((Object *)val);
    if (th == 0U) {
        verifyFail(pName, "target object has zeroed header", (uintptr_t)owner,
                   val);
    }
    bool otherDomainEvacActive =
        (vctx->phase == HELIX_VERIFY_FINISH_YOUNG &&
         atomic_load_explicit(&heap->oldGroupEvacActive,
                              memory_order_relaxed)) ||
        (vctx->phase == HELIX_VERIFY_FINISH_GROUP &&
         atomic_load_explicit(&heap->youngGcActive, memory_order_relaxed));
    if (HelixObject_IsForwardedWord(th) &&
        (!otherDomainEvacActive || targetInVerifiedCSet)) {
        verifyFail(pName, "unupdated ref still points to forwarded 0b11 shell",
                   (uintptr_t)owner, val);
    }
    if (vctx->checkOldToYoungCards && vctx->srcState == HELIX_REGION_OLD &&
        !vctx->srcIsLeaf && isYoungRegionState(dstSt)) {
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
            verifyFail(pName, "missing Old->Young dirty card at Finish-Young",
                       (uintptr_t)slot, val);
        }
    }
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
    mutex_lock(&heap->specialObjectsLock);
    if (heap->specialOldPrefix > heap->specialObjectCount) {
        size_t pfx = heap->specialOldPrefix;
        size_t cnt = heap->specialObjectCount;
        mutex_unlock(&heap->specialObjectsLock);
        verifyFail(pName, "specialOldPrefix > specialObjectCount", pfx, cnt);
    }
    for (size_t i = 0U; i < heap->specialOldPrefix; i++) {
        Object *sp = heap->specialObjects[i].obj;
        if (sp == NULL || !HelixHeap_ContainsPtr(heap, sp)) {
            mutex_unlock(&heap->specialObjectsLock);
            verifyFail(pName, "invalid obj inside specialOldPrefix", i,
                       (uintptr_t)sp);
        }
        uint32_t spR = HelixHeap_RegionIndex(heap, (uintptr_t)sp);
        HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[spR].state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(spSt) || isYoungRegionState(spSt)) {
            mutex_unlock(&heap->specialObjectsLock);
            verifyFail(pName, "Young/Inactive obj inside specialOldPrefix", i,
                       (uintptr_t)spSt);
        }
    }
    mutex_unlock(&heap->specialObjectsLock);

    // 4. Surviving heap reference graph, OLD_LEAF purity, and cross-gen cards.
    bool oldBmValid =
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_relaxed);
    bool oldReclaimedEver =
        atomic_load_explicit(&heap->oldReclaimedEver, memory_order_relaxed);
    bool checkCards = (phase == HELIX_VERIFY_FINISH_YOUNG);

    for (uint32_t rIdx = 0U; rIdx < committed; rIdx++) {
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st) || st == HELIX_REGION_RESERVED ||
            st == HELIX_REGION_HUMONGOUS_CONT) {
            continue;
        }
        if (csetTag != HELIX_CSET_NONE && heap->csetTable[rIdx] == csetTag &&
            !HelixRegion_IsPinnedForDomain(r, pinDomainMask)) {
            continue;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t top = atomic_load_explicit(&r->top, memory_order_relaxed);
        if (top <= base) {
            continue;
        }
        bool isLeaf = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF);
        VerifySlotCtx vctx = {
            .phase = phase,
            .csetTag = csetTag,
            .pinDomainMask = pinDomainMask,
            .committed = committed,
            .srcState = st,
            .srcIsLeaf = isLeaf,
            .checkOldToYoungCards = checkCards,
        };

        uintptr_t tams = atomic_load_explicit(&r->tams, memory_order_relaxed);
        if (st == HELIX_REGION_HUMONGOUS_START) {
            Object *hObj = (Object *)base;
            uintptr_t hh = HelixObject_LoadHeaderRelaxed(hObj);
            if (hh != 0U && !HelixObject_IsForwardedWord(hh)) {
                bool hLive = true;
                if (oldBmValid && base < tams) {
                    hLive = HelixBitmap_Test(
                        &heap->liveBitmap, HelixHeap_GranuleIndex(heap, base));
                } else if (!oldBmValid && oldReclaimedEver) {
                    hLive = false;
                }
                if (hLive) {
                    visitObjectPreciseSlotsRange(
                        heap, hObj, 0, UINTPTR_MAX, false,
                        HELIX_VISIT_ALL_REFS_FOR_UPDATE, verifySlotVisitor,
                        &vctx);
                }
            }
            continue;
        }

        if (!oldBmValid && oldReclaimedEver &&
            (st == HELIX_REGION_OLD || tams > base)) {
            // After a prior Old reclaim and once `oldLiveBitmapValid` has been
            // cleared, dead pre-TAMS corpses in Old (or long-pinned Young)
            // regions may hold pre-recycling stale pointers; skip them until
            // Final-Mark or Full-STW republishes `oldLiveBitmapValid`.
            continue;
        }

        uint8_t bmState =
            atomic_load_explicit(&r->bitmapState, memory_order_acquire);

        // 4a. Pre-TAMS prefix `[base, min(top, tams))` when `oldBmValid` is
        //     true (Full-STW, Finish-Group, and post-Full-STW Finish-Young):
        //     iterate strictly live objects via `liveBitmap` (covers both
        //     HELIX_BM_FULL and pinned HELIX_BM_ANCHORS_ONLY regions without
        //     visiting dead un-zeroed corpses inside pinned regions).
        uintptr_t postTamsStart = base;
        if (oldBmValid && tams > base) {
            uintptr_t preEnd = top < tams ? top : tams;
            size_t gCur = HelixHeap_GranuleIndex(heap, base);
            size_t gPreEnd = HelixHeap_GranuleIndex(heap, preEnd);
            size_t found = 0U;
            while (HelixBitmap_FindNextSet(&heap->liveBitmap, gCur, gPreEnd,
                                           &found)) {
                uintptr_t objAddr = HelixHeap_AddrForGranule(heap, found);
                Object *obj = (Object *)objAddr;
                uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
                if (h != 0U && !HelixObject_IsForwardedWord(h)) {
                    Rtti *rtti = HelixObject_RttiFromHeader(h);
                    if (isLeaf) {
                        if (!HelixObject_IsPointerFree(rtti)) {
                            verifyFail(pName,
                                       "pointer-bearing object inside OLD_LEAF "
                                       "region",
                                       rIdx, objAddr);
                        }
                    } else {
                        visitObjectPreciseSlotsRange(
                            heap, obj, 0, UINTPTR_MAX, false,
                            HELIX_VISIT_ALL_REFS_FOR_UPDATE, verifySlotVisitor,
                            &vctx);
                    }
                }
                gCur = found + 1U;
            }
            postTamsStart = preEnd;
        }

        if (postTamsStart >= top) {
            continue;
        }

        // 4b. Post-TAMS range `[postTamsStart, top)` (or full region before
        //     any Old reclaim): every allocated object is allocate-black.
        if (bmState != HELIX_BM_FULL) {
            helix_scanYoungRangePreciseSlots(
                heap, rIdx, postTamsStart, top, top, false,
                HELIX_VISIT_ALL_REFS_FOR_UPDATE, verifySlotVisitor, &vctx);
            continue;
        }

        size_t gCur = HelixHeap_GranuleIndex(heap, postTamsStart);
        size_t gEnd = HelixHeap_GranuleIndex(heap, top);
        size_t found = 0U;
        while (
            HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gEnd, &found)) {
            uintptr_t objAddr = HelixHeap_AddrForGranule(heap, found);
            Object *obj = (Object *)objAddr;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(obj);
            if (h != 0U && !HelixObject_IsForwardedWord(h)) {
                Rtti *rtti = HelixObject_RttiFromHeader(h);
                if (isLeaf) {
                    if (!HelixObject_IsPointerFree(rtti)) {
                        verifyFail(pName,
                                   "pointer-bearing object inside OLD_LEAF "
                                   "region",
                                   rIdx, objAddr);
                    }
                } else {
                    visitObjectPreciseSlotsRange(
                        heap, obj, 0, UINTPTR_MAX, false,
                        HELIX_VISIT_ALL_REFS_FOR_UPDATE, verifySlotVisitor,
                        &vctx);
                }
            }
            gCur = found + 1U;
        }
    }

    atomic_fetch_add_explicit(&heap->verifyPasses, 1ULL, memory_order_relaxed);
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

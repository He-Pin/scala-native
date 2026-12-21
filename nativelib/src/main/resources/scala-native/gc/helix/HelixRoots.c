#if defined(SCALANATIVE_GC_HELIX)

#include "HelixRoots.h"
#include "HelixObject.h"
#include "stackOverflowGuards.h"
#include <stdatomic.h>
#if defined(SCALANATIVE_HELIX_STATEPOINT)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "HelixStackMap.h"
static atomic_bool g_smInitDone = false;
static bool g_smAvailable = false;
static bool g_smLogEnabled = false;
static bool g_smShadowMode = false;
static bool g_smPinPrecise = false;
static HelixStackMap g_rootsStackMap;
static uint8_t *g_rootsStackMapRaw = NULL;
static uintptr_t g_rootsPieSlide = 0;

typedef struct PreciseSlotAdapterCtx {
    HelixHeap *heap;
    HelixRootSlotCallback onSlot;
    void *userCtx;
} PreciseSlotAdapterCtx;

static void preciseSlotAdapter(void **slot, bool isDerived, void *rawCtx);
static void helixStatepointNoteSlot(HelixHeap *heap, void **slot,
                                    bool isDerived, void *userCtx);
#endif

typedef struct RootScanCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool pinRegions;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onRoot;
    void *userCtx;
    HelixLocalStack *rawYoungStack;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixPreciseRootList *preciseOut;
    size_t spPreciseDeferred;
    size_t spPrecisePinned;
#endif
} RootScanCtx;

static void scanConservativeWord(RootScanCtx *ctx, uintptr_t word) {
    HelixHeap *heap = ctx->heap;
    if (!HelixHeap_ContainsAddr(heap, word)) {
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, word);
    if (rIdx >= ctx->committed) {
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
            return;
        }
        if (HelixRegion_IsPinned(r)) {
            // Init-Young STW bulk-dirties every populated card of every pinned
            // Young/Survivor region for parallel workerYoungEvac scanning.
            return;
        }
    } else if (ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_OLD ||
            atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                ctx->filterGroupId ||
            HelixRegion_IsPinned(r)) {
            return;
        }
    } else if (ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st)) {
            return;
        }
        if ((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
            atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                HELIX_BM_FULL) {
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            if (word < tams && ctx->rawYoungStack != NULL) {
                HelixLocalStack_Push(ctx->rawYoungStack, (void *)word);
            }
            return;
        }
    } else if (ctx->pinRegions && ctx->onRoot == NULL &&
               HelixRegion_IsPinned(r)) {
        return;
    }
    Object *obj = HelixHeap_FindObjectContaining(heap, word);
    if (obj == NULL) {
        return;
    }
    if (ctx->pinRegions) {
        uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        HelixRegion_SetCyclePinned(&heap->regions[objRIdx], true);
    }
    if (ctx->onRoot != NULL) {
        ctx->onRoot(heap, obj, ctx->userCtx);
    }
}

NO_SANITIZE static void scanConservativeRange(RootScanCtx *ctx, word_t **from,
                                              size_t wordsLength,
                                              size_t stride) {
    const uintptr_t alignMask = ~(sizeof(word_t) - 1);
    uint8_t *alignedFrom = (uint8_t *)((uintptr_t)from & alignMask);
    uint8_t *to = alignedFrom + wordsLength * sizeof(word_t);
    uint8_t *limit = (uint8_t *)((uintptr_t)to & alignMask);

    for (uint8_t *cur = alignedFrom; cur < limit; cur += stride) {
        uintptr_t val = *(uintptr_t *)cur;
        if (HelixHeap_ContainsAddr(ctx->heap, val)) {
            scanConservativeWord(ctx, val);
        }
    }
}

static void dynamicRootScanAdapter(void *rawCtx, void *low, void *high) {
    RootScanCtx *ctx = (RootScanCtx *)rawCtx;
    if (high <= low)
        return;
    size_t words = ((uintptr_t)high - (uintptr_t)low) / sizeof(word_t);
    scanConservativeRange(ctx, (word_t **)low, words, sizeof(word_t));
}

NO_SANITIZE static void scanThreadStack(RootScanCtx *ctx,
                                        MutatorThread *thread) {
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        return;
    }
    word_t **stackBottom = thread->stackBottom;
    intptr_t gcEntryTop =
        atomic_load_explicit(&thread->gcEntryStackTop, memory_order_acquire);
    word_t **stackTop = NULL;
    const RegistersBuffer *regsToScan = &thread->registersBuffer;
    if (gcEntryTop != 0) {
        stackTop = (word_t **)gcEntryTop;
        regsToScan = &thread->gcEntryRegisters;
    } else {
        do {
            stackTop = HelixMutatorThread_GetStackTop(thread, false);
        } while (stackTop == NULL);
    }

    stackBottom = (word_t **)threadStackScanBottom(thread->threadInfo, stackTop,
                                                   stackBottom);
#ifdef SCALANATIVE_THREAD_ALT_STACK
    if (thread->threadInfo != NULL && thread->threadInfo->stackTop != NULL &&
        thread->threadInfo->stackBottom != NULL &&
        (isOnSignalHandlerStack(thread->threadInfo, stackTop) ||
         !isOnThreadStack(thread->threadInfo, stackTop))) {
        void *stackScanLimit = threadStackScanableLimit(thread->threadInfo);
        stackTop =
            (word_t **)(stackScanLimit != NULL ? stackScanLimit
                                               : thread->threadInfo->stackTop);
        if (thread->threadInfo->signalHandlerStack != NULL) {
            scanConservativeRange(
                ctx, (word_t **)thread->threadInfo->signalHandlerStack,
                thread->threadInfo->signalHandlerStackSize / sizeof(word_t),
                sizeof(word_t));
        }
    }
#endif

    word_t **rangeStart = stackTop < stackBottom ? stackTop : stackBottom;
    word_t **rangeEnd = stackTop < stackBottom ? stackBottom : stackTop;
    StackScanRange ranges[2];
    int nRanges = threadStackScanableRanges(rangeStart, rangeEnd,
                                            thread->threadInfo, ranges);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    size_t spPreciseFrames = 0;
    size_t spPreciseSlots = 0;
    size_t spFallbackWords = 0;
    bool spReady = HelixRoots_InitStackMap();
#endif
    for (int i = 0; i < nRanges; i++) {
        word_t **from = (word_t **)ranges[i].from;
        word_t **to = (word_t **)ranges[i].to;
        if (to > from) {
#if defined(SCALANATIVE_HELIX_STATEPOINT)
            bool shadowMode = g_smShadowMode;
            uintptr_t preciseSpanStart = 0;
            uintptr_t preciseSpanEnd = 0;
            if (spReady) {
                const uintptr_t smMin =
                    g_rootsPieSlide + g_rootsStackMap.minReturnAddr;
                const uintptr_t smMax =
                    g_rootsPieSlide + g_rootsStackMap.maxReturnAddr;
                for (word_t **cur = from; cur < to; cur++) {
                    uintptr_t retCand = (uintptr_t)*cur;
                    if (retCand < smMin || retCand > smMax) {
                        continue;
                    }
                    uintptr_t nextSp = (uintptr_t)cur + sizeof(void *);
                    if (nextSp <= (uintptr_t)to) {
                        const HelixStackMapEntry *hit =
                            HelixStackMap_FindRecord(&g_rootsStackMap,
                                                     retCand - g_rootsPieSlide);
                        if (hit != NULL) {
                            uintptr_t curRet = retCand;
                            uintptr_t curSp = nextSp;
                            uintptr_t stackEnd = (uintptr_t)to;
                            const HelixStackMapEntry *rec = hit;
                            PreciseSlotAdapterCtx adapter = {
                                ctx->heap, helixStatepointNoteSlot, ctx};
                            while (rec != NULL) {
                                spPreciseSlots +=
                                    HelixStackMap_VisitEntryRoots(
                                        &g_rootsStackMap, rec, 0, curSp,
                                        preciseSlotAdapter, &adapter);
                                spPreciseFrames++;
                                if (rec->stackSize == 0 ||
                                    (rec->stackSize % sizeof(void *)) != 0 ||
                                    rec->stackSize > (stackEnd - curSp)) {
                                    break;
                                }
                                if (preciseSpanStart == 0) {
                                    preciseSpanStart = curSp;
                                }
                                preciseSpanEnd =
                                    curSp + (uintptr_t)rec->stackSize;
                                uintptr_t retSlot = preciseSpanEnd;
                                if (retSlot + sizeof(void *) > stackEnd) {
                                    break;
                                }
                                curRet = *(uintptr_t *)retSlot;
                                curSp = retSlot + sizeof(void *);
                                if (curRet < smMin || curRet > smMax) {
                                    break;
                                }
                                rec = HelixStackMap_FindRecord(
                                    &g_rootsStackMap,
                                    curRet - g_rootsPieSlide);
                            }
                            break;
                        }
                    }
                }
            }
            if (!shadowMode && preciseSpanEnd > preciseSpanStart &&
                preciseSpanStart >= (uintptr_t)from &&
                preciseSpanEnd <= (uintptr_t)to) {
                size_t belowWords =
                    ((size_t)(preciseSpanStart - (uintptr_t)from)) /
                    sizeof(word_t);
                if (belowWords > 0) {
                    spFallbackWords += belowWords;
                    scanConservativeRange(ctx, from, belowWords,
                                          sizeof(word_t));
                }
                size_t aboveWords =
                    ((size_t)((uintptr_t)to - preciseSpanEnd)) / sizeof(word_t);
                if (aboveWords > 0) {
                    spFallbackWords += aboveWords;
                    scanConservativeRange(ctx, (word_t **)preciseSpanEnd,
                                          aboveWords, sizeof(word_t));
                }
            } else {
                size_t words = (size_t)(to - from);
                spFallbackWords += words;
                scanConservativeRange(ctx, from, words, sizeof(word_t));
            }
#else
            scanConservativeRange(ctx, from, (size_t)(to - from),
                                  sizeof(word_t));
#endif
        }
    }
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    if (g_smLogEnabled) {
        fprintf(stderr,
                "[HelixStatepoint] ready=%d precise_frames=%zu "
                "precise_slots=%zu fallback_words=%zu\n",
                spReady ? 1 : 0, spPreciseFrames, spPreciseSlots,
                spFallbackWords);
    }
#endif

    size_t regBytes = sizeof(thread->registersBuffer);
    size_t regStride =
#if defined(CAPTURE_SETJMP)
        sizeof(uint32_t);
#else
        sizeof(word_t);
#endif
    scanConservativeRange(ctx, (word_t **)regsToScan, regBytes / sizeof(word_t),
                          regStride);

    // Scan managed TLS slots (currentThread, currentNativeThread,
    // currentLockStack). This handles mounted virtual threads accurately
    // with temporary cycle-pinning only (zero permanent pinning!).
    for (int i = 0; i < 3; i++) {
        if (thread->tlsSlots[i] != NULL) {
            uintptr_t val = *(uintptr_t *)thread->tlsSlots[i];
            if (HelixHeap_ContainsAddr(ctx->heap, val)) {
                scanConservativeWord(ctx, val);
            }
        }
    }
}

static void scanCustomRoots(RootScanCtx *ctx) {
    HelixCustomRoots *roots = &ctx->heap->customRoots;
    mutex_lock(&roots->lock);
    for (HelixRootNode *it = roots->head; it != NULL; it = it->next) {
        if (it->high > it->low) {
            size_t words =
                ((uintptr_t)it->high - (uintptr_t)it->low) / sizeof(word_t);
            scanConservativeRange(ctx, (word_t **)it->low, words,
                                  sizeof(word_t));
        }
    }
    mutex_unlock(&roots->lock);
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
void HelixPreciseRootList_Init(HelixPreciseRootList *list) {
    list->items = list->inlineBuf;
    list->count = 0;
    list->capacity = HELIX_PRECISE_ROOT_INLINE_CAP;
}

void HelixPreciseRootList_Destroy(HelixPreciseRootList *list) {
    if (list->items != list->inlineBuf) {
        free(list->items);
    }
    list->items = list->inlineBuf;
    list->count = 0;
    list->capacity = HELIX_PRECISE_ROOT_INLINE_CAP;
}

static bool preciseRootListPush(HelixPreciseRootList *list, void **slot,
                                uintptr_t origWord, Object *obj,
                                bool isDerived) {
    if (list->count >= list->capacity) {
        size_t newCap = list->capacity * 2;
        HelixPreciseRootSlot *grown = NULL;
        if (list->items == list->inlineBuf) {
            grown = (HelixPreciseRootSlot *)malloc(
                newCap * sizeof(HelixPreciseRootSlot));
            if (grown == NULL) {
                return false;
            }
            memcpy(grown, list->inlineBuf,
                   list->count * sizeof(HelixPreciseRootSlot));
        } else {
            grown = (HelixPreciseRootSlot *)realloc(
                list->items, newCap * sizeof(HelixPreciseRootSlot));
            if (grown == NULL) {
                return false;
            }
        }
        list->items = grown;
        list->capacity = newCap;
    }
    HelixPreciseRootSlot entry = {slot, origWord, obj, isDerived};
    list->items[list->count++] = entry;
    return true;
}

void HelixRoots_ScanAllCollectPrecise(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId,
                                      HelixRootObjectCallback onRoot,
                                      void *userCtx,
                                      HelixPreciseRootList *preciseOut) {
    atomic_thread_fence(memory_order_seq_cst);
    HelixLocalStack rawYoungStack;
    HelixLocalStack *rawYoungPtr = NULL;
    if (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
        rawYoungPtr = &rawYoungStack;
    }
    RootScanCtx ctx = {heap,          HelixHeap_CommittedRegions(heap),
                       pinRegions,    filter,
                       filterGroupId, onRoot,
                       userCtx,       rawYoungPtr,
                       preciseOut,    0,
                       0};

    HelixMutatorThreads_ForEach(thread) { scanThreadStack(&ctx, thread); }
    scanCustomRoots(&ctx);
    GCHooks_scanDynamicRoots(dynamicRootScanAdapter, &ctx);
    if (rawYoungPtr != NULL) {
        HelixLocalStack_Flush(rawYoungPtr);
    }
    if (g_smLogEnabled && preciseOut != NULL) {
        fprintf(stderr,
                "[HelixStatepoint] scan_summary filter=%d precise_deferred=%zu "
                "precise_pinned=%zu\n",
                (int)filter, ctx.spPreciseDeferred, ctx.spPrecisePinned);
    }
}
#endif

void HelixRoots_ScanAll(HelixHeap *heap, bool pinRegions,
                        HelixRootFilter filter, int32_t filterGroupId,
                        HelixRootObjectCallback onRoot, void *userCtx) {
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixRoots_ScanAllCollectPrecise(heap, pinRegions, filter, filterGroupId,
                                     onRoot, userCtx, NULL);
#else
    atomic_thread_fence(memory_order_seq_cst);
    HelixLocalStack rawYoungStack;
    HelixLocalStack *rawYoungPtr = NULL;
    if (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
        rawYoungPtr = &rawYoungStack;
    }
    RootScanCtx ctx = {heap,          HelixHeap_CommittedRegions(heap),
                       pinRegions,    filter,
                       filterGroupId, onRoot,
                       userCtx,       rawYoungPtr};

    HelixMutatorThreads_ForEach(thread) { scanThreadStack(&ctx, thread); }
    scanCustomRoots(&ctx);
    GCHooks_scanDynamicRoots(dynamicRootScanAdapter, &ctx);
    if (rawYoungPtr != NULL) {
        HelixLocalStack_Flush(rawYoungPtr);
    }
#endif
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
static void helixStatepointNoteSlot(HelixHeap *heap, void **slot,
                                    bool isDerived, void *userCtx) {
    RootScanCtx *ctx = (RootScanCtx *)userCtx;
    if (ctx == NULL || slot == NULL) {
        return;
    }
    uintptr_t word = (uintptr_t)(*slot);
    if (!HelixHeap_ContainsAddr(heap, word)) {
        return;
    }
    bool pinPrecise = g_smPinPrecise;
    if (pinPrecise || ctx->preciseOut == NULL || !ctx->pinRegions ||
        ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        scanConservativeWord(ctx, word);
        if (pinPrecise) {
            ctx->spPrecisePinned++;
        }
        return;
    }

    uint32_t rIdx = HelixHeap_RegionIndex(heap, word);
    if (rIdx >= ctx->committed) {
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
            return;
        }
        if (HelixRegion_IsPinned(r)) {
            return;
        }
    } else if (ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        if (st != HELIX_REGION_OLD ||
            atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                ctx->filterGroupId ||
            HelixRegion_IsPinned(r)) {
            return;
        }
    }

    Object *obj = HelixHeap_FindObjectContaining(heap, word);
    if (obj == NULL) {
        return;
    }
    // Derived or interior pointers cannot be safely relocated without their
    // paired base slot pointer; fall back safely to cycle-pinning the region.
    bool exactAlignedStart =
        (!isDerived && (uintptr_t)obj == word &&
         (word & (HELIX_ALLOC_ALIGNMENT - 1)) == 0);
    if (exactAlignedStart &&
        preciseRootListPush(ctx->preciseOut, slot, word, obj, isDerived)) {
        ctx->spPreciseDeferred++;
        return;
    }

    uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    HelixRegion_SetCyclePinned(&heap->regions[objRIdx], true);
    ctx->spPrecisePinned++;
    if (ctx->onRoot != NULL) {
        ctx->onRoot(heap, obj, ctx->userCtx);
    }
}

bool HelixRoots_InitStackMap(void) {
    bool expected = false;
    if (atomic_compare_exchange_strong_explicit(
            &g_smInitDone, &expected, true, memory_order_acq_rel,
            memory_order_acquire)) {
        g_smLogEnabled = (getenv("GC_HELIX_STATEPOINT_LOG") != NULL);
        g_smShadowMode = (getenv("GC_HELIX_STATEPOINT_SHADOW") != NULL);
        g_smPinPrecise = (getenv("GC_HELIX_STATEPOINT_PIN_PRECISE") != NULL);
        bool logInit = g_smLogEnabled;
        struct timespec t0, t1;
        if (logInit) {
            clock_gettime(CLOCK_MONOTONIC, &t0);
        }
        g_smAvailable = HelixStackMap_LoadFromSelfElf(
            &g_rootsStackMap, &g_rootsStackMapRaw, &g_rootsPieSlide);
        if (logInit) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double initMs = (double)(t1.tv_sec - t0.tv_sec) * 1e3 +
                            (double)(t1.tv_nsec - t0.tv_nsec) * 1e-6;
            fprintf(stderr,
                    "[HelixStatepoint] init=%d init_ms=%.2f funcs=%u recs=%u "
                    "locs=%zu slide=0x%lx\n",
                    g_smAvailable ? 1 : 0, initMs, g_rootsStackMap.numFunctions,
                    g_rootsStackMap.numRecords, g_rootsStackMap.locationCount,
                    (unsigned long)g_rootsPieSlide);
        }
    }
    return g_smAvailable;
}

static void preciseSlotAdapter(void **slot, bool isDerived, void *rawCtx) {
    PreciseSlotAdapterCtx *ctx = (PreciseSlotAdapterCtx *)rawCtx;
    ctx->onSlot(ctx->heap, slot, isDerived, ctx->userCtx);
}

size_t HelixRoots_ScanStackPrecise(HelixHeap *heap, uintptr_t returnAddr,
                                   uintptr_t framePtr, uintptr_t stackPtr,
                                   HelixRootSlotCallback onSlot, void *userCtx,
                                   size_t *outSlotsVisited) {
    if (outSlotsVisited != NULL) {
        *outSlotsVisited = 0;
    }
    if (!HelixRoots_InitStackMap() || onSlot == NULL) {
        return 0;
    }
    PreciseSlotAdapterCtx adapter = {heap, onSlot, userCtx};
    size_t frames = 0;
    size_t totalSlots = 0;
    uintptr_t curRet = returnAddr;
    uintptr_t curFp = framePtr;
    uintptr_t curSp = stackPtr;

    // Walk contiguous statepoint-compiled frames using recorded stackSize.
    // On x86_64 SysV ABI, `callerRsp = frameBottom + sizeof(void *)` where
    // the saved return address lives at `curSp + frameSize`.
    while (curRet >= g_rootsPieSlide) {
        uintptr_t staticRet = curRet - g_rootsPieSlide;
        const HelixStackMapEntry *rec =
            HelixStackMap_FindRecord(&g_rootsStackMap, staticRet);
        if (rec == NULL) {
            break;
        }
        totalSlots += HelixStackMap_VisitEntryRoots(
            &g_rootsStackMap, rec, curFp, curSp, preciseSlotAdapter, &adapter);
        frames++;
        if (rec->stackSize == 0) {
            break;
        }
        uintptr_t retSlot = curSp + (uintptr_t)rec->stackSize;
        curRet = *(uintptr_t *)retSlot;
        curSp = retSlot + sizeof(void *);
        curFp = 0;
    }

    if (outSlotsVisited != NULL) {
        *outSlotsVisited = totalSlots;
    }
    return frames;
}
#endif // SCALANATIVE_HELIX_STATEPOINT

#endif // SCALANATIVE_GC_HELIX

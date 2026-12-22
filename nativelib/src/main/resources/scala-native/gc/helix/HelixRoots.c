#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixRoots.h"
#include "HelixCollectorInternal.h"
#include "stackOverflowGuards.h"
#include <stdatomic.h>
#include <string.h>

#define HELIX_YOUNG_BITSET_MAX_REGIONS 4096u
#define HELIX_YOUNG_BITSET_WORDS (HELIX_YOUNG_BITSET_MAX_REGIONS / 64u)
#define HELIX_STW_SPECIAL_BATCH 16U

typedef struct RootScanCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool pinRegions;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onRoot;
    void *userCtx;
    HelixLocalStack *rawYoungStack;
    bool useYoungBits;
    // Strictly read-only L1 snapshot across parallel STW workers (zero MESI
    // cache-line invalidation or data races).
    const uint64_t *youngBits;
    uint64_t scannedBytes;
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
        const uint64_t *const youngBits =
            ctx->useYoungBits ? ctx->youngBits : NULL;
        if (youngBits != NULL &&
            ((youngBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) == 0ULL) {
            return;
        }
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
            return;
        }
        if (HelixRegion_IsPinned(r)) {
            // Init-Young STW bulk-dirties every populated card of every pinned
            // Young/Survivor region for parallel helix_workerYoungEvac
            // scanning.
            return;
        }
        // In Init-Young STW (YOUNG_ONLY + pinRegions), every pinned
        // Young/Survivor region has all populated cards bulk-dirtied for
        // parallel helix_workerYoungEvac scanning outside STW. Pinning directly
        // on `word < r->top` avoids 64 KiB TLAB linear walks inside
        // HelixHeap_FindObjectContaining.
        if (ctx->pinRegions && ctx->onRoot == NULL) {
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (word < rTop) {
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
            }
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
    Object *obj = HelixHeap_FindObjectContainingSTW(heap, word);
    if (obj == NULL) {
        return;
    }
    if (ctx->pinRegions) {
        uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        HelixRegion_SetCyclePinMask(
            &heap->regions[objRIdx],
            HelixRoots_CyclePinMaskForFilter(ctx->filter));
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
    if (limit > alignedFrom) {
        ctx->scannedBytes += (uint64_t)(limit - alignedFrom);
    }

    HelixHeap *const heap = ctx->heap;
    const uintptr_t heapBase = heap->heapBase;
    const size_t heapSpan = heap->heapMaxBytes;
    const uint32_t committed = ctx->committed;
    const uint32_t regionShift = heap->regionShift;
    HelixRegion *const regions = heap->regions;

    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY && ctx->pinRegions &&
        ctx->onRoot == NULL) {
        const uint64_t *const youngBits =
            ctx->useYoungBits ? ctx->youngBits : NULL;
        if (stride == sizeof(word_t)) {
            HELIX_SIMD_FOR_EACH_HEAP_WORD(
                alignedFrom, limit, heapBase, heapSpan, val, {
                    uint32_t rIdx = (uint32_t)((val - heapBase) >> regionShift);
                    if (rIdx >= committed) {
                        continue;
                    }
                    if (youngBits != NULL &&
                        ((youngBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) ==
                            0ULL) {
                        continue;
                    }
                    HelixRegion *r = &regions[rIdx];
                    HelixRegionState st =
                        (HelixRegionState)atomic_load_explicit(
                            &r->state, memory_order_relaxed);
                    if (st != HELIX_REGION_YOUNG &&
                        st != HELIX_REGION_YOUNG_SURVIVOR) {
                        continue;
                    }
                    if (HelixRegion_IsPinned(r)) {
                        continue;
                    }
                    uintptr_t rTop =
                        atomic_load_explicit(&r->top, memory_order_relaxed);
                    if (val < rTop) {
                        HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                    }
                });
            return;
        }
        for (uint8_t *cur = alignedFrom; cur < limit; cur += stride) {
            uintptr_t val;
            HELIX_SWAR_MEMCPY(&val, cur, sizeof(val));
            uintptr_t off = val - heapBase;
            if (off >= heapSpan) {
                continue;
            }
            uint32_t rIdx = (uint32_t)(off >> regionShift);
            if (rIdx >= committed) {
                continue;
            }
            if (youngBits != NULL &&
                ((youngBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) == 0ULL) {
                continue;
            }
            HelixRegion *r = &regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed);
            if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
                continue;
            }
            if (HelixRegion_IsPinned(r)) {
                continue;
            }
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (val < rTop) {
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
            }
        }
        return;
    }

    if (stride == sizeof(word_t)) {
        HELIX_SIMD_FOR_EACH_HEAP_WORD(alignedFrom, limit, heapBase, heapSpan,
                                      val, { scanConservativeWord(ctx, val); });
        return;
    }
    for (uint8_t *cur = alignedFrom; cur < limit; cur += stride) {
        uintptr_t val;
        HELIX_SWAR_MEMCPY(&val, cur, sizeof(val));
        if ((val - heapBase) < heapSpan) {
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
    for (int i = 0; i < nRanges; i++) {
        word_t **from = (word_t **)ranges[i].from;
        word_t **to = (word_t **)ranges[i].to;
        if (to > from) {
            scanConservativeRange(ctx, from, (size_t)(to - from),
                                  sizeof(word_t));
        }
    }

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

static void buildReadOnlyYoungBits(HelixHeap *heap, uint32_t committed,
                                   uint64_t *youngBits) {
    size_t nWords = ((size_t)committed + 63u) >> 6;
    memset(youngBits, 0, nWords * sizeof(uint64_t));
    for (uint32_t ri = 0; ri < committed; ri++) {
        HelixRegion *rr = &heap->regions[ri];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &rr->state, memory_order_relaxed);
        if ((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
            !HelixRegion_IsPinned(rr)) {
            youngBits[ri >> 6] |= (1ULL << (ri & 63u));
        }
    }
}

static inline MutatorThread *stealNextMutator(atomic_uintptr_t *cursor) {
    uintptr_t cur = atomic_load_explicit(cursor, memory_order_relaxed);
    while (cur != 0U) {
        MutatorThread *t = (MutatorThread *)cur;
        uintptr_t next = (uintptr_t)t->next;
        if (atomic_compare_exchange_weak_explicit(cursor, &cur, next,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            return t;
        }
    }
    return NULL;
}

static inline HelixRootNode *stealNextCustomRoot(atomic_uintptr_t *cursor) {
    uintptr_t cur = atomic_load_explicit(cursor, memory_order_relaxed);
    while (cur != 0U) {
        HelixRootNode *node = (HelixRootNode *)cur;
        uintptr_t next = (uintptr_t)node->next;
        if (atomic_compare_exchange_weak_explicit(cursor, &cur, next,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            return node;
        }
    }
    return NULL;
}

void helix_workerStwScanRoots(HelixHeap *heap, int workerId) {
    HelixStwRootScanState *st = (HelixStwRootScanState *)atomic_load_explicit(
        &heap->stwRootScanState, memory_order_acquire);
    if (st == NULL) {
        return;
    }

    HelixLocalStack markStack;
    HelixLocalStack markYoungStack;
    HelixLocalSpanQueue markSpans;
    OldMarkRootCtx markRootCtx = {&markStack, &markYoungStack, &markSpans};
    HelixLocalStack rawYoungStack;
    HelixLocalStack *rawYoungPtr = NULL;
    HelixRootObjectCallback onRoot = NULL;
    void *userCtx = NULL;

    if (st->isOldMarkMode) {
        HelixLocalStack_Init(&markStack, &heap->oldMarkQueue);
        HelixLocalStack_Init(&markYoungStack, &heap->oldMarkYoungQueue);
        HelixLocalSpanQueue_Init(&markSpans, &heap->oldSpanQueue);
        onRoot = helix_oldMarkRootCallback;
        userCtx = &markRootCtx;
        if (st->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
            HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
            rawYoungPtr = &rawYoungStack;
        }
    }

    RootScanCtx ctx = {heap,
                       st->committed,
                       st->pinRegions,
                       st->filter,
                       st->filterGroupId,
                       onRoot,
                       userCtx,
                       rawYoungPtr,
                       st->useYoungBits,
                       st->youngBits,
                       0ULL};

    uint64_t localWorkUnits = 0ULL;
    // 1. Steal mutator thread stacks & registers lock-free (zero malloc).
    MutatorThread *thread;
    while ((thread = stealNextMutator(&st->mutatorCursor)) != NULL) {
        scanThreadStack(&ctx, thread);
        localWorkUnits++;
    }

    // 2. Steal custom root ranges lock-free (coordinator holds
    // customRoots.lock).
    HelixRootNode *rootNode;
    while ((rootNode = stealNextCustomRoot(&st->customRootCursor)) != NULL) {
        if (rootNode->high > rootNode->low) {
            size_t words =
                ((uintptr_t)rootNode->high - (uintptr_t)rootNode->low) /
                sizeof(word_t);
            scanConservativeRange(&ctx, (word_t **)rootNode->low, words,
                                  sizeof(word_t));
        }
        localWorkUnits++;
    }

    // 3. Steal specialObjects (BlobArrays & SuspendedStacks VT stacks) in
    //    disjoint batches of 16 (coordinator holds specialObjectsLock).
    uint64_t localYoungSkipped = 0ULL;
    if (st->scanSpecials) {
        for (;;) {
            size_t start = atomic_fetch_add_explicit(&st->specialCursor,
                                                     HELIX_STW_SPECIAL_BATCH,
                                                     memory_order_relaxed);
            if (start >= st->specialCount) {
                break;
            }
            size_t end = start + HELIX_STW_SPECIAL_BATCH;
            if (end > st->specialCount) {
                end = st->specialCount;
            }
            uint64_t skipBefore = localYoungSkipped;
            for (size_t i = start; i < end; i++) {
                if (i + 4U < end && heap->specialObjects[i + 4U].obj != NULL) {
                    HelixSwar_PrefetchReadNT(heap->specialObjects[i + 4U].obj);
                }
                helix_scanSpecialEntrySTW(
                    heap, &heap->specialObjects[i], st->committed,
                    st->pinRegions, st->filter, st->filterGroupId, NULL, NULL,
                    &localYoungSkipped, &ctx.scannedBytes);
            }
            uint64_t batchCount = (uint64_t)(end - start);
            uint64_t skippedInBatch = localYoungSkipped - skipBefore;
            uint64_t scannedInBatch = batchCount > skippedInBatch
                                          ? (batchCount - skippedInBatch)
                                          : 0ULL;
            localWorkUnits += scannedInBatch > 0ULL ? scannedInBatch : 1ULL;
        }
    }

    // 4. Coordinator-only GCHooks dynamic root scan (waiting coroutine stacks).
    if (workerId == HELIX_WORKER_ID_COORDINATOR ||
        workerId == HELIX_WORKER_ID_FALLBACK) {
        GCHooks_scanDynamicRoots(dynamicRootScanAdapter, &ctx);
    }

    if (localYoungSkipped > 0ULL) {
        atomic_fetch_add_explicit(&st->specialYoungSkipped, localYoungSkipped,
                                  memory_order_relaxed);
    }
    if (st->isOldMarkMode) {
        HelixLocalStack_Flush(&markStack);
        HelixLocalStack_Flush(&markYoungStack);
        HelixLocalSpanQueue_Flush(&markSpans);
        if (rawYoungPtr != NULL) {
            HelixLocalStack_Flush(rawYoungPtr);
        }
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localWorkUnits,
                                  ctx.scannedBytes, 0ULL);
}

static void runStwRootScanParallel(HelixHeap *heap, bool pinRegions,
                                   bool scanSpecials, bool isOldMarkMode,
                                   HelixRootFilter filter,
                                   int32_t filterGroupId,
                                   bool useChasingThreads) {
    atomic_thread_fence(memory_order_seq_cst);
    // Prime stackOverflowGuards.h's non-atomic lazy `stackGuardPages()` static
    // cache once on the coordinator before waking parallel STW workers.
    (void)stackGuardPages();

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint64_t youngBits[HELIX_YOUNG_BITSET_WORDS];
    bool useYoungBits = (filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                         committed <= HELIX_YOUNG_BITSET_MAX_REGIONS);
    if (useYoungBits) {
        buildReadOnlyYoungBits(heap, committed, youngBits);
    }

    size_t mutatorCount = 0U;
    HelixMutatorThreads_ForEach(t) {
        (void)t;
        mutatorCount++;
    }

    mutex_lock(&heap->customRoots.lock);
    size_t customCount = 0U;
    for (HelixRootNode *it = heap->customRoots.head; it != NULL;
         it = it->next) {
        customCount++;
    }
    if (scanSpecials) {
        mutex_lock(&heap->specialObjectsLock);
    }
    size_t specialCount = scanSpecials ? heap->specialObjectCount : 0U;

    HelixStwRootScanState st;
    st.committed = committed;
    st.pinRegions = pinRegions;
    st.scanSpecials = scanSpecials;
    st.isOldMarkMode = isOldMarkMode;
    st.filter = filter;
    st.filterGroupId = filterGroupId;
    st.useYoungBits = useYoungBits;
    st.youngBits = useYoungBits ? youngBits : NULL;
    atomic_init(&st.mutatorCursor, (uintptr_t)helixMutatorThreads);
    atomic_init(&st.customRootCursor, (uintptr_t)heap->customRoots.head);
    atomic_init(&st.specialCursor, 0U);
    st.specialCount = specialCount;
    atomic_init(&st.specialYoungSkipped, 0ULL);

    size_t specialBatches =
        scanSpecials ? ((specialCount + HELIX_STW_SPECIAL_BATCH - 1U) /
                        HELIX_STW_SPECIAL_BATCH)
                     : 0U;
    size_t workUnits = mutatorCount + specialBatches + customCount;

    atomic_store_explicit(&heap->stwRootScanState, (void *)&st,
                          memory_order_release);
    HelixHeap_RunStwParallelTask(heap, HELIX_TASK_STW_SCAN_ROOTS, workUnits,
                                 useChasingThreads);
    atomic_store_explicit(&heap->stwRootScanState, NULL, memory_order_release);

    if (scanSpecials) {
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
            atomic_store_explicit(&heap->lastStwSpecialYoungSkipped,
                                  atomic_load_explicit(&st.specialYoungSkipped,
                                                       memory_order_relaxed),
                                  memory_order_release);
        }
        mutex_unlock(&heap->specialObjectsLock);
    }
    mutex_unlock(&heap->customRoots.lock);
}

void HelixRoots_ScanAllAndSpecialsSTW(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId) {
    runStwRootScanParallel(heap, pinRegions, /*scanSpecials=*/true,
                           /*isOldMarkMode=*/false, filter, filterGroupId,
                           false);
}

void HelixRoots_ScanOldMarkRootsSTW(HelixHeap *heap, bool pinRegions,
                                    HelixRootFilter filter,
                                    bool useChasingThreads) {
    runStwRootScanParallel(heap, pinRegions, /*scanSpecials=*/false,
                           /*isOldMarkMode=*/true, filter, -1,
                           useChasingThreads);
}

void HelixRoots_ScanAll(HelixHeap *heap, bool pinRegions,
                        HelixRootFilter filter, int32_t filterGroupId,
                        HelixRootObjectCallback onRoot, void *userCtx) {
    atomic_thread_fence(memory_order_seq_cst);
    HelixLocalStack rawYoungStack;
    HelixLocalStack *rawYoungPtr = NULL;
    if (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
        rawYoungPtr = &rawYoungStack;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint64_t youngBits[HELIX_YOUNG_BITSET_WORDS];
    bool useYoungBits = (filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                         committed <= HELIX_YOUNG_BITSET_MAX_REGIONS);
    if (useYoungBits) {
        buildReadOnlyYoungBits(heap, committed, youngBits);
    }
    RootScanCtx ctx = {heap,          committed,
                       pinRegions,    filter,
                       filterGroupId, onRoot,
                       userCtx,       rawYoungPtr,
                       useYoungBits,  useYoungBits ? youngBits : NULL,
                       0ULL};

    HelixMutatorThreads_ForEach(thread) { scanThreadStack(&ctx, thread); }
    scanCustomRoots(&ctx);
    GCHooks_scanDynamicRoots(dynamicRootScanAdapter, &ctx);
    if (rawYoungPtr != NULL) {
        HelixLocalStack_Flush(rawYoungPtr);
    }
}

#endif // SCALANATIVE_GC_HELIX

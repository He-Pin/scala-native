#if defined(SCALANATIVE_GC_HELIX)

#include "HelixRoots.h"
#include "HelixObject.h"
#include "stackOverflowGuards.h"
#include <stdatomic.h>

typedef struct RootScanCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool pinRegions;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onRoot;
    void *userCtx;
    HelixLocalStack *rawYoungStack;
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
        // In Init-Young STW (YOUNG_ONLY + pinRegions), every pinned
        // Young/Survivor region has all populated cards bulk-dirtied for
        // parallel workerYoungEvac scanning outside STW. Pinning directly on
        // `word < r->top` avoids 64 KiB TLAB linear walks inside
        // HelixHeap_FindObjectContaining.
        if (ctx->pinRegions && ctx->onRoot == NULL) {
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (word < rTop) {
                HelixRegion_SetCyclePinBits(r, HELIX_CYCLE_PIN_YOUNG, true);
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
    Object *obj = HelixHeap_FindObjectContaining(heap, word);
    if (obj == NULL) {
        return;
    }
    if (ctx->pinRegions) {
        uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        uint8_t pinBits = (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY)
                              ? HELIX_CYCLE_PIN_YOUNG
                          : (ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP)
                              ? HELIX_CYCLE_PIN_OLD_GROUP
                              : HELIX_CYCLE_PIN_ALL;
        HelixRegion_SetCyclePinBits(&heap->regions[objRIdx], pinBits, true);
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
}

#endif // SCALANATIVE_GC_HELIX

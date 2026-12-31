#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixRoots.h"
#include "HelixCollectorInternal.h"
#include "staticRoots.h"
#include "staticSections.h"
#include "stackOverflowGuards.h"
#include <stdatomic.h>
#include <string.h>

static inline void helixMaybeRecordYoungPinnedRootWordSTW(HelixRootScanCtx *ctx,
                                                          HelixHeap *heap,
                                                          uintptr_t word) {
    if (ctx->seenWords != NULL) {
        size_t slot = ((size_t)(word >> HELIX_ALLOC_ALIGNMENT_SHIFT) ^
                       (size_t)(word >> (HELIX_ALLOC_ALIGNMENT_SHIFT + 8U))) &
                      (HELIX_STW_OLD_MARK_SEEN_SLOTS - 1U);
        if (ctx->seenWords[slot] == word) {
            return;
        }
        ctx->seenWords[slot] = word;
    }
    HelixHeap_RecordYoungPinnedRootWordSTW(heap, word);
}

static inline void helixPinRawPtrRootTarget(HelixRootScanCtx *ctx,
                                            HelixRegion *r, uintptr_t word) {
    uintptr_t rTop = atomic_load_explicit(&r->top, memory_order_relaxed);
    if (word < rTop) {
        Object *bp = HelixHeap_FindObjectContainingSTW(ctx->heap, word);
        if (bp != NULL) {
            helix_scanObjectConservativeFields(
                ctx->heap, bp, /*pinRegions=*/true,
                /*allowObjectTracer=*/false, /*skipAboveTams=*/false,
                ctx->filter, ctx->filterGroupId, NULL, NULL);
        }
    }
}

static void scanConservativeWord(HelixRootScanCtx *ctx, uintptr_t word) {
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
        bool isRawPtrRegion =
            UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR));
        if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
            if (UNLIKELY(isRawPtrRegion && st == HELIX_REGION_OLD &&
                         ctx->pinRegions && ctx->onRoot == NULL)) {
                helixPinRawPtrRootTarget(ctx, r, word);
            } else if (UNLIKELY(HelixRegion_HasFlag(
                                    r, HELIX_REGION_FLAG_YOUNG_EAGER) &&
                                ctx->pinRegions && ctx->onRoot == NULL)) {
                uintptr_t rTop =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                if (word < rTop) {
                    uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                    HelixRegion *hr = &heap->regions[headId];
                    if ((atomic_load_explicit(&hr->cyclePinned,
                                              memory_order_relaxed) &
                         HELIX_CYCLE_PIN_YOUNG) == 0U) {
                        HelixRegion_SetCyclePinMask(hr, HELIX_CYCLE_PIN_YOUNG);
                    }
                }
            }
            return;
        }
        bool captureRoot =
            (ctx->pinRegions && ctx->onRoot == NULL && !isRawPtrRegion &&
             HelixHeap_ShouldCaptureYoungPinnedRootSTW(heap, r));
        if (!isRawPtrRegion && !captureRoot && HelixRegion_StaysInYoungGc(r)) {
            // Init-Young STW bulk-dirties every populated card of every pinned
            // Young/Survivor region for parallel helix_workerYoungEvac
            // scanning.
            return;
        }
        // In Init-Young STW (YOUNG_ONLY + pinRegions), non-traced pinned
        // Young/Survivor regions have all populated cards swept via
        // `YOUNG_FULL_SCAN`; eligible cycle-pinned non-leaf regions instead
        // record every conservative root word `< r->top` into
        // `youngPinnedRootWords` for exact parallel tracing outside STW.
        // Pinning directly on `word < r->top` avoids 64 KiB TLAB linear walks
        // inside HelixHeap_FindObjectContaining. For
        // `HELIX_REGION_FLAG_RAW_PTR` regions (`HELIX_BM_FULL`), also follow
        // the stack-live `BoxedPtr`'s interior `rawptr` field to pin its target
        // Young/Survivor region. For permanently-pinned `YOUNG_LEAF` regions,
        // still record `HELIX_CYCLE_PIN_YOUNG` when any root points into `r` so
        // Young Pin-Probe (`HELIX_CSET_YOUNG_PINNED`) never probes a
        // stack/global- rooted leaf region.
        if (ctx->pinRegions && ctx->onRoot == NULL) {
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (word < rTop) {
                if (!HelixRegion_StaysInYoungGc(r)) {
                    HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                }
                if (captureRoot) {
                    helixMaybeRecordYoungPinnedRootWordSTW(ctx, heap, word);
                }
                if (UNLIKELY(isRawPtrRegion)) {
                    helixPinRawPtrRootTarget(ctx, r, word);
                }
            }
            return;
        }
    } else if (ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP) {
        const uint64_t *const groupBits =
            ctx->useYoungBits ? ctx->youngBits : NULL;
        if (groupBits != NULL &&
            ((groupBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) == 0ULL) {
            return;
        }
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (ctx->pinRegions && ctx->onRoot == NULL &&
            !HelixRegion_IsInactiveState(st) &&
            UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
            helixPinRawPtrRootTarget(ctx, r, word);
        }
        if (st != HELIX_REGION_OLD ||
            atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                ctx->filterGroupId ||
            HelixRegion_StaysInOldGroup(r)) {
            return;
        }
        if (ctx->pinRegions && ctx->onRoot == NULL) {
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (word < rTop) {
                HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_OLD_GROUP);
            }
            return;
        }
    } else if (ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        if (ctx->seenWords != NULL) {
            size_t slot =
                ((size_t)(word >> HELIX_ALLOC_ALIGNMENT_SHIFT) ^
                 (size_t)(word >> (HELIX_ALLOC_ALIGNMENT_SHIFT + 8U))) &
                (HELIX_STW_OLD_MARK_SEEN_SLOTS - 1U);
            if (ctx->seenWords[slot] == word) {
                return;
            }
            ctx->seenWords[slot] = word;
        }
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st)) {
            return;
        }
        if (ctx->rawYoungStack != NULL &&
            (ctx->deferAllOldMarkRoots ||
             ((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
              atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
                  HELIX_BM_FULL))) {
            uintptr_t tams =
                atomic_load_explicit(&r->tams, memory_order_relaxed);
            if (word < tams) {
                HelixLocalStack_Push(ctx->rawYoungStack, (void *)word);
            }
            return;
        }
        if (!ctx->pinRegions && (word & ~HELIX_ALLOC_ALIGNMENT_MASK) == 0U &&
            HelixBitmap_TestRelaxed(&heap->liveBitmap,
                                    HelixHeap_GranuleIndex(heap, word))) {
            return;
        }
    } else if (ctx->pinRegions && ctx->onRoot == NULL) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (HelixRegion_IsInactiveState(st)) {
            return;
        }
        if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
            helixPinRawPtrRootTarget(ctx, r, word);
        }
        if (HelixRegion_StaysInAllGc(r)) {
            return;
        }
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

NO_SANITIZE void HelixRoots_ScanConservativeRange(HelixRootScanCtx *ctx,
                                                  word_t **from,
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
                    bool isRawPtrRegion = UNLIKELY(
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR));
                    if (st != HELIX_REGION_YOUNG &&
                        st != HELIX_REGION_YOUNG_SURVIVOR) {
                        if (UNLIKELY(isRawPtrRegion &&
                                     st == HELIX_REGION_OLD)) {
                            helixPinRawPtrRootTarget(ctx, r, val);
                        } else if (UNLIKELY(HelixRegion_HasFlag(
                                       r, HELIX_REGION_FLAG_YOUNG_EAGER))) {
                            uintptr_t rTop = atomic_load_explicit(
                                &r->top, memory_order_relaxed);
                            if (val < rTop) {
                                uint32_t headId =
                                    HelixHeap_SpanHeadId(heap, rIdx);
                                HelixRegion *hr = &regions[headId];
                                if ((atomic_load_explicit(
                                         &hr->cyclePinned,
                                         memory_order_relaxed) &
                                     HELIX_CYCLE_PIN_YOUNG) == 0U) {
                                    HelixRegion_SetCyclePinMask(
                                        hr, HELIX_CYCLE_PIN_YOUNG);
                                }
                            }
                        }
                        continue;
                    }
                    bool captureRoot =
                        (!isRawPtrRegion &&
                         HelixHeap_ShouldCaptureYoungPinnedRootSTW(heap, r));
                    if (!isRawPtrRegion && !captureRoot &&
                        HelixRegion_StaysInYoungGc(r)) {
                        continue;
                    }
                    uintptr_t rTop =
                        atomic_load_explicit(&r->top, memory_order_relaxed);
                    if (val < rTop) {
                        if (!HelixRegion_StaysInYoungGc(r)) {
                            HelixRegion_SetCyclePinMask(r,
                                                        HELIX_CYCLE_PIN_YOUNG);
                        }
                        if (captureRoot) {
                            helixMaybeRecordYoungPinnedRootWordSTW(ctx, heap,
                                                                   val);
                        }
                        if (UNLIKELY(isRawPtrRegion)) {
                            helixPinRawPtrRootTarget(ctx, r, val);
                        }
                    }
                });
            return;
        }
        for (uint8_t *cur = alignedFrom; cur < limit; cur += stride) {
            uintptr_t val;
            HELIX_NOSAN_COPY_BYTES(&val, cur, sizeof(val));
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
            bool isRawPtrRegion =
                UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR));
            if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
                if (UNLIKELY(isRawPtrRegion && st == HELIX_REGION_OLD)) {
                    helixPinRawPtrRootTarget(ctx, r, val);
                } else if (UNLIKELY(HelixRegion_HasFlag(
                               r, HELIX_REGION_FLAG_YOUNG_EAGER))) {
                    uintptr_t rTop =
                        atomic_load_explicit(&r->top, memory_order_relaxed);
                    if (val < rTop) {
                        uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                        HelixRegion *hr = &regions[headId];
                        if ((atomic_load_explicit(&hr->cyclePinned,
                                                  memory_order_relaxed) &
                             HELIX_CYCLE_PIN_YOUNG) == 0U) {
                            HelixRegion_SetCyclePinMask(hr,
                                                        HELIX_CYCLE_PIN_YOUNG);
                        }
                    }
                }
                continue;
            }
            bool captureRoot =
                (!isRawPtrRegion &&
                 HelixHeap_ShouldCaptureYoungPinnedRootSTW(heap, r));
            if (!isRawPtrRegion && !captureRoot &&
                HelixRegion_StaysInYoungGc(r)) {
                continue;
            }
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (val < rTop) {
                if (!HelixRegion_StaysInYoungGc(r)) {
                    HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                }
                if (captureRoot) {
                    helixMaybeRecordYoungPinnedRootWordSTW(ctx, heap, val);
                }
                if (UNLIKELY(isRawPtrRegion)) {
                    helixPinRawPtrRootTarget(ctx, r, val);
                }
            }
        }
        return;
    }

    if (ctx->filter == HELIX_ROOT_FILTER_OLD_GROUP && ctx->pinRegions &&
        ctx->onRoot == NULL && stride == sizeof(word_t)) {
        const uint64_t *const groupBits =
            ctx->useYoungBits ? ctx->youngBits : NULL;
        const int32_t targetGroupId = ctx->filterGroupId;
        HELIX_SIMD_FOR_EACH_HEAP_WORD(
            alignedFrom, limit, heapBase, heapSpan, val, {
                uint32_t rIdx = (uint32_t)((val - heapBase) >> regionShift);
                if (rIdx >= committed) {
                    continue;
                }
                if (groupBits != NULL &&
                    ((groupBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) == 0ULL) {
                    continue;
                }
                HelixRegion *r = &regions[rIdx];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if (UNLIKELY(
                        HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR) &&
                        !HelixRegion_IsInactiveState(st))) {
                    helixPinRawPtrRootTarget(ctx, r, val);
                }
                if (st != HELIX_REGION_OLD ||
                    atomic_load_explicit(&r->groupId, memory_order_relaxed) !=
                        targetGroupId ||
                    HelixRegion_StaysInOldGroup(r)) {
                    continue;
                }
                uintptr_t rTop =
                    atomic_load_explicit(&r->top, memory_order_relaxed);
                if (val < rTop) {
                    HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_OLD_GROUP);
                }
            });
        return;
    }

    if (stride == sizeof(word_t)) {
        HELIX_SIMD_FOR_EACH_HEAP_WORD(alignedFrom, limit, heapBase, heapSpan,
                                      val, { scanConservativeWord(ctx, val); });
        return;
    }
    for (uint8_t *cur = alignedFrom; cur < limit; cur += stride) {
        uintptr_t val;
        HELIX_NOSAN_COPY_BYTES(&val, cur, sizeof(val));
        if ((val - heapBase) < heapSpan) {
            scanConservativeWord(ctx, val);
        }
    }
}

NO_SANITIZE void HelixRoots_DynamicRootScanAdapter(void *rawCtx, void *low,
                                                   void *high) {
    HelixRootScanCtx *ctx = (HelixRootScanCtx *)rawCtx;
    if (high <= low)
        return;
    size_t words = ((uintptr_t)high - (uintptr_t)low) / sizeof(word_t);
    HelixRoots_ScanConservativeRange(ctx, (word_t **)low, words,
                                     sizeof(word_t));
}

#ifdef SN_ASAN
// Scan a single ASan fake-stack frame `[low, high)` while skipping poisoned
// ASan redzones, out-of-scope locals, and freed (`0xf5`) fake-stack slots:
// ASan reuses fake-stack slots in a per-size-class ring without zeroing old
// payloads, so scanning poisoned bytes would retain stale heap pointers from
// earlier returned functions. Every live in-scope local word is guaranteed
// unpoisoned by ASan.
static NO_SANITIZE void helixScanAsanFakeFrame(void *rawCtx, void *low,
                                               void *high) {
    HelixRootScanCtx *ctx = (HelixRootScanCtx *)rawCtx;
    if (high <= low) {
        return;
    }
    uintptr_t cur = ((uintptr_t)low + (sizeof(word_t) - 1U)) &
                    ~(uintptr_t)(sizeof(word_t) - 1U);
    uintptr_t end = (uintptr_t)high & ~(uintptr_t)(sizeof(word_t) - 1U);
    while (cur < end) {
        if (!__asan_address_is_poisoned((const void *)cur)) {
            word_t w = 0U;
            HELIX_NOSAN_COPY_BYTES(&w, (const void *)cur, sizeof(word_t));
            ctx->scannedBytes += sizeof(word_t);
            if (HelixHeap_ContainsAddr(ctx->heap, w)) {
                scanConservativeWord(ctx, w);
            }
        }
        cur += sizeof(word_t);
    }
}

NOINLINE NO_SANITIZE void HelixRoots_ScanAsanFakeFrames(HelixRootScanCtx *ctx,
                                                        void *low, void *high,
                                                        void *asanFakeStack) {
    if (asanFakeStack == NULL || high <= low) {
        return;
    }
    AsanFakeStack_scanFrames(helixScanAsanFakeFrame, ctx, low, high,
                             asanFakeStack);
}
#endif

static int extractThreadStackRanges(MutatorThread *thread,
                                    StackScanRange outRanges[2],
                                    const RegistersBuffer **outRegs,
                                    void **outAltStack,
                                    size_t *outAltStackSize) {
    *outAltStack = NULL;
    *outAltStackSize = 0U;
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
    *outRegs = regsToScan;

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
            *outAltStack = thread->threadInfo->signalHandlerStack;
            *outAltStackSize = thread->threadInfo->signalHandlerStackSize;
        }
    }
#endif

    word_t **rangeStart = stackTop < stackBottom ? stackTop : stackBottom;
    word_t **rangeEnd = stackTop < stackBottom ? stackBottom : stackTop;
    return threadStackScanableRanges(rangeStart, rangeEnd, thread->threadInfo,
                                     outRanges);
}

static inline bool helixAlignStackScanRange(StackScanRange r, uintptr_t *outLo,
                                            uintptr_t *outHi) {
    const uintptr_t alignMask = ~(sizeof(word_t) - 1U);
    uintptr_t lo = (uintptr_t)r.from & alignMask;
    uintptr_t hi = (uintptr_t)r.to & alignMask;
    if (hi <= lo) {
        return false;
    }
    *outLo = lo;
    *outHi = hi;
    return true;
}

HELIX_INTERNAL int HelixRoots_GetThreadScanRanges(
    MutatorThread *thread, HelixThreadStackExtent outRanges[2],
    const void **outRegs, size_t *outRegBytes, size_t *outRegStride,
    void **outAltStack, size_t *outAltStackBytes) {
    StackScanRange raw[2];
    const RegistersBuffer *regs = NULL;
    void *alt = NULL;
    size_t altSize = 0U;
    int n = extractThreadStackRanges(thread, raw, &regs, &alt, &altSize);
    int valid = 0;
    for (int i = 0; i < n && i < 2; i++) {
        uintptr_t lo = 0U;
        uintptr_t hi = 0U;
        if (helixAlignStackScanRange(raw[i], &lo, &hi)) {
            outRanges[valid].lo = lo;
            outRanges[valid].hi = hi;
            valid++;
        }
    }
    if (outRegs != NULL) {
        *outRegs = (const void *)regs;
    }
    if (outRegBytes != NULL) {
        *outRegBytes = sizeof(thread->registersBuffer);
    }
    if (outRegStride != NULL) {
#if defined(CAPTURE_SETJMP)
        *outRegStride = sizeof(uint32_t);
#else
        *outRegStride = sizeof(word_t);
#endif
    }
    if (outAltStack != NULL) {
        *outAltStack = alt;
    }
    if (outAltStackBytes != NULL) {
        *outAltStackBytes = altSize;
    }
    return valid;
}

size_t HelixRoots_CollectLargeThreadStackChunks(MutatorThread *thread,
                                                HelixStwRangeChunk *outChunks,
                                                size_t maxChunks,
                                                size_t *outAddedBytes,
                                                size_t *outTotalStackBytes) {
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        return 0U;
    }
    StackScanRange ranges[2];
    const RegistersBuffer *regsToScan = NULL;
    void *altStack = NULL;
    size_t altStackSize = 0U;
    int nRanges = extractThreadStackRanges(thread, ranges, &regsToScan,
                                           &altStack, &altStackSize);
    void *asanFakeStack = HelixMutatorThread_LoadAsanFakeStack(thread);
    (void)asanFakeStack;
    size_t produced = 0U;
    size_t addedBytes = 0U;
    size_t totalBytes = altStack != NULL ? altStackSize : 0U;
    totalBytes += sizeof(thread->registersBuffer);
    bool overflowed = false;
    for (int i = 0; i < nRanges; i++) {
        uintptr_t lo = 0U;
        uintptr_t hi = 0U;
        if (!helixAlignStackScanRange(ranges[i], &lo, &hi)) {
            continue;
        }
        size_t span = (size_t)(hi - lo);
        totalBytes += span;
        if (overflowed || outChunks == NULL ||
            span <= HELIX_STW_RANGE_CHUNK_BYTES) {
            continue;
        }
        size_t need = (span + HELIX_STW_RANGE_CHUNK_BYTES - 1U) /
                      HELIX_STW_RANGE_CHUNK_BYTES;
        if (produced + need > maxChunks) {
            overflowed = true;
            continue;
        }
        for (uintptr_t p = lo; p < hi; p += HELIX_STW_RANGE_CHUNK_BYTES) {
            uintptr_t chunkEnd = p + HELIX_STW_RANGE_CHUNK_BYTES;
            if (chunkEnd > hi) {
                chunkEnd = hi;
            }
            outChunks[produced].low = (void *)p;
            outChunks[produced].high = (void *)chunkEnd;
#ifdef SN_ASAN
            outChunks[produced].asanFakeStack = asanFakeStack;
#endif
            outChunks[produced].isCustomRoot = false;
            produced++;
        }
        addedBytes += span;
    }
    if (outTotalStackBytes != NULL) {
        *outTotalStackBytes += totalBytes;
    }
    if (overflowed) {
        return SIZE_MAX; // Overflow signal: caller falls back cleanly
    }
    if (outAddedBytes != NULL) {
        *outAddedBytes += addedBytes;
    }
    return produced;
}

NO_SANITIZE void HelixRoots_ScanThreadStackWithChunking(HelixRootScanCtx *ctx,
                                                        MutatorThread *thread,
                                                        bool skipLargeRanges) {
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        return;
    }
    StackScanRange ranges[2];
    const RegistersBuffer *regsToScan = NULL;
    void *altStack = NULL;
    size_t altStackSize = 0U;
    int nRanges = extractThreadStackRanges(thread, ranges, &regsToScan,
                                           &altStack, &altStackSize);
    void *asanFakeStack = HelixMutatorThread_LoadAsanFakeStack(thread);
    if (altStack != NULL && altStackSize > 0U) {
        HelixRoots_ScanConservativeRange(ctx, (word_t **)altStack,
                                         altStackSize / sizeof(word_t),
                                         sizeof(word_t));
        HelixRoots_ScanAsanFakeFrames(
            ctx, altStack, (char *)altStack + altStackSize, asanFakeStack);
    }
    for (int i = 0; i < nRanges; i++) {
        uintptr_t lo = 0U;
        uintptr_t hi = 0U;
        if (!helixAlignStackScanRange(ranges[i], &lo, &hi)) {
            continue;
        }
        size_t spanBytes = (size_t)(hi - lo);
        if (skipLargeRanges && spanBytes > HELIX_STW_RANGE_CHUNK_BYTES) {
            continue;
        }
        HelixRoots_ScanConservativeRange(
            ctx, (word_t **)lo, spanBytes / sizeof(word_t), sizeof(word_t));
        HelixRoots_ScanAsanFakeFrames(ctx, (void *)lo, (void *)hi,
                                      asanFakeStack);
    }

    size_t regBytes = sizeof(thread->registersBuffer);
    size_t regStride =
#if defined(CAPTURE_SETJMP)
        sizeof(uint32_t);
#else
        sizeof(word_t);
#endif
    HelixRoots_ScanConservativeRange(ctx, (word_t **)regsToScan,
                                     regBytes / sizeof(word_t), regStride);
    HelixRoots_ScanAsanFakeFrames(ctx, (void *)regsToScan,
                                  (char *)regsToScan + regBytes, asanFakeStack);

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

NO_SANITIZE void HelixRoots_ScanThreadStack(HelixRootScanCtx *ctx,
                                            MutatorThread *thread) {
    HelixRoots_ScanThreadStackWithChunking(ctx, thread, false);
}

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
static inline INLINE void scanCustomCompressed32(HelixRootScanCtx *ctx,
                                                 uint32_t enc, size_t maxEnc,
                                                 uintptr_t decodeBase) {
    if (enc < HELIX_COMPRESSED_HEAP_MIN_ENC || (size_t)enc >= maxEnc) {
        return;
    }
    HelixHeap *const heap = ctx->heap;
    uintptr_t addr = decodeBase + ((uintptr_t)enc << HELIX_COMPRESSED_SHIFT);
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= ctx->committed) {
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (HelixRegion_IsInactiveState(st)) {
        return;
    }
    uintptr_t rTop = atomic_load_explicit(&r->top, memory_order_acquire);
    if (addr >= rTop) {
        return;
    }
    // Compressed references always target an exact managed object base address
    // (never interior bytes). When the region's allocBitmap is FULL, reject
    // non-object-start words immediately to prevent false pinning.
    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
            HELIX_BM_FULL &&
        !HelixBitmap_Test(&heap->allocBitmap,
                          HelixHeap_GranuleIndex(heap, addr))) {
        return;
    }
    scanConservativeWord(ctx, addr);
}
#endif

void *HelixRoots_EffectiveCustomRootEnd(void *low, void *high) {
    if (high <= low) {
        return high;
    }
    uintptr_t rtPoolLo = (uintptr_t)scalanative_runtime_class_pool();
    if (rtPoolLo != 0U && (uintptr_t)low == rtPoolLo) {
        size_t poolSize = scalanative_runtime_class_pool_size();
        if ((uintptr_t)high == rtPoolLo + poolSize) {
            size_t used = scalanative_runtime_class_pool_used();
            if (used < poolSize) {
                return (void *)(rtPoolLo + used);
            }
        }
    }
    return high;
}

NO_SANITIZE void HelixRoots_ScanCustomRootRange(HelixRootScanCtx *ctx,
                                                void *low, void *high) {
    high = HelixRoots_EffectiveCustomRootEnd(low, high);
    if (high <= low) {
        return;
    }
    size_t bytes = (uintptr_t)high - (uintptr_t)low;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    // Static `__sn_globals` (64-bit module slots) and `runtimeClassPool`
    // (16B-aligned runtime `java.lang.Class` RTTIs whose reference fields are
    // wide 64-bit via `wideRefClasses`) hold zero 32-bit compressed slots;
    // scan via the fast 64-bit SIMD range scanner without 32-bit splitting so
    // 32-bit RTTI integers (flags/classRef/size) never cause false pins.
    const SNStaticSection *globalsSec = scalanative_static_globals_section();
    uintptr_t rtPoolLo = (uintptr_t)scalanative_runtime_class_pool();
    uintptr_t rtPoolHi =
        rtPoolLo != 0U ? rtPoolLo + scalanative_runtime_class_pool_size() : 0U;
    bool inWideStaticRoot =
        (globalsSec != NULL && (uintptr_t)low >= (uintptr_t)globalsSec->start &&
         (uintptr_t)high <= (uintptr_t)globalsSec->end) ||
        (rtPoolHi > rtPoolLo && (uintptr_t)low >= rtPoolLo &&
         (uintptr_t)high <= rtPoolHi);
    if (inWideStaticRoot && (((uintptr_t)low & (sizeof(word_t) - 1U)) == 0U)) {
        size_t words = bytes / sizeof(word_t);
        HelixRoots_ScanConservativeRange(ctx, (word_t **)low, words,
                                         sizeof(word_t));
        return;
    }
    HelixHeap *const heap = ctx->heap;
    size_t committedEnc =
        ((size_t)ctx->committed << heap->regionShift) >> HELIX_COMPRESSED_SHIFT;
    size_t maxEnc = (size_t)HELIX_COMPRESSED_HEAP_MIN_ENC + committedEnc;
    if (maxEnc > (size_t)HELIX_COMPRESSED_STATIC_TAG) {
        maxEnc = (size_t)HELIX_COMPRESSED_STATIC_TAG;
    }
    const uintptr_t decodeBase = scalanative_GC_helix_heap_decode_base;
    uintptr_t cur = ((uintptr_t)low + 3U) & ~(uintptr_t)3U;
    uintptr_t end = (uintptr_t)high & ~(uintptr_t)3U;
    if (end > cur) {
        ctx->scannedBytes += (uint64_t)(end - cur);
    }
    if ((cur & (sizeof(word_t) - 1U)) != 0U && cur + sizeof(uint32_t) <= end) {
        uint32_t enc = 0U;
        HELIX_NOSAN_COPY_BYTES(&enc, (const void *)cur, sizeof(uint32_t));
        scanCustomCompressed32(ctx, enc, maxEnc, decodeBase);
        cur += sizeof(uint32_t);
    }
    while (cur + sizeof(word_t) <= end) {
        word_t w = 0;
        HELIX_NOSAN_COPY_BYTES(&w, (const void *)cur, sizeof(word_t));
        if (HelixHeap_ContainsAddr(heap, w)) {
            scanConservativeWord(ctx, w);
        }
        // Always also scan both 32-bit halves: a custom-root / SafeZone object
        // may pack a 32-bit compressed ref adjacent to a small 32-bit scalar
        // (e.g. `1` or `2` matching `heapBase >> 32`) whose combined 64-bit
        // pattern happens to fall in `[heapBase, heapBase + heapMaxBytes)`.
        // The `0x00100000` guard band + `allocBitmap` check reject false pins.
        scanCustomCompressed32(ctx, (uint32_t)w, maxEnc, decodeBase);
        scanCustomCompressed32(ctx, (uint32_t)(w >> 32), maxEnc, decodeBase);
        cur += sizeof(word_t);
    }
    if (cur + sizeof(uint32_t) <= end) {
        uint32_t enc = 0U;
        HELIX_NOSAN_COPY_BYTES(&enc, (const void *)cur, sizeof(uint32_t));
        scanCustomCompressed32(ctx, enc, maxEnc, decodeBase);
    }
#else
    size_t words = bytes / sizeof(word_t);
    HelixRoots_ScanConservativeRange(ctx, (word_t **)low, words,
                                     sizeof(word_t));
#endif
}

static void scanCustomRoots(HelixRootScanCtx *ctx) {
    HelixCustomRoots *roots = &ctx->heap->customRoots;
    mutex_lock(&roots->lock);
    for (HelixRootNode *it = roots->head; it != NULL; it = it->next) {
        if (it->high > it->low) {
            HelixRoots_ScanCustomRootRange(ctx, it->low, it->high);
        }
    }
    mutex_unlock(&roots->lock);
}

void HelixRoots_BuildReadOnlyYoungBits(HelixHeap *heap, uint32_t committed,
                                       uint64_t *youngBits) {
    size_t nWords = ((size_t)committed + 63u) >> 6;
    if (LIKELY(heap->youngRegionBitmap != NULL &&
               heap->rawPtrRegionBitmap != NULL)) {
        const bool includeYoungEager =
            heap->youngEagerLeafBitmap != NULL &&
            HelixHeap_YoungEagerLeafRegions(heap) > 0U &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed);
        // O(active Young + RAW_PTR + YOUNG_EAGER words) summary scan: skips 64
        // clean Old/Humongous/Free regions per L1 bitmap word load (784 B total
        // at 196 GiB = 6,272 regions, 0 descriptor cache misses on Old words).
        for (size_t w = 0U; w < nWords; w++) {
            uint64_t validMask =
                HelixSwar_ValidWordMask64(committed, (uint32_t)w);
            uint64_t eagerW =
                includeYoungEager
                    ? atomic_load_explicit(&heap->youngEagerLeafBitmap[w],
                                           memory_order_relaxed)
                    : 0ULL;
            uint64_t cand = (atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                  memory_order_relaxed) |
                             atomic_load_explicit(&heap->rawPtrRegionBitmap[w],
                                                  memory_order_relaxed) |
                             eagerW) &
                            validMask;
            uint64_t outWord = 0ULL;
            while (cand != 0ULL) {
                unsigned bit = HelixSwar_Ctz64(cand);
                cand = HelixSwar_ClearLowestBit64(cand);
                uint32_t ri = ((uint32_t)w << 6) + (uint32_t)bit;
                HelixRegion *rr = &heap->regions[ri];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &rr->state, memory_order_relaxed);
                bool isRaw = HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_RAW_PTR);
                bool isYoungEager =
                    includeYoungEager &&
                    HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_YOUNG_EAGER) &&
                    !HelixRegion_IsInactiveState(st);
                if (((st == HELIX_REGION_YOUNG ||
                      st == HELIX_REGION_YOUNG_SURVIVOR) &&
                     (!HelixRegion_StaysInYoungGc(rr) || isRaw)) ||
                    (st == HELIX_REGION_OLD && isRaw) || isYoungEager) {
                    outWord |= (1ULL << bit);
                }
            }
            youngBits[w] = outWord;
        }
        return;
    }
    const bool includeYoungEagerFallback =
        HelixHeap_YoungEagerLeafRegions(heap) > 0U &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed);
    memset(youngBits, 0, nWords * sizeof(uint64_t));
    for (uint32_t ri = 0; ri < committed; ri++) {
        HelixRegion *rr = &heap->regions[ri];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &rr->state, memory_order_relaxed);
        bool isYoungEager =
            includeYoungEagerFallback &&
            HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_YOUNG_EAGER) &&
            !HelixRegion_IsInactiveState(st);
        if (((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
             (!HelixRegion_StaysInYoungGc(rr) ||
              HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_RAW_PTR))) ||
            (st == HELIX_REGION_OLD &&
             HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_RAW_PTR)) ||
            isYoungEager) {
            youngBits[ri >> 6] |= (1ULL << (ri & 63u));
        }
    }
}

bool HelixRoots_BuildReadOnlyOldGroupBits(HelixHeap *heap, uint32_t committed,
                                          int32_t filterGroupId,
                                          uint64_t *groupBits) {
    if (committed == 0U) {
        return false;
    }
    size_t nWords = ((size_t)committed + 63u) >> 6;
    uint64_t anyBit = 0ULL;
    if (LIKELY(heap->rawPtrRegionBitmap != NULL)) {
        for (size_t w = 0U; w < nWords; w++) {
            uint64_t validMask =
                HelixSwar_ValidWordMask64(committed, (uint32_t)w);
            uint64_t raw = atomic_load_explicit(&heap->rawPtrRegionBitmap[w],
                                                memory_order_relaxed) &
                           validMask;
            groupBits[w] = raw;
            anyBit |= raw;
        }
        if (filterGroupId >= 0 &&
            (uint32_t)filterGroupId < heap->groupPlan.groupCount &&
            heap->groupPlan.groups[filterGroupId].regionIds != NULL) {
            const HelixGroup *grp = &heap->groupPlan.groups[filterGroupId];
            for (uint32_t i = 0U; i < grp->count; i++) {
                uint32_t ri = grp->regionIds[i];
                if (ri >= committed) {
                    continue;
                }
                HelixRegion *rr = &heap->regions[ri];
                uint32_t span = 1U;
                if (HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_SUPER_HEAD) &&
                    rr->humongousSpan >= 2U &&
                    rr->humongousSpan <= HELIX_MEDIUM_SUPER_SPAN) {
                    span = rr->humongousSpan;
                }
                for (uint32_t k = 0U; k < span && ri + k < committed; k++) {
                    HelixRegion *rk = &heap->regions[ri + k];
                    HelixRegionState st =
                        (HelixRegionState)atomic_load_explicit(
                            &rk->state, memory_order_relaxed);
                    if (st == HELIX_REGION_OLD &&
                        atomic_load_explicit(&rk->groupId,
                                             memory_order_relaxed) ==
                            filterGroupId &&
                        !HelixRegion_StaysInOldGroup(rk)) {
                        uint32_t idx = ri + k;
                        groupBits[idx >> 6] |= (1ULL << (idx & 63u));
                        anyBit |= 1ULL;
                    }
                }
            }
            return anyBit != 0ULL;
        }
        if (heap->oldRegionBitmap != NULL) {
            for (size_t w = 0U; w < nWords; w++) {
                uint64_t validMask =
                    HelixSwar_ValidWordMask64(committed, (uint32_t)w);
                uint64_t cand = atomic_load_explicit(&heap->oldRegionBitmap[w],
                                                     memory_order_relaxed) &
                                validMask;
                while (cand != 0ULL) {
                    unsigned bit = HelixSwar_Ctz64(cand);
                    cand = HelixSwar_ClearLowestBit64(cand);
                    uint32_t ri = ((uint32_t)w << 6) + (uint32_t)bit;
                    HelixRegion *rr = &heap->regions[ri];
                    HelixRegionState st =
                        (HelixRegionState)atomic_load_explicit(
                            &rr->state, memory_order_relaxed);
                    if (st == HELIX_REGION_OLD &&
                        atomic_load_explicit(&rr->groupId,
                                             memory_order_relaxed) ==
                            filterGroupId &&
                        !HelixRegion_StaysInOldGroup(rr)) {
                        groupBits[w] |= (1ULL << bit);
                        anyBit |= 1ULL;
                    }
                }
            }
            return anyBit != 0ULL;
        }
    }
    for (size_t w = 0U; w < nWords; w++) {
        uint64_t wordBits = 0ULL;
        uint32_t baseRi = (uint32_t)(w << 6);
        uint32_t limit = committed > baseRi ? (committed - baseRi) : 0U;
        if (limit > 64U) {
            limit = 64U;
        }
        for (uint32_t b = 0U; b < limit; b++) {
            uint32_t ri = baseRi + b;
            HelixRegion *rr = &heap->regions[ri];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &rr->state, memory_order_relaxed);
            bool isRaw = HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_RAW_PTR) &&
                         !HelixRegion_IsInactiveState(st);
            bool inGrp =
                (st == HELIX_REGION_OLD &&
                 atomic_load_explicit(&rr->groupId, memory_order_relaxed) ==
                     filterGroupId &&
                 !HelixRegion_StaysInOldGroup(rr));
            if (isRaw || inGrp) {
                wordBits |= (1ULL << b);
            }
        }
        groupBits[w] = wordBits;
        anyBit |= wordBits;
    }
    return anyBit != 0ULL;
}

void HelixRoots_ScanAll(HelixHeap *heap, bool pinRegions,
                        HelixRootFilter filter, int32_t filterGroupId,
                        HelixRootObjectCallback onRoot, void *userCtx) {
    atomic_thread_fence(memory_order_seq_cst);
    HelixLocalStack rawYoungStack;
    HelixLocalStack *rawYoungPtr = NULL;
    bool deferAllOldMarkRoots = false;
    uintptr_t seenWordsBuf[HELIX_STW_OLD_MARK_SEEN_SLOTS];
    uintptr_t *seenWordsPtr = NULL;
    if (filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        HelixLocalStack_Init(&rawYoungStack, &heap->oldMarkRawYoungRoots);
        rawYoungPtr = &rawYoungStack;
        deferAllOldMarkRoots =
            (!pinRegions && !atomic_load_explicit(&heap->checkmarkEnabled,
                                                  memory_order_relaxed));
        if (deferAllOldMarkRoots) {
            memset(seenWordsBuf, 0, sizeof(seenWordsBuf));
            seenWordsPtr = seenWordsBuf;
        }
    } else if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY && pinRegions &&
               onRoot == NULL && heap->youngPinnedRootCaptureActive) {
        memset(seenWordsBuf, 0, sizeof(seenWordsBuf));
        seenWordsPtr = seenWordsBuf;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint64_t stackYoungBits[HELIX_YOUNG_BITSET_WORDS];
    uint64_t *youngBitsBuf = NULL;
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY ||
        (filter == HELIX_ROOT_FILTER_OLD_GROUP && pinRegions &&
         onRoot == NULL)) {
        if (LIKELY(heap->stwYoungRootBitmap != NULL &&
                   committed <= heap->maxRegions)) {
            youngBitsBuf = heap->stwYoungRootBitmap;
        } else if (committed <= HELIX_YOUNG_BITSET_MAX_REGIONS) {
            youngBitsBuf = stackYoungBits;
        }
    }
    bool useYoungBits = (youngBitsBuf != NULL);
    if (useYoungBits) {
        if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
            HelixRoots_BuildReadOnlyYoungBits(heap, committed, youngBitsBuf);
        } else if (!HelixRoots_BuildReadOnlyOldGroupBits(
                       heap, committed, filterGroupId, youngBitsBuf)) {
            return;
        }
    }
    HelixRootScanCtx ctx = {heap,
                            committed,
                            pinRegions,
                            filter,
                            filterGroupId,
                            onRoot,
                            userCtx,
                            rawYoungPtr,
                            useYoungBits,
                            youngBitsBuf,
                            deferAllOldMarkRoots,
                            seenWordsPtr,
                            0ULL};

    HelixMutatorThreads_ForEach(thread) {
        HelixRoots_ScanThreadStack(&ctx, thread);
    }
    scanCustomRoots(&ctx);
    GCHooks_scanDynamicRoots(HelixRoots_DynamicRootScanAdapter, &ctx);
    if (rawYoungPtr != NULL) {
        HelixLocalStack_Flush(rawYoungPtr);
    }
}

NO_SANITIZE void HelixRoots_ScanExactRootsSTW(HelixHeap *heap,
                                              HelixRootObjectCallback onRoot,
                                              void *userCtx) {
    atomic_thread_fence(memory_order_seq_cst);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    HelixRootScanCtx ctx = {heap,
                            committed,
                            /*pinRegions=*/false,
                            HELIX_ROOT_FILTER_ALL,
                            -1,
                            onRoot,
                            userCtx,
                            NULL,
                            false,
                            NULL,
                            false,
                            NULL,
                            0ULL};

    HelixMutatorThreads_ForEach(thread) {
        if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
            continue;
        }
        for (int i = 0; i < 3; i++) {
            if (thread->tlsSlots[i] != NULL) {
                uintptr_t val = *(uintptr_t *)thread->tlsSlots[i];
                if (HelixHeap_ContainsAddr(heap, val)) {
                    scanConservativeWord(&ctx, val);
                }
            }
        }
    }
    // Scan static Scala root sections (`__sn_globals`, `runtimeClassPool`),
    // exact custom C-root ranges (unit-test globals), and exact movable
    // `StableRef[T]` off-heap slots, skipping mutable C-heap `Zone`
    // (`MemoryPool`) arenas tagged with `HELIX_ROOT_FLAG_ZONE_ARENA` and
    // conservative `GCHooks_scanDynamicRoots` providers (which include parked
    // OS carrier-thread waiting stacks in `delimcc_oneshot.c`; both are
    // captured conservatively at t=0 in `checkmarkInitRoots` under Yuasa SATB
    // and scanned via `HelixRoots_ScanAll` with conservative pre-TAMS
    // filtering).
    HelixCustomRoots *roots = &heap->customRoots;
    mutex_lock(&roots->lock);
    for (HelixRootNode *it = roots->head; it != NULL; it = it->next) {
        if (it->high <= it->low) {
            continue;
        }
        if ((it->flags & HELIX_ROOT_FLAG_ZONE_ARENA) == 0U) {
            HelixRoots_ScanCustomRootRange(&ctx, it->low, it->high);
        }
    }
    mutex_unlock(&roots->lock);
    HelixStableRef_VisitRootsSTW(heap, onRoot, userCtx);
}

void HelixRoots_PrimeStackGuardCache(void) {
    // Prime stackOverflowGuards.h's TU-local non-atomic `static size_t
    // computed` inside HelixRoots.c (the exact TU that executes
    // HelixRoots_ScanThreadStack
    // -> threadStackScanableLimit) once on the coordinator before waking
    // parallel STW workers.
    (void)stackGuardPages();
}

#endif // defined(SCALANATIVE_GC_HELIX)

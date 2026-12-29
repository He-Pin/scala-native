#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixRoots.h"
#include "HelixCollectorInternal.h"
#include "staticRoots.h"
#include "staticSections.h"
#include "stackOverflowGuards.h"
#include <stdatomic.h>
#if defined(SCALANATIVE_HELIX_STATEPOINT)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "HelixStackMap.h"
#if defined(SCALANATIVE_HELIX_STACKFRAME)
#include "HelixStackFrame.h"
static HelixStackFrameState g_sfState;
static bool g_sfEnabled = false;
static bool g_sfReady = false;
#endif
static atomic_int g_smInitState = 0; // 0=uninit, 1=initing, 2=done
static bool g_smAvailable = false;
static bool g_smLoadedInPause = false;
static bool g_smAtexitRegistered = false;
static int g_smLogMode = 0; // 0=off, 1=exit summary, 2=verbose per-cycle
static _Atomic(uint64_t) g_spScans = 0;
static _Atomic(uint64_t) g_spReadyCount = 0;
static _Atomic(uint64_t) g_spPreciseFrames = 0;
static _Atomic(uint64_t) g_spPreciseSlots = 0;
static _Atomic(uint64_t) g_spFallbackWords = 0;
static _Atomic(uint64_t) g_spDeferred = 0;
static _Atomic(uint64_t) g_spPinned = 0;
static _Atomic(uint64_t) g_spRelocCycles = 0;
static _Atomic(uint64_t) g_spRelocOldPhase4 = 0;
static _Atomic(uint64_t) g_spRelocSlots = 0;
static _Atomic(uint64_t) g_spRelocForwarded = 0;
// Where each thread stack walk started: at a runtime entry's record, at the
// caller of a frame that switched to Unmanaged, or nowhere (conservative).
static _Atomic(uint64_t) g_spAnchorExact = 0;
static _Atomic(uint64_t) g_spAnchorUnmanaged = 0;
static _Atomic(uint64_t) g_spAnchorNone = 0;
// Young regions pinned by a word that is not known to be a reference: in a
// stack range scanned conservatively, in saved registers, or in a thread's
// own root slots. Then all pinned young regions, whatever pinned them, and all
// young regions, summed over the young cycles.
static _Atomic(uint64_t) g_spPinsStack = 0;
static _Atomic(uint64_t) g_spPinsRegisters = 0;
static _Atomic(uint64_t) g_spPinsThread = 0;
static _Atomic(uint64_t) g_spPinnedYoung = 0;
static _Atomic(uint64_t) g_spYoungRegions = 0;

static int parseStatepointLogEnv(const char *env) {
    if (env == NULL || env[0] == '\0' || (env[0] == '0' && env[1] == '\0')) {
        return 0;
    }
    if ((env[0] == '2' && env[1] == '\0') || strcmp(env, "verbose") == 0) {
        return 2;
    }
    return 1;
}

static void helixStatepointSummaryDump(void) {
    fprintf(stderr,
            "[HelixStatepoint] summary scans=%llu ready=%llu "
            "precise_frames=%llu precise_slots=%llu fallback_words=%llu "
            "deferred=%llu pinned=%llu reloc_cycles=%llu old_phase4=%llu "
            "reloc_slots=%llu forwarded=%llu\n",
            (unsigned long long)atomic_load_explicit(&g_spScans,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spReadyCount,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spPreciseFrames,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spPreciseSlots,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spFallbackWords,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spDeferred,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spPinned,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spRelocCycles,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spRelocOldPhase4,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spRelocSlots,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spRelocForwarded,
                                                     memory_order_relaxed));
    fprintf(
        stderr,
        "[HelixStatepoint] walk_start exact=%llu unmanaged=%llu none=%llu\n",
        (unsigned long long)atomic_load_explicit(&g_spAnchorExact,
                                                 memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&g_spAnchorUnmanaged,
                                                 memory_order_relaxed),
        (unsigned long long)atomic_load_explicit(&g_spAnchorNone,
                                                 memory_order_relaxed));
    fprintf(stderr,
            "[HelixStatepoint] young_pins stack=%llu registers=%llu "
            "thread=%llu all=%llu young_regions=%llu\n",
            (unsigned long long)atomic_load_explicit(&g_spPinsStack,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spPinsRegisters,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spPinsThread,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spPinnedYoung,
                                                     memory_order_relaxed),
            (unsigned long long)atomic_load_explicit(&g_spYoungRegions,
                                                     memory_order_relaxed));
}

int HelixRoots_GetStatepointLogMode(void) { return g_smLogMode; }

void HelixRoots_RecordYoungPins(size_t pinned, size_t youngRegions) {
    if (g_smLogMode == 0)
        return;
    atomic_fetch_add_explicit(&g_spPinnedYoung, (uint64_t)pinned,
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&g_spYoungRegions, (uint64_t)youngRegions,
                              memory_order_relaxed);
}

void HelixRoots_RecordRelocateStats(size_t slots, size_t forwarded,
                                    int oldPhase4) {
    if (g_smLogMode == 0)
        return;
    atomic_fetch_add_explicit(&g_spRelocCycles, 1, memory_order_relaxed);
    if (oldPhase4) {
        atomic_fetch_add_explicit(&g_spRelocOldPhase4, 1, memory_order_relaxed);
    }
    atomic_fetch_add_explicit(&g_spRelocSlots, (uint64_t)slots,
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&g_spRelocForwarded, (uint64_t)forwarded,
                              memory_order_relaxed);
}
static bool g_smShadowMode = false;
static bool g_smPinPrecise = false;
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
// GC_HELIX_STATEPOINT_HEURISTIC_START=1 brings back the old walk start (the
// first stack word that is a statepoint return address) for comparison, on
// x86-64 only: elsewhere such a word does not tell where the frame begins.
static bool g_smHeuristicStart = false;
#endif
static HelixStackMap g_rootsStackMap;
static uint8_t *g_rootsStackMapRaw = NULL;
static uintptr_t g_rootsPieSlide = 0;

#if defined(__x86_64__) || defined(_M_X64)
#define HELIX_SM_SP_REG 7u
#define HELIX_SM_FP_REG 6u
#elif defined(__aarch64__) || defined(_M_ARM64)
#define HELIX_SM_SP_REG 31u
#define HELIX_SM_FP_REG 29u
#else
#define HELIX_SM_SP_REG 0xFFFFu
#define HELIX_SM_FP_REG 0xFFFFu
#endif

static inline const HelixStackMapEntry *helixSmFindCached(uintptr_t staticRet) {
    return HelixStackMap_FindRecord(&g_rootsStackMap, staticRet);
}

typedef struct PreciseSlotAdapterCtx {
    HelixHeap *heap;
    HelixRootSlotCallback onSlot;
    void *userCtx;
} PreciseSlotAdapterCtx;

#include "HelixStackWatermark.h"
#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
static bool helixRootsIsKnownRetAddr(uintptr_t retAddr, void *ctx) {
    (void)ctx;
    return helixSmFindCached(HelixStackMap_StripReturnAddr(retAddr) -
                             g_rootsPieSlide) != NULL;
}
#endif
static void preciseSlotAdapter(void **slot, bool isDerived, void **baseSlot,
                               void *rawCtx);
static void helixStatepointNoteSlot(HelixHeap *heap, void **slot,
                                    bool isDerived, void **baseSlot,
                                    void *userCtx);
#endif

// Optional env-gated root-scan breakdown profiler (GC_HELIX_YOUNG_BREAKDOWN=1).
#include "shared/Time.h"
typedef struct {
    int8_t enabled;
    uint64_t calls;
    uint64_t threadsTotal;
    uint64_t threadsInHost;
    uint64_t threadsManaged;
    uint64_t threadsUnmanaged;
    uint64_t threadsGcEntry;
    uint64_t smSearchNs;
    uint64_t smWalkNs;
    uint64_t fallbackNs;
    uint64_t regsTlsNs;
    uint64_t customNs;
    uint64_t dynamicNs;
    uint64_t fallbackWords;
    uint64_t dynamicWords;
    uint64_t customWords;
    uint64_t heapHits;
    uint64_t preciseFrames;
    uint64_t preciseSlots;
    uint64_t stackBytes;
} HelixRootsBD;

static HelixRootsBD g_rootsBD = {.enabled = -1};

static void helixRootsBDDump(void) {
    if (g_rootsBD.enabled != 1)
        return;
    uint64_t tot = g_rootsBD.smSearchNs + g_rootsBD.smWalkNs +
                   g_rootsBD.fallbackNs + g_rootsBD.regsTlsNs +
                   g_rootsBD.customNs + g_rootsBD.dynamicNs;
    double td = tot > 0 ? (double)tot : 1.0;
    double n = g_rootsBD.calls > 0 ? (double)g_rootsBD.calls : 1.0;
    fprintf(
        stderr,
        "\n[HelixRootsBD] calls=%llu total=%.2fms (%.1fus/call)\n"
        "  threads/call: total=%.1f inHost=%.1f managed=%.1f unmanaged=%.1f "
        "gcEntry=%.1f stackKB=%.1f\n"
        "  smSearch=%.2fms(%.1f%%) smWalk=%.2fms(%.1f%%) "
        "fallback=%.2fms(%.1f%%) "
        "regsTls=%.2fms(%.1f%%) custom=%.2fms(%.1f%%) dynamic=%.2fms(%.1f%%)\n"
        "  words/call: fallback=%.0f custom=%.0f dynamic=%.0f heapHits=%.0f "
        "pFrames=%.1f pSlots=%.1f\n",
        (unsigned long long)g_rootsBD.calls, (double)tot / 1e6,
        (double)tot / (1e3 * n), g_rootsBD.threadsTotal / n,
        g_rootsBD.threadsInHost / n, g_rootsBD.threadsManaged / n,
        g_rootsBD.threadsUnmanaged / n, g_rootsBD.threadsGcEntry / n,
        g_rootsBD.stackBytes / (1024.0 * n), (double)g_rootsBD.smSearchNs / 1e6,
        100.0 * g_rootsBD.smSearchNs / td, (double)g_rootsBD.smWalkNs / 1e6,
        100.0 * g_rootsBD.smWalkNs / td, (double)g_rootsBD.fallbackNs / 1e6,
        100.0 * g_rootsBD.fallbackNs / td, (double)g_rootsBD.regsTlsNs / 1e6,
        100.0 * g_rootsBD.regsTlsNs / td, (double)g_rootsBD.customNs / 1e6,
        100.0 * g_rootsBD.customNs / td, (double)g_rootsBD.dynamicNs / 1e6,
        100.0 * g_rootsBD.dynamicNs / td, g_rootsBD.fallbackWords / n,
        g_rootsBD.customWords / n, g_rootsBD.dynamicWords / n,
        g_rootsBD.heapHits / n, g_rootsBD.preciseFrames / n,
        g_rootsBD.preciseSlots / n);
    fflush(stderr);
}

// Used only in SCALANATIVE_HELIX_STATEPOINT builds.
__attribute__((unused)) static inline bool helixRootsBDEnabled(void) {
    int8_t e = g_rootsBD.enabled;
    if (UNLIKELY(e < 0)) {
        const char *env = getenv("GC_HELIX_YOUNG_BREAKDOWN");
        e = (env != NULL && env[0] == '1') ? 1 : 0;
        g_rootsBD.enabled = e;
        if (e == 1)
            atexit(helixRootsBDDump);
    }
    return e == 1;
}

// Optional env-gated fallback profiler (GC_HELIX_FALLBACK_PROFILE=1).
typedef struct {
    int8_t enabled;
    uint64_t calls;
    uint64_t belowWords, belowNs;
    uint64_t aboveWords, aboveNs;
    uint64_t noSpanWords, noSpanNs;
    uint64_t spanFound, spanMissed;
    uint64_t fbHeapHits, fbYoungHits, fbPinnedSkip, fbOldHits;
    uint64_t custHeapHits, custYoungHits, custOldHits;
    uintptr_t topStartRet[8];
    uint64_t topStartCnt[8];
    uintptr_t topEndRet[8];
    uint64_t topEndCnt[8];
} HelixFbProf;

static HelixFbProf g_fbProf = {.enabled = -1};
static int g_fbMode = 0; // 0=none, 1=fb, 2=custom

// Used only in SCALANATIVE_HELIX_STATEPOINT builds.
__attribute__((unused)) static void fbRecordAddr(uintptr_t *addrs,
                                                 uint64_t *cnts, uintptr_t a) {
    if (a == 0)
        return;
    for (int i = 0; i < 8; i++) {
        if (addrs[i] == a) {
            cnts[i]++;
            return;
        }
        if (addrs[i] == 0) {
            addrs[i] = a;
            cnts[i] = 1;
            return;
        }
    }
}

static void helixFbProfDump(void) {
    if (g_fbProf.enabled != 1)
        return;
    double n = g_fbProf.calls ? (double)g_fbProf.calls : 1.0;
    fprintf(
        stderr,
        "\n[HelixFbProf] calls=%llu spanFound=%.1f/call spanMissed=%.1f/call\n"
        "  below (top/C):  %.1f words/call  %.2fms (%.1fus/call)\n"
        "  above (bottom): %.1f words/call  %.2fms (%.1fus/call)\n"
        "  noSpan (full):  %.1f words/call  %.2fms (%.1fus/call)\n"
        "  fbHits/call:   heap=%.1f young=%.1f pinnedSkip=%.1f old=%.1f\n"
        "  custHits/call: heap=%.1f young=%.1f old=%.1f\n",
        (unsigned long long)g_fbProf.calls, g_fbProf.spanFound / n,
        g_fbProf.spanMissed / n, g_fbProf.belowWords / n,
        (double)g_fbProf.belowNs / 1e6, (double)g_fbProf.belowNs / (1e3 * n),
        g_fbProf.aboveWords / n, (double)g_fbProf.aboveNs / 1e6,
        (double)g_fbProf.aboveNs / (1e3 * n), g_fbProf.noSpanWords / n,
        (double)g_fbProf.noSpanNs / 1e6, (double)g_fbProf.noSpanNs / (1e3 * n),
        g_fbProf.fbHeapHits / n, g_fbProf.fbYoungHits / n,
        g_fbProf.fbPinnedSkip / n, g_fbProf.fbOldHits / n,
        g_fbProf.custHeapHits / n, g_fbProf.custYoungHits / n,
        g_fbProf.custOldHits / n);
    fprintf(stderr, "  topStartRet:");
    for (int i = 0; i < 8 && g_fbProf.topStartRet[i]; i++)
        fprintf(stderr, " 0x%lx(%llu)", (unsigned long)g_fbProf.topStartRet[i],
                (unsigned long long)g_fbProf.topStartCnt[i]);
    fprintf(stderr, "\n  topEndRet:  ");
    for (int i = 0; i < 8 && g_fbProf.topEndRet[i]; i++)
        fprintf(stderr, " 0x%lx(%llu)", (unsigned long)g_fbProf.topEndRet[i],
                (unsigned long long)g_fbProf.topEndCnt[i]);
    fprintf(stderr, "\n");
    fflush(stderr);
}

// Used only in SCALANATIVE_HELIX_STATEPOINT builds.
__attribute__((unused)) static inline bool helixFbProfEnabled(void) {
    int8_t e = g_fbProf.enabled;
    if (UNLIKELY(e < 0)) {
        const char *env = getenv("GC_HELIX_FALLBACK_PROFILE");
        e = (env != NULL && env[0] == '1') ? 1 : 0;
        g_fbProf.enabled = e;
        if (e == 1)
            atexit(helixFbProfDump);
    }
    return e == 1;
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
            if (g_fbMode == 1)
                g_fbProf.fbOldHits++;
            else if (g_fbMode == 2)
                g_fbProf.custOldHits++;
            if (UNLIKELY(isRawPtrRegion && st == HELIX_REGION_OLD &&
                         ctx->pinRegions && ctx->onRoot == NULL)) {
                helixPinRawPtrRootTarget(ctx, r, word);
            }
            return;
        }
        if (!isRawPtrRegion && HelixRegion_IsPinned(r)) {
            if (g_fbMode == 1)
                g_fbProf.fbPinnedSkip++;
            // Init-Young STW bulk-dirties every populated card of every pinned
            // Young/Survivor region for parallel helix_workerYoungEvac
            // scanning.
            return;
        }
        // In Init-Young STW (YOUNG_ONLY + pinRegions), every pinned
        // Young/Survivor region has all populated cards bulk-dirtied for
        // parallel helix_workerYoungEvac scanning outside STW. Pinning directly
        // on `word < r->top` avoids 64 KiB TLAB linear walks inside
        // HelixHeap_FindObjectContaining. For `HELIX_REGION_FLAG_RAW_PTR`
        // regions (`HELIX_BM_FULL`), also follow the stack-live `BoxedPtr`'s
        // interior `rawptr` field to pin its target Young/Survivor region.
        if (ctx->pinRegions && ctx->onRoot == NULL) {
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (word < rTop) {
                if (!HelixRegion_IsPinned(r)) {
                    HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                    ctx->youngPins++;
                }
                if (UNLIKELY(isRawPtrRegion)) {
                    helixPinRawPtrRootTarget(ctx, r, word);
                }
            }
            return;
        }
        if (g_fbMode == 1)
            g_fbProf.fbYoungHits++;
        else if (g_fbMode == 2)
            g_fbProf.custYoungHits++;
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
            HelixRegion_IsPinned(r)) {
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
                        }
                        continue;
                    }
                    if (!isRawPtrRegion && HelixRegion_IsPinned(r)) {
                        continue;
                    }
                    uintptr_t rTop =
                        atomic_load_explicit(&r->top, memory_order_relaxed);
                    if (val < rTop) {
                        if (!HelixRegion_IsPinned(r)) {
                            HelixRegion_SetCyclePinMask(r,
                                                        HELIX_CYCLE_PIN_YOUNG);
                            ctx->youngPins++;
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
                }
                continue;
            }
            if (!isRawPtrRegion && HelixRegion_IsPinned(r)) {
                continue;
            }
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (val < rTop) {
                if (!HelixRegion_IsPinned(r)) {
                    HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
                    ctx->youngPins++;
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
                    HelixRegion_IsPinned(r)) {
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

void HelixRoots_DynamicRootScanAdapter(void *rawCtx, void *low, void *high) {
    HelixRootScanCtx *ctx = (HelixRootScanCtx *)rawCtx;
    if (high <= low)
        return;
    size_t words = ((uintptr_t)high - (uintptr_t)low) / sizeof(word_t);
    if (ctx->bdYoung)
        g_rootsBD.dynamicWords += words;
    HelixRoots_ScanConservativeRange(ctx, (word_t **)low, words,
                                     sizeof(word_t));
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
static void helixStatepointNoteSlot(HelixHeap *heap, void **slot,
                                    bool isDerived, void **baseSlot,
                                    void *userCtx);

NO_SANITIZE static void scanStackRootFrames(HelixRootScanCtx *ctx,
                                            MutatorThread *thread,
                                            word_t **stackTop) {
    if (thread == NULL || thread->stackRootFrames == NULL) {
        return;
    }
    bool stackTopInSeg = stackTop != NULL && HelixMutator_InActiveStackSegment(
                                                 thread, (uintptr_t)stackTop);
    uintptr_t floorSp = stackTopInSeg ? (uintptr_t)stackTop : 0U;
    HelixStackRootFrame **link = &thread->stackRootFrames;
    size_t steps = 0U;
    uintptr_t lastInSeg = 0U;
    while (*link != NULL) {
        if (++steps > HELIX_STACK_ROOT_FRAME_MAX_CHAIN) {
            *link = NULL;
            break;
        }
        HelixStackRootFrame *cur = *link;
        uintptr_t curAddr = (uintptr_t)cur;
        bool curInSeg = HelixMutator_InActiveStackSegment(thread, curAddr);
        if (curInSeg && stackTopInSeg && curAddr < floorSp) {
            HelixStackRootFrame *next = NULL;
            if (HelixMutator_RecoverStackRootFromShadow(
                    thread, cur, floorSp, false, lastInSeg, &next)) {
                *link = next;
                continue;
            }
            *link = HelixMutator_IsStackRootFrameHeaderValid(cur) ? cur->prev
                                                                  : NULL;
            continue;
        }
        if (!HelixMutator_IsStackRootFrameHeaderValid(cur)) {
            HelixStackRootFrame *next = NULL;
            if (HelixMutator_RecoverStackRootFromShadow(
                    thread, cur, floorSp, false, lastInSeg, &next)) {
                *link = next;
                continue;
            }
            *link = NULL;
            break;
        }
        if (curInSeg) {
            if (lastInSeg != 0U && curAddr <= lastInSeg) {
                HelixStackRootFrame *next = NULL;
                if (HelixMutator_RecoverStackRootFromShadow(
                        thread, cur, floorSp, false, lastInSeg, &next)) {
                    *link = next;
                    continue;
                }
                *link = NULL;
                break;
            }
            lastInSeg = curAddr;
        }
        if (cur->slots != NULL) {
            for (uint64_t i = 0; i < cur->count; i++) {
                void **slot = (void **)cur->slots[i];
                if (slot != NULL &&
                    (((uintptr_t)slot & (sizeof(void *) - 1U)) == 0U)) {
                    helixStatepointNoteSlot(ctx->heap, slot, false, NULL, ctx);
                }
            }
        }
        link = &cur->prev;
    }
}
#endif

#if defined(SCALANATIVE_HELIX_STACKFRAME)
static void helixSfSlotCb(void **slot, bool isDerived, void **baseSlot,
                          void *rawCtx) {
    HelixRootScanCtx *ctx = (HelixRootScanCtx *)rawCtx;
    if (ctx == NULL || slot == NULL) {
        return;
    }
    helixStatepointNoteSlot(ctx->heap, slot, isDerived, baseSlot, ctx);
}

static int helixSfFallbackCb(uintptr_t curSp, uint32_t remainingBytes,
                             uintptr_t curIP, void *rawCtx) {
    (void)curIP;
    HelixRootScanCtx *ctx = (HelixRootScanCtx *)rawCtx;
    if (ctx == NULL || curSp == 0 || remainingBytes == 0) {
        return 0;
    }
    /* Read-only conservative scan on active carrier thread stack.
     * HelixRoots_ScanConservativeRange sets cyclePinned on hit regions so
     * Phase 2 HelixRoots_RelocatePreciseRootSlotsSTW strictly honors pins. */
    size_t words = (size_t)remainingBytes / sizeof(word_t);
    if (words > 0) {
        HelixRoots_ScanConservativeRange(ctx, (word_t **)curSp, words,
                                         sizeof(word_t));
    }
    return 0;
}
typedef struct HelixSfRangeScanCtx {
    void (*scan)(void *ctx, void *low, void *high);
    void *ctx;
    bool isSpecialScan;
} HelixSfRangeScanCtx;

static void helixSfRangeSlotCb(void **slot, bool isDerived, void **baseSlot,
                               void *rawCtx) {
    HelixSfRangeScanCtx *rctx = (HelixSfRangeScanCtx *)rawCtx;
    if (rctx == NULL || rctx->scan == NULL || slot == NULL) {
        return;
    }
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    if (rctx->isSpecialScan && rctx->ctx != NULL) {
        SpecialScanCtx *sctx = (SpecialScanCtx *)rctx->ctx;
        if (sctx->preciseOut != NULL && !sctx->pinRegions) {
            HelixRootScanCtx noteCtx = {
                .heap = sctx->heap,
                .committed = sctx->committed,
                .pinRegions = true,
                .filter = sctx->filter,
                .filterGroupId = sctx->filterGroupId,
                .onRoot = sctx->onObj,
                .userCtx = sctx->userCtx,
                .rawYoungStack = sctx->rawYoungStack,
                .useYoungBits = false,
                .youngBits = NULL,
                .scannedBytes = 0ULL,
                .preciseOut = sctx->preciseOut,
                .spPreciseDeferred = 0,
                .spPrecisePinned = 0,
            };
            helixStatepointNoteSlot(sctx->heap, slot, isDerived, baseSlot,
                                    &noteCtx);
            sctx->scannedBytes += sizeof(*slot);
            if ((noteCtx.spPreciseDeferred > 0 &&
                 sctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) ||
                noteCtx.spPrecisePinned > 0) {
                HelixSpecialScan_NoteMovingYoung(sctx);
            }
            return;
        }
    }
#else
    (void)isDerived;
    (void)baseSlot;
#endif
    const size_t slotWidth = sizeof(*slot);
    rctx->scan(rctx->ctx, (void *)slot, (void *)((uintptr_t)slot + slotWidth));
}

static int helixSfRangeFallbackCb(uintptr_t curSp, uint32_t remainingBytes,
                                  uintptr_t curIP, void *rawCtx) {
    (void)curIP;
    HelixSfRangeScanCtx *rctx = (HelixSfRangeScanCtx *)rawCtx;
    if (rctx == NULL || rctx->scan == NULL || curSp == 0 ||
        remainingBytes == 0) {
        return 0;
    }
    SpecialScanCtx *sctx = (rctx->isSpecialScan && rctx->ctx != NULL)
                               ? (SpecialScanCtx *)rctx->ctx
                               : NULL;
    bool savedPin = false;
    if (sctx != NULL) {
        savedPin = sctx->pinRegions;
        sctx->pinRegions = true;
    }
    rctx->scan(rctx->ctx, (void *)curSp, (void *)(curSp + remainingBytes));
    if (sctx != NULL) {
        sctx->pinRegions = savedPin;
    }
    return 0;
}

/* Rollback covers HelixRoots_DynamicRootScanAdapter (preciseOut/counters) and
 * helix_scanSpecialConservativeRange (SpecialScanCtx counters). Any other
 * caller-supplied range scanner must be monotonic/idempotent. */
bool scalanative_helix_oneshot_sfs_scan(
    void *sfs, void *top, void *bottom, void *guardPage, size_t guardPageSize,
    void (*scan)(void *ctx, void *low, void *high), void *ctx) {
    (void)top;
    (void)bottom;
    if (sfs == NULL || scan == NULL || ctx == NULL || !g_sfEnabled ||
        !g_sfReady) {
        return false;
    }
    const StackFrameSlice *slice = (const StackFrameSlice *)sfs;
    if (!StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }
    if (scan == HelixRoots_DynamicRootScanAdapter) {
        HelixRootScanCtx *rootCtx = (HelixRootScanCtx *)ctx;
        bool savedPin = rootCtx->pinRegions;
        bool canReloc = false;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        const bool hasPreciseCollector = (rootCtx->preciseOut != NULL);
#else
        const bool hasPreciseCollector = false;
#endif
        if (savedPin && hasPreciseCollector) {
            canReloc = HelixRoots_ValidateSliceRelocatableWithStateSTW(
                &g_sfState, (StackFrameSlice *)sfs,
                /*markPinnedOnFail=*/true, NULL);
            if (canReloc) {
                /* Keep `rootCtx->pinRegions == true` so
                 * `helixStatepointNoteSlot` records exact slots into
                 * `preciseOut`, pins any `RAW_PTR` `BoxedPtr` target, and lets
                 * `helixSfFallbackCb` cycle-pin conservative tail frames. */
                HelixRoots_SetSliceUnpinnedScan((StackFrameSlice *)sfs, true);
            }
        }
        size_t snapPreciseCount =
            (rootCtx->preciseOut != NULL) ? rootCtx->preciseOut->count : 0;
        size_t snapDeferred = rootCtx->spPreciseDeferred;
        size_t snapPinned = rootCtx->spPrecisePinned;
        HelixSfWalkResult res;
        bool walked = HelixStackFrame_WalkOneshotSliceSTW(
            &g_sfState, slice, (uintptr_t)guardPage,
            guardPage != NULL ? guardPageSize : 0U, helixSfSlotCb,
            helixSfFallbackCb, rootCtx, &res);
        rootCtx->pinRegions = savedPin;
        if (walked) {
            return true;
        }
        if (canReloc) {
            HelixRoots_SetSliceUnpinnedScan((StackFrameSlice *)sfs, false);
            StackFrameSlice_Pin((StackFrameSlice *)sfs);
        }
        if (rootCtx->preciseOut != NULL) {
            rootCtx->preciseOut->count = snapPreciseCount;
        }
        rootCtx->spPreciseDeferred = snapDeferred;
        rootCtx->spPrecisePinned = snapPinned;
        return false;
    }
    HelixSfRangeScanCtx rctx;
    rctx.scan = scan;
    rctx.ctx = ctx;
    rctx.isSpecialScan = (scan == helix_scanSpecialConservativeRange);
    SpecialScanCtx *sctx = rctx.isSpecialScan ? (SpecialScanCtx *)ctx : NULL;
    bool savedPin = (sctx != NULL) ? sctx->pinRegions : false;
    bool canReloc = false;
    if (sctx != NULL && savedPin) {
        bool hasLiveCollector = (sctx->onObj != NULL);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        if (sctx->preciseOut != NULL) {
            hasLiveCollector = true;
        }
#endif
        if (hasLiveCollector) {
            canReloc = HelixRoots_ValidateSliceRelocatableWithStateSTW(
                &g_sfState, (StackFrameSlice *)sfs,
                /*markPinnedOnFail=*/true, NULL);
            if (canReloc) {
                HelixRoots_SetSliceUnpinnedScan((StackFrameSlice *)sfs, true);
                sctx->pinRegions = false;
            }
        }
    }
    const SpecialScanCtx snapSpecial =
        sctx != NULL ? *sctx : (SpecialScanCtx){0};
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    size_t snapPreciseCount = (sctx != NULL && sctx->preciseOut != NULL)
                                  ? sctx->preciseOut->count
                                  : 0;
#endif
    HelixSfWalkResult res;
    bool walked = HelixStackFrame_WalkOneshotSliceSTW(
        &g_sfState, slice, (uintptr_t)guardPage,
        guardPage != NULL ? guardPageSize : 0U, helixSfRangeSlotCb,
        helixSfRangeFallbackCb, &rctx, &res);
    if (sctx != NULL) {
        sctx->pinRegions = savedPin;
    }
    if (walked) {
        if (sctx != NULL) {
            sctx->scannedAnyRange = true;
            if (canReloc && sctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
                /* Do not cache youngCleanHandle: Finish-STW must visit this
                 * slice to relocate any Young pointers it holds. */
                HelixSpecialScan_NoteMovingYoung(sctx);
            }
        }
        return true;
    }
    if (canReloc) {
        HelixRoots_SetSliceUnpinnedScan((StackFrameSlice *)sfs, false);
        StackFrameSlice_Pin((StackFrameSlice *)sfs);
    }
    if (sctx != NULL) {
        sctx->scannedAnyRange = snapSpecial.scannedAnyRange;
        sctx->hitYoungGen = snapSpecial.hitYoungGen;
        sctx->youngPinOverflow = snapSpecial.youngPinOverflow;
        sctx->youngPinR0 = snapSpecial.youngPinR0;
        sctx->youngPinR1 = snapSpecial.youngPinR1;
        sctx->scannedBytes = snapSpecial.scannedBytes;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        if (sctx->preciseOut != NULL) {
            sctx->preciseOut->count = snapPreciseCount;
        }
#endif
    }
    return false;
}

/* Rollback contract: on failure, snapshot rollback restores state only for
 * non-relocating precise scans (`!relocate && scan ==
 * HelixRoots_DynamicRootScanAdapter`: `preciseOut->count`, `spPreciseDeferred`,
 * `spPrecisePinned`) and `SpecialScanCtx` state (`scannedAnyRange`,
 * `hitYoungGen`, `youngPinR0/R1`, `scannedBytes`). Any custom or relocating
 * walk must treat partial callbacks as monotonic/idempotent. */
bool scalanative_helix_multishot_sfs_scan(void *sfs, bool relocate,
                                          void (*scan)(void *ctx, void *low,
                                                       void *high),
                                          void *ctx) {
    if (sfs == NULL || scan == NULL || ctx == NULL || !g_sfEnabled ||
        !g_sfReady) {
        return false;
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((flags & SFS_FLAG_INLINE_PAYLOAD) == 0U ||
        !StackFrameSlice_ShouldWalk(slice)) {
        return false;
    }
    if (!relocate && scan == HelixRoots_DynamicRootScanAdapter) {
        HelixRootScanCtx *rootCtx = (HelixRootScanCtx *)ctx;
        size_t snapPreciseCount =
            (rootCtx->preciseOut != NULL) ? rootCtx->preciseOut->count : 0;
        size_t snapDeferred = rootCtx->spPreciseDeferred;
        size_t snapPinned = rootCtx->spPrecisePinned;
        HelixSfWalkResult res;
        if (HelixStackFrame_WalkMultishotSliceSTW(
                &g_sfState, slice, false, helixSfSlotCb, helixSfFallbackCb,
                rootCtx, &res)) {
            return true;
        }
        if (rootCtx->preciseOut != NULL) {
            rootCtx->preciseOut->count = snapPreciseCount;
        }
        rootCtx->spPreciseDeferred = snapDeferred;
        rootCtx->spPrecisePinned = snapPinned;
        return false;
    }
    HelixSfRangeScanCtx rctx;
    rctx.scan = scan;
    rctx.ctx = ctx;
    rctx.isSpecialScan = (scan == helix_scanSpecialConservativeRange);
    SpecialScanCtx *sctx = rctx.isSpecialScan ? (SpecialScanCtx *)ctx : NULL;
    const SpecialScanCtx snapSpecial =
        sctx != NULL ? *sctx : (SpecialScanCtx){0};
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    size_t snapPreciseCount = (sctx != NULL && sctx->preciseOut != NULL)
                                  ? sctx->preciseOut->count
                                  : 0;
#endif
    HelixSfWalkResult res;
    if (HelixStackFrame_WalkMultishotSliceSTW(
            &g_sfState, slice, relocate, helixSfRangeSlotCb,
            helixSfRangeFallbackCb, &rctx, &res)) {
        if (sctx != NULL) {
            sctx->scannedAnyRange = true;
        }
        return true;
    }
    if (sctx != NULL) {
        sctx->scannedAnyRange = snapSpecial.scannedAnyRange;
        sctx->hitYoungGen = snapSpecial.hitYoungGen;
        sctx->youngPinOverflow = snapSpecial.youngPinOverflow;
        sctx->youngPinR0 = snapSpecial.youngPinR0;
        sctx->youngPinR1 = snapSpecial.youngPinR1;
        sctx->scannedBytes = snapSpecial.scannedBytes;
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        if (sctx->preciseOut != NULL) {
            sctx->preciseOut->count = snapPreciseCount;
        }
#endif
    }
    return false;
}

typedef struct HelixSfsHeapForwardCtx {
    HelixHeap *heap;
    uint32_t committed;
    uint8_t csetTag;
    size_t forwarded;
} HelixSfsHeapForwardCtx;

static void *helixSfsHeapForwardObj(void *oldObj, void *rawCtx) {
    HelixSfsHeapForwardCtx *fctx = (HelixSfsHeapForwardCtx *)rawCtx;
    if (fctx == NULL || fctx->heap == NULL || oldObj == NULL) {
        return oldObj;
    }
    HelixHeap *heap = fctx->heap;
    uintptr_t addr = (uintptr_t)oldObj;
    if (!HelixHeap_ContainsAddr(heap, addr) ||
        (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) != 0U) {
        return oldObj;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= fctx->committed) {
        return oldObj;
    }
    uint8_t tag = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_relaxed);
    if (tag == HELIX_CSET_NONE ||
        (fctx->csetTag != HELIX_CSET_NONE && tag != fctx->csetTag)) {
        return oldObj;
    }
    /* Fail closed on interior/derived pointers across all bitmap states
     * (HELIX_BM_FULL uses O(1) allocBitmap lookup; HELIX_BM_ANCHORS_ONLY /
     * HELIX_BM_MATERIALIZING verify and materialize the local TLAB slice). */
    if (!HelixHeap_IsValidRetiredObjectStart(heap, rIdx,
                                             (const Object *)oldObj)) {
        return oldObj;
    }
    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)oldObj);
    if (HelixObject_IsForwardedWord(h)) {
        Object *fwd = HelixObject_ForwardedAddr(h);
        if (fwd != NULL && fwd != (Object *)oldObj) {
            fctx->forwarded++;
            return (void *)fwd;
        }
    }
    return oldObj;
}

static _Atomic(bool) g_fullGcHasUnrelocatedBusySlice = false;

void HelixRoots_SetSliceUnpinnedScan(StackFrameSlice *slice, bool enable) {
    if (slice == NULL) {
        return;
    }
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    for (;;) {
        if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
            return;
        }
        uint32_t next = enable ? (cur | SFS_FLAG_UNPINNED_SCAN)
                               : (cur & ~SFS_FLAG_UNPINNED_SCAN);
        if (next == cur) {
            return;
        }
        if (SFS_CAS_ACQ_REL(&slice->flags, &cur, next)) {
            return;
        }
    }
}

void HelixRoots_ResetUnrelocatedBusyFlag(void) {
    atomic_store_explicit(&g_fullGcHasUnrelocatedBusySlice, false,
                          memory_order_relaxed);
}

bool HelixRoots_HasUnrelocatedBusySlice(void) {
    return atomic_load_explicit(&g_fullGcHasUnrelocatedBusySlice,
                                memory_order_relaxed);
}

static void helixSfsForwardRangeIfCSetForwarded(HelixHeap *heap,
                                                uint32_t committed,
                                                uint8_t csetTag, uintptr_t low,
                                                uintptr_t high) {
    HelixSfsHeapForwardCtx fctx = {
        .heap = heap,
        .committed = committed,
        .csetTag = csetTag,
        .forwarded = 0,
    };
    uintptr_t p =
        (low + (sizeof(uintptr_t) - 1U)) & ~(uintptr_t)(sizeof(uintptr_t) - 1U);
    for (; p + sizeof(uintptr_t) <= high; p += sizeof(uintptr_t)) {
        void *orig = NULL;
        memcpy(&orig, (const void *)p, sizeof(orig));
        void *fwd = helixSfsHeapForwardObj(orig, &fctx);
        if (fwd != orig) {
            memcpy((void *)p, &fwd, sizeof(fwd));
        }
    }
}

static void helixSfsFallbackPinOldGroupRange(HelixHeap *heap,
                                             uint32_t committed, uintptr_t low,
                                             uintptr_t high) {
    if (heap == NULL || high <= low) {
        return;
    }
    const uintptr_t mask = ~(sizeof(word_t) - 1U);
    uintptr_t cur = low & mask;
    uintptr_t end = high & mask;
    for (; cur < end; cur += sizeof(word_t)) {
        uintptr_t w = 0U;
        memcpy(&w, (const void *)cur, sizeof(w));
        if (!HelixHeap_ContainsAddr(heap, w)) {
            continue;
        }
        uint32_t rIdx = HelixHeap_RegionIndex(heap, w);
        if (rIdx >= committed) {
            continue;
        }
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        if (st != HELIX_REGION_OLD || HelixRegion_IsPinned(r)) {
            continue;
        }
        Object *obj = HelixHeap_FindObjectContaining(heap, w);
        if (obj != NULL) {
            uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
            HelixRegion_SetCyclePinMask(&heap->regions[objRIdx],
                                        HELIX_CYCLE_PIN_OLD_GROUP);
        }
    }
}

static void helixSfsFallbackPinSlice(HelixHeap *heap, uint32_t committed,
                                     const StackFrameSlice *slice,
                                     uint8_t csetTag, bool forwardOnly) {
    if (heap == NULL || slice == NULL) {
        return;
    }
    bool isFullStw =
        (atomic_load_explicit(&heap->phase, memory_order_relaxed) ==
         HELIX_PHASE_FULL_STW);
    bool oldGroupOnly = (csetTag == HELIX_CSET_OLD && !isFullStw);
    HelixRootFilter filter = (csetTag == HELIX_CSET_YOUNG)
                                 ? HELIX_ROOT_FILTER_YOUNG_ONLY
                                 : HELIX_ROOT_FILTER_ALL;
    SpecialScanCtx sctx = {
        .heap = heap,
        .committed = committed,
        .pinRegions = true,
        .skipAboveTams = false,
        .filter = filter,
        .filterGroupId = -1,
        .onObj = NULL,
        .userCtx = NULL,
        .rawYoungStack = NULL,
        .scannedAnyRange = false,
        .hitYoungGen = false,
        .youngPinR0 = UINT32_MAX,
        .youngPinR1 = UINT32_MAX,
        .scannedBytes = 0ULL,
    };
    /* StackFrameSlice [payloadBase, payloadBase + payloadSizeBytes) covers only
     * the usable stack payload and excludes any PROT_NONE guard page below
     * topSp. The SuspendedStack chain visitor does not carry guard-page bounds,
     * so scan the payload range directly without a no-op guard wrapper. */
    uintptr_t payloadBase = StackFrameSlice_PayloadBase(slice);
    if (payloadBase != 0U && slice->payloadSizeBytes > 0U) {
        assert(payloadBase <= UINTPTR_MAX - (uintptr_t)slice->payloadSizeBytes);
        uintptr_t payloadEnd = payloadBase + (uintptr_t)slice->payloadSizeBytes;
        if (forwardOnly) {
            helixSfsForwardRangeIfCSetForwarded(heap, committed, csetTag,
                                                payloadBase, payloadEnd);
        }
        if (oldGroupOnly) {
            helixSfsFallbackPinOldGroupRange(heap, committed, payloadBase,
                                             payloadEnd);
        } else {
            helix_scanSpecialConservativeRange(&sctx, (void *)payloadBase,
                                               (void *)payloadEnd);
        }
    }
    uint16_t csrMask = slice->topCsrValidMask;
    for (uint32_t i = 0; i < REFMAP_MAX_CSR_REGS; i++) {
        if ((csrMask & (uint16_t)(1U << i)) != 0U) {
            uintptr_t slotLow = (uintptr_t)&slice->topRegSaveSlots[i];
            uintptr_t slotHigh = (uintptr_t)(&slice->topRegSaveSlots[i] + 1);
            if (forwardOnly) {
                helixSfsForwardRangeIfCSetForwarded(heap, committed, csetTag,
                                                    slotLow, slotHigh);
            }
            if (oldGroupOnly) {
                helixSfsFallbackPinOldGroupRange(heap, committed, slotLow,
                                                 slotHigh);
            } else {
                helix_scanSpecialConservativeRange(&sctx, (void *)slotLow,
                                                   (void *)slotHigh);
            }
        }
    }
}

bool HelixRoots_RelocateStackFrameSliceWithStateSTW(
    HelixHeap *heap, const HelixStackFrameState *st, StackFrameSlice *slice,
    uint8_t csetTag, HelixSfWalkResult *outResult, size_t *outForwarded) {
    if (outForwarded != NULL) {
        *outForwarded = 0;
    }
    if (heap == NULL || st == NULL || !st->smReady || slice == NULL) {
        if (outResult != NULL) {
            memset(outResult, 0, sizeof(*outResult));
            outResult->status = REFMAP_ERR_ARG;
        }
        return false;
    }
    HelixSfsHeapForwardCtx fctx;
    fctx.heap = heap;
    fctx.committed = HelixHeap_CommittedRegions(heap);
    fctx.csetTag = csetTag;
    fctx.forwarded = 0;

    HelixSfWalkResult res;
    bool ok = HelixStackFrame_RelocateSliceSTW(
        st, slice, helixSfsHeapForwardObj, &fctx, &res);
    if (outResult != NULL) {
        *outResult = res;
    }
    if (outForwarded != NULL) {
        *outForwarded = fctx.forwarded;
    }
    bool bypassedPin = ((uint32_t)SFS_LOAD_ACQUIRE(&slice->flags) &
                        SFS_FLAG_UNPINNED_SCAN) != 0U;
    if (bypassedPin) {
        HelixRoots_SetSliceUnpinnedScan(slice, false);
    }
    if (ok) {
        return true;
    }
    /* Transient busy state: only skip fallback pinning when Init-STW did NOT
     * bypass conservative pinning for this cycle. */
    if (res.status == SFS_ERR_BUSY) {
        if (!bypassedPin) {
            return false;
        }
        StackFrameSlice_Pin(slice);
        atomic_store_explicit(&g_fullGcHasUnrelocatedBusySlice, true,
                              memory_order_relaxed);
        helixSfsFallbackPinSlice(heap, fctx.committed, slice, csetTag,
                                 /*forwardOnly=*/false);
        return false;
    }
    /* Permanent error or SFS_ERR_PINNED (including SFS_FLAG_IMMUTABLE):
     * fail closed by pinning all conservatively referenced regions (and
     * forwarding exact CSet-forwarded slots in Old/Full GC before shell scrub;
     * when Young GC bypassed pinning and did not forward slots, suppress shell
     * scrubbing so the pinned slice never observes a zeroed header). */
    bool doForwardOnly = (csetTag == HELIX_CSET_OLD);
    if (!doForwardOnly && bypassedPin) {
        atomic_store_explicit(&g_fullGcHasUnrelocatedBusySlice, true,
                              memory_order_relaxed);
    }
    helixSfsFallbackPinSlice(heap, fctx.committed, slice, csetTag,
                             /*forwardOnly=*/doForwardOnly);
    return false;
}

bool HelixRoots_RelocateStackFrameSliceSTW(HelixHeap *heap,
                                           StackFrameSlice *slice,
                                           uint8_t csetTag,
                                           HelixSfWalkResult *outResult,
                                           size_t *outForwarded) {
    if (!g_sfEnabled || !g_sfReady) {
        if (outResult != NULL) {
            memset(outResult, 0, sizeof(*outResult));
        }
        if (outForwarded != NULL) {
            *outForwarded = 0;
        }
        return false;
    }
    return HelixRoots_RelocateStackFrameSliceWithStateSTW(
        heap, &g_sfState, slice, csetTag, outResult, outForwarded);
}

typedef struct HelixSfsOneshotRelocCtx {
    HelixHeap *heap;
    uint8_t csetTag;
} HelixSfsOneshotRelocCtx;

static bool helixSfsOneshotRelocVisitor(void *sfs, void *rawCtx) {
    HelixSfsOneshotRelocCtx *ctx = (HelixSfsOneshotRelocCtx *)rawCtx;
    if (sfs != NULL && ctx != NULL) {
        (void)HelixRoots_RelocateStackFrameSliceSTW(
            ctx->heap, (StackFrameSlice *)sfs, ctx->csetTag, NULL, NULL);
    }
    /* Always return false so the chain visitor walks every node in the chain.
     */
    return false;
}

bool HelixRoots_ValidateSliceRelocatableWithStateSTW(
    const HelixStackFrameState *st, StackFrameSlice *slice,
    bool markPinnedOnFail, int *outStatus) {
    if (st == NULL || !st->smReady || slice == NULL) {
        if (outStatus != NULL) {
            *outStatus = REFMAP_ERR_ARG;
        }
        return false;
    }
    uint32_t framesValidated = 0U;
    int vrc = StackFrameSlice_ValidateChainRelocatableSTW(
        slice, st->smIndex.pool, st->smIndex.poolSize, StackMap_Lookup,
        (void *)&st->smIndex, /*allowDerived=*/true, &framesValidated);
    if (outStatus != NULL) {
        *outStatus = vrc;
    }
    if (vrc == REFMAP_OK) {
        return true;
    }
    if (markPinnedOnFail && vrc != SFS_ERR_BUSY) {
        /* StackFrameSlice_Pin safely leaves SFS_FLAG_IMMUTABLE untouched. */
        StackFrameSlice_Pin(slice);
    }
    return false;
}

bool HelixRoots_ValidateSliceRelocatableSTW(StackFrameSlice *slice,
                                            bool markPinnedOnFail,
                                            int *outStatus) {
    if (!g_sfEnabled || !g_sfReady) {
        if (outStatus != NULL) {
            *outStatus = REFMAP_ERR_ARG;
        }
        return false;
    }
    return HelixRoots_ValidateSliceRelocatableWithStateSTW(
        &g_sfState, slice, markPinnedOnFail, outStatus);
}

void HelixRoots_RelocateOneshotChainSTW(HelixHeap *heap,
                                        void *suspendedStackHandle,
                                        uint8_t csetTag) {
    if (heap == NULL || suspendedStackHandle == NULL || !g_sfEnabled ||
        !g_sfReady) {
        return;
    }
    HelixSfsOneshotRelocCtx rctx = {
        .heap = heap,
        .csetTag = csetTag,
    };
    (void)HelixStackFrame_VisitOneshotChain(suspendedStackHandle,
                                            helixSfsOneshotRelocVisitor, &rctx);
}

void HelixRoots_RelocateWaitingStacksSTW(HelixHeap *heap, uint8_t csetTag) {
    if (heap == NULL || !g_sfEnabled || !g_sfReady) {
        return;
    }
    HelixSfsOneshotRelocCtx rctx = {
        .heap = heap,
        .csetTag = csetTag,
    };
    (void)HelixStackFrame_VisitWaitingStacks(helixSfsOneshotRelocVisitor,
                                             &rctx);
}

void HelixRoots_SwapStackFrameStateSTW(const HelixStackFrameState *next,
                                       bool nextEnabled, bool nextReady,
                                       HelixStackFrameState *outPrev,
                                       bool *outPrevEnabled,
                                       bool *outPrevReady) {
    if (outPrev != NULL) {
        *outPrev = g_sfState;
    }
    if (outPrevEnabled != NULL) {
        *outPrevEnabled = g_sfEnabled;
    }
    if (outPrevReady != NULL) {
        *outPrevReady = g_sfReady;
    }
    if (next != NULL) {
        g_sfState = *next;
    }
    g_sfEnabled = nextEnabled;
    g_sfReady = nextReady;
    HelixStackFrame_SetActiveState((g_sfEnabled && g_sfReady) ? &g_sfState
                                                              : NULL);
}
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT) &&                                   \
    defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
static inline bool helixAnchorSlotInRange(uintptr_t slot, uintptr_t lo,
                                          uintptr_t hi) {
    return (slot & (sizeof(void *) - 1u)) == 0 && slot >= lo &&
           slot + 2 * sizeof(void *) <= hi;
}

static inline const HelixStackMapEntry *helixAnchorRecordFor(uintptr_t word) {
    uintptr_t ret = HelixStackMap_StripReturnAddr(word);
    if (ret < g_rootsPieSlide + g_rootsStackMap.minReturnAddr ||
        ret > g_rootsPieSlide + g_rootsStackMap.maxReturnAddr) {
        return NULL;
    }
    return helixSmFindCached(ret - g_rootsPieSlide);
}

#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
// Whether the frame [sp, sp + size) has its frame record at `fp`: the frame
// pointer of the caller, then the return address into it.
static inline bool helixFrameRecordInFrame(uintptr_t fp, uintptr_t sp,
                                           uintptr_t size) {
    return fp % sizeof(void *) == 0 && fp >= sp && size >= 2 * sizeof(void *) &&
           fp - sp <= size - 2 * sizeof(void *);
}
#endif

// The slot the precise walk of `thread` starts at, or 0 when its stack has to
// be scanned conservatively. Never a guess: the slot comes from a runtime
// entry that managed code called (see HELIX_MANAGED_ENTRY), and the address
// in it has to be a statepoint. `*startSp` is the stack pointer of the managed
// frame at that call.
NO_SANITIZE static uintptr_t helixResolveManagedAnchor(MutatorThread *thread,
                                                       uintptr_t lo,
                                                       uintptr_t hi,
                                                       uintptr_t *startSp) {
    uintptr_t hard = thread->managedEntrySlot;
    uintptr_t soft =
        atomic_load_explicit(&thread->unmanagedEntrySlot, memory_order_acquire);
    if (soft != 0 && hard == 0) {
        // Managed code switched the thread to Unmanaged around a blocking
        // call and the thread keeps running. The frame above `soft` can be
        // between that switch and the call, reloading references into
        // registers, or it has returned and the slot is dead stack. Either
        // way its own slots are not trustworthy: leave that frame to the
        // conservative scan, which pins what it finds, and start the precise
        // walk at its caller.
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        const uintptr_t sp = thread->unmanagedEntrySp;
        const uintptr_t fp = thread->unmanagedEntryFp;
        const HelixStackMapEntry *rec =
            helixAnchorRecordFor(thread->unmanagedEntryRet);
        if (rec == NULL || rec->stackSize == 0 ||
            (rec->stackSize % sizeof(void *)) != 0 || sp < lo || sp >= hi ||
            rec->stackSize >= hi - sp ||
            !helixFrameRecordInFrame(fp, sp, rec->stackSize)) {
            return 0;
        }
        const uintptr_t callerSlot = fp + sizeof(void *);
        const uintptr_t callerSp = sp + (uintptr_t)rec->stackSize;
#else
        if (!helixAnchorSlotInRange(soft, lo, hi)) {
            return 0;
        }
        const HelixStackMapEntry *rec =
            helixAnchorRecordFor(*(uintptr_t *)soft);
        if (rec == NULL || rec->stackSize == 0 ||
            (rec->stackSize % sizeof(void *)) != 0 ||
            rec->stackSize > hi - soft) {
            return 0;
        }
        uintptr_t callerSlot =
            soft + sizeof(void *) + (uintptr_t)rec->stackSize;
        const uintptr_t callerSp = callerSlot + sizeof(void *);
#endif
        if (!helixAnchorSlotInRange(callerSlot, lo, hi) ||
            helixAnchorRecordFor(*(uintptr_t *)callerSlot) == NULL) {
            return 0;
        }
        *startSp = callerSp;
        atomic_fetch_add_explicit(&g_spAnchorUnmanaged, 1,
                                  memory_order_relaxed);
        return callerSlot;
    }
    if (hard == 0 || !helixAnchorSlotInRange(hard, lo, hi) ||
        *(uintptr_t *)hard != thread->managedEntryRet ||
        thread->managedEntrySp <= hard || thread->managedEntrySp >= hi ||
        helixAnchorRecordFor(*(uintptr_t *)hard) == NULL) {
        return 0;
    }
    *startSp = thread->managedEntrySp;
    atomic_fetch_add_explicit(&g_spAnchorExact, 1, memory_order_relaxed);
    return hard;
}
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT)
// The coroutine switch notes where a parked stack's frames start. Without that
// these stacks are scanned word by word.
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
#define HELIX_PARKED_FRAMES_SUPPORTED 1
// Words at the top of a managed frame that can hold the registers it saved.
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
#define HELIX_CALLEE_SAVED_REGISTERS 12U // x19 to x28 and the frame record
#else
#define HELIX_CALLEE_SAVED_REGISTERS 6U // rbx, rbp, r12 to r15
#endif

typedef enum {
    HELIX_PARKED_KEEP,    // its objects stay where they are
    HELIX_PARKED_WAITING, // until the coroutine that it started returns
    HELIX_PARKED_ASLEEP   // seen by an earlier young pause
} HelixParkedState;

// Notes one exact slot of a parked stack for relocation, or pins its object.
NO_SANITIZE static void helixNoteParkedSlot(HelixRootScanCtx *ctx, void **slot,
                                            bool isDerived, void **baseSlot,
                                            HelixParkedState state) {
    HelixPreciseRootList *const list = ctx->preciseOut;
    const size_t before = list->count;
    if (state == HELIX_PARKED_KEEP || list->parkedCount >= list->parkedLimit) {
        ctx->preciseOut = NULL;
    }
    helixStatepointNoteSlot(ctx->heap, slot, isDerived, baseSlot, ctx);
    ctx->preciseOut = list;
    if (list->count == before) {
        return;
    }
    Object *obj = list->items[before].obj;
    const uintptr_t header = HelixObject_LoadHeaderAcquire(obj);
    if (header == 0 || HelixObject_IsForwardedWord(header) ||
        HelixObject_SizeFromHeader(obj, header) <=
            (list->parkedCount < HELIX_PARKED_SLOT_BUDGET
                 ? HELIX_PARKED_OBJECT_LIMIT
                 : HELIX_PARKED_SMALL_OBJECT_LIMIT)) {
        list->items[before].isAsleep = state == HELIX_PARKED_ASLEEP;
        list->parkedCount++;
        return;
    }
    list->count = before;
    ctx->spPreciseDeferred--;
    ctx->spPrecisePinned++;
    HelixRegion_SetCyclePinMask(
        &ctx->heap->regions[HelixHeap_RegionIndex(ctx->heap, (uintptr_t)obj)],
        HelixRoots_CyclePinMaskForFilter(ctx->filter));
}

// One reference slot of a parked stack, for either range scanner that the
// stacks are scanned with.
NO_SANITIZE static void
helixScanParkedSlot(void (*scan)(void *ctx, void *low, void *high), void *ctx,
                    void **slot, bool isDerived, void **baseSlot,
                    HelixParkedState state) {
    if (scan == HelixRoots_DynamicRootScanAdapter) {
        HelixRootScanCtx *rctx = (HelixRootScanCtx *)ctx;
        rctx->scannedBytes += sizeof(*slot);
        if (rctx->bdYoung) {
            g_rootsBD.dynamicWords++;
        }
        helixNoteParkedSlot(rctx, slot, isDerived, baseSlot, state);
        return;
    }
    SpecialScanCtx *sctx = (SpecialScanCtx *)ctx;
    sctx->scannedAnyRange = true;
    sctx->scannedBytes += sizeof(*slot);
    HelixHeap *const heap = sctx->heap;
    uintptr_t word = (uintptr_t)(*slot);
    if (baseSlot != NULL &&
        HelixHeap_ContainsAddr(heap, (uintptr_t)*baseSlot)) {
        word = (uintptr_t)(*baseSlot);
    }
    if (!HelixHeap_ContainsAddr(heap, word)) {
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, word);
    if (rIdx >= sctx->committed) {
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    if (st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR) {
        if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR))) {
            // The pause leaves a raw pointer box in an old region where it is,
            // but the box may be all that keeps a young target in place. The
            // word scanner pins the target and reports only a young one, so a
            // box with an old target or one outside the heap does not keep the
            // stack from being skipped.
            helix_scanSpecialConservativeRange(sctx, &word, &word + 1);
        }
        return;
    }
    // Also when the region is pinned: the object that owns this stack must not
    // be remembered as free of young references.
    HelixSpecialScan_NoteMovingYoung(sctx);
    HelixRootScanCtx noteCtx = {.heap = heap,
                                .committed = sctx->committed,
                                .pinRegions = true,
                                .filter = sctx->filter,
                                .filterGroupId = sctx->filterGroupId,
                                .onRoot = NULL,
                                .userCtx = sctx->userCtx,
                                .rawYoungStack = sctx->rawYoungStack,
                                .preciseOut = sctx->preciseOut};
    helixNoteParkedSlot(&noteCtx, slot, isDerived, baseSlot, state);
}
#endif

// The managed frames of the parked stack [top, bottom) from the return address
// in `retSlot` on, whose lowest frame has its stack pointer at `callerSp`.
// Returns the end of the frames whose references it reported, or NULL when it
// reported nothing and the stack has to be scanned word by word. A walk that
// stops at `last` has seen every frame that can hold a reference. Only for the
// young pause: the marker reads these stacks while their owner may be resuming
// them. `*pausedIn` is the last young pause that walked the stack since it was
// parked, 0 for none; NULL for a stack that waits for a coroutine.
NO_SANITIZE void *scalanative_helix_scan_parked_frames(
    void *retSlot, void *callerSp, void *last, void *top, void *bottom,
    uint32_t *pausedIn, void (*scan)(void *ctx, void *low, void *high),
    void *ctx) {
#if defined(HELIX_PARKED_FRAMES_SUPPORTED)
    if (retSlot == NULL || ctx == NULL ||
        atomic_load_explicit(&g_smInitState, memory_order_acquire) != 2 ||
        !g_smAvailable || g_smPinPrecise || g_smShadowMode) {
        return NULL;
    }
    if (scan == HelixRoots_DynamicRootScanAdapter) {
        const HelixRootScanCtx *rctx = (const HelixRootScanCtx *)ctx;
        if (rctx->filter != HELIX_ROOT_FILTER_YOUNG_ONLY || !rctx->pinRegions ||
            rctx->preciseOut == NULL || rctx->onRoot != NULL) {
            return NULL;
        }
    } else if (scan == helix_scanSpecialConservativeRange) {
        const SpecialScanCtx *sctx = (const SpecialScanCtx *)ctx;
        if (sctx->filter != HELIX_ROOT_FILTER_YOUNG_ONLY || !sctx->pinRegions ||
            sctx->preciseOut == NULL || sctx->onObj != NULL ||
            sctx->skipAboveTams) {
            return NULL;
        }
    } else {
        return NULL;
    }
    const bool isRootScan = scan == HelixRoots_DynamicRootScanAdapter;
    HelixPreciseRootList *const list =
        isRootScan ? ((HelixRootScanCtx *)ctx)->preciseOut
                   : ((SpecialScanCtx *)ctx)->preciseOut;
    HelixParkedState state = HELIX_PARKED_WAITING;
    if (pausedIn != NULL) {
        HelixHeap *const heap = isRootScan ? ((HelixRootScanCtx *)ctx)->heap
                                           : ((SpecialScanCtx *)ctx)->heap;
        const uint32_t pause =
            atomic_load_explicit(&heap->youngRootScans, memory_order_relaxed);
        const uint32_t last = __atomic_load_n(pausedIn, __ATOMIC_RELAXED);
        // Many stacks wake up before the next pause, so the objects of a stack
        // that was just parked are not worth a copy yet.
        state = last == 0U || last == pause ? HELIX_PARKED_KEEP
                                            : HELIX_PARKED_ASLEEP;
        __atomic_store_n(pausedIn, pause, __ATOMIC_RELAXED);
    }
    // The next pauses skip a stack only if none of its references is young, so
    // decide before the walk; a very deep stack still ends in the middle.
    const size_t allowed = HELIX_PARKED_SLOT_BUDGET +
                           list->parkedStacks * HELIX_PARKED_SLOTS_PER_STACK;
    list->parkedLimit = list->parkedCount < allowed
                            ? list->parkedCount + HELIX_PARKED_SLOT_BUDGET
                            : list->parkedCount;
    list->parkedStacks++;
    const uintptr_t hi = (uintptr_t)bottom;
    uintptr_t slotAddr = (uintptr_t)retSlot;
    uintptr_t sp = (uintptr_t)callerSp;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
    // The slot is in a frame record, next to the frame pointer of the caller.
    uintptr_t fp = helixAnchorSlotInRange(slotAddr, (uintptr_t)top, hi)
                       ? ((uintptr_t *)slotAddr)[-1]
                       : 0;
#else
    uintptr_t fp = 0;
#endif
    uintptr_t end = 0;
    while (helixAnchorSlotInRange(slotAddr, (uintptr_t)top, hi)) {
        const uintptr_t ret = *(uintptr_t *)slotAddr;
        const HelixStackMapEntry *rec = helixAnchorRecordFor(ret);
        if (rec == NULL || rec->stackSize == 0 ||
            (rec->stackSize % sizeof(void *)) != 0 || sp <= slotAddr ||
            sp > hi || rec->stackSize > hi - sp) {
            break;
        }
        const uintptr_t frameEnd = sp + (uintptr_t)rec->stackSize;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        if (!helixFrameRecordInFrame(fp, sp, rec->stackSize)) {
            break;
        }
#else
        const bool fpAtTop = HelixStackMap_HasFpAtTop(
            &g_rootsStackMap, rec,
            HelixStackMap_StripReturnAddr(ret) - g_rootsPieSlide);
        if (fp == 0 && fpAtTop) {
            fp = frameEnd - sizeof(void *);
        }
#endif
        const HelixStackMapLocation *locs =
            HelixStackMap_Locations(&g_rootsStackMap, rec);
        void **slots[64];
        if (rec->numLocations > 64) {
            break;
        }
        uint32_t resolved = 0;
        for (; resolved < rec->numLocations; resolved++) {
            const HelixStackMapLocation *loc = &locs[resolved];
            uintptr_t base = loc->dwarfRegNum == HELIX_SM_SP_REG   ? sp
                             : loc->dwarfRegNum == HELIX_SM_FP_REG ? fp
                                                                   : 0;
            uintptr_t addr = base + (uintptr_t)(intptr_t)loc->offset;
            if (loc->locType != HELIX_SM_LOC_INDIRECT || base == 0 ||
                (addr & (sizeof(void *) - 1u)) != 0 || addr < sp ||
                addr + sizeof(void *) > hi) {
                break;
            }
            slots[resolved] = (void **)addr;
        }
        if (resolved != rec->numLocations) {
            break;
        }
        for (uint32_t i = 0; i < rec->numLocations; i++) {
            void **baseSlot = NULL;
            if (locs[i].isDerived != 0 &&
                locs[i].baseLocIndex != HELIX_SM_NO_BASE &&
                locs[i].baseLocIndex < rec->numLocations) {
                baseSlot = slots[locs[i].baseLocIndex];
            }
            helixScanParkedSlot(scan, ctx, slots[i], locs[i].isDerived != 0,
                                baseSlot, state);
        }
        end = frameEnd;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        slotAddr = fp + sizeof(void *);
        sp = frameEnd;
        fp = *(uintptr_t *)fp;
#else
        uintptr_t nextFp = 0;
        if (fpAtTop && fp != 0 && (fp & (sizeof(void *) - 1u)) == 0 &&
            fp + sizeof(void *) <= hi) {
            uintptr_t saved = *(uintptr_t *)fp;
            if ((saved & (sizeof(void *) - 1u)) == 0 &&
                saved >= frameEnd + sizeof(void *) &&
                saved + sizeof(void *) <= hi) {
                nextFp = saved;
            }
        }
        fp = nextFp;
        slotAddr = frameEnd;
        sp = frameEnd + sizeof(void *);
#endif
    }
    if (end != 0 && end != (uintptr_t)last) {
        // The rest of the stack holds frames of C code, which can keep a
        // reference in a callee-saved register. A managed frame that it called
        // back into has saved that register below its return address.
        slotAddr = (uintptr_t)retSlot;
        sp = (uintptr_t)callerSp;
        for (uintptr_t frameEnd = 0; frameEnd != end;) {
            frameEnd =
                sp + (uintptr_t)helixAnchorRecordFor(*(uintptr_t *)slotAddr)
                         ->stackSize;
            const uintptr_t saved =
                frameEnd - HELIX_CALLEE_SAVED_REGISTERS * sizeof(void *);
            scan(ctx, (void *)(saved > sp ? saved : sp), (void *)frameEnd);
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
            slotAddr = ((uintptr_t *)slotAddr)[-1] + sizeof(void *);
            sp = frameEnd;
#else
            slotAddr = frameEnd;
            sp = frameEnd + sizeof(void *);
#endif
        }
    }
    return (void *)end;
#else
    (void)retSlot, (void)callerSp, (void)last, (void)top, (void)bottom,
        (void)pausedIn, (void)scan, (void)ctx;
    return NULL;
#endif
}
#endif

NO_SANITIZE void HelixRoots_ScanThreadStack(HelixRootScanCtx *ctx,
                                            MutatorThread *thread) {
    if (ctx->bdYoung)
        g_rootsBD.threadsTotal++;
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        if (ctx->bdYoung)
            g_rootsBD.threadsInHost++;
        return;
    }
    if (ctx->bdYoung) {
        if (atomic_load_explicit(&thread->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed)
            g_rootsBD.threadsManaged++;
        else
            g_rootsBD.threadsUnmanaged++;
    }
    word_t **stackBottom = thread->stackBottom;
    intptr_t gcEntryTop =
        atomic_load_explicit(&thread->gcEntryStackTop, memory_order_acquire);
    word_t **stackTop = NULL;
    const RegistersBuffer *regsToScan = &thread->registersBuffer;
    if (gcEntryTop != 0) {
        if (ctx->bdYoung)
            g_rootsBD.threadsGcEntry++;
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
            HelixRoots_ScanConservativeRange(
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
#if defined(__x86_64__)
    const bool wmActive = HelixWm_IsEnabled();
    uintptr_t wmMinSurvivedSp = 0;
    uintptr_t wmSkipFloor = 0;
    uintptr_t wmSkipSpanEnd = 0;
    uint32_t wmSkipFrames = 0;
    bool wmUsedDeeperTier = false;
    uint64_t wmCurGen = 0;
    if (wmActive) {
        uintptr_t prevShallowSp = thread->wmShallowTrapSp;
        wmMinSurvivedSp = HelixWm_DisarmThread(thread, false);
        wmCurGen = HelixWm_GetFullCycleGen();
        if (wmMinSurvivedSp != 0 &&
            ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
            thread->wmCleanEpoch == wmCurGen) {
            for (int ti = 0; ti < HELIX_WM_MAX_TIERS; ti++) {
                uintptr_t fl = atomic_load_explicit(&thread->wmTierFloor[ti],
                                                    memory_order_acquire);
                if (fl != 0 && fl >= wmMinSurvivedSp &&
                    thread->wmTierSpanEnd[ti] > fl) {
                    if (wmSkipFloor == 0 || fl < wmSkipFloor) {
                        wmSkipFloor = fl;
                        wmSkipSpanEnd = thread->wmTierSpanEnd[ti];
                        wmSkipFrames = thread->wmTierFrames[ti];
                        wmUsedDeeperTier = (prevShallowSp != 0 &&
                                            wmMinSurvivedSp > prevShallowSp);
                    }
                }
            }
        }
        HelixWm_ClearCleanSuffix(thread);
    }
#endif
    size_t spPreciseFrames = 0;
    size_t spPreciseSlots = 0;
    size_t spFallbackWords = 0;
    bool spReady = HelixRoots_InitStackMap();
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    uintptr_t spAnchorSlot = 0;
    uintptr_t spAnchorSp = 0;
    if (spReady && !g_smHeuristicStart) {
        spAnchorSlot = helixResolveManagedAnchor(
            thread, (uintptr_t)rangeStart, (uintptr_t)rangeEnd, &spAnchorSp);
        if (spAnchorSlot == 0) {
            atomic_fetch_add_explicit(&g_spAnchorNone, 1, memory_order_relaxed);
        }
    }
#endif
#if defined(__x86_64__)
    HelixWmPlannedTrap wmPlannedTraps[HELIX_WM_MAX_TIERS];
    uint32_t wmPlannedCount = 0;
    if (wmActive && gcEntryTop == 0 && spReady && thread->wmTrapCount == 0 &&
        rangeEnd > rangeStart) {
        wmPlannedCount = HelixWm_FindExactFpTraps(
            thread, (uintptr_t)rangeStart, (uintptr_t)rangeEnd,
            g_rootsPieSlide + g_rootsStackMap.minReturnAddr,
            g_rootsPieSlide + g_rootsStackMap.maxReturnAddr,
            helixRootsIsKnownRetAddr, NULL, wmPlannedTraps, HELIX_WM_MAX_TIERS);
    }
#endif
#endif
    bool skipRegisters = false;
    const size_t pinsAtStart = ctx->youngPins;
    for (int i = 0; i < nRanges; i++) {
        word_t **from = (word_t **)ranges[i].from;
        word_t **to = (word_t **)ranges[i].to;
        if (to > from) {
            if (ctx->bdYoung)
                g_rootsBD.stackBytes +=
                    (uint64_t)((uintptr_t)to - (uintptr_t)from);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
            bool shadowMode = g_smShadowMode;
            uintptr_t preciseSpanStart = 0;
            uintptr_t preciseSpanEnd = 0;
            uintptr_t firstRet = 0;
            uintptr_t lastRet = 0;
            uint64_t tSm0 = ctx->bdYoung ? Time_current_nanos() : 0ULL;
            uint64_t tWalkNs = 0ULL;
            if (spReady) {
                const uintptr_t smMin =
                    g_rootsPieSlide + g_rootsStackMap.minReturnAddr;
                const uintptr_t smMax =
                    g_rootsPieSlide + g_rootsStackMap.maxReturnAddr;
                word_t **walkFrom = from;
                word_t **walkTo = to;
#if !defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
                walkTo = walkFrom; // no exact start is known
#else
                if (!g_smHeuristicStart) {
                    // Start at the recorded managed frame boundary or not at
                    // all. Searching the words below it for something that
                    // looks like a return address finds stale ones.
                    if (spAnchorSlot >= (uintptr_t)from &&
                        spAnchorSlot < (uintptr_t)to) {
                        walkFrom = (word_t **)spAnchorSlot;
                        walkTo = walkFrom + 1;
                    } else {
                        walkTo = walkFrom;
                    }
                }
#endif
                for (word_t **cur = walkFrom; cur < walkTo; cur++) {
                    uintptr_t retCand =
                        HelixStackMap_StripReturnAddr((uintptr_t)*cur);
                    if (retCand < smMin || retCand > smMax) {
                        continue;
                    }
                    uintptr_t nextSp = (uintptr_t)cur + sizeof(void *);
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
                    nextSp = spAnchorSp;
#endif
                    if (nextSp <= (uintptr_t)to) {
                        const HelixStackMapEntry *hit =
                            helixSmFindCached(retCand - g_rootsPieSlide);
                        if (hit != NULL) {
#if defined(SCALANATIVE_HELIX_STACKFRAME) &&                                   \
    !defined(HELIX_MANAGED_ANCHOR_AARCH64)
                            if (g_sfEnabled && g_sfReady) {
                                size_t snapPreciseCount =
                                    (ctx->preciseOut != NULL)
                                        ? ctx->preciseOut->count
                                        : 0;
                                size_t snapDeferred = ctx->spPreciseDeferred;
                                size_t snapPinned = ctx->spPrecisePinned;
                                HelixSfWalkResult sfRes;
                                if (HelixStackFrame_WalkCarrierStackSTW(
                                        &g_sfState, retCand, nextSp,
                                        (uintptr_t)to, helixSfSlotCb,
                                        helixSfFallbackCb, ctx, &sfRes)) {
                                    preciseSpanStart = nextSp;
                                    preciseSpanEnd = (uintptr_t)to;
                                    firstRet = retCand;
                                    lastRet = retCand;
                                    spPreciseFrames += sfRes.framesWalked;
                                    spPreciseSlots += sfRes.slotsVisited;
                                    break;
                                }
                                /* Roll back partial V2 walk state before
                                 * falling through to the legacy HelixStackMap
                                 * walker. */
                                if (ctx->preciseOut != NULL) {
                                    ctx->preciseOut->count = snapPreciseCount;
                                }
                                ctx->spPreciseDeferred = snapDeferred;
                                ctx->spPrecisePinned = snapPinned;
                            }
#endif
                            uintptr_t curRet = retCand;
                            uintptr_t curSp = nextSp;
                            uintptr_t stackEnd = (uintptr_t)to;
                            const HelixStackMapEntry *rec = hit;
                            PreciseSlotAdapterCtx adapter = {
                                ctx->heap, helixStatepointNoteSlot, ctx};
                            const bool spYoungFast =
                                (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
                                 ctx->useYoungBits && !g_smPinPrecise &&
                                 ctx->preciseOut != NULL && ctx->pinRegions &&
                                 HELIX_SM_SP_REG != 0xFFFFu);
                            HelixHeap *const spHeap = ctx->heap;
                            const uintptr_t spHeapBase = spHeap->heapBase;
                            const uint8_t spRegionShift = spHeap->regionShift;
                            const uintptr_t spHeapSpan =
                                (uintptr_t)ctx->committed << spRegionShift;
                            const uint64_t *const spYoungBits = ctx->youngBits;
                            uint64_t tW0 =
                                ctx->bdYoung ? Time_current_nanos() : 0ULL;
                            // Tracks saved-slot locations for callee-saved
                            // DWARF registers during exact unwind so
                            // HELIX_SM_LOC_REGISTER roots can relocate in-place
                            // when populated (otherwise falling back safely to
                            // conservative cycle-pinning).
                            void **calleeSavedSlot[HELIX_SM_CALLEE_SAVED_REGS] =
                                {0};
                            uintptr_t curFp = 0;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
                            curFp = *((uintptr_t *)cur - 1);
#endif
#if defined(__x86_64__)
                            uintptr_t wmCandFloor[HELIX_WM_MAX_TIERS] = {0};
                            uint32_t wmCandFrames[HELIX_WM_MAX_TIERS] = {0};
#endif
                            while (rec != NULL) {
#if defined(__x86_64__)
                                if (spYoungFast && wmSkipFloor != 0 &&
                                    curSp >= wmSkipFloor &&
                                    wmSkipSpanEnd <= stackEnd) {
                                    if (preciseSpanStart == 0) {
                                        preciseSpanStart = curSp;
                                        firstRet = curRet;
                                    }
                                    preciseSpanEnd = wmSkipSpanEnd;
                                    spPreciseFrames += wmSkipFrames;
                                    HelixWm_RecordSkippedFrames(wmSkipFrames);
                                    if (wmUsedDeeperTier) {
                                        HelixWm_RecordTierHit();
                                    }
                                    for (uint32_t ti = 0; ti < wmPlannedCount;
                                         ti++) {
                                        if (wmCandFloor[ti] == 0) {
                                            if (wmSkipFloor >=
                                                wmPlannedTraps[ti].frameSp) {
                                                wmCandFloor[ti] = wmSkipFloor;
                                                wmCandFrames[ti] = wmSkipFrames;
                                            }
                                        } else {
                                            wmCandFrames[ti] += wmSkipFrames;
                                        }
                                    }
                                    break;
                                }
                                uint32_t frameYoungSlots = 0;
                                bool frameAllSpReg = true;
#endif
                                uintptr_t effFp = curFp;
#if defined(__x86_64__)
                                const bool fpAtTop = HelixStackMap_HasFpAtTop(
                                    &g_rootsStackMap, rec,
                                    curRet - g_rootsPieSlide);
                                if (effFp == 0 && fpAtTop &&
                                    rec->stackSize >= sizeof(void *) &&
                                    (rec->stackSize % sizeof(void *)) == 0 &&
                                    rec->stackSize <= (stackEnd - curSp)) {
                                    uintptr_t candFp =
                                        curSp + (uintptr_t)rec->stackSize -
                                        sizeof(void *);
                                    if ((candFp & (sizeof(void *) - 1u)) == 0 &&
                                        candFp >= curSp &&
                                        candFp + sizeof(void *) <= stackEnd) {
                                        effFp = candFp;
                                    }
                                }
#elif defined(HELIX_MANAGED_ANCHOR_AARCH64)
                                if (!helixFrameRecordInFrame(curFp, curSp,
                                                             rec->stackSize)) {
                                    effFp = 0; // an outer frame's
                                }
#endif
                                uint32_t nLocs = rec->numLocations;
                                if (nLocs > 0) {
                                    // Pre-check that every recorded root
                                    // location in this frame is resolvable with
                                    // effFp / curSp / calleeSavedSlot. If any
                                    // location is unresolvable, break BEFORE
                                    // advancing preciseSpanEnd so this frame
                                    // and its callers fall back to conservative
                                    // scan instead of silently dropping live
                                    // roots.
                                    const HelixStackMapLocation *checkLoc =
                                        HelixStackMap_Locations(
                                            &g_rootsStackMap, rec);
                                    void **resolvedSlotsBuf[64];
                                    bool useResolvedBuf = (nLocs <= 64u);
                                    bool allSpRegCheck = true;
                                    bool hasUnresolvedLoc = false;
                                    for (uint32_t li = 0; li < nLocs; li++) {
                                        void **rSlot = NULL;
                                        // A callee can write to a raw slot of
                                        // this frame, so the next pause has to
                                        // look at the frame again.
                                        if (checkLoc[li].isDerived != 0 &&
                                            checkLoc[li].baseLocIndex ==
                                                HELIX_SM_NO_BASE) {
                                            allSpRegCheck = false;
                                        }
                                        if (checkLoc[li].locType ==
                                            HELIX_SM_LOC_INDIRECT) {
                                            uint16_t reg =
                                                checkLoc[li].dwarfRegNum;
                                            if (reg == HELIX_SM_SP_REG) {
                                                rSlot =
                                                    (void **)((intptr_t)curSp +
                                                              checkLoc[li]
                                                                  .offset);
                                            } else if (reg == HELIX_SM_FP_REG &&
                                                       effFp != 0) {
                                                allSpRegCheck = false;
                                                uintptr_t sAddr =
                                                    (uintptr_t)((intptr_t)
                                                                    effFp +
                                                                checkLoc[li]
                                                                    .offset);
                                                if ((sAddr & (sizeof(void *) -
                                                              1u)) != 0 ||
                                                    sAddr < curSp ||
                                                    sAddr + sizeof(void *) >
                                                        stackEnd) {
                                                    hasUnresolvedLoc = true;
                                                    break;
                                                }
                                                rSlot = (void **)sAddr;
                                            } else {
                                                hasUnresolvedLoc = true;
                                                break;
                                            }
                                        } else if (checkLoc[li].locType ==
                                                   HELIX_SM_LOC_REGISTER) {
                                            allSpRegCheck = false;
                                            uint16_t reg =
                                                checkLoc[li].dwarfRegNum;
                                            if (reg >=
                                                    HELIX_SM_CALLEE_SAVED_REGS ||
                                                calleeSavedSlot[reg] == NULL) {
                                                hasUnresolvedLoc = true;
                                                break;
                                            }
                                            rSlot = calleeSavedSlot[reg];
                                        } else {
                                            hasUnresolvedLoc = true;
                                            break;
                                        }
                                        if (useResolvedBuf) {
                                            resolvedSlotsBuf[li] = rSlot;
                                        }
                                    }
                                    if (hasUnresolvedLoc) {
                                        break;
                                    }
                                    if (spYoungFast) {
#if defined(__x86_64__)
                                        if (!allSpRegCheck) {
                                            frameAllSpReg = false;
                                        }
#else
                                        (void)allSpRegCheck;
#endif
                                        const HelixStackMapLocation *baseLoc =
                                            checkLoc;
                                        for (uint32_t li = 0; li < nLocs;
                                             li++) {
                                            void **slot = NULL;
                                            if (useResolvedBuf) {
                                                slot = resolvedSlotsBuf[li];
                                            } else if (baseLoc[li].locType ==
                                                       HELIX_SM_LOC_INDIRECT) {
                                                uint16_t reg =
                                                    baseLoc[li].dwarfRegNum;
                                                if (reg == HELIX_SM_SP_REG) {
                                                    slot =
                                                        (void **)((intptr_t)
                                                                      curSp +
                                                                  baseLoc[li]
                                                                      .offset);
                                                } else if (
                                                    reg == HELIX_SM_FP_REG &&
                                                    effFp != 0) {
                                                    slot =
                                                        (void **)((intptr_t)
                                                                      effFp +
                                                                  baseLoc[li]
                                                                      .offset);
                                                } else {
                                                    continue;
                                                }
                                            } else if (baseLoc[li].locType ==
                                                       HELIX_SM_LOC_REGISTER) {
                                                uint16_t reg =
                                                    baseLoc[li].dwarfRegNum;
                                                if (reg <
                                                    HELIX_SM_CALLEE_SAVED_REGS) {
                                                    slot = calleeSavedSlot[reg];
                                                }
                                                if (slot == NULL) {
                                                    continue;
                                                }
                                            } else {
                                                continue;
                                            }
                                            spPreciseSlots++;
                                            void **bSlot = NULL;
                                            if (UNLIKELY(
                                                    baseLoc[li].isDerived !=
                                                    0) &&
                                                baseLoc[li].baseLocIndex !=
                                                    HELIX_SM_NO_BASE &&
                                                baseLoc[li].baseLocIndex <
                                                    rec->numLocations) {
                                                const HelixStackMapLocation
                                                    *bLoc =
                                                        &baseLoc
                                                            [baseLoc[li]
                                                                 .baseLocIndex];
                                                if (bLoc->locType ==
                                                        HELIX_SM_LOC_INDIRECT &&
                                                    bLoc->dwarfRegNum ==
                                                        HELIX_SM_SP_REG) {
                                                    bSlot =
                                                        (void **)((intptr_t)
                                                                      curSp +
                                                                  bLoc->offset);
                                                } else if (
                                                    bLoc->locType ==
                                                        HELIX_SM_LOC_INDIRECT &&
                                                    bLoc->dwarfRegNum ==
                                                        HELIX_SM_FP_REG &&
                                                    effFp != 0) {
                                                    bSlot =
                                                        (void **)((intptr_t)
                                                                      effFp +
                                                                  bLoc->offset);
                                                } else if (
                                                    bLoc->locType ==
                                                        HELIX_SM_LOC_REGISTER &&
                                                    bLoc->dwarfRegNum <
                                                        HELIX_SM_CALLEE_SAVED_REGS) {
                                                    bSlot = calleeSavedSlot
                                                        [bLoc->dwarfRegNum];
                                                }
                                            }
                                            uintptr_t w =
                                                (bSlot != NULL)
                                                    ? (uintptr_t)(*bSlot)
                                                    : (uintptr_t)(*slot);
                                            if (UNLIKELY(bSlot != NULL &&
                                                         (w - spHeapBase) >=
                                                             spHeapSpan)) {
                                                w = (uintptr_t)(*slot);
                                            }
                                            uintptr_t off = w - spHeapBase;
                                            if (off < spHeapSpan) {
                                                uint32_t rIdx =
                                                    (uint32_t)(off >>
                                                               spRegionShift);
                                                if (((spYoungBits[rIdx >> 6] >>
                                                      (rIdx & 63u)) &
                                                     1ULL) != 0ULL) {
#if defined(__x86_64__)
                                                    frameYoungSlots++;
#endif
                                                    helixStatepointNoteSlot(
                                                        spHeap, slot,
                                                        baseLoc[li].isDerived !=
                                                            0,
                                                        bSlot, ctx);
                                                }
                                            }
                                        }
                                    } else {
                                        spPreciseSlots +=
                                            HelixStackMap_VisitEntryRootsWithRegs(
                                                &g_rootsStackMap, rec, effFp,
                                                curSp, calleeSavedSlot,
                                                preciseSlotAdapter, &adapter);
                                    }
                                }
#if defined(__x86_64__)
                                if (spYoungFast) {
                                    for (uint32_t ti = 0; ti < wmPlannedCount;
                                         ti++) {
                                        if (curSp >=
                                            wmPlannedTraps[ti].frameSp) {
                                            if (frameYoungSlots > 0 ||
                                                !frameAllSpReg) {
                                                wmCandFloor[ti] = 0;
                                                wmCandFrames[ti] = 0;
                                            } else if (wmCandFloor[ti] == 0) {
                                                wmCandFloor[ti] = curSp;
                                                wmCandFrames[ti] = 1;
                                            } else {
                                                wmCandFrames[ti]++;
                                            }
                                        }
                                    }
                                }
#endif
                                spPreciseFrames++;
                                if (rec->stackSize == 0 ||
                                    (rec->stackSize % sizeof(void *)) != 0 ||
                                    rec->stackSize > (stackEnd - curSp)) {
                                    break;
                                }
                                if (preciseSpanStart == 0) {
                                    preciseSpanStart = curSp;
                                    firstRet = curRet;
                                }
                                lastRet = curRet;
                                preciseSpanEnd =
                                    curSp + (uintptr_t)rec->stackSize;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
                                // The frame's own record leads to its caller.
                                if (effFp == 0) {
                                    break;
                                }
                                curFp = *(uintptr_t *)effFp;
                                curRet = HelixStackMap_StripReturnAddr(
                                    *((uintptr_t *)effFp + 1));
                                curSp = preciseSpanEnd;
#else
                                uintptr_t retSlot = preciseSpanEnd;
                                if (retSlot + sizeof(void *) > stackEnd) {
                                    break;
                                }
                                uintptr_t nextFp = 0;
#if defined(__x86_64__)
                                if (fpAtTop && effFp != 0 &&
                                    (effFp & (sizeof(void *) - 1u)) == 0 &&
                                    effFp + sizeof(void *) <= stackEnd) {
                                    uintptr_t savedFp = *(uintptr_t *)effFp;
                                    uintptr_t nextSp = retSlot + sizeof(void *);
                                    if (savedFp != 0 &&
                                        (savedFp & (sizeof(void *) - 1u)) ==
                                            0 &&
                                        savedFp >= nextSp &&
                                        savedFp + sizeof(void *) <= stackEnd) {
                                        nextFp = savedFp;
                                    }
                                }
#endif
                                curRet = HelixStackMap_StripReturnAddr(
                                    *(uintptr_t *)retSlot);
                                curSp = retSlot + sizeof(void *);
                                curFp = nextFp;
#endif
                                if (curRet < smMin || curRet > smMax) {
                                    break;
                                }
                                rec =
                                    helixSmFindCached(curRet - g_rootsPieSlide);
#if defined(__x86_64__)
                                // Only arm a return barrier when the frame walk
                                // is rooted at an exact gcEntryStackTop
                                // boundary; on Unmanaged threads with
                                // gcEntryTop == 0, the linear scan from
                                // helixApproximateStackTop() can match a stale
                                // return address inside dead/C stack space.
                                if (wmActive && gcEntryTop != 0 &&
                                    rec != NULL && thread->wmTrapCount == 0 &&
                                    spPreciseFrames >= 2) {
                                    HelixWm_ArmTrap(thread,
                                                    (uintptr_t *)retSlot,
                                                    curRet, curSp);
                                }
#endif
                            }
#if defined(__x86_64__)
                            if (wmActive && spYoungFast && wmPlannedCount > 0) {
                                bool anyStored = false;
                                for (uint32_t ti = 0; ti < wmPlannedCount;
                                     ti++) {
                                    if (wmCandFloor[ti] != 0 &&
                                        wmCandFrames[ti] > 0 &&
                                        preciseSpanEnd > wmCandFloor[ti]) {
                                        thread->wmTierSpanEnd[ti] =
                                            preciseSpanEnd;
                                        thread->wmTierFrames[ti] =
                                            wmCandFrames[ti];
                                        atomic_store_explicit(
                                            &thread->wmTierFloor[ti],
                                            wmCandFloor[ti],
                                            memory_order_release);
                                        anyStored = true;
                                    }
                                }
                                if (anyStored) {
                                    thread->wmCleanEpoch = wmCurGen;
                                }
                            }
#endif
                            if (tW0)
                                tWalkNs += (Time_current_nanos() - tW0);
                            break;
                        }
                    }
                }
            }
            if (tSm0) {
                uint64_t tSm1 = Time_current_nanos();
                g_rootsBD.smWalkNs += tWalkNs;
                g_rootsBD.smSearchNs +=
                    (tSm1 - tSm0) > tWalkNs ? ((tSm1 - tSm0) - tWalkNs) : 0ULL;
            }
            uint64_t tFb0 = ctx->bdYoung ? Time_current_nanos() : 0ULL;
            size_t fbBefore = spFallbackWords;
            bool fbOn = (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) &&
                        helixFbProfEnabled();
            if (fbOn)
                g_fbMode = 1;
            if (!shadowMode && preciseSpanEnd > preciseSpanStart &&
                preciseSpanStart >= (uintptr_t)from &&
                preciseSpanEnd <= (uintptr_t)to) {
                if (fbOn) {
                    g_fbProf.spanFound++;
                    fbRecordAddr(g_fbProf.topStartRet, g_fbProf.topStartCnt,
                                 firstRet);
                    fbRecordAddr(g_fbProf.topEndRet, g_fbProf.topEndCnt,
                                 lastRet);
                }
                word_t **below = from;
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
                // The entry this thread parked in holds no references, and
                // its caller's registers are saved at the floor and up.
                uintptr_t floor = thread->managedEntryFloor;
                if (floor != 0 && spAnchorSlot != 0 &&
                    spAnchorSlot == thread->managedEntrySlot &&
                    floor > (uintptr_t)from && floor < spAnchorSlot &&
                    spAnchorSlot <= preciseSpanStart) {
                    below = (word_t **)floor;
                    skipRegisters = true;
                }
#endif
                size_t belowWords =
                    ((size_t)(preciseSpanStart - (uintptr_t)below)) /
                    sizeof(word_t);
                if (belowWords > 0) {
                    uint64_t tb0 = fbOn ? Time_current_nanos() : 0ULL;
                    spFallbackWords += belowWords;
                    HelixRoots_ScanConservativeRange(ctx, below, belowWords,
                                                     sizeof(word_t));
                    if (tb0) {
                        g_fbProf.belowWords += belowWords;
                        g_fbProf.belowNs += (Time_current_nanos() - tb0);
                    }
                }
                size_t aboveWords =
                    ((size_t)((uintptr_t)to - preciseSpanEnd)) / sizeof(word_t);
                if (aboveWords > 0) {
                    uint64_t ta0 = fbOn ? Time_current_nanos() : 0ULL;
                    spFallbackWords += aboveWords;
                    HelixRoots_ScanConservativeRange(
                        ctx, (word_t **)preciseSpanEnd, aboveWords,
                        sizeof(word_t));
                    if (ta0) {
                        g_fbProf.aboveWords += aboveWords;
                        g_fbProf.aboveNs += (Time_current_nanos() - ta0);
                    }
                }
            } else {
                if (fbOn)
                    g_fbProf.spanMissed++;
                size_t words = (size_t)(to - from);
                uint64_t tn0 = fbOn ? Time_current_nanos() : 0ULL;
                spFallbackWords += words;
                HelixRoots_ScanConservativeRange(ctx, from, words,
                                                 sizeof(word_t));
                if (tn0) {
                    g_fbProf.noSpanWords += words;
                    g_fbProf.noSpanNs += (Time_current_nanos() - tn0);
                }
            }
            if (fbOn)
                g_fbMode = 0;
            if (tFb0) {
                g_rootsBD.fallbackNs += (Time_current_nanos() - tFb0);
                g_rootsBD.fallbackWords += (spFallbackWords - fbBefore);
            }
#else
            HelixRoots_ScanConservativeRange(ctx, from, (size_t)(to - from),
                                             sizeof(word_t));
#endif
        }
    }
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    if (g_smLogMode >= 1) {
        atomic_fetch_add_explicit(&g_spScans, 1, memory_order_relaxed);
        if (spReady) {
            atomic_fetch_add_explicit(&g_spReadyCount, 1, memory_order_relaxed);
        }
        atomic_fetch_add_explicit(&g_spPreciseFrames, (uint64_t)spPreciseFrames,
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(&g_spPreciseSlots, (uint64_t)spPreciseSlots,
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(&g_spFallbackWords, (uint64_t)spFallbackWords,
                                  memory_order_relaxed);
        if (g_smLogMode >= 2) {
            fprintf(stderr,
                    "[HelixStatepoint] ready=%d precise_frames=%zu "
                    "precise_slots=%zu fallback_words=%zu\n",
                    spReady ? 1 : 0, spPreciseFrames, spPreciseSlots,
                    spFallbackWords);
        }
    }
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT)
    if (ctx->bdYoung) {
        g_rootsBD.preciseFrames += spPreciseFrames;
        g_rootsBD.preciseSlots += spPreciseSlots;
    }
#endif
    uint64_t tReg0 = ctx->bdYoung ? Time_current_nanos() : 0ULL;
    size_t regBytes = sizeof(thread->registersBuffer);
    size_t regStride =
#if defined(CAPTURE_SETJMP)
        sizeof(uint32_t);
#else
        sizeof(word_t);
#endif
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(__x86_64__)
    if (wmActive && gcEntryTop == 0 && spReady && thread->wmTrapCount == 0 &&
        wmPlannedCount > 0) {
        for (uint32_t ti = 0; ti < wmPlannedCount; ti++) {
            HelixWm_ArmTrap(thread, wmPlannedTraps[ti].retSlot,
                            wmPlannedTraps[ti].origRet,
                            wmPlannedTraps[ti].frameSp);
        }
        if (thread->wmTrapCount > 0) {
            thread->wmShallowTrapSp = wmPlannedTraps[0].frameSp;
        }
    }
    if (wmActive && ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) {
        for (int ti = 0; ti < HELIX_WM_MAX_TIERS; ti++) {
            uintptr_t fl = atomic_load_explicit(&thread->wmTierFloor[ti],
                                                memory_order_relaxed);
            if (fl != 0) {
                bool covered = false;
                for (uint32_t j = 0; j < thread->wmTrapCount; j++) {
                    if (thread->wmTraps[j].frameSp != 0 &&
                        thread->wmTraps[j].frameSp <= fl) {
                        covered = true;
                        break;
                    }
                }
                if (!covered) {
                    atomic_store_explicit(&thread->wmTierFloor[ti], 0,
                                          memory_order_release);
                    thread->wmTierSpanEnd[ti] = 0;
                    thread->wmTierFrames[ti] = 0;
                }
            }
        }
    }
#endif
    const size_t pinsAfterStack = ctx->youngPins;
    if (!skipRegisters) {
        HelixRoots_ScanConservativeRange(ctx, (word_t **)regsToScan,
                                         regBytes / sizeof(word_t), regStride);
    }
    const size_t pinsAfterRegisters = ctx->youngPins;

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
#if defined(SCALANATIVE_HELIX_POST_OPT_SP) || defined(SCALANATIVE_PRECISE_STACK)
    if (thread->currentException != NULL) {
        uintptr_t excVal = (uintptr_t)thread->currentException;
        if (HelixHeap_ContainsAddr(ctx->heap, excVal)) {
            scanConservativeWord(ctx, excVal);
        }
    }
#endif
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    // Always scan active stack-allocated closure root frames, even when
    // HelixStackWatermark skips their owning cold frames.
    scanStackRootFrames(ctx, thread, stackTop);
    if (g_smLogMode >= 1) {
        atomic_fetch_add_explicit(&g_spPinsStack,
                                  (uint64_t)(pinsAfterStack - pinsAtStart),
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(
            &g_spPinsRegisters, (uint64_t)(pinsAfterRegisters - pinsAfterStack),
            memory_order_relaxed);
        atomic_fetch_add_explicit(
            &g_spPinsThread, (uint64_t)(ctx->youngPins - pinsAfterRegisters),
            memory_order_relaxed);
    }
#else
    (void)pinsAtStart;
    (void)pinsAfterStack;
    (void)pinsAfterRegisters;
#endif
    if (tReg0)
        g_rootsBD.regsTlsNs += (Time_current_nanos() - tReg0);
}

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
#if defined(SCALANATIVE_HELIX_STATEPOINT) ||                                   \
    defined(SCALANATIVE_HELIX_STACKFRAME)
    // HelixRoots_ScanThreadStack walks the whole stack itself, so no part of it
    // is handed out as a chunk. Only its size is reported.
    outChunks = NULL;
#endif
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        return 0U;
    }
    StackScanRange ranges[2];
    const RegistersBuffer *regsToScan = NULL;
    void *altStack = NULL;
    size_t altStackSize = 0U;
    int nRanges = extractThreadStackRanges(thread, ranges, &regsToScan,
                                           &altStack, &altStackSize);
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
#if defined(SCALANATIVE_HELIX_STATEPOINT) ||                                   \
    defined(SCALANATIVE_HELIX_STACKFRAME)
    (void)skipLargeRanges;
    HelixRoots_ScanThreadStack(ctx, thread);
    return;
#else
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        return;
    }
    StackScanRange ranges[2];
    const RegistersBuffer *regsToScan = NULL;
    void *altStack = NULL;
    size_t altStackSize = 0U;
    int nRanges = extractThreadStackRanges(thread, ranges, &regsToScan,
                                           &altStack, &altStackSize);
    if (altStack != NULL && altStackSize > 0U) {
        HelixRoots_ScanConservativeRange(ctx, (word_t **)altStack,
                                         altStackSize / sizeof(word_t),
                                         sizeof(word_t));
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
#if defined(SCALANATIVE_HELIX_POST_OPT_SP) || defined(SCALANATIVE_PRECISE_STACK)
    if (thread->currentException != NULL) {
        uintptr_t excVal = (uintptr_t)thread->currentException;
        if (HelixHeap_ContainsAddr(ctx->heap, excVal)) {
            scanConservativeWord(ctx, excVal);
        }
    }
#endif
#endif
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
    const uintptr_t decodeBase = scalanative_GC_helix_heap_decode_base;
    size_t maxEnc = (heap->heapBase - decodeBase +
                     ((size_t)ctx->committed << heap->regionShift)) >>
                    HELIX_COMPRESSED_SHIFT;
    if (maxEnc > (size_t)HELIX_COMPRESSED_HEAP_END_ENC) {
        maxEnc = (size_t)HELIX_COMPRESSED_HEAP_END_ENC;
    }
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
            if (ctx->bdYoung) {
                g_rootsBD.customWords +=
                    ((uintptr_t)it->high - (uintptr_t)it->low) / sizeof(word_t);
            }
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
        // O(active Young + RAW_PTR words) summary scan: skips 64 clean
        // Old/Humongous/Free regions per L1 bitmap word load (784 B total at
        // 196 GiB = 6,272 regions, 0 descriptor cache misses on Old words).
        for (size_t w = 0U; w < nWords; w++) {
            uint64_t validMask =
                HelixSwar_ValidWordMask64(committed, (uint32_t)w);
            uint64_t cand = (atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                  memory_order_relaxed) |
                             atomic_load_explicit(&heap->rawPtrRegionBitmap[w],
                                                  memory_order_relaxed)) &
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
                if (((st == HELIX_REGION_YOUNG ||
                      st == HELIX_REGION_YOUNG_SURVIVOR) &&
                     (!HelixRegion_IsPinned(rr) || isRaw)) ||
                    (st == HELIX_REGION_OLD && isRaw)) {
                    outWord |= (1ULL << bit);
                }
            }
            youngBits[w] = outWord;
        }
        return;
    }
    memset(youngBits, 0, nWords * sizeof(uint64_t));
    for (uint32_t ri = 0; ri < committed; ri++) {
        HelixRegion *rr = &heap->regions[ri];
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &rr->state, memory_order_relaxed);
        if (((st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR) &&
             (!HelixRegion_IsPinned(rr) ||
              HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_RAW_PTR))) ||
            (st == HELIX_REGION_OLD &&
             HelixRegion_HasFlag(rr, HELIX_REGION_FLAG_RAW_PTR))) {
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
                        !HelixRegion_IsPinned(rk)) {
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
                        !HelixRegion_IsPinned(rr)) {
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
                 !HelixRegion_IsPinned(rr));
            if (isRaw || inGrp) {
                wordBits |= (1ULL << b);
            }
        }
        groupBits[w] = wordBits;
        anyBit |= wordBits;
    }
    return anyBit != 0ULL;
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
void HelixRoots_ScanAllCollectPrecise(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId,
                                      HelixRootObjectCallback onRoot,
                                      void *userCtx,
                                      HelixPreciseRootList *preciseOut) {
#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
    if (filter != HELIX_ROOT_FILTER_YOUNG_ONLY && HelixWm_IsEnabledFast()) {
        HelixWm_BumpFullCycleGen();
    }
#endif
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
    bool bdYoung =
        (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) && helixRootsBDEnabled();
    HelixRootScanCtx ctx = {.heap = heap,
                            .committed = committed,
                            .pinRegions = pinRegions,
                            .filter = filter,
                            .filterGroupId = filterGroupId,
                            .onRoot = onRoot,
                            .userCtx = userCtx,
                            .rawYoungStack = rawYoungPtr,
                            .bdYoung = bdYoung,
                            .useYoungBits = useYoungBits,
                            .youngBits = youngBitsBuf,
                            .deferAllOldMarkRoots = deferAllOldMarkRoots,
                            .seenWords = seenWordsPtr,
                            .scannedBytes = 0ULL,
                            .preciseOut = preciseOut,
                            .spPreciseDeferred = 0,
                            .spPrecisePinned = 0};
    if (bdYoung)
        g_rootsBD.calls++;
    HelixMutatorThreads_ForEach(thread) {
        HelixRoots_ScanThreadStack(&ctx, thread);
    }
    uint64_t tC0 = bdYoung ? Time_current_nanos() : 0ULL;
    bool fbCust =
        (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) && helixFbProfEnabled();
    if (fbCust) {
        g_fbProf.calls++;
        g_fbMode = 2;
    }
    scanCustomRoots(&ctx);
    if (fbCust)
        g_fbMode = 0;
    uint64_t tC1 = bdYoung ? Time_current_nanos() : 0ULL;
    GCHooks_scanDynamicRoots(HelixRoots_DynamicRootScanAdapter, &ctx);
    if (bdYoung) {
        uint64_t tC2 = Time_current_nanos();
        g_rootsBD.customNs += (tC1 - tC0);
        g_rootsBD.dynamicNs += (tC2 - tC1);
    }
    if (rawYoungPtr != NULL) {
        HelixLocalStack_Flush(rawYoungPtr);
    }
    if (g_smLogMode >= 1 && preciseOut != NULL) {
        atomic_fetch_add_explicit(&g_spDeferred,
                                  (uint64_t)ctx.spPreciseDeferred,
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(&g_spPinned, (uint64_t)ctx.spPrecisePinned,
                                  memory_order_relaxed);
        if (g_smLogMode >= 2) {
            fprintf(
                stderr,
                "[HelixStatepoint] scan_summary filter=%d precise_deferred=%zu "
                "precise_pinned=%zu\n",
                (int)filter, ctx.spPreciseDeferred, ctx.spPrecisePinned);
        }
    }
}
#endif

void HelixRootScanCursor_Init(HelixRootScanCursor *cursor) {
    cursor->threads = cursor->inlineBuf;
    cursor->count = 0;
    atomic_init(&cursor->nextIdx, 0);

    size_t cap = HELIX_ROOT_CURSOR_INLINE_CAP;
    HelixMutatorThreads_ForEach(thread) {
        if (cursor->count == cap) {
            size_t newCap = cap * 2u;
            MutatorThread **grown = NULL;
            if (cursor->threads == cursor->inlineBuf) {
                grown =
                    (MutatorThread **)malloc(newCap * sizeof(MutatorThread *));
                if (grown != NULL) {
                    memcpy(grown, cursor->inlineBuf,
                           cursor->count * sizeof(MutatorThread *));
                }
            } else {
                grown = (MutatorThread **)realloc(
                    cursor->threads, newCap * sizeof(MutatorThread *));
            }
            if (grown == NULL) {
                break;
            }
            cursor->threads = grown;
            cap = newCap;
        }
        cursor->threads[cursor->count++] = thread;
    }
}

void HelixRootScanCursor_Destroy(HelixRootScanCursor *cursor) {
    if (cursor->threads != NULL && cursor->threads != cursor->inlineBuf) {
        free(cursor->threads);
    }
    cursor->threads = NULL;
    cursor->count = 0;
    atomic_store_explicit(&cursor->nextIdx, 0, memory_order_relaxed);
}

MutatorThread *HelixRootScanCursor_Claim(HelixRootScanCursor *cursor) {
    size_t idx =
        atomic_fetch_add_explicit(&cursor->nextIdx, 1u, memory_order_relaxed);
    if (idx >= cursor->count) {
        return NULL;
    }
    return cursor->threads[idx];
}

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
    HelixRootScanCtx ctx = {.heap = heap,
                            .committed = committed,
                            .pinRegions = pinRegions,
                            .filter = filter,
                            .filterGroupId = filterGroupId,
                            .onRoot = onRoot,
                            .userCtx = userCtx,
                            .rawYoungStack = rawYoungPtr,
                            .bdYoung = false,
                            .useYoungBits = useYoungBits,
                            .youngBits = youngBitsBuf,
                            .deferAllOldMarkRoots = deferAllOldMarkRoots,
                            .seenWords = seenWordsPtr,
                            .scannedBytes = 0ULL};

    HelixRootScanCursor cursor;
    HelixRootScanCursor_Init(&cursor);
    MutatorThread *thread;
    while ((thread = HelixRootScanCursor_Claim(&cursor)) != NULL) {
        HelixRoots_ScanThreadStack(&ctx, thread);
    }
    HelixRootScanCursor_Destroy(&cursor);
    scanCustomRoots(&ctx);
    GCHooks_scanDynamicRoots(HelixRoots_DynamicRootScanAdapter, &ctx);
    if (rawYoungPtr != NULL) {
        HelixLocalStack_Flush(rawYoungPtr);
    }
#endif
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
static void helixStatepointNoteSlot(HelixHeap *heap, void **slot,
                                    bool isDerived, void **baseSlot,
                                    void *userCtx) {
    HelixRootScanCtx *ctx = (HelixRootScanCtx *)userCtx;
    if (ctx == NULL || slot == NULL) {
        return;
    }
    uintptr_t word = (uintptr_t)(*slot);
    bool hasBaseSlot = (isDerived && baseSlot != NULL);
    uintptr_t baseWord = hasBaseSlot ? (uintptr_t)(*baseSlot) : 0U;
    uintptr_t lookupWord = hasBaseSlot ? baseWord : word;
    if (!HelixHeap_ContainsAddr(heap, lookupWord)) {
        if (!hasBaseSlot || !HelixHeap_ContainsAddr(heap, word)) {
            return;
        }
        hasBaseSlot = false;
        lookupWord = word;
    }
    bool pinPrecise = g_smPinPrecise;
    if (pinPrecise || ctx->preciseOut == NULL || !ctx->pinRegions ||
        ctx->filter == HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG) {
        scanConservativeWord(ctx, lookupWord);
        if (pinPrecise) {
            ctx->spPrecisePinned++;
        }
        return;
    }

    uint32_t rIdx = HelixHeap_RegionIndex(heap, lookupWord);
    if (rIdx >= ctx->committed) {
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    // A `BoxedPtr` that is live in a precise frame still owns a raw interior
    // pointer. The exact-root path below only relocates the box itself, so
    // give the pointer's target the same cycle pin the conservative stack
    // scan gives it (see `scanConservativeWord`).
    if (UNLIKELY(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR)) &&
        ctx->pinRegions && ctx->onRoot == NULL &&
        !HelixRegion_IsInactiveState(st)) {
        helixPinRawPtrRootTarget(ctx, r, lookupWord);
    }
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

    // The start of an object in a region without a full bitmap is found by a
    // walk from the start of its allocation buffer, tens of microseconds for
    // each slot of every stack. A stack map tells which slots hold the start of
    // an object, and the compiler marks an address inside one that has no base
    // with its low bit. So only a slot that isn't aligned, or that is derived
    // without a base, needs the walk, and not even that when its region is
    // pinned anyway.
    Object *obj = NULL;
    const bool isStart = (hasBaseSlot || !isDerived) &&
                         (lookupWord & (HELIX_ALLOC_ALIGNMENT - 1)) == 0;
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
        atomic_load_explicit(&r->bitmapState, memory_order_relaxed) !=
            HELIX_BM_FULL) {
        if (lookupWord >= atomic_load_explicit(&r->top, memory_order_relaxed)) {
            return;
        }
        if (isStart) {
            obj = (Object *)lookupWord;
            assert(HelixHeap_FindObjectContaining(heap, lookupWord) == obj);
        } else if (ctx->onRoot == NULL) {
            HelixRegion_SetCyclePinMask(r, HELIX_CYCLE_PIN_YOUNG);
            ctx->spPrecisePinned++;
            return;
        }
    }
    if (obj == NULL) {
        obj = HelixHeap_FindObjectContaining(heap, lookupWord);
    }
    if (obj == NULL) {
        return;
    }
    // Non-derived aligned exact roots relocate in-place directly.
    bool exactAlignedStart = (!isDerived && (uintptr_t)obj == word &&
                              (word & (HELIX_ALLOC_ALIGNMENT - 1)) == 0);
    if (exactAlignedStart &&
        HelixPreciseRootList_Push(ctx->preciseOut, slot, word, obj, false, NULL,
                                  0)) {
        ctx->spPreciseDeferred++;
        return;
    }

    // Derived or interior pointers paired with an aligned exact base slot
    // targeting the same object relocate via delta = newBase - origBase
    // without cycle-pinning the source region (including one-past-the-end or
    // cross-region derived pointers anchored by baseWord).
    if (hasBaseSlot && (baseWord & (HELIX_ALLOC_ALIGNMENT - 1)) == 0 &&
        (uintptr_t)obj == baseWord &&
        HelixPreciseRootList_Push(ctx->preciseOut, slot, word, obj, true,
                                  baseSlot, baseWord)) {
        ctx->spPreciseDeferred++;
        return;
    }

    uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    HelixRegion_SetCyclePinMask(&heap->regions[objRIdx],
                                HelixRoots_CyclePinMaskForFilter(ctx->filter));
    ctx->spPrecisePinned++;
    if (ctx->onRoot != NULL) {
        ctx->onRoot(heap, obj, ctx->userCtx);
    }
}

bool HelixRoots_InitStackMap(void) {
    if (LIKELY(atomic_load_explicit(&g_smInitState, memory_order_acquire) ==
               2)) {
        return g_smAvailable;
    }
    int expected = 0;
    if (atomic_compare_exchange_strong_explicit(&g_smInitState, &expected, 1,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        g_smLoadedInPause = atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                                 memory_order_relaxed);
        g_smLogMode = parseStatepointLogEnv(getenv("GC_HELIX_STATEPOINT_LOG"));
        if (g_smLogMode >= 1 && !g_smAtexitRegistered) {
            g_smAtexitRegistered = true;
            atexit(helixStatepointSummaryDump);
        }
        g_smShadowMode = (getenv("GC_HELIX_STATEPOINT_SHADOW") != NULL);
        g_smPinPrecise = (getenv("GC_HELIX_STATEPOINT_PIN_PRECISE") != NULL);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED) && defined(__x86_64__)
        g_smHeuristicStart =
            (getenv("GC_HELIX_STATEPOINT_HEURISTIC_START") != NULL);
#endif
        bool logInit = (g_smLogMode >= 2);
        struct timespec t0, t1;
        if (logInit) {
            clock_gettime(CLOCK_MONOTONIC, &t0);
        }
        g_smAvailable = HelixStackMap_LoadFromSelfElf(
            &g_rootsStackMap, &g_rootsStackMapRaw, &g_rootsPieSlide);
#if defined(SCALANATIVE_HELIX_STACKFRAME)
        /* Init-once env toggle (matches GC_HELIX_STATEPOINT_* semantics). */
        const char *sfEnv = getenv("GC_HELIX_STACKFRAME");
        g_sfEnabled = (sfEnv == NULL || !(sfEnv[0] == '0' && sfEnv[1] == '\0'));
        if (g_sfEnabled && g_smAvailable) {
            g_sfReady = HelixStackFrame_LoadSelf(&g_sfState);
            if (g_sfReady) {
                HelixStackFrame_SetActiveState(&g_sfState);
            }
        }
#endif
        if (logInit) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double initMs = (double)(t1.tv_sec - t0.tv_sec) * 1e3 +
                            (double)(t1.tv_nsec - t0.tv_nsec) * 1e-6;
            fprintf(stderr,
                    "[HelixStatepoint] init=%d init_ms=%.2f funcs=%u recs=%u "
                    "slide=0x%lx\n",
                    g_smAvailable ? 1 : 0, initMs, g_rootsStackMap.numFunctions,
                    (unsigned)HelixStackMap_CountRecords(&g_rootsStackMap),
                    (unsigned long)g_rootsPieSlide);
        }
        atomic_store_explicit(&g_smInitState, 2, memory_order_release);
    } else {
        while (atomic_load_explicit(&g_smInitState, memory_order_acquire) !=
               2) {
            thread_yield();
        }
    }
    return g_smAvailable;
}

void HelixRoots_PrepareStackMap(bool callerIsMutator) {
    if (LIKELY(atomic_load_explicit(&g_smInitState, memory_order_acquire) ==
               2)) {
        return;
    }
    bool switched = helix_enterUnmanagedForGcWork(callerIsMutator);
    (void)HelixRoots_InitStackMap();
    helix_leaveUnmanagedForGcWork(switched);
}

void HelixRoots_AfterForkChild(void) {
    if (atomic_load_explicit(&g_smInitState, memory_order_relaxed) == 2) {
        HelixStackMap_AfterForkChild(&g_rootsStackMap);
    } else {
        memset(&g_rootsStackMap, 0, sizeof(g_rootsStackMap));
        g_rootsStackMapRaw = NULL;
        g_rootsPieSlide = 0;
        g_smAvailable = false;
#if defined(SCALANATIVE_HELIX_STACKFRAME)
        HelixStackFrame_SetActiveState(NULL);
        memset(&g_sfState, 0, sizeof(g_sfState));
        g_sfReady = false;
#endif
        atomic_store_explicit(&g_smInitState, 0, memory_order_relaxed);
    }
}

void HelixRoots_ShutdownStackMap(void) {
    if (atomic_load_explicit(&g_smInitState, memory_order_acquire) == 0) {
        return;
    }
#if defined(SCALANATIVE_HELIX_STACKFRAME)
    HelixStackFrame_SetActiveState(NULL);
    if (g_sfState.initialized || g_sfReady) {
        HelixStackFrame_Destroy(&g_sfState);
    }
    g_sfReady = false;
    g_sfEnabled = false;
#endif
    HelixStackMap_Destroy(&g_rootsStackMap);
    if (g_rootsStackMapRaw != NULL) {
        free(g_rootsStackMapRaw);
        g_rootsStackMapRaw = NULL;
    }
    g_rootsPieSlide = 0;
    g_smAvailable = false;
    g_smLoadedInPause = false;
    atomic_store_explicit(&g_smInitState, 0, memory_order_release);
}

uint64_t HelixRoots_SurvivingStackMapBytes(void) {
    if (atomic_load_explicit(&g_smInitState, memory_order_acquire) != 2) {
        return 0ULL;
    }
    uint64_t bytes = (uint64_t)HelixStackMap_AccountedBytes(&g_rootsStackMap);
#if defined(SCALANATIVE_HELIX_STACKFRAME)
    if (g_sfReady) {
        bytes += (uint64_t)HelixStackFrame_AccountedBytes(&g_sfState);
    }
#endif
    return bytes;
}

bool HelixRoots_StackMapLoadedInPause(void) { return g_smLoadedInPause; }

#if defined(GC_ASSERTIONS)
bool HelixRoots_SwapStackMapForTest(HelixStackMap *map, bool available) {
    HelixStackMap previous = g_rootsStackMap;
    const bool wasAvailable = g_smAvailable;
    g_rootsStackMap = *map;
    g_smAvailable = available;
    *map = previous;
    return wasAvailable;
}
#endif

static void preciseSlotAdapter(void **slot, bool isDerived, void **baseSlot,
                               void *rawCtx) {
    PreciseSlotAdapterCtx *ctx = (PreciseSlotAdapterCtx *)rawCtx;
    ctx->onSlot(ctx->heap, slot, isDerived, baseSlot, ctx->userCtx);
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
    void **calleeSavedSlot[HELIX_SM_CALLEE_SAVED_REGS] = {0};

    // Walk contiguous statepoint-compiled frames using recorded stackSize.
    // On x86_64 SysV ABI, `callerRsp = frameBottom + sizeof(void *)` where
    // the saved return address lives at `curSp + frameSize`.
    while ((curRet = HelixStackMap_StripReturnAddr(curRet)) >=
           g_rootsPieSlide) {
        uintptr_t staticRet = curRet - g_rootsPieSlide;
        const HelixStackMapEntry *rec =
            HelixStackMap_FindRecord(&g_rootsStackMap, staticRet);
        if (rec == NULL) {
            break;
        }
        uintptr_t effFp = curFp;
#if defined(__x86_64__)
        const bool fpAtTop =
            HelixStackMap_HasFpAtTop(&g_rootsStackMap, rec, staticRet);
        if (effFp == 0 && fpAtTop && rec->stackSize >= sizeof(void *) &&
            (rec->stackSize % sizeof(void *)) == 0) {
            effFp = curSp + (uintptr_t)rec->stackSize - sizeof(void *);
        }
#endif
        totalSlots += HelixStackMap_VisitEntryRootsWithRegs(
            &g_rootsStackMap, rec, effFp, curSp, calleeSavedSlot,
            preciseSlotAdapter, &adapter);
        frames++;
        if (rec->stackSize == 0) {
            break;
        }
#if defined(__x86_64__)
        uintptr_t retSlot = curSp + (uintptr_t)rec->stackSize;
        uintptr_t nextFp = 0;
        if (fpAtTop && effFp != 0 && (effFp & (sizeof(void *) - 1u)) == 0) {
            uintptr_t savedFp = *(uintptr_t *)effFp;
            uintptr_t nextSp = retSlot + sizeof(void *);
            if (savedFp != 0 && (savedFp & (sizeof(void *) - 1u)) == 0 &&
                savedFp >= nextSp) {
                nextFp = savedFp;
            }
        }
        curRet = HelixStackMap_StripReturnAddr(*(uintptr_t *)retSlot);
        curSp = retSlot + sizeof(void *);
        curFp = nextFp;
#elif defined(__aarch64__)
        uintptr_t callerSp = curSp + (uintptr_t)rec->stackSize;
        if (curFp == 0 || (curFp & (sizeof(uintptr_t) - 1u)) != 0 ||
            curFp < curSp || curFp + sizeof(uintptr_t) > callerSp) {
            break;
        }
        uintptr_t prevFp = *(uintptr_t *)curFp;
        curRet = *((uintptr_t *)curFp + 1);
        curSp = callerSp;
        if (prevFp != 0 && (prevFp & (sizeof(uintptr_t) - 1u)) == 0 &&
            prevFp >= curSp) {
            curFp = prevFp;
        } else {
            curFp = 0;
        }
#else
        break;
#endif
    }

    if (outSlotsVisited != NULL) {
        *outSlotsVisited = totalSlots;
    }
    return frames;
}
#else
void HelixRoots_ShutdownStackMap(void) {}
uint64_t HelixRoots_SurvivingStackMapBytes(void) { return 0ULL; }
#endif // SCALANATIVE_HELIX_STATEPOINT

NO_SANITIZE void HelixRoots_ScanExactRootsSTW(HelixHeap *heap,
                                              HelixRootObjectCallback onRoot,
                                              void *userCtx) {
    atomic_thread_fence(memory_order_seq_cst);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    HelixRootScanCtx ctx = {.heap = heap,
                            .committed = committed,
                            .pinRegions = false,
                            .filter = HELIX_ROOT_FILTER_ALL,
                            .filterGroupId = -1,
                            .onRoot = onRoot,
                            .userCtx = userCtx};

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

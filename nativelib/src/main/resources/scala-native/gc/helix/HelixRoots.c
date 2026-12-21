#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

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

// Direct-mapped L1 cache (512 * 16B = 8 KB) for immutable stackmap lookups.
#if defined(__x86_64__) || defined(_M_X64)
#define HELIX_SM_SP_REG 7u
#elif defined(__aarch64__) || defined(_M_ARM64)
#define HELIX_SM_SP_REG 31u
#else
#define HELIX_SM_SP_REG 0xFFFFu
#endif

#define HELIX_SM_CACHE_SIZE 512u
typedef struct HelixSmCacheSlot {
    uintptr_t staticRet;
    const HelixStackMapEntry *entry;
} HelixSmCacheSlot;
static HelixSmCacheSlot g_smCache[HELIX_SM_CACHE_SIZE];

static inline const HelixStackMapEntry *helixSmFindCached(uintptr_t staticRet) {
    uint32_t idx = (uint32_t)(((staticRet >> 2) ^ (staticRet >> 11)) &
                              (HELIX_SM_CACHE_SIZE - 1u));
    if (g_smCache[idx].staticRet == staticRet) {
        return g_smCache[idx].entry;
    }
    const HelixStackMapEntry *entry =
        HelixStackMap_FindRecord(&g_rootsStackMap, staticRet);
    g_smCache[idx].staticRet = staticRet;
    g_smCache[idx].entry = entry;
    return entry;
}

typedef struct PreciseSlotAdapterCtx {
    HelixHeap *heap;
    HelixRootSlotCallback onSlot;
    void *userCtx;
} PreciseSlotAdapterCtx;


#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
static atomic_bool g_wmInitDone = false;
static atomic_bool g_wmEnabled = false;
static atomic_uint_least64_t g_wmArmedCount = 0;
static atomic_uint_least64_t g_wmFiredCount = 0;
static atomic_uint_least64_t g_wmDisarmedCount = 0;
static atomic_uint_least64_t g_wmScanDisarmedCount = 0;
static atomic_uint_least64_t g_wmThrowDisarmedCount = 0;
static atomic_uint_least64_t g_wmMismatchCount = 0;
static atomic_uint_least64_t g_wmSkippedFramesCount = 0;
static atomic_uint_least64_t g_wmTierHitsCount = 0;
static atomic_uint_least64_t g_wmFullCycleGen = 1;

extern void helix_return_barrier(void);

static void helixWmReportStats(void) {
    uint64_t armed = atomic_load_explicit(&g_wmArmedCount, memory_order_relaxed);
    uint64_t fired = atomic_load_explicit(&g_wmFiredCount, memory_order_relaxed);
    uint64_t disarmed =
        atomic_load_explicit(&g_wmDisarmedCount, memory_order_relaxed);
    uint64_t scanD =
        atomic_load_explicit(&g_wmScanDisarmedCount, memory_order_relaxed);
    uint64_t throwD =
        atomic_load_explicit(&g_wmThrowDisarmedCount, memory_order_relaxed);
    uint64_t mismatch =
        atomic_load_explicit(&g_wmMismatchCount, memory_order_relaxed);
    uint64_t skipped =
        atomic_load_explicit(&g_wmSkippedFramesCount, memory_order_relaxed);
    uint64_t tierHits =
        atomic_load_explicit(&g_wmTierHitsCount, memory_order_relaxed);
    fprintf(stderr,
            "[helix-wm] armed=%llu fired=%llu disarmed=%llu (scan=%llu throw=%llu) mismatch=%llu skipped_frames=%llu tier_hits=%llu\n",
            (unsigned long long)armed, (unsigned long long)fired,
            (unsigned long long)disarmed, (unsigned long long)scanD,
            (unsigned long long)throwD, (unsigned long long)mismatch,
            (unsigned long long)skipped, (unsigned long long)tierHits);
}

static bool helixWmEnabled(void) {
    if (!atomic_load_explicit(&g_wmInitDone, memory_order_acquire)) {
        const char *env = getenv("GC_HELIX_STACK_WATERMARK");
        bool en = (env != NULL && (env[0] == '1' || strcmp(env, "true") == 0));
        atomic_store_explicit(&g_wmEnabled, en, memory_order_relaxed);
        if (en) {
            atexit(helixWmReportStats);
        }
        atomic_store_explicit(&g_wmInitDone, true, memory_order_release);
    }
    return atomic_load_explicit(&g_wmEnabled, memory_order_relaxed);
}

static inline void helixWmClearCleanSuffix(HelixMutatorThread *thread) {
    for (int i = 0; i < HELIX_WM_MAX_TIERS; i++) {
        atomic_store_explicit(&thread->wmTierFloor[i], 0, memory_order_release);
        thread->wmTierSpanEnd[i] = 0;
        thread->wmTierFrames[i] = 0;
    }
    thread->wmShallowTrapSp = 0;
    thread->wmCleanEpoch = 0;
}

// Returns the shallowest (lowest-address) surviving trap's frameSp, or 0 if
// no trap survived cleanly (or fromThrow/mismatch invalidated all tiers).
static uintptr_t helixWmDisarmThread(HelixMutatorThread *thread,
                                     bool fromThrow) {
    if (thread == NULL) {
        return 0;
    }
    if (thread->wmTrapCount == 0) {
        helixWmClearCleanSuffix(thread);
        return 0;
    }
    uint32_t n = thread->wmTrapCount;
    bool hadError = fromThrow;
    uintptr_t minSurvivedSp = 0;
    for (uint32_t i = n; i > 0; i--) {
        HelixWatermarkTrap *t = &thread->wmTraps[i - 1];
        if (t->retSlot != NULL) {
            if (*t->retSlot == (uintptr_t)&helix_return_barrier) {
                *t->retSlot = t->origRetAddr;
                if (!hadError && t->frameSp != 0 &&
                    (minSurvivedSp == 0 || t->frameSp < minSurvivedSp)) {
                    minSurvivedSp = t->frameSp;
                }
                atomic_fetch_add_explicit(&g_wmDisarmedCount, 1,
                                          memory_order_relaxed);
                atomic_fetch_add_explicit(fromThrow ? &g_wmThrowDisarmedCount
                                                    : &g_wmScanDisarmedCount,
                                          1, memory_order_relaxed);
            } else {
                hadError = true;
                atomic_fetch_add_explicit(&g_wmMismatchCount, 1,
                                          memory_order_relaxed);
            }
        }
        t->retSlot = NULL;
        t->origRetAddr = 0;
        t->frameSp = 0;
    }
    thread->wmTrapCount = 0;
    if (hadError || minSurvivedSp == 0) {
        helixWmClearCleanSuffix(thread);
        return 0;
    }
    return minSurvivedSp;
}

static void helixWmArmTrap(HelixMutatorThread *thread, uintptr_t *retSlot,
                           uintptr_t origRetAddr, uintptr_t frameSp) {
    if (thread == NULL || retSlot == NULL ||
        thread->wmTrapCount >= HELIX_WM_MAX_TRAPS) {
        return;
    }
    if (origRetAddr == 0 || origRetAddr == (uintptr_t)&helix_return_barrier) {
        return;
    }
    if (*retSlot != origRetAddr) {
        return;
    }
    for (uint32_t i = 0; i < thread->wmTrapCount; i++) {
        if (thread->wmTraps[i].retSlot == retSlot) {
            return;
        }
    }
    HelixWatermarkTrap *t = &thread->wmTraps[thread->wmTrapCount++];
    t->retSlot = retSlot;
    t->origRetAddr = origRetAddr;
    t->frameSp = frameSp;
    *retSlot = (uintptr_t)&helix_return_barrier;
    atomic_fetch_add_explicit(&g_wmArmedCount, 1, memory_order_relaxed);
}


static const HelixStackMapEntry *helixSmFindCached(uintptr_t retAddr);
typedef struct HelixWmPlannedTrap {
    uintptr_t *retSlot;
    uintptr_t origRet;
    uintptr_t frameSp;
} HelixWmPlannedTrap;

static uint32_t helixWmFindExactFpTraps(HelixMutatorThread *thread,
                                        uintptr_t stackStart,
                                        uintptr_t stackEnd, uintptr_t smMin,
                                        uintptr_t smMax,
                                        HelixWmPlannedTrap *outTraps,
                                        uint32_t maxTraps) {
    static const uint32_t kTierDepths[HELIX_WM_MAX_TIERS] = {2u, 6u, 10u};
    if (thread == NULL || thread->wmTrapCount != 0 || maxTraps == 0) {
        return 0;
    }
    uintptr_t fp =
        (uintptr_t)atomic_load_explicit(&thread->wmExactFp, memory_order_acquire);
    if (fp == 0) {
        return 0;
    }
    uint32_t liveScalaFrames = 0;
    uint32_t found = 0;
    for (int depth = 0; depth < 32 && found < maxTraps; depth++) {
        if ((fp & 0x7u) != 0 || fp < stackStart ||
            fp + 2 * sizeof(uintptr_t) > stackEnd) {
            break;
        }
        uintptr_t nextFp = *(uintptr_t *)fp;
        uintptr_t retSlot = fp + sizeof(uintptr_t);
        uintptr_t retAddr = *(uintptr_t *)retSlot;
        if (retAddr >= smMin && retAddr <= smMax &&
            helixSmFindCached(retAddr - g_rootsPieSlide) != NULL) {
            liveScalaFrames++;
            if (found < HELIX_WM_MAX_TIERS &&
                liveScalaFrames == kTierDepths[found]) {
                uintptr_t frameSp = retSlot + sizeof(uintptr_t);
                if (found == 0 || frameSp > outTraps[found - 1].frameSp) {
                    outTraps[found].retSlot = (uintptr_t *)retSlot;
                    outTraps[found].origRet = retAddr;
                    outTraps[found].frameSp = frameSp;
                    found++;
                }
            }
        }
        if (nextFp <= fp || nextFp >= stackEnd) {
            break;
        }
        fp = nextFp;
    }
    return found;
}

void HelixRoots_DisarmWatermarkForCurrentThread(void) {
    if (!atomic_load_explicit(&g_wmEnabled, memory_order_acquire)) {
        return;
    }
    helixWmDisarmThread(HelixMutatorThread_Current(), true);
}

// Invoked from helix_return_barrier trampoline with retSlot == placeholder slot.
// Restores the original return address into *retSlot and advances watermark.
__attribute__((used)) void helix_return_barrier_handler(uintptr_t *retSlot) {
    HelixMutatorThread *thread = HelixMutatorThread_Current();
    uintptr_t orig = 0;
    if (thread != NULL) {
        for (uint32_t i = thread->wmTrapCount; i > 0; i--) {
            HelixWatermarkTrap *t = &thread->wmTraps[i - 1];
            if (t->retSlot == retSlot) {
                orig = t->origRetAddr;
                uintptr_t newWm = (uintptr_t)retSlot + sizeof(void *);
                if (newWm > thread->stackWatermark) {
                    thread->stackWatermark = newWm;
                }
                // Progressive invalidation: only clear tiers whose floor is
                // at or above (lower/equal address than) the returning frame.
                // Deeper tiers protected by still-armed traps remain valid.
                for (int ti = 0; ti < HELIX_WM_MAX_TIERS; ti++) {
                    uintptr_t fl = atomic_load_explicit(&thread->wmTierFloor[ti],
                                                        memory_order_relaxed);
                    if (fl != 0 && fl <= newWm) {
                        atomic_store_explicit(&thread->wmTierFloor[ti], 0,
                                              memory_order_release);
                        thread->wmTierSpanEnd[ti] = 0;
                        thread->wmTierFrames[ti] = 0;
                    }
                }
                // Compact trap list
                uint32_t last = thread->wmTrapCount - 1;
                if (i - 1 != last) {
                    thread->wmTraps[i - 1] = thread->wmTraps[last];
                }
                thread->wmTraps[last].retSlot = NULL;
                thread->wmTraps[last].origRetAddr = 0;
                thread->wmTraps[last].frameSp = 0;
                thread->wmTrapCount = last;
                break;
            }
        }
    }
    atomic_fetch_add_explicit(&g_wmFiredCount, 1, memory_order_relaxed);
    if (orig != 0) {
        *retSlot = orig;
    }
}

__asm__(
    ".text\n"
    ".globl helix_return_barrier\n"
    ".hidden helix_return_barrier\n"
    ".type helix_return_barrier, @function\n"
    "helix_return_barrier:\n"
    "    subq $8, %rsp\n"
    "    pushfq\n"
    "    pushq %rax\n"
    "    pushq %rdx\n"
    "    pushq %rcx\n"
    "    pushq %rsi\n"
    "    pushq %rdi\n"
    "    pushq %r8\n"
    "    pushq %r9\n"
    "    pushq %r10\n"
    "    pushq %r11\n"
    "    subq $32, %rsp\n"
    "    movdqu %xmm0, (%rsp)\n"
    "    movdqu %xmm1, 16(%rsp)\n"
    "    leaq 112(%rsp), %rdi\n"
    "    subq $8, %rsp\n"
    "    call helix_return_barrier_handler\n"
    "    addq $8, %rsp\n"
    "    movdqu 16(%rsp), %xmm1\n"
    "    movdqu (%rsp), %xmm0\n"
    "    addq $32, %rsp\n"
    "    popq %r11\n"
    "    popq %r10\n"
    "    popq %r9\n"
    "    popq %r8\n"
    "    popq %rdi\n"
    "    popq %rsi\n"
    "    popq %rcx\n"
    "    popq %rdx\n"
    "    popq %rax\n"
    "    popfq\n"
    "    ret\n"
    ".size helix_return_barrier, .-helix_return_barrier\n"
);
#endif

static void preciseSlotAdapter(void **slot, bool isDerived, void *rawCtx);
static void helixStatepointNoteSlot(HelixHeap *heap, void **slot,
                                    bool isDerived, void *userCtx);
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
    if (g_rootsBD.enabled != 1) return;
    uint64_t tot = g_rootsBD.smSearchNs + g_rootsBD.smWalkNs +
                   g_rootsBD.fallbackNs + g_rootsBD.regsTlsNs +
                   g_rootsBD.customNs + g_rootsBD.dynamicNs;
    double td = tot > 0 ? (double)tot : 1.0;
    double n = g_rootsBD.calls > 0 ? (double)g_rootsBD.calls : 1.0;
    fprintf(stderr,
            "\n[HelixRootsBD] calls=%llu total=%.2fms (%.1fus/call)\n"
            "  threads/call: total=%.1f inHost=%.1f managed=%.1f unmanaged=%.1f gcEntry=%.1f stackKB=%.1f\n"
            "  smSearch=%.2fms(%.1f%%) smWalk=%.2fms(%.1f%%) fallback=%.2fms(%.1f%%) "
            "regsTls=%.2fms(%.1f%%) custom=%.2fms(%.1f%%) dynamic=%.2fms(%.1f%%)\n"
            "  words/call: fallback=%.0f custom=%.0f dynamic=%.0f heapHits=%.0f pFrames=%.1f pSlots=%.1f\n",
            (unsigned long long)g_rootsBD.calls, (double)tot / 1e6, (double)tot / (1e3 * n),
            g_rootsBD.threadsTotal / n, g_rootsBD.threadsInHost / n,
            g_rootsBD.threadsManaged / n, g_rootsBD.threadsUnmanaged / n,
            g_rootsBD.threadsGcEntry / n, g_rootsBD.stackBytes / (1024.0 * n),
            (double)g_rootsBD.smSearchNs / 1e6, 100.0 * g_rootsBD.smSearchNs / td,
            (double)g_rootsBD.smWalkNs / 1e6, 100.0 * g_rootsBD.smWalkNs / td,
            (double)g_rootsBD.fallbackNs / 1e6, 100.0 * g_rootsBD.fallbackNs / td,
            (double)g_rootsBD.regsTlsNs / 1e6, 100.0 * g_rootsBD.regsTlsNs / td,
            (double)g_rootsBD.customNs / 1e6, 100.0 * g_rootsBD.customNs / td,
            (double)g_rootsBD.dynamicNs / 1e6, 100.0 * g_rootsBD.dynamicNs / td,
            g_rootsBD.fallbackWords / n, g_rootsBD.customWords / n,
            g_rootsBD.dynamicWords / n, g_rootsBD.heapHits / n,
            g_rootsBD.preciseFrames / n, g_rootsBD.preciseSlots / n);
    fflush(stderr);
}

static inline bool helixRootsBDEnabled(void) {
    int8_t e = g_rootsBD.enabled;
    if (UNLIKELY(e < 0)) {
        const char *env = getenv("GC_HELIX_YOUNG_BREAKDOWN");
        e = (env != NULL && env[0] == '1') ? 1 : 0;
        g_rootsBD.enabled = e;
        if (e == 1) atexit(helixRootsBDDump);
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

static void fbRecordAddr(uintptr_t *addrs, uint64_t *cnts, uintptr_t a) {
    if (a == 0) return;
    for (int i = 0; i < 8; i++) {
        if (addrs[i] == a) { cnts[i]++; return; }
        if (addrs[i] == 0) { addrs[i] = a; cnts[i] = 1; return; }
    }
}

static void helixFbProfDump(void) {
    if (g_fbProf.enabled != 1) return;
    double n = g_fbProf.calls ? (double)g_fbProf.calls : 1.0;
    fprintf(stderr,
            "\n[HelixFbProf] calls=%llu spanFound=%.1f/call spanMissed=%.1f/call\n"
            "  below (top/C):  %.1f words/call  %.2fms (%.1fus/call)\n"
            "  above (bottom): %.1f words/call  %.2fms (%.1fus/call)\n"
            "  noSpan (full):  %.1f words/call  %.2fms (%.1fus/call)\n"
            "  fbHits/call:   heap=%.1f young=%.1f pinnedSkip=%.1f old=%.1f\n"
            "  custHits/call: heap=%.1f young=%.1f old=%.1f\n",
            (unsigned long long)g_fbProf.calls,
            g_fbProf.spanFound / n, g_fbProf.spanMissed / n,
            g_fbProf.belowWords / n, (double)g_fbProf.belowNs / 1e6, (double)g_fbProf.belowNs / (1e3 * n),
            g_fbProf.aboveWords / n, (double)g_fbProf.aboveNs / 1e6, (double)g_fbProf.aboveNs / (1e3 * n),
            g_fbProf.noSpanWords / n, (double)g_fbProf.noSpanNs / 1e6, (double)g_fbProf.noSpanNs / (1e3 * n),
            g_fbProf.fbHeapHits / n, g_fbProf.fbYoungHits / n, g_fbProf.fbPinnedSkip / n, g_fbProf.fbOldHits / n,
            g_fbProf.custHeapHits / n, g_fbProf.custYoungHits / n, g_fbProf.custOldHits / n);
    fprintf(stderr, "  topStartRet:");
    for (int i = 0; i < 8 && g_fbProf.topStartRet[i]; i++)
        fprintf(stderr, " 0x%lx(%llu)", (unsigned long)g_fbProf.topStartRet[i], (unsigned long long)g_fbProf.topStartCnt[i]);
    fprintf(stderr, "\n  topEndRet:  ");
    for (int i = 0; i < 8 && g_fbProf.topEndRet[i]; i++)
        fprintf(stderr, " 0x%lx(%llu)", (unsigned long)g_fbProf.topEndRet[i], (unsigned long long)g_fbProf.topEndCnt[i]);
    fprintf(stderr, "\n");
    fflush(stderr);
}

static inline bool helixFbProfEnabled(void) {
    int8_t e = g_fbProf.enabled;
    if (UNLIKELY(e < 0)) {
        const char *env = getenv("GC_HELIX_FALLBACK_PROFILE");
        e = (env != NULL && env[0] == '1') ? 1 : 0;
        g_fbProf.enabled = e;
        if (e == 1) atexit(helixFbProfDump);
    }
    return e == 1;
}

#define HELIX_YOUNG_BITSET_MAX_REGIONS 4096u
#define HELIX_YOUNG_BITSET_WORDS (HELIX_YOUNG_BITSET_MAX_REGIONS / 64u)

typedef struct RootScanCtx {
    HelixHeap *heap;
    uint32_t committed;
    bool pinRegions;
    HelixRootFilter filter;
    int32_t filterGroupId;
    HelixRootObjectCallback onRoot;
    void *userCtx;
    HelixLocalStack *rawYoungStack;
    bool bdYoung;
    bool useYoungBits;
    uint64_t *youngBits;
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
            if (g_fbMode == 1) g_fbProf.fbOldHits++;
            else if (g_fbMode == 2) g_fbProf.custOldHits++;
            return;
        }
        if (HelixRegion_IsPinned(r)) {
            if (g_fbMode == 1) g_fbProf.fbPinnedSkip++;
            // Init-Young STW bulk-dirties every populated card of every pinned
            // Young/Survivor region for parallel workerYoungEvac scanning.
            return;
        }
        if (g_fbMode == 1) g_fbProf.fbYoungHits++;
        else if (g_fbMode == 2) g_fbProf.custYoungHits++;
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

    // Fast path for HELIX_ROOT_FILTER_YOUNG_ONLY with word stride: hoist heap
    // bounds/shift/regions into registers and filter out OLD + already-pinned
    // Young regions inline without calling scanConservativeWord.
    if (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY &&
        stride == sizeof(word_t)) {
        HelixHeap *const heap = ctx->heap;
        const uintptr_t heapBase = heap->heapBase;
        const uint8_t regionShift = heap->regionShift;
        const uintptr_t heapSpan = (uintptr_t)ctx->committed << regionShift;
        HelixRegion *const regions = heap->regions;
        uint64_t *const youngBits = ctx->useYoungBits ? ctx->youngBits : NULL;
        const bool trackBd = ctx->bdYoung;
        const int fbMode = g_fbMode;
        for (uint8_t *cur = alignedFrom; cur < limit; cur += sizeof(word_t)) {
            uintptr_t val;
            __builtin_memcpy(&val, cur, sizeof(val));
            uintptr_t off = val - heapBase;
            if (off < heapSpan) {
                if (trackBd) g_rootsBD.heapHits++;
                if (fbMode == 1) g_fbProf.fbHeapHits++;
                else if (fbMode == 2) g_fbProf.custHeapHits++;
                uint32_t rIdx = (uint32_t)(off >> regionShift);
                if (youngBits != NULL &&
                    ((youngBits[rIdx >> 6] >> (rIdx & 63u)) & 1ULL) == 0ULL) {
                    continue;
                }
                HelixRegion *r = &regions[rIdx];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_relaxed);
                if (st != HELIX_REGION_YOUNG &&
                    st != HELIX_REGION_YOUNG_SURVIVOR) {
                    if (fbMode == 1) g_fbProf.fbOldHits++;
                    else if (fbMode == 2) g_fbProf.custOldHits++;
                    continue;
                }
                if (HelixRegion_IsPinned(r)) {
                    if (youngBits != NULL) {
                        youngBits[rIdx >> 6] &= ~(1ULL << (rIdx & 63u));
                    }
                    if (fbMode == 1) g_fbProf.fbPinnedSkip++;
                    continue;
                }
                if (fbMode == 1) g_fbProf.fbYoungHits++;
                else if (fbMode == 2) g_fbProf.custYoungHits++;
                // In Init-Young STW (YOUNG_ONLY + pinRegions), every pinned
                // Young/Survivor region has all populated cards bulk-dirtied
                // for parallel workerYoungEvac scanning outside STW. Pinning
                // directly on `val < r->top` avoids 64 KiB TLAB linear walks
                // inside HelixHeap_FindObjectContaining.
                if (ctx->pinRegions) {
                    uintptr_t rTop =
                        atomic_load_explicit(&r->top, memory_order_relaxed);
                    if (val < rTop) {
                        HelixRegion_SetCyclePinned(r, true);
                        if (youngBits != NULL) {
                            youngBits[rIdx >> 6] &= ~(1ULL << (rIdx & 63u));
                        }
                    }
                    continue;
                }
                Object *obj = HelixHeap_FindObjectContaining(heap, val);
                if (obj != NULL && ctx->onRoot != NULL) {
                    ctx->onRoot(heap, obj, ctx->userCtx);
                }
            }
        }
        return;
    }

    for (uint8_t *cur = alignedFrom; cur < limit; cur += stride) {
        uintptr_t val;
        __builtin_memcpy(&val, cur, sizeof(val));
        if (HelixHeap_ContainsAddr(ctx->heap, val)) {
            if (ctx->bdYoung) g_rootsBD.heapHits++;
            if (g_fbMode == 1) g_fbProf.fbHeapHits++;
            else if (g_fbMode == 2) g_fbProf.custHeapHits++;
            scanConservativeWord(ctx, val);
        }
    }
}

static void dynamicRootScanAdapter(void *rawCtx, void *low, void *high) {
    RootScanCtx *ctx = (RootScanCtx *)rawCtx;
    if (high <= low)
        return;
    size_t words = ((uintptr_t)high - (uintptr_t)low) / sizeof(word_t);
    if (ctx->bdYoung) g_rootsBD.dynamicWords += words;
    scanConservativeRange(ctx, (word_t **)low, words, sizeof(word_t));
}

NO_SANITIZE static void scanThreadStack(RootScanCtx *ctx,
                                        MutatorThread *thread) {
    if (ctx->bdYoung) g_rootsBD.threadsTotal++;
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        if (ctx->bdYoung) g_rootsBD.threadsInHost++;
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
        if (ctx->bdYoung) g_rootsBD.threadsGcEntry++;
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
#if defined(__x86_64__)
    const bool wmActive = helixWmEnabled();
    uintptr_t wmMinSurvivedSp = 0;
    uintptr_t wmSkipFloor = 0;
    uintptr_t wmSkipSpanEnd = 0;
    uint32_t wmSkipFrames = 0;
    bool wmUsedDeeperTier = false;
    uint64_t wmCurGen = 0;
    if (wmActive) {
        uintptr_t prevShallowSp = thread->wmShallowTrapSp;
        wmMinSurvivedSp = helixWmDisarmThread(thread, false);
        wmCurGen = atomic_load_explicit(&g_wmFullCycleGen, memory_order_acquire);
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
                        wmUsedDeeperTier =
                            (prevShallowSp != 0 && wmMinSurvivedSp > prevShallowSp);
                    }
                }
            }
        }
        helixWmClearCleanSuffix(thread);
    }
#endif
    size_t spPreciseFrames = 0;
    size_t spPreciseSlots = 0;
    size_t spFallbackWords = 0;
    bool spReady = HelixRoots_InitStackMap();
#if defined(__x86_64__)
    HelixWmPlannedTrap wmPlannedTraps[HELIX_WM_MAX_TIERS];
    uint32_t wmPlannedCount = 0;
    if (wmActive && gcEntryTop == 0 && spReady && thread->wmTrapCount == 0 &&
        rangeEnd > rangeStart) {
        wmPlannedCount = helixWmFindExactFpTraps(
            thread, (uintptr_t)rangeStart, (uintptr_t)rangeEnd,
            g_rootsPieSlide + g_rootsStackMap.minReturnAddr,
            g_rootsPieSlide + g_rootsStackMap.maxReturnAddr, wmPlannedTraps,
            HELIX_WM_MAX_TIERS);
    }
#endif
#endif
    for (int i = 0; i < nRanges; i++) {
        word_t **from = (word_t **)ranges[i].from;
        word_t **to = (word_t **)ranges[i].to;
        if (to > from) {
            if (ctx->bdYoung) g_rootsBD.stackBytes += (uint64_t)((uintptr_t)to - (uintptr_t)from);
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
                for (word_t **cur = from; cur < to; cur++) {
                    uintptr_t retCand = (uintptr_t)*cur;
                    if (retCand < smMin || retCand > smMax) {
                        continue;
                    }
                    uintptr_t nextSp = (uintptr_t)cur + sizeof(void *);
                    if (nextSp <= (uintptr_t)to) {
                        const HelixStackMapEntry *hit =
                            helixSmFindCached(retCand - g_rootsPieSlide);
                        if (hit != NULL) {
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
                            uint64_t *const spYoungBits = ctx->youngBits;
                            const HelixStackMapLocation *const spLocs =
                                g_rootsStackMap.locations;
                            uint64_t tW0 = ctx->bdYoung ? Time_current_nanos() : 0ULL;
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
                                    atomic_fetch_add_explicit(
                                        &g_wmSkippedFramesCount, wmSkipFrames,
                                        memory_order_relaxed);
                                    if (wmUsedDeeperTier) {
                                        atomic_fetch_add_explicit(
                                            &g_wmTierHitsCount, 1,
                                            memory_order_relaxed);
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
                                uint32_t nLocs = rec->numLocations;
                                if (nLocs > 0) {
                                    if (spYoungFast) {
                                        const HelixStackMapLocation *baseLoc =
                                            &spLocs[rec->locOffset];
                                        for (uint32_t li = 0; li < nLocs; li++) {
                                            if (baseLoc[li].dwarfRegNum !=
                                                HELIX_SM_SP_REG) {
#if defined(__x86_64__)
                                                frameAllSpReg = false;
#endif
                                                continue;
                                            }
                                            void **slot =
                                                (void **)((intptr_t)curSp +
                                                          baseLoc[li].offset);
                                            spPreciseSlots++;
                                            uintptr_t w = (uintptr_t)(*slot);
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
                                                        ctx);
                                                }
                                            }
                                        }
                                    } else {
                                        spPreciseSlots +=
                                            HelixStackMap_VisitEntryRoots(
                                                &g_rootsStackMap, rec, 0, curSp,
                                                preciseSlotAdapter, &adapter);
                                    }
                                }
#if defined(__x86_64__)
                                if (spYoungFast) {
                                    for (uint32_t ti = 0; ti < wmPlannedCount;
                                         ti++) {
                                        if (curSp >= wmPlannedTraps[ti].frameSp) {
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
                                uintptr_t retSlot = preciseSpanEnd;
                                if (retSlot + sizeof(void *) > stackEnd) {
                                    break;
                                }
                                curRet = *(uintptr_t *)retSlot;
                                curSp = retSlot + sizeof(void *);
                                if (curRet < smMin || curRet > smMax) {
                                    break;
                                }
                                rec = helixSmFindCached(
                                    curRet - g_rootsPieSlide);
#if defined(__x86_64__)
                                // Only arm a return barrier when the frame walk is
                                // rooted at an exact gcEntryStackTop boundary; on
                                // Unmanaged threads with gcEntryTop == 0, the linear
                                // scan from helixApproximateStackTop() can match a
                                // stale return address inside dead/C stack space.
                                if (wmActive && gcEntryTop != 0 && rec != NULL &&
                                    thread->wmTrapCount == 0 &&
                                    spPreciseFrames >= 2) {
                                    helixWmArmTrap(thread,
                                                   (uintptr_t *)retSlot, curRet,
                                                   curSp);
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
                            if (tW0) tWalkNs += (Time_current_nanos() - tW0);
                            break;
                        }
                    }
                }
            }
            if (tSm0) {
                uint64_t tSm1 = Time_current_nanos();
                g_rootsBD.smWalkNs += tWalkNs;
                g_rootsBD.smSearchNs += (tSm1 - tSm0) > tWalkNs ? ((tSm1 - tSm0) - tWalkNs) : 0ULL;
            }
            uint64_t tFb0 = ctx->bdYoung ? Time_current_nanos() : 0ULL;
            size_t fbBefore = spFallbackWords;
            bool fbOn = (ctx->filter == HELIX_ROOT_FILTER_YOUNG_ONLY) && helixFbProfEnabled();
            if (fbOn) g_fbMode = 1;
            if (!shadowMode && preciseSpanEnd > preciseSpanStart &&
                preciseSpanStart >= (uintptr_t)from &&
                preciseSpanEnd <= (uintptr_t)to) {
                if (fbOn) {
                    g_fbProf.spanFound++;
                    fbRecordAddr(g_fbProf.topStartRet, g_fbProf.topStartCnt, firstRet);
                    fbRecordAddr(g_fbProf.topEndRet, g_fbProf.topEndCnt, lastRet);
                }
                size_t belowWords =
                    ((size_t)(preciseSpanStart - (uintptr_t)from)) /
                    sizeof(word_t);
                if (belowWords > 0) {
                    uint64_t tb0 = fbOn ? Time_current_nanos() : 0ULL;
                    spFallbackWords += belowWords;
                    scanConservativeRange(ctx, from, belowWords,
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
                    scanConservativeRange(ctx, (word_t **)preciseSpanEnd,
                                          aboveWords, sizeof(word_t));
                    if (ta0) {
                        g_fbProf.aboveWords += aboveWords;
                        g_fbProf.aboveNs += (Time_current_nanos() - ta0);
                    }
                }
            } else {
                if (fbOn) g_fbProf.spanMissed++;
                size_t words = (size_t)(to - from);
                uint64_t tn0 = fbOn ? Time_current_nanos() : 0ULL;
                spFallbackWords += words;
                scanConservativeRange(ctx, from, words, sizeof(word_t));
                if (tn0) {
                    g_fbProf.noSpanWords += words;
                    g_fbProf.noSpanNs += (Time_current_nanos() - tn0);
                }
            }
            if (fbOn) g_fbMode = 0;
            if (tFb0) {
                g_rootsBD.fallbackNs += (Time_current_nanos() - tFb0);
                g_rootsBD.fallbackWords += (spFallbackWords - fbBefore);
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
            helixWmArmTrap(thread, wmPlannedTraps[ti].retSlot,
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
#if defined(SCALANATIVE_HELIX_DIRECT_SP)
    if (thread->currentException != NULL) {
        uintptr_t excVal = (uintptr_t)thread->currentException;
        if (HelixHeap_ContainsAddr(ctx->heap, excVal)) {
            scanConservativeWord(ctx, excVal);
        }
    }
#endif
    if (tReg0) g_rootsBD.regsTlsNs += (Time_current_nanos() - tReg0);
}

static void scanCustomRoots(RootScanCtx *ctx) {
    HelixCustomRoots *roots = &ctx->heap->customRoots;
    mutex_lock(&roots->lock);
    for (HelixRootNode *it = roots->head; it != NULL; it = it->next) {
        if (it->high > it->low) {
            size_t words =
                ((uintptr_t)it->high - (uintptr_t)it->low) / sizeof(word_t);
            if (ctx->bdYoung) g_rootsBD.customWords += words;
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
#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
    if (filter != HELIX_ROOT_FILTER_YOUNG_ONLY &&
        atomic_load_explicit(&g_wmEnabled, memory_order_acquire)) {
        atomic_fetch_add_explicit(&g_wmFullCycleGen, 1, memory_order_release);
    }
#endif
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
    bool bdYoung = (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) && helixRootsBDEnabled();
    RootScanCtx ctx = {heap,          committed,
                       pinRegions,    filter,
                       filterGroupId, onRoot,
                       userCtx,       rawYoungPtr,
                       bdYoung,       useYoungBits,
                       useYoungBits ? youngBits : NULL,
                       preciseOut,    0,
                       0};
    if (bdYoung) g_rootsBD.calls++;
    HelixMutatorThreads_ForEach(thread) { scanThreadStack(&ctx, thread); }
    uint64_t tC0 = bdYoung ? Time_current_nanos() : 0ULL;
    bool fbCust = (filter == HELIX_ROOT_FILTER_YOUNG_ONLY) && helixFbProfEnabled();
    if (fbCust) { g_fbProf.calls++; g_fbMode = 2; }
    scanCustomRoots(&ctx);
    if (fbCust) g_fbMode = 0;
    uint64_t tC1 = bdYoung ? Time_current_nanos() : 0ULL;
    GCHooks_scanDynamicRoots(dynamicRootScanAdapter, &ctx);
    if (bdYoung) {
        uint64_t tC2 = Time_current_nanos();
        g_rootsBD.customNs += (tC1 - tC0);
        g_rootsBD.dynamicNs += (tC2 - tC1);
    }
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
                       userCtx,       rawYoungPtr,
                       false,         false,
                       NULL};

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
    if (ctx->useYoungBits && objRIdx < ctx->committed) {
        ctx->youngBits[objRIdx >> 6] &= ~(1ULL << (objRIdx & 63u));
    }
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
        for (size_t ci = 0; ci < HELIX_SM_CACHE_SIZE; ci++) {
            g_smCache[ci].staticRet = UINTPTR_MAX;
            g_smCache[ci].entry = NULL;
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
#if defined(__x86_64__)
        uintptr_t retSlot = curSp + (uintptr_t)rec->stackSize;
        curRet = *(uintptr_t *)retSlot;
        curSp = retSlot + sizeof(void *);
        curFp = 0;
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
#endif // SCALANATIVE_HELIX_STATEPOINT

#endif // SCALANATIVE_GC_HELIX

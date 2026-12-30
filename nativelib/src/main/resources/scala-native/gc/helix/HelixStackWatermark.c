#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixStackWatermark.h"
#if defined(SCALANATIVE_HELIX_STATEPOINT)
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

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

bool HelixWm_IsEnabled(void) {
    if (!atomic_load_explicit(&g_wmInitDone, memory_order_acquire)) {
        const char *env = getenv("GC_HELIX_STACK_WATERMARK");
        bool en = (env != NULL && (env[0] == '1' || strcmp(env, "true") == 0));
#if defined(_WIN32)
        // The system unwinds by the return addresses, which the traps replace
        en = false;
#endif
        atomic_store_explicit(&g_wmEnabled, en, memory_order_relaxed);
        if (en) {
            atexit(helixWmReportStats);
        }
        atomic_store_explicit(&g_wmInitDone, true, memory_order_release);
    }
    return atomic_load_explicit(&g_wmEnabled, memory_order_relaxed);
}

void HelixWm_ClearCleanSuffix(HelixMutatorThread *thread) {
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
uintptr_t HelixWm_DisarmThread(HelixMutatorThread *thread,
                                     bool fromThrow) {
    if (thread == NULL) {
        return 0;
    }
    if (thread->wmTrapCount == 0) {
        HelixWm_ClearCleanSuffix(thread);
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
        HelixWm_ClearCleanSuffix(thread);
        return 0;
    }
    return minSurvivedSp;
}

void HelixWm_ArmTrap(HelixMutatorThread *thread, uintptr_t *retSlot,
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




uint32_t HelixWm_FindExactFpTraps(HelixMutatorThread *thread,
                                  uintptr_t stackStart, uintptr_t stackEnd,
                                  uintptr_t smMin, uintptr_t smMax,
                                  HelixWmRetAddrPredicate isKnownRetAddr,
                                  void *predCtx, HelixWmPlannedTrap *outTraps,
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
            isKnownRetAddr != NULL && isKnownRetAddr(retAddr, predCtx)) {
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
    HelixMutatorThread *thread = HelixMutatorThread_Current();
    if (thread != NULL) {
        atomic_store_explicit(&thread->wmExactFp, 0, memory_order_release);
    }
    if (!atomic_load_explicit(&g_wmEnabled, memory_order_acquire)) {
        return;
    }
    HelixWm_DisarmThread(thread, true);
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

#if !defined(_WIN32)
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
#else
void helix_return_barrier(void) { abort(); }
#endif

bool HelixWm_IsEnabledFast(void) {
    return atomic_load_explicit(&g_wmEnabled, memory_order_acquire);
}

uint64_t HelixWm_GetFullCycleGen(void) {
    return atomic_load_explicit(&g_wmFullCycleGen, memory_order_acquire);
}

void HelixWm_BumpFullCycleGen(void) {
    atomic_fetch_add_explicit(&g_wmFullCycleGen, 1, memory_order_release);
}

void HelixWm_RecordSkippedFrames(uint64_t frames) {
    atomic_fetch_add_explicit(&g_wmSkippedFramesCount, frames,
                              memory_order_relaxed);
}

void HelixWm_RecordTierHit(void) {
    atomic_fetch_add_explicit(&g_wmTierHitsCount, 1, memory_order_relaxed);
}
#endif

void HelixPreciseRootList_Init(HelixPreciseRootList *list) {
    list->items = list->inlineBuf;
    list->count = 0;
    list->capacity = HELIX_PRECISE_ROOT_INLINE_CAP;
    list->parkedCount = 0;
    list->parkedStacks = 0;
    list->parkedLimit = 0;
}

void HelixPreciseRootList_Destroy(HelixPreciseRootList *list) {
    if (list->items != list->inlineBuf) {
        free(list->items);
    }
    list->items = list->inlineBuf;
    list->count = 0;
    list->capacity = HELIX_PRECISE_ROOT_INLINE_CAP;
    list->parkedCount = 0;
    list->parkedStacks = 0;
    list->parkedLimit = 0;
}

static bool helixPreciseRootListReserve(HelixPreciseRootList *list,
                                        size_t extra) {
    const size_t needed = list->count + extra;
    if (needed <= list->capacity) {
        return true;
    }
    size_t newCap = list->capacity * 2;
    while (newCap < needed) {
        newCap *= 2;
    }
    const bool isInline = list->items == list->inlineBuf;
    HelixPreciseRootSlot *grown = (HelixPreciseRootSlot *)realloc(
        isInline ? NULL : list->items, newCap * sizeof(HelixPreciseRootSlot));
    if (grown == NULL) {
        return false;
    }
    if (isInline) {
        memcpy(grown, list->inlineBuf,
               list->count * sizeof(HelixPreciseRootSlot));
    }
    list->items = grown;
    list->capacity = newCap;
    return true;
}

bool HelixPreciseRootList_Push(HelixPreciseRootList *list, void **slot,
                                uintptr_t origWord, Object *obj,
                                bool isDerived, void **baseSlot,
                                uintptr_t origBase) {
    if (!helixPreciseRootListReserve(list, 1U)) {
        return false;
    }
    list->items[list->count++] = (HelixPreciseRootSlot){.slot = slot,
                                                        .origWord = origWord,
                                                        .obj = obj,
                                                        .isDerived = isDerived,
                                                        .baseSlot = baseSlot,
                                                        .origBase = origBase};
    return true;
}

bool HelixPreciseRootList_Append(HelixPreciseRootList *list,
                                 const HelixPreciseRootList *from) {
    if (!helixPreciseRootListReserve(list, from->count)) {
        return false;
    }
    memcpy(list->items + list->count, from->items,
           from->count * sizeof(HelixPreciseRootSlot));
    list->count += from->count;
    list->parkedCount += from->parkedCount;
    return true;
}
#endif // SCALANATIVE_HELIX_STATEPOINT

void scalanative_helix_on_stack_switch(void) {
#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixRoots_DisarmWatermarkForCurrentThread();
#endif
}

#endif // SCALANATIVE_GC_HELIX && 64-bit

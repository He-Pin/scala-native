#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) &&                                           \
    (UINTPTR_MAX == UINT64_MAX || defined(SCALANATIVE_HELIX_STATEPOINT))

#include "HelixStackWatermark.h"
#if defined(SCALANATIVE_HELIX_STATEPOINT)
#include <errno.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(HELIX_WM_SUPPORTED)
#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixCollectorInternal.h"
#include "HelixFrameWalk.h"
#include "HelixObject.h"

// A trap is this many frames below the top, or below the last trap.
#define HELIX_WM_TRAP_FRAMES 32U
// It is right below the top frame if the thread waits: that frame has to run
// before the thread can return to others.
#define HELIX_WM_TRAP_FRAMES_WAITING 1U
// How many more frames to try, if the return addresses can't be replaced.
#define HELIX_WM_EXTRA_FRAMES 32U
// Frames to read or to heal at a time, with the lock of their thread.
#define HELIX_WM_BATCH_FRAMES 256U
// A frame with more derived pointers than this keeps the other objects where
// they are.
#define HELIX_WM_MAX_DERIVED 64U

static atomic_bool g_wmInitDone = false;
static atomic_int g_wmMode = 0; // 0 off, 1 deep stacks, 2 every stack
static atomic_uint g_wmPendingCount = 0;
static atomic_uint_least64_t g_wmArmingPauses = 0;
static atomic_uint_least64_t g_wmArmingNanos = 0;
static atomic_uint_least64_t g_wmArmedCount = 0;
static atomic_uint_least64_t g_wmFiredCount = 0;
static atomic_uint_least64_t g_wmDisarmedCount = 0;
static atomic_uint_least64_t g_wmThrowDisarmedCount = 0;
static atomic_uint_least64_t g_wmMismatchCount = 0;
static atomic_uint_least64_t g_wmDeferredCount = 0;
static atomic_uint_least64_t g_wmSurveyedFrames = 0;
static atomic_uint_least64_t g_wmHealedFrames = 0;
static atomic_uint_least64_t g_wmSpecialsCount = 0;
// What to do with the pending frames. Nothing until the pause that leaves them
// has chosen what moves.
static atomic_int g_wmWork = HELIX_WM_NOTHING;

typedef struct HelixWmFork {
    HelixWmGuard guard;
    bool locked;
} HelixWmFork;
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, HelixWmFork, wmFork, {0});
#define wmFork SN_THREAD_LOCAL(wmFork)

extern void helix_return_barrier(void);

static void helixWmCount(atomic_uint_least64_t *counter, uint64_t n) {
    atomic_fetch_add_explicit(counter, n, memory_order_relaxed);
}

static unsigned long long helixWmStat(atomic_uint_least64_t *counter) {
    return (unsigned long long)atomic_load_explicit(counter,
                                                    memory_order_relaxed);
}

static void helixWmReportStats(void) {
    fprintf(
        stderr,
        "[helix-wm] armed=%llu fired=%llu disarmed=%llu (throw=%llu) "
        "mismatch=%llu deferred=%llu surveyed_frames=%llu healed_frames=%llu "
        "specials=%llu arming_pauses=%llu arming_us=%llu\n",
        helixWmStat(&g_wmArmedCount), helixWmStat(&g_wmFiredCount),
        helixWmStat(&g_wmDisarmedCount), helixWmStat(&g_wmThrowDisarmedCount),
        helixWmStat(&g_wmMismatchCount), helixWmStat(&g_wmDeferredCount),
        helixWmStat(&g_wmSurveyedFrames), helixWmStat(&g_wmHealedFrames),
        helixWmStat(&g_wmSpecialsCount), helixWmStat(&g_wmArmingPauses),
        helixWmStat(&g_wmArmingNanos) / 1000U);
}

void HelixWm_CountArming(bool pausesAgain, uint64_t nanos) {
    helixWmCount(&g_wmArmingPauses, pausesAgain ? 1U : 0U);
    helixWmCount(&g_wmArmingNanos, nanos);
}

// Whether the hardware compares return addresses with copies of its own, so
// that none can be replaced. These instructions do nothing where that doesn't
// exist.
static bool helixWmHasShadowStack(void) {
#if defined(__x86_64__)
    uint64_t pointer = 0;
    // rdsspq %rax, in bytes for assemblers that don't know it
    __asm__ volatile(".byte 0xf3, 0x48, 0x0f, 0x1e, 0xc8" : "+a"(pointer));
    return pointer != 0;
#elif defined(__aarch64__)
    register uint64_t features __asm__("x16") = 1U; // guarded control stack
    __asm__ volatile("hint #40" : "+r"(features));  // chkfeat x16
    return features == 0;
#else
    return false;
#endif
}

static int helixWmMode(void) {
    if (!atomic_load_explicit(&g_wmInitDone, memory_order_acquire)) {
        const char *env = getenv("GC_HELIX_STACK_WATERMARK");
        int mode = 1;
        if (env != NULL) {
            mode =
                env[0] == '2' ? 2 : (env[0] == '1' || strcmp(env, "true") == 0);
        }
        // Who asks for it in so many words wants to know what it did.
        const bool reports = env != NULL && mode != 0;
        if (mode != 0 && helixWmHasShadowStack()) {
            if (reports) {
                fprintf(stderr, "[helix-wm] off: this process runs with "
                                "hardware checks of return addresses\n");
            }
            mode = 0;
        }
        int expected = 0;
        if (mode != 0 &&
            atomic_compare_exchange_strong(&g_wmMode, &expected, mode) &&
            reports) {
            atexit(helixWmReportStats);
        }
        atomic_store_explicit(&g_wmInitDone, true, memory_order_release);
    }
    return atomic_load_explicit(&g_wmMode, memory_order_relaxed);
}

#if defined(GC_ASSERTIONS)
static atomic_int g_wmHeldWork = HELIX_WM_NOTHING;

int HelixWm_SetModeForTest(int mode) {
    (void)helixWmMode();
    return atomic_exchange(&g_wmMode, mode);
}

void HelixWm_HoldHealingForTest(HelixWmWork work) {
    atomic_store(&g_wmHeldWork, work);
}
HelixWmWork HelixWm_WorkForTest(void) {
    return (HelixWmWork)atomic_load(&g_wmWork);
}

uint64_t HelixWm_DeferredForTest(void) {
    return atomic_load(&g_wmDeferredCount);
}
#endif

bool HelixWm_IsEnabled(void) { return helixWmMode() != 0; }

uintptr_t HelixWm_MinStackBytes(bool waits) {
    return helixWmMode() == 2 ? 1U : waits ? 1024U : (uintptr_t)16U << 10;
}

uintptr_t HelixWm_MinTotalBytes(void) {
    return helixWmMode() == 2 ? 1U : (uintptr_t)64U << 10;
}

static uint32_t helixWmTrapFrames(void) {
    return helixWmMode() == 2 ? 2U : HELIX_WM_TRAP_FRAMES;
}

// The lock. A signal handler can run managed code, which throws exceptions, so
// it must not interrupt a thread that holds the lock of its own state.

static bool helixWmTryLock(HelixMutatorThread *thread) {
    unsigned int expected = 0;
    return atomic_load_explicit(&thread->wmLock, memory_order_relaxed) == 0 &&
           atomic_compare_exchange_strong_explicit(&thread->wmLock, &expected,
                                                   1U, memory_order_acquire,
                                                   memory_order_relaxed);
}

static void helixWmRelease(HelixMutatorThread *thread) {
    atomic_store_explicit(&thread->wmLock, 0U, memory_order_release);
}

// Code in a signal handler may need a lock that the thread holds.
static void helixWmBlockSignals(HelixWmGuard *guard, bool block) {
    guard->blocked = block;
    if (block) {
        // Not those that say that the code is wrong
        sigset_t set;
        sigfillset(&set);
        sigdelset(&set, SIGSEGV);
        sigdelset(&set, SIGBUS);
        sigdelset(&set, SIGFPE);
        sigdelset(&set, SIGILL);
        sigdelset(&set, SIGTRAP);
        sigdelset(&set, SIGABRT);
        pthread_sigmask(SIG_BLOCK, &set, &guard->saved);
    }
}

static void helixWmRestoreSignals(const HelixWmGuard *guard) {
    if (guard->blocked) {
        pthread_sigmask(SIG_SETMASK, &guard->saved, NULL);
    }
}

void HelixWm_Lock(HelixMutatorThread *thread, HelixWmGuard *guard) {
    helixWmBlockSignals(guard, thread == HelixMutatorThread_Current());
    for (uint32_t spins = 0; !helixWmTryLock(thread); spins++) {
        if (spins < 64U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

void HelixWm_Unlock(HelixMutatorThread *thread, const HelixWmGuard *guard) {
    helixWmRelease(thread);
    helixWmRestoreSignals(guard);
}

// The threads with pending frames. No other lock is taken with this one, except
// by trying.
static atomic_uint g_wmListLock = 0;
static HelixMutatorThread *g_wmPendingList = NULL;

static void helixWmLockList(void) {
    while (atomic_exchange_explicit(&g_wmListLock, 1U, memory_order_acquire) !=
           0) {
        Helix_CpuPause();
    }
}

static void helixWmUnlockList(void) {
    atomic_store_explicit(&g_wmListLock, 0U, memory_order_release);
}

// The rest up to the handler needs the lock.

static void helixWmSetPending(HelixMutatorThread *thread, bool pending) {
    if (atomic_load_explicit(&thread->wmPending, memory_order_relaxed) ==
        pending) {
        return;
    }
    helixWmLockList();
    atomic_store_explicit(&thread->wmPending, pending, memory_order_relaxed);
    if (pending) {
        thread->wmPendingPrev = NULL;
        thread->wmPendingNext = g_wmPendingList;
        if (g_wmPendingList != NULL) {
            g_wmPendingList->wmPendingPrev = thread;
        }
        g_wmPendingList = thread;
        atomic_fetch_add_explicit(&g_wmPendingCount, 1U, memory_order_release);
    } else {
        if (thread->wmPendingPrev != NULL) {
            thread->wmPendingPrev->wmPendingNext = thread->wmPendingNext;
        } else {
            g_wmPendingList = thread->wmPendingNext;
        }
        if (thread->wmPendingNext != NULL) {
            thread->wmPendingNext->wmPendingPrev = thread->wmPendingPrev;
        }
        atomic_fetch_sub_explicit(&g_wmPendingCount, 1U, memory_order_release);
    }
    helixWmUnlockList();
}

static bool helixWmIsPending(HelixMutatorThread *thread) {
    return atomic_load_explicit(&thread->wmPending, memory_order_relaxed);
}

void HelixWm_ForgetOldFrames(HelixMutatorThread *thread) {
    thread->wmOldFrom = UINTPTR_MAX;
    thread->wmOldSince = 0;
}

// Forgets what is known of the frames below the trap.
static void helixWmForgetFrames(HelixMutatorThread *thread) {
    thread->wmSurveying = false;
    thread->wmSurveyed = false;
    thread->wmSpecialCount = 0;
    HelixWm_ForgetOldFrames(thread);
}

static void helixWmSetUnarmed(HelixMutatorThread *thread) {
    atomic_store_explicit(&thread->wmArmed, false, memory_order_relaxed);
    helixWmForgetFrames(thread);
}

NO_SANITIZE
static void helixWmSetTrap(HelixMutatorThread *thread, HelixFramePlace at) {
    // The frames above the trap run, and can store other references.
    if (thread->wmOldFrom < at.sp) {
        thread->wmOldFrom = at.sp;
    }
    if (thread->wmOldSince != 0 && thread->wmOldSince < at.sp) {
        thread->wmOldSince = at.sp;
    }
    uintptr_t *const word = (uintptr_t *)at.retSlot;
    thread->wmTrap = (HelixWatermarkTrap){at, *word};
    atomic_store_explicit(&thread->wmArmed, true, memory_order_relaxed);
    *word = (uintptr_t)&helix_return_barrier;
}

// For a return that has read the trap and not reached the handler yet
static void helixWmRememberTrap(HelixMutatorThread *thread) {
    thread->wmDropped[thread->wmDroppedCount++ % HELIX_WM_DROPPED_TRAPS] =
        thread->wmTrap;
}

// Puts back the return address that the trap replaced.
NO_SANITIZE
static void helixWmRemoveTrap(HelixMutatorThread *thread) {
    const HelixWatermarkTrap *const trap = &thread->wmTrap;
    helixWmRememberTrap(thread);
    uintptr_t *const word = (uintptr_t *)trap->at.retSlot;
    if (*word == (uintptr_t)&helix_return_barrier) {
        *word = trap->origRetAddr;
        helixWmCount(&g_wmDisarmedCount, 1);
    } else {
        // Something else wrote there, which no code of ours does
        helixWmCount(&g_wmMismatchCount, 1);
    }
    atomic_store_explicit(&thread->wmArmed, false, memory_order_relaxed);
}

typedef struct HelixWmWalk {
    HelixFrame frame;
    const HelixStackMapLocation *locs;
} HelixWmWalk;

// Opens the frame at `at`. Returns false where a pause has to scan the stack
// word by word.
NO_SANITIZE
static bool helixWmOpen(HelixMutatorThread *thread, HelixFramePlace at,
                        uintptr_t limit, HelixWmWalk *walk) {
    uintptr_t slide;
    const HelixStackMap *const map = HelixRoots_StackMap(&slide);
    if (map == NULL || !HelixFrame_IsSlotInRange(at.retSlot, 0, limit) ||
        !HelixFrame_OpenWith(&walk->frame, map, slide, at,
                             HelixWm_ReturnWord(thread, at.retSlot), limit)) {
        return false;
    }
    walk->locs = HelixStackMap_Locations(map, walk->frame.record);
    return HelixFrame_HasAllSlots(&walk->frame, walk->locs);
}

// The first frame, at least `frames` below the one at `at`, whose return
// address can be replaced.
NO_SANITIZE
static bool helixWmFindTrapPlace(HelixMutatorThread *thread, HelixFramePlace at,
                                 uintptr_t limit, uint32_t frames,
                                 HelixFramePlace *place) {
    HelixWmWalk walk;
    if (!helixWmOpen(thread, at, limit, &walk)) {
        return false;
    }
    for (uint32_t i = 1; i < frames + HELIX_WM_EXTRA_FRAMES; i++) {
        at = HelixFrame_Caller(&walk.frame, limit);
        if (!helixWmOpen(thread, at, limit, &walk)) {
            return false;
        }
        if (i < frames) {
            continue;
        }
        // Not one with a signature: it would fail the check of the return
        uintptr_t word = HelixWm_ReturnWord(thread, at.retSlot);
#if defined(__arm__)
        word &= ~(uintptr_t)1u; // selects the instruction set
#endif
        if (word == walk.frame.ret) {
            *place = at;
            return true;
        }
    }
    return false;
}

void HelixWm_Validate(HelixMutatorThread *thread, uintptr_t stackTop) {
    if (HelixWm_IsArmed(thread) &&
        (thread->wmTrap.at.retSlot < stackTop ||
         *(const uintptr_t *)thread->wmTrap.at.retSlot !=
             (uintptr_t)&helix_return_barrier)) {
        helixWmCount(&g_wmMismatchCount, 1);
        helixWmRememberTrap(thread);
        helixWmSetPending(thread, false);
        helixWmSetUnarmed(thread);
    }
}

// The specials of frames that are gone
static void helixWmDropSpecials(HelixMutatorThread *thread) {
    uint32_t count = 0;
    for (uint32_t i = 0; i < thread->wmSpecialCount; i++) {
        if (thread->wmSpecials[i] >= thread->wmTrap.at.sp) {
            thread->wmSpecials[count++] = thread->wmSpecials[i];
        }
    }
    thread->wmSpecialCount = count;
}

bool HelixWm_ArmBelow(HelixMutatorThread *thread, HelixFramePlace from,
                      uintptr_t limit, bool waits) {
    HelixFramePlace place;
    if (!helixWmFindTrapPlace(thread, from, limit,
                              waits ? HELIX_WM_TRAP_FRAMES_WAITING
                                    : helixWmTrapFrames(),
                              &place) ||
        (HelixWm_IsArmed(thread) && place.sp >= thread->wmTrap.at.sp)) {
        return false;
    }
    // Only the frames above the last trap are new.
    const bool knowsRest = HelixWm_IsArmed(thread) && thread->wmSurveyed &&
                           thread->wmLimit == limit;
    thread->wmSurveyEnd = knowsRest ? thread->wmTrap.at.sp : UINTPTR_MAX;
    if (knowsRest) {
        helixWmDropSpecials(thread);
    } else {
        helixWmForgetFrames(thread);
    }
    if (HelixWm_IsArmed(thread)) {
        helixWmRemoveTrap(thread);
    }
    helixWmSetTrap(thread, place);
    helixWmCount(&g_wmArmedCount, 1);
    thread->wmLimit = limit;
    thread->wmSurveyAt = place;
    thread->wmSurveying = true;
    thread->wmSurveyed = false;
    return true;
}

void HelixWm_Defer(HelixMutatorThread *thread) {
    assert(thread->wmOldFrom >= thread->wmTrap.at.sp);
    thread->wmHealAt = thread->wmTrap.at;
    thread->wmOldSince = 0;
    atomic_store_explicit(&g_wmWork, HELIX_WM_NOTHING, memory_order_relaxed);
    helixWmSetPending(thread, true);
    helixWmCount(&g_wmDeferredCount, 1);
}

// Survey

static bool helixWmAddSpecial(HelixMutatorThread *thread, void **slot,
                              uintptr_t tag) {
    if (thread->wmSpecialCount == thread->wmSpecialCapacity) {
        const uint32_t capacity = thread->wmSpecialCapacity == 0
                                      ? 32U
                                      : thread->wmSpecialCapacity * 2U;
        uintptr_t *grown = (uintptr_t *)realloc(
            thread->wmSpecials, (size_t)capacity * sizeof(uintptr_t));
        if (grown == NULL) {
            return false;
        }
        thread->wmSpecials = grown;
        thread->wmSpecialCapacity = capacity;
    }
    thread->wmSpecials[thread->wmSpecialCount++] = (uintptr_t)slot | tag;
    helixWmCount(&g_wmSpecialsCount, 1);
    return true;
}

// A box with a raw pointer lives in a region of such boxes.
NO_SANITIZE
static bool helixWmHoldsBox(HelixHeap *heap, void *const *slot) {
    uintptr_t word = __atomic_load_n((const uintptr_t *)slot, __ATOMIC_ACQUIRE);
    for (;;) {
        if (!HelixHeap_ContainsAddr(heap, word)) {
            return false;
        }
        const uint32_t region = HelixHeap_RegionIndex(heap, word);
        const bool isBox = region < HelixHeap_CommittedRegions(heap) &&
                           HelixRegion_HasFlag(&heap->regions[region],
                                               HELIX_REGION_FLAG_RAW_PTR);
        // An old collection that stops the program meanwhile can move the
        // object and use its region for something else.
        atomic_thread_fence(memory_order_acquire);
        const uintptr_t now =
            __atomic_load_n((const uintptr_t *)slot, __ATOMIC_ACQUIRE);
        if (now == word) {
            return isBox;
        }
        word = now;
    }
}

// Whether the heal takes care of location `i`, which is derived, as one of
// `*healed` in this frame.
static inline void **helixWmHealableBase(const HelixWmWalk *walk, uint32_t i,
                                         uint32_t *healed) {
    void **const base = HelixFrame_BaseSlot(&walk->frame, walk->locs, i);
    if (base == NULL || walk->locs[walk->locs[i].baseLocIndex].isDerived != 0 ||
        *healed == HELIX_WM_MAX_DERIVED) {
        return NULL;
    }
    (*healed)++;
    return base;
}

static bool helixWmIsObjectWord(uintptr_t word) {
    return (word & (HELIX_ALLOC_ALIGNMENT - 1)) == 0;
}

NO_SANITIZE
static bool helixWmSurveyFrame(HelixHeap *heap, HelixMutatorThread *thread,
                               const HelixWmWalk *walk) {
    uint32_t healed = 0;
    for (uint32_t i = 0; i < walk->frame.record->numLocations; i++) {
        void **const slot = HelixFrame_Slot(&walk->frame, &walk->locs[i]);
        const uintptr_t word = (uintptr_t)*slot;
        bool ok = true;
        if (UNLIKELY(walk->locs[i].isDerived != 0)) {
            void **const base =
                HelixFrame_BaseSlot(&walk->frame, walk->locs, i);
            if (base == NULL) {
                // The callee can write to it until the last moment
                ok = helixWmAddSpecial(thread, slot, 0);
            } else if (!HelixHeap_ContainsAddr(heap, (uintptr_t)*base)) {
                ok = !HelixHeap_ContainsAddr(heap, word) ||
                     helixWmAddSpecial(thread, slot, 0);
            } else if (helixWmHealableBase(walk, i, &healed) == NULL) {
                ok = helixWmAddSpecial(thread, base, 0);
            }
        } else if (!HelixHeap_ContainsAddr(heap, word)) {
            continue;
        } else if (UNLIKELY(!helixWmIsObjectWord(word))) {
            ok = helixWmAddSpecial(thread, slot, 0);
        } else if (UNLIKELY(helixWmHoldsBox(heap, slot))) {
            ok = helixWmAddSpecial(thread, slot, HELIX_WM_SPECIAL_BOX);
        }
        if (!ok) {
            return false;
        }
    }
    return true;
}

// Returns how many frames it read.
static uint32_t helixWmSurveyBatch(HelixHeap *heap,
                                   HelixMutatorThread *thread) {
    uint32_t i;
    for (i = 0; i < HELIX_WM_BATCH_FRAMES; i++) {
        if (thread->wmSurveyAt.sp >= thread->wmSurveyEnd) {
            thread->wmSurveying = false;
            thread->wmSurveyed = true;
            return i;
        }
        HelixWmWalk walk;
        if (!helixWmOpen(thread, thread->wmSurveyAt, thread->wmLimit, &walk)) {
            thread->wmSpanEnd = thread->wmSurveyAt.sp;
#if !defined(HELIX_MANAGED_ANCHOR_AARCH64)
            // The word before it is not part of a frame that was read
            thread->wmSpanEnd = thread->wmSurveyAt.retSlot;
#endif
            thread->wmSurveying = false;
            thread->wmSurveyed = true;
            return i;
        }
        if (!helixWmSurveyFrame(heap, thread, &walk)) {
            // No memory: the next pause reads all frames
            thread->wmSurveying = false;
            return i;
        }
        helixWmCount(&g_wmSurveyedFrames, 1);
        thread->wmSurveyAt = HelixFrame_Caller(&walk.frame, thread->wmLimit);
    }
    return i;
}

// Healing

// Who heals, and where the copies go.
typedef struct HelixWmPlabs {
    HelixYoungPlabSet *young;
    HelixAllocBuffer *old;
    HelixAllocBuffer *oldLeaf;
    bool onlyResolve; // the collection is gone, only look where objects went
    bool isOldWorker; // copies for the old collection
} HelixWmPlabs;

// Where the object at `ref` is from now on, as for a load from the heap.
static uintptr_t helixWmHealRef(HelixHeap *heap, uintptr_t ref,
                                const HelixWmPlabs *plabs) {
    const uint32_t region = HelixHeap_RegionIndex(heap, ref);
    if (region >= HelixHeap_CommittedRegions(heap)) {
        return ref;
    }
    Object *const object = (Object *)ref;
    const uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[region], memory_order_acquire);
    if (UNLIKELY(plabs->onlyResolve)) {
        return cset != HELIX_CSET_NONE &&
                       HelixHeap_IsValidObjectStart(heap, object)
                   ? (uintptr_t)HelixObject_ResolveForwarded(object)
                   : ref;
    }
    if (cset == HELIX_CSET_YOUNG) {
        return (uintptr_t)HelixCollector_EvacuateObjectVerifiedEx(
            heap, object, plabs->young, plabs->old, plabs->oldLeaf);
    }
    if (cset == HELIX_CSET_OLD) {
        return (uintptr_t)helix_evacuateObjectImpl(
            heap, object, NULL, plabs->old, plabs->oldLeaf, NULL,
            plabs->isOldWorker, true, NULL);
    }
    if (cset == HELIX_CSET_NONE ||
        atomic_load_explicit(&g_wmWork, memory_order_relaxed) !=
            HELIX_WM_MOVE_YOUNG) {
        return ref;
    }
    if (cset == HELIX_CSET_YOUNG_EAGER_LEAF) {
        HelixRegion *const head =
            &heap->regions[HelixHeap_SpanHeadId(heap, region)];
        if (!HelixRegion_HasFlagRelaxed(head, HELIX_REGION_FLAG_LEAF_HIT)) {
            HelixRegion_SetFlag(head, HELIX_REGION_FLAG_LEAF_HIT);
        }
    } else if (HelixHeap_IsYoungPinnedCSet(cset) &&
               ref < atomic_load_explicit(&heap->regions[region].top,
                                          memory_order_acquire)) {
        (void)HelixCollector_MarkYoungPinnedObject(heap, object, region, NULL,
                                                   true);
    }
    return ref;
}

// Whether no young collection moves the object at `ref` or frees it. Only a
// full collection makes an old region a young one. Until they have survived a
// few young collections, arrays without references that have regions of their
// own can be freed by one.
static bool helixWmIsOld(HelixHeap *heap, uintptr_t ref) {
    const HelixRegion *const region =
        &heap->regions[HelixHeap_RegionIndex(heap, ref)];
    const int state =
        atomic_load_explicit(&region->state, memory_order_acquire);
    return (state == HELIX_REGION_OLD ||
            state == HELIX_REGION_HUMONGOUS_START ||
            state == HELIX_REGION_HUMONGOUS_CONT) &&
           !HelixRegion_HasFlag(region, HELIX_REGION_FLAG_YOUNG_EAGER);
}

// Returns whether all references are to old objects.
NO_SANITIZE
static bool helixWmHealFrame(HelixHeap *heap, const HelixWmWalk *walk,
                             const HelixWmPlabs *plabs) {
    bool isOld = true;
    struct {
        void **slot;
        uintptr_t base;
        uintptr_t offset;
    } derived[HELIX_WM_MAX_DERIVED];
    uint32_t derivedCount = 0;
    const uint32_t count = walk->frame.record->numLocations;
    for (uint32_t i = 0; i < count; i++) {
        if (LIKELY(walk->locs[i].isDerived == 0)) {
            continue;
        }
        void **const from = HelixFrame_BaseSlot(&walk->frame, walk->locs, i);
        if (from == NULL || !HelixHeap_ContainsAddr(heap, (uintptr_t)*from)) {
            continue;
        }
        const uint32_t at = derivedCount;
        if (helixWmHealableBase(walk, i, &derivedCount) != NULL) {
            void **const slot = HelixFrame_Slot(&walk->frame, &walk->locs[i]);
            const uintptr_t base = (uintptr_t)*from;
            derived[at].slot = slot;
            derived[at].base = base;
            derived[at].offset = (uintptr_t)*slot - base;
        }
    }
    for (uint32_t i = 0; i < count; i++) {
        if (UNLIKELY(walk->locs[i].isDerived != 0)) {
            continue;
        }
        void **const slot = HelixFrame_Slot(&walk->frame, &walk->locs[i]);
        const uintptr_t word = (uintptr_t)*slot;
        if (!HelixHeap_ContainsAddr(heap, word) || !helixWmIsObjectWord(word)) {
            continue;
        }
        const uintptr_t now = helixWmHealRef(heap, word, plabs);
        if (now != word) {
            __atomic_store_n(slot, (void *)now, __ATOMIC_RELAXED);
        }
        isOld = isOld && helixWmIsOld(heap, now);
    }
    for (uint32_t i = 0; i < derivedCount; i++) {
        if (!helixWmIsObjectWord(derived[i].base)) {
            continue;
        }
        const uintptr_t now = helixWmHealRef(heap, derived[i].base, plabs);
        if (now != derived[i].base) {
            __atomic_store_n(derived[i].slot, (void *)(now + derived[i].offset),
                             __ATOMIC_RELAXED);
        }
    }
    return isOld;
}

#if defined(GC_ASSERTIONS)
NO_SANITIZE
static void helixWmAssertOldFrom(HelixHeap *heap, HelixMutatorThread *thread) {
    HelixFramePlace at = thread->wmHealAt;
    HelixWmWalk walk;
    while (helixWmOpen(thread, at, thread->wmLimit, &walk)) {
        for (uint32_t i = 0; i < walk.frame.record->numLocations; i++) {
            const uintptr_t word =
                (uintptr_t)*HelixFrame_Slot(&walk.frame, &walk.locs[i]);
            assert(walk.locs[i].isDerived != 0 || !helixWmIsObjectWord(word) ||
                   !HelixHeap_ContainsAddr(heap, word) ||
                   helixWmIsOld(heap, word));
        }
        at = HelixFrame_Caller(&walk.frame, thread->wmLimit);
    }
}
#endif

// Adds `word` to the roots of old marking, as the pause does.
static inline void helixWmMarkRoot(HelixHeap *heap, uintptr_t word,
                                   HelixLocalStack *roots) {
    if (!HelixHeap_ContainsAddr(heap, word)) {
        return;
    }
    const uint32_t region = HelixHeap_RegionIndex(heap, word);
    if (region < HelixHeap_CommittedRegions(heap) &&
        word < atomic_load_explicit(&heap->regions[region].tams,
                                    memory_order_relaxed)) {
        HelixLocalStack_Push(roots, (void *)word);
    }
}

// The derived references without a base are specials, which the pause has read.
NO_SANITIZE
static void helixWmMarkFrame(HelixHeap *heap, const HelixWmWalk *walk,
                             HelixLocalStack *roots) {
    for (uint32_t i = 0; i < walk->frame.record->numLocations; i++) {
        void **const slot =
            walk->locs[i].isDerived == 0
                ? HelixFrame_Slot(&walk->frame, &walk->locs[i])
                : HelixFrame_BaseSlot(&walk->frame, walk->locs, i);
        if (slot != NULL) {
            helixWmMarkRoot(heap, (uintptr_t)*slot, roots);
        }
    }
}

// Heals up to `frames` frames, but only those above the stack address `end`.
static void helixWmHeal(HelixHeap *heap, HelixMutatorThread *thread,
                        uintptr_t end, uint32_t frames,
                        const HelixWmPlabs *plabs) {
    const int work =
        plabs->onlyResolve
            ? HELIX_WM_NOTHING
            : (int)atomic_load_explicit(&g_wmWork, memory_order_acquire);
    const bool marks = work == HELIX_WM_MARK_OLD;
    const bool movesYoung = work == HELIX_WM_MOVE_YOUNG;
    HelixLocalStack roots;
    if (marks) {
        HelixLocalStack_Init(&roots, &heap->oldMarkRawYoungRoots);
    }
    bool isLast = false;
    for (uint32_t i = 0; i < frames && thread->wmHealAt.sp < end; i++) {
        if (movesYoung && thread->wmHealAt.sp >= thread->wmOldFrom) {
#if defined(GC_ASSERTIONS)
            helixWmAssertOldFrom(heap, thread);
#endif
            isLast = true;
            break;
        }
        HelixWmWalk walk;
        if (!helixWmOpen(thread, thread->wmHealAt, thread->wmLimit, &walk)) {
            isLast = true;
            break;
        }
        if (marks) {
            helixWmMarkFrame(heap, &walk, &roots);
        } else if (!helixWmHealFrame(heap, &walk, plabs)) {
            thread->wmOldSince = 0;
        } else if (thread->wmOldSince == 0) {
            thread->wmOldSince = thread->wmHealAt.sp;
        }
        helixWmCount(&g_wmHealedFrames, 1);
        thread->wmHealAt = HelixFrame_Caller(&walk.frame, thread->wmLimit);
    }
    if (marks) {
        HelixLocalStack_Flush(&roots);
    }
    if (movesYoung) {
        // Lets the workers trace the copies now instead of in the next pause.
        HelixMutatorThread_PreFlushYoungLvb(HelixMutatorThread_Current());
    }
    if (isLast) {
        if (movesYoung && thread->wmOldSince != 0) {
            thread->wmOldFrom = thread->wmOldSince;
        }
        helixWmSetPending(thread, false);
    }
}

void HelixWm_HealAll(HelixHeap *heap, HelixMutatorThread *thread) {
    if (helixWmIsPending(thread) &&
        atomic_load_explicit(&g_wmWork, memory_order_acquire) !=
            HELIX_WM_NOTHING) {
        const HelixWmPlabs none = {0};
        helixWmHeal(heap, thread, UINTPTR_MAX, UINT32_MAX, &none);
    }
}

// The frames below the traps of all threads, for the collector.

// These lock the state of the thread that they return. The thread itself needs
// that lock before it can go away.

static HelixMutatorThread *helixWmPickPending(void) {
    helixWmLockList();
    HelixMutatorThread *thread = g_wmPendingList;
    while (thread != NULL && !helixWmTryLock(thread)) {
        thread = thread->wmPendingNext; // who has the lock heals
    }
    helixWmUnlockList();
    return thread;
}

// Each round of surveys tries once per thread. Only the collector changes it.
static uint32_t g_wmSurveyId;

// Reads frames of all threads until `frames` is used up. Returns whether that
// was enough, and sets `*busy` if another has the lock of a thread.
static bool helixWmSurveySome(HelixHeap *heap, uint32_t frames, bool *busy) {
    bool enough = true;
    HelixMutatorThreads_LockRead();
    HelixMutatorThreads_ForEach(thread) {
        if (!HelixWm_IsArmed(thread)) {
            continue;
        }
        bool more = true;
        while (more && frames != 0) {
            if (!helixWmTryLock(thread)) {
                *busy = true;
                break;
            }
            if (thread->wmSurveyId != g_wmSurveyId && HelixWm_IsArmed(thread)) {
                thread->wmSurveyId = g_wmSurveyId;
                helixWmDropSpecials(thread);
                if (!thread->wmSurveying && !thread->wmSurveyed) {
                    helixWmForgetFrames(thread);
                    thread->wmSurveyAt = thread->wmTrap.at;
                    thread->wmSurveyEnd = UINTPTR_MAX;
                    thread->wmSurveying = true;
                }
            }
            if (thread->wmSurveying) {
                const uint32_t used = helixWmSurveyBatch(heap, thread) + 16;
                frames -= used < frames ? used : frames;
            }
            more = thread->wmSurveying;
            helixWmRelease(thread);
        }
        if (frames == 0) {
            enough = false;
            break;
        }
    }
    HelixMutatorThreads_UnlockRead();
    return enough;
}

void HelixWm_SurveyAll(HelixHeap *heap, bool again) {
    const bool isMutator = HelixMutatorThread_Current() != NULL;
    g_wmSurveyId += again ? 1U : 0U;
    bool enough = false;
    bool busy = false;
    while (!enough || busy) {
        HelixWmGuard guard;
        busy = false;
        helixWmBlockSignals(&guard, isMutator);
        enough = helixWmSurveySome(heap, 8U * HELIX_WM_BATCH_FRAMES, &busy);
        helixWmRestoreSignals(&guard);
        if (busy) {
            Helix_MicroYield();
        }
    }
}

static void helixWmHealPending(HelixHeap *heap, const HelixWmPlabs *plabs) {
    const bool isMutator = HelixMutatorThread_Current() != NULL;
    while (HelixWm_AnyPending()) {
#if defined(GC_ASSERTIONS)
        const int work = atomic_load(&g_wmWork);
        if (work != HELIX_WM_NOTHING && work == atomic_load(&g_wmHeldWork)) {
            return;
        }
#endif
        HelixWmGuard guard;
        helixWmBlockSignals(&guard, isMutator);
        HelixMutatorThread *const thread = helixWmPickPending();
        if (thread != NULL) {
            helixWmHeal(heap, thread, UINTPTR_MAX, HELIX_WM_BATCH_FRAMES,
                        plabs);
            helixWmRelease(thread);
        }
        helixWmRestoreSignals(&guard);
        if (thread == NULL) {
            return;
        }
    }
}

void HelixWm_HealPending(HelixHeap *heap) {
    if (HelixWm_AnyPending()) {
        const HelixWmPlabs plabs = {.young = helixWorkerYoungPlabs(),
                                    .old = helixWorkerOldPlab(),
                                    .oldLeaf = helixWorkerOldLeafPlab()};
        helixWmHealPending(heap, &plabs);
    }
}

void HelixWm_FinishPending(HelixHeap *heap) {
    HelixAllocBuffer old = {0, 0, 0, UINT32_MAX, 0};
    HelixAllocBuffer oldLeaf = {0, 0, 0, UINT32_MAX, 0};
    const HelixWmPlabs plabs = {
        .old = &old, .oldLeaf = &oldLeaf, .isOldWorker = true};
    while (HelixWm_AnyPending()) {
        helixWmHealPending(heap, &plabs);
        if (HelixWm_AnyPending()) {
            Helix_MicroYield();
        }
    }
    HelixHeap_RetirePlab(heap, &old);
    HelixHeap_RetirePlab(heap, &oldLeaf);
}

bool HelixWm_AnyPending(void) {
    return atomic_load_explicit(&g_wmPendingCount, memory_order_acquire) != 0;
}

void HelixWm_StartHealingSTW(HelixWmWork work) {
    if (!HelixWm_AnyPending()) {
        return;
    }
    atomic_store_explicit(&g_wmWork, work, memory_order_release);
    if (work != HELIX_WM_NOTHING) {
        return;
    }
    HelixMutatorThreads_ForEach(thread) {
        HelixWmGuard guard;
        HelixWm_Lock(thread, &guard);
        helixWmSetPending(thread, false);
        HelixWm_Unlock(thread, &guard);
    }
}

// The thread itself

static HelixWmPlabs helixWmOwnPlabs(HelixMutatorThread *self) {
    return (HelixWmPlabs){.young = &self->youngCopyPlabs,
                          .old = &self->oldCopyPlab,
                          .oldLeaf = &self->oldLeafCopyPlab};
}

// Takes the trap off, and makes all references on the stack right.
static void helixWmDisarm(HelixMutatorThread *self) {
    if (!HelixWm_IsArmed(self) && !helixWmIsPending(self)) {
        return;
    }
    // Objects must not be copied while a pause counts on this thread not to,
    // so this waits for the end of one.
    const bool switched =
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
        GC_MutatorThreadState_Unmanaged;
    if (switched) {
        HelixMutatorThread_Admit(self);
    }
    HelixWmGuard guard;
    HelixWm_Lock(self, &guard);
    if (helixWmIsPending(self)) {
        const HelixWmPlabs plabs = helixWmOwnPlabs(self);
        helixWmHeal(&helixHeap, self, UINTPTR_MAX, UINT32_MAX, &plabs);
    }
    if (HelixWm_IsArmed(self)) {
        helixWmRemoveTrap(self);
        helixWmSetUnarmed(self);
    }
    HelixWm_Unlock(self, &guard);
    if (switched) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
}

void HelixRoots_DisarmWatermarkForCurrentThread(void) {
    HelixMutatorThread *const self = HelixMutatorThread_Current();
    if (self == NULL || !(HelixWm_IsArmed(self) || helixWmIsPending(self))) {
        return;
    }
    helixWmCount(&g_wmThrowDisarmedCount, 1);
    helixWmDisarm(self);
}

void HelixWm_Init(HelixMutatorThread *thread) {
    atomic_init(&thread->wmLock, 0U);
    atomic_init(&thread->wmArmed, false);
    atomic_init(&thread->wmPending, false);
    helixWmForgetFrames(thread);
    thread->wmSurveyId = 0;
    thread->wmSpecials = NULL;
    thread->wmSpecialCapacity = 0;
    thread->wmDroppedCount = 0;
}

void HelixWm_Forget(HelixMutatorThread *thread) {
    // Armed until this, so the lock also waits for a collector that works on it
    if (!HelixWm_IsArmed(thread) && !helixWmIsPending(thread)) {
        return;
    }
    HelixWmGuard guard;
    HelixWm_Lock(thread, &guard);
    helixWmSetPending(thread, false);
    helixWmSetUnarmed(thread);
    HelixWm_Unlock(thread, &guard);
}

void HelixWm_Destroy(HelixMutatorThread *thread) {
    HelixWm_Forget(thread);
    free(thread->wmSpecials);
    thread->wmSpecials = NULL;
    thread->wmSpecialCapacity = 0;
}

void HelixWm_BeforeFork(void) {
    HelixMutatorThread *const self = HelixMutatorThread_Current();
    if (self != NULL && HelixWm_IsEnabled()) {
        HelixWmGuard guard;
        HelixWm_Lock(self, &guard);
        wmFork.guard = guard;
        wmFork.locked = true;
    }
}

void HelixWm_AfterForkParent(void) {
    if (wmFork.locked) {
        const HelixWmGuard guard = wmFork.guard;
        wmFork.locked = false;
        HelixWm_Unlock(HelixMutatorThread_Current(), &guard);
    }
}

void HelixWm_AfterForkChild(HelixMutatorThread *self) {
    // The other threads, and what they had pending, don't exist here
    atomic_store_explicit(&g_wmListLock, 0U, memory_order_relaxed);
    self->wmPendingPrev = NULL;
    self->wmPendingNext = NULL;
    g_wmPendingList = helixWmIsPending(self) ? self : NULL;
    atomic_store_explicit(&g_wmPendingCount, helixWmIsPending(self) ? 1U : 0U,
                          memory_order_relaxed);
    if (wmFork.locked) {
        const HelixWmGuard guard = wmFork.guard;
        wmFork.locked = false;
        HelixWm_Unlock(self, &guard);
    }
}

void HelixWm_RecoverAfterForkChild(HelixHeap *heap) {
    HelixMutatorThread *const self = HelixMutatorThread_Current();
    if (self == NULL || !helixWmIsPending(self)) {
        return;
    }
    HelixWmGuard guard;
    HelixWm_Lock(self, &guard);
    const HelixWmPlabs plabs = {.onlyResolve = true};
    helixWmHeal(heap, self, UINTPTR_MAX, UINT32_MAX, &plabs);
    helixWmSetPending(self, false);
    helixWmForgetFrames(self);
    HelixWm_Unlock(self, &guard);
}

// Whether a function whose return took the trap leaves this stack pointer.
static bool helixWmIsReturnTo(const HelixWatermarkTrap *trap,
                              uintptr_t frameSp) {
#if defined(__i386__)
    // One that returns in memory pops the pointer to it
    return frameSp == trap->at.sp || frameSp == trap->at.sp + sizeof(void *);
#else
    return frameSp == trap->at.sp;
#endif
}

// Called by helix_return_barrier with the stack pointer after the return.
// Returns where the function would have returned to.
__attribute__((used)) uintptr_t
helix_return_barrier_handler(uintptr_t frameSp) {
    const int savedErrno = errno;
    HelixMutatorThread *const self = HelixMutatorThread_Current();
    if (self == NULL) {
        fprintf(stderr, "[Helix] return barrier taken by a foreign thread\n");
        abort();
    }
    // A collection doesn't expect it from a thread in foreign code.
    assert(atomic_load(&self->state) == GC_MutatorThreadState_Managed);
    HelixWmGuard guard;
    HelixWm_Lock(self, &guard);
    const HelixWatermarkTrap trap = self->wmTrap;
    if (!HelixWm_IsArmed(self) || !helixWmIsReturnTo(&trap, frameSp)) {
        // A signal handler ran code that took the trap off after the return and
        // before we got here.
        const uint32_t dropped = self->wmDroppedCount;
        for (uint32_t i = 1; i <= dropped && i <= HELIX_WM_DROPPED_TRAPS; i++) {
            const HelixWatermarkTrap *old =
                &self->wmDropped[(dropped - i) % HELIX_WM_DROPPED_TRAPS];
            if (helixWmIsReturnTo(old, frameSp)) {
                const uintptr_t ret = old->origRetAddr;
                HelixWm_Unlock(self, &guard);
                errno = savedErrno;
                return ret;
            }
        }
        fprintf(stderr, "[Helix] return barrier taken without a trap\n");
        abort();
    }
    helixWmCount(&g_wmFiredCount, 1);
    HelixFramePlace next;
    const bool hasNext = helixWmFindTrapPlace(self, trap.at, self->wmLimit,
                                              helixWmTrapFrames(), &next);
    if (helixWmIsPending(self)) {
        const HelixWmPlabs plabs = helixWmOwnPlabs(self);
        helixWmHeal(&helixHeap, self, hasNext ? next.sp : UINTPTR_MAX,
                    UINT32_MAX, &plabs);
    }
    if (hasNext) {
        helixWmSetTrap(self, next);
        if (self->wmSurveying && self->wmSurveyAt.sp < next.sp) {
            self->wmSurveyAt = next;
        }
    } else {
        helixWmSetUnarmed(self);
    }
    HelixWm_Unlock(self, &guard);
    errno = savedErrno;
    return trap.origRetAddr;
}

#if defined(__APPLE__)
#define HELIX_WM_SYMBOL(name) "_" #name
#define HELIX_WM_BEGIN                                                         \
    ".text\n.p2align 4\n.globl _helix_return_barrier\n"                        \
    ".private_extern _helix_return_barrier\n"
#define HELIX_WM_END ""
#else
#define HELIX_WM_SYMBOL(name) #name
#define HELIX_WM_BEGIN                                                         \
    ".text\n.p2align 4\n.globl helix_return_barrier\n"                         \
    ".hidden helix_return_barrier\n"                                           \
    ".type helix_return_barrier, %function\n"
#define HELIX_WM_END ".size helix_return_barrier, .-helix_return_barrier\n"
#endif

// Keeps the registers a function returns values in.
#if defined(__x86_64__)
__asm__(HELIX_WM_BEGIN HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    subq $8, %rsp\n" // the return address goes back here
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
    "    subq $40, %rsp\n"
    "    movdqu %xmm0, (%rsp)\n"
    "    movdqu %xmm1, 16(%rsp)\n"
    "    leaq 128(%rsp), %rdi\n"
    "    callq " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    movq %rax, 120(%rsp)\n"
    "    movdqu 16(%rsp), %xmm1\n"
    "    movdqu (%rsp), %xmm0\n"
    "    addq $40, %rsp\n"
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
    "    retq\n"
    HELIX_WM_END);
#elif defined(__i386__)
// Nothing keeps the x87 registers over a call, and one can hold the result.
#if defined(__SSE__)
#define HELIX_WM_SAVE_XMM                                                      \
    "    movups %xmm0, (%esp)\n"                                               \
    "    movups %xmm1, 16(%esp)\n"                                             \
    "    movups %xmm2, 32(%esp)\n"
#define HELIX_WM_LOAD_XMM                                                      \
    "    movups (%esp), %xmm0\n"                                               \
    "    movups 16(%esp), %xmm1\n"                                             \
    "    movups 32(%esp), %xmm2\n"
#else
#define HELIX_WM_SAVE_XMM ""
#define HELIX_WM_LOAD_XMM ""
#endif
__asm__(HELIX_WM_BEGIN HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    subl $4, %esp\n" // the return address goes back here
    "    pushfl\n"
    "    pushl %eax\n"
    "    pushl %edx\n"
    "    pushl %ecx\n"
    "    pushl %ebx\n"
    "    leal 24(%esp), %ebx\n"
    "    subl $184, %esp\n"
    "    andl $-16, %esp\n"
    HELIX_WM_SAVE_XMM
    "    fnsave 48(%esp)\n"
    "    subl $16, %esp\n"
    "    movl %ebx, (%esp)\n"
    "    calll " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    addl $16, %esp\n"
    "    frstor 48(%esp)\n"
    HELIX_WM_LOAD_XMM
    "    movl %eax, -4(%ebx)\n"
    "    leal -24(%ebx), %esp\n"
    "    popl %ebx\n"
    "    popl %ecx\n"
    "    popl %edx\n"
    "    popl %eax\n"
    "    popfl\n"
    "    retl\n"
    HELIX_WM_END);
#elif defined(__arm__)
#if defined(__thumb__)
#define HELIX_WM_ISA ".thumb\n.thumb_func\n"
#else
#define HELIX_WM_ISA ".arm\n"
#endif
#if defined(__ARM_FP)
#define HELIX_WM_SAVE_FP "    vpush {d0-d7}\n"
#define HELIX_WM_LOAD_FP "    vpop {d0-d7}\n"
#define HELIX_WM_FP_SIZE 64
#else
#define HELIX_WM_SAVE_FP ""
#define HELIX_WM_LOAD_FP ""
#define HELIX_WM_FP_SIZE 0
#endif
#define HELIX_WM_STR_(value) #value
#define HELIX_WM_STR(value) HELIX_WM_STR_(value)
__asm__(".syntax unified\n" HELIX_WM_BEGIN HELIX_WM_ISA
    HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    sub sp, sp, #4\n" // the return address goes back here
    "    push {r0-r3, r12}\n"
    HELIX_WM_SAVE_FP
    "    add r0, sp, #(24 + " HELIX_WM_STR(HELIX_WM_FP_SIZE) ")\n"
    "    bl " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    str r0, [sp, #(20 + " HELIX_WM_STR(HELIX_WM_FP_SIZE) ")]\n"
    HELIX_WM_LOAD_FP
    "    pop {r0-r3, r12}\n"
    "    pop {pc}\n"
    HELIX_WM_END);
#else
__asm__(HELIX_WM_BEGIN HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    sub sp, sp, #208\n"
    "    stp x0, x1, [sp]\n"
    "    stp x2, x3, [sp, #16]\n"
    "    stp x4, x5, [sp, #32]\n"
    "    stp x6, x7, [sp, #48]\n"
    "    str x8, [sp, #64]\n"
    "    stp q0, q1, [sp, #80]\n"
    "    stp q2, q3, [sp, #112]\n"
    "    stp q4, q5, [sp, #144]\n"
    "    stp q6, q7, [sp, #176]\n"
    "    add x0, sp, #208\n"
    "    bl " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    mov x30, x0\n"
    "    ldp x0, x1, [sp]\n"
    "    ldp x2, x3, [sp, #16]\n"
    "    ldp x4, x5, [sp, #32]\n"
    "    ldp x6, x7, [sp, #48]\n"
    "    ldr x8, [sp, #64]\n"
    "    ldp q0, q1, [sp, #80]\n"
    "    ldp q2, q3, [sp, #112]\n"
    "    ldp q4, q5, [sp, #144]\n"
    "    ldp q6, q7, [sp, #176]\n"
    "    add sp, sp, #208\n"
    "    ret\n"
    HELIX_WM_END);
#endif
#endif // HELIX_WM_SUPPORTED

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
#if defined(HELIX_WM_SUPPORTED)
    HelixRoots_DisarmWatermarkForCurrentThread();
#endif
}

#endif // SCALANATIVE_GC_HELIX && (64-bit || SCALANATIVE_HELIX_STATEPOINT)

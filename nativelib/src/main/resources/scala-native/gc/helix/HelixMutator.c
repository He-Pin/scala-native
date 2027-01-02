#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)
#ifdef _MSC_VER
#include <intrin.h>
#endif

#include "HelixMutator.h"
#include "HelixAllocProfile.h"
#include "HelixFootprint.h"
#include "HelixHeap.h"
#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixStackWatermark.h"
#include "HelixSynchronizer.h"
#include "externalThreadGC.h"
#include "shared/GCConfig.h"
#include "shared/Log.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

#ifndef _WIN32
#include <errno.h>
#include <signal.h>
#include <unistd.h>
#ifdef __linux__
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include <sys/resource.h>
#endif
#include <sys/syscall.h>
#endif
#endif

HelixAllocBuffer helixEmptyTlabSentinel = {0};
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, , MutatorThread *, currentMutatorThread,
                       NULL);
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, HELIX_INTERNAL, HelixAllocBuffer *,
                       helixCurrentTlab, &helixEmptyTlabSentinel);
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, bool, helixIsInternalGCThread,
                       false);
#define helixIsInternalGCThread SN_THREAD_LOCAL(helixIsInternalGCThread)
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, bool,
                       helixThreadModuleInitActive, false);
#define helixThreadModuleInitActive SN_THREAD_LOCAL(helixThreadModuleInitActive)
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, uint64_t,
                       helixUnattachedAllocDeadlineCtx, 0ULL);
#define helixUnattachedAllocDeadlineCtx                                        \
    SN_THREAD_LOCAL(helixUnattachedAllocDeadlineCtx)

MutatorThread *helixMutatorThreads = NULL;
atomic_uint_least64_t helixExitedAllocatedBytes = 0;

static rwlock_t mutatorThreadsLock;

void HelixMutatorThreads_Init(void) { rwlock_init(&mutatorThreadsLock); }

void HelixMutator_MarkInternalGCThread(void) { helixIsInternalGCThread = true; }

void HelixMutatorThreads_LockRead(void) {
    if (HelixLockdep_BeforeLock((const void *)&mutatorThreadsLock, true,
                                false)) {
        HelixSched_Point(HELIX_SCHED_SITE_PRE_LOCK);
        bool locked = rwlock_lockRead(&mutatorThreadsLock);
        (void)locked;
        assert(locked);
        HelixLockdep_AfterLock((const void *)&mutatorThreadsLock, false, true,
                               false);
    }
}

void HelixMutatorThreads_UnlockRead(void) {
    if (HelixLockdep_BeforeUnlock((const void *)&mutatorThreadsLock)) {
        bool unlocked = rwlock_unlockRead(&mutatorThreadsLock);
        (void)unlocked;
        assert(unlocked);
        HelixSched_Point(HELIX_SCHED_SITE_POST_UNLOCK);
    }
}

void HelixMutatorThreads_LockWrite(void) {
    if (!HelixLockdep_BeforeLock((const void *)&mutatorThreadsLock, false,
                                 false)) {
        return;
    }
    HelixSched_Point(HELIX_SCHED_SITE_PRE_LOCK);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_fetch_add_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_relaxed);
#endif
    bool locked = rwlock_lockWrite(&mutatorThreadsLock);
    (void)locked;
    assert(locked);
    HelixLockdep_AfterLock((const void *)&mutatorThreadsLock, false, false,
                           false);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_fetch_sub_explicit(&HelixSynchronizer_lifecycleWaiters, 1,
                              memory_order_release);
#endif
}

void HelixMutatorThreads_UnlockWrite(void) {
    if (HelixLockdep_BeforeUnlock((const void *)&mutatorThreadsLock)) {
        bool unlocked = rwlock_unlockWrite(&mutatorThreadsLock);
        (void)unlocked;
        assert(unlocked);
        HelixSched_Point(HELIX_SCHED_SITE_POST_UNLOCK);
    }
}

NO_SANITIZE static inline bool
helixStackRootFrameHeaderValid(const HelixStackRootFrame *frame) {
    return HelixMutator_IsStackRootFrameHeaderValid(frame);
}

static int helixShadowFindIndex(const MutatorThread *thread,
                                const HelixStackRootFrame *target) {
    if (thread == NULL || target == NULL) {
        return -1;
    }
    uint32_t depth = thread->stackRootShadowDepth;
    if (depth > HELIX_STACK_ROOT_SHADOW_CAP) {
        depth = HELIX_STACK_ROOT_SHADOW_CAP;
    }
    for (int i = (int)depth - 1; i >= 0; i--) {
        if (thread->stackRootShadow[i] == target) {
            return i;
        }
    }
    return -1;
}

NO_SANITIZE static bool
helixPrefixContainsNode(const HelixStackRootFrame *head,
                        const HelixStackRootFrame *stopBefore,
                        const HelixStackRootFrame *cand) {
    const HelixStackRootFrame *cur = head;
    for (uint32_t step = 0U;
         cur != NULL && cur != stopBefore && step < HELIX_STACK_ROOT_SHADOW_CAP;
         step++) {
        if (cur == cand) {
            return true;
        }
        if (!helixStackRootFrameHeaderValid(cur)) {
            break;
        }
        cur = cur->prev;
    }
    return false;
}

NO_SANITIZE static void helixRebuildShadowFromChain(MutatorThread *thread,
                                                    HelixStackRootFrame *head) {
    if (thread == NULL) {
        return;
    }
    thread->stackRootShadowDepth = 0U;
    if (head == NULL) {
        return;
    }
    HelixStackRootFrame *rev[HELIX_STACK_ROOT_SHADOW_CAP];
    uint32_t n = 0U;
    HelixStackRootFrame *cur = head;
    while (cur != NULL && n < HELIX_STACK_ROOT_SHADOW_CAP) {
        if (!helixStackRootFrameHeaderValid(cur)) {
            break;
        }
        bool dup = false;
        for (uint32_t i = 0U; i < n; i++) {
            if (rev[i] == cur) {
                dup = true;
                break;
            }
        }
        if (dup) {
            break;
        }
        rev[n++] = cur;
        cur = cur->prev;
    }
    for (uint32_t i = 0U; i < n; i++) {
        thread->stackRootShadow[i] = rev[n - 1U - i];
    }
    thread->stackRootShadowDepth = n;
}

static void helixShadowTruncateAt(MutatorThread *thread,
                                  const HelixStackRootFrame *frame) {
    int idx = helixShadowFindIndex(thread, frame);
    if (idx >= 0) {
        thread->stackRootShadowDepth = (uint32_t)idx;
    }
}

NO_SANITIZE bool HelixMutator_RecoverStackRootFromShadow(
    MutatorThread *thread, const HelixStackRootFrame *brokenOrDead,
    uintptr_t floorSp, bool strictAbove, uintptr_t lastInSeg,
    HelixStackRootFrame **outNext) {
    if (outNext != NULL) {
        *outNext = NULL;
    }
    int idx = helixShadowFindIndex(thread, brokenOrDead);
    if (idx < 0) {
        return false;
    }
    for (int j = idx - 1; j >= 0; j--) {
        HelixStackRootFrame *cand = thread->stackRootShadow[j];
        if (!helixStackRootFrameHeaderValid(cand)) {
            continue;
        }
        uintptr_t candAddr = (uintptr_t)cand;
        if (HelixMutator_InActiveStackSegment(thread, candAddr)) {
            if (floorSp != 0U) {
                if (strictAbove ? (candAddr <= floorSp)
                                : (candAddr < floorSp)) {
                    continue;
                }
            }
            if (lastInSeg != 0U && candAddr <= lastInSeg) {
                continue;
            }
        } else if (helixPrefixContainsNode(thread->stackRootFrames,
                                           brokenOrDead, cand)) {
            continue;
        }
        thread->stackRootShadowDepth = (uint32_t)(j + 1);
        if (outNext != NULL) {
            *outNext = cand;
        }
        return true;
    }
    thread->stackRootShadowDepth = 0U;
    return true;
}

NO_SANITIZE void scalanative_helix_push_stack_roots(HelixStackRootFrame *frame,
                                                    void **slots,
                                                    uint64_t count) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || frame == NULL ||
        (((uintptr_t)frame & (sizeof(void *) - 1U)) != 0U)) {
        return;
    }
    assert(count <= HELIX_STACK_ROOT_FRAME_MAX_SLOTS);
    if (count > HELIX_STACK_ROOT_FRAME_MAX_SLOTS) {
        return;
    }
    if (count > 0ULL &&
        (slots == NULL || (((uintptr_t)slots & (sizeof(void *) - 1U)) != 0U))) {
        return;
    }
    if (self->stackRootFrames == NULL) {
        self->stackRootShadowDepth = 0U;
    } else if (helixShadowFindIndex(self, self->stackRootFrames) < 0) {
        helixRebuildShadowFromChain(self, self->stackRootFrames);
    }
    // Prune any stale in-segment frames at or below `frame` left behind by
    // exception unwinding, longjmp, or re-push of the same loop-scoped slot
    // (downward-growing stacks), recovering outer live frames from
    // `stackRootShadow` even if an unwound frame was already overwritten.
    bool frameInSeg = HelixMutator_InActiveStackSegment(self, (uintptr_t)frame);
    uintptr_t floorAddr = frameInSeg ? (uintptr_t)frame : 0U;
    HelixStackRootFrame **link = &self->stackRootFrames;
    size_t steps = 0U;
    uintptr_t lastInSeg = 0U;
    while (*link != NULL) {
        if (++steps > HELIX_STACK_ROOT_FRAME_MAX_CHAIN) {
            *link = NULL;
            break;
        }
        HelixStackRootFrame *cur = *link;
        if (cur == frame) {
            HelixStackRootFrame *next = NULL;
            if (HelixMutator_RecoverStackRootFromShadow(
                    self, cur, floorAddr, frameInSeg, lastInSeg, &next)) {
                *link = next;
            } else {
                *link = helixStackRootFrameHeaderValid(cur) ? cur->prev : NULL;
            }
            continue;
        }
        if (!helixStackRootFrameHeaderValid(cur)) {
            HelixStackRootFrame *next = NULL;
            if (HelixMutator_RecoverStackRootFromShadow(
                    self, cur, floorAddr, frameInSeg, lastInSeg, &next)) {
                *link = next;
                continue;
            }
            *link = NULL;
            break;
        }
        uintptr_t curAddr = (uintptr_t)cur;
        if (HelixMutator_InActiveStackSegment(self, curAddr)) {
            if (frameInSeg && curAddr <= (uintptr_t)frame) {
                HelixStackRootFrame *next = NULL;
                if (HelixMutator_RecoverStackRootFromShadow(
                        self, cur, (uintptr_t)frame, true, lastInSeg, &next)) {
                    *link = next;
                } else {
                    *link = cur->prev;
                }
                continue;
            }
            if (lastInSeg != 0U && curAddr <= lastInSeg) {
                HelixStackRootFrame *next = NULL;
                if (HelixMutator_RecoverStackRootFromShadow(
                        self, cur, floorAddr, frameInSeg, lastInSeg, &next)) {
                    *link = next;
                    continue;
                }
                *link = NULL;
                break;
            }
            lastInSeg = curAddr;
        }
        link = &cur->prev;
    }
    frame->prev = self->stackRootFrames;
    frame->count = count;
    frame->slots = slots;
    self->stackRootFrames = frame;

    uint32_t out = 0U;
    uint32_t curDepth = self->stackRootShadowDepth;
    if (curDepth > HELIX_STACK_ROOT_SHADOW_CAP) {
        curDepth = HELIX_STACK_ROOT_SHADOW_CAP;
    }
    for (uint32_t i = 0U; i < curDepth; i++) {
        HelixStackRootFrame *e = self->stackRootShadow[i];
        if (e == frame) {
            continue;
        }
        if (frameInSeg &&
            HelixMutator_InActiveStackSegment(self, (uintptr_t)e) &&
            (uintptr_t)e <= (uintptr_t)frame) {
            continue;
        }
        self->stackRootShadow[out++] = e;
    }
    if (out < HELIX_STACK_ROOT_SHADOW_CAP) {
        self->stackRootShadow[out++] = frame;
        self->stackRootShadowDepth = out;
    } else {
        const uint32_t keepBase = 16U;
        memmove(&self->stackRootShadow[keepBase],
                &self->stackRootShadow[keepBase + 1U],
                (HELIX_STACK_ROOT_SHADOW_CAP - keepBase - 1U) *
                    sizeof(HelixStackRootFrame *));
        self->stackRootShadow[HELIX_STACK_ROOT_SHADOW_CAP - 1U] = frame;
        self->stackRootShadowDepth = HELIX_STACK_ROOT_SHADOW_CAP;
    }
}

void scalanative_helix_pop_stack_roots(HelixStackRootFrame *frame) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || frame == NULL) {
        return;
    }
    if (self->stackRootFrames == frame) {
        if (self->stackRootShadowDepth > 0U &&
            self->stackRootShadowDepth <= HELIX_STACK_ROOT_SHADOW_CAP &&
            self->stackRootShadow[self->stackRootShadowDepth - 1U] == frame) {
            self->stackRootShadowDepth--;
        } else {
            helixShadowTruncateAt(self, frame);
        }
        self->stackRootFrames = frame->prev;
        frame->prev = NULL;
        frame->slots = NULL;
        frame->count = 0U;
        return;
    }
    if (frame->slots != NULL && self->stackRootFrames != NULL &&
        HelixMutator_InActiveStackSegment(self, (uintptr_t)frame) &&
        HelixMutator_InActiveStackSegment(self,
                                          (uintptr_t)self->stackRootFrames) &&
        (uintptr_t)self->stackRootFrames < (uintptr_t)frame) {
        helixShadowTruncateAt(self, frame);
        self->stackRootFrames = frame->prev;
        frame->prev = NULL;
        frame->slots = NULL;
        frame->count = 0U;
    }
}

NO_SANITIZE void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL || floorSp == 0U) {
        return;
    }
    if (self->stackRootFrames == NULL) {
        self->stackRootShadowDepth = 0U;
        return;
    }
    if (!HelixMutator_InActiveStackSegment(self, floorSp)) {
        return;
    }
    HelixStackRootFrame **link = &self->stackRootFrames;
    size_t steps = 0U;
    uintptr_t lastInSeg = 0U;
    while (*link != NULL) {
        if (++steps > HELIX_STACK_ROOT_FRAME_MAX_CHAIN) {
            *link = NULL;
            break;
        }
        HelixStackRootFrame *cur = *link;
        uintptr_t curAddr = (uintptr_t)cur;
        bool curInSeg = HelixMutator_InActiveStackSegment(self, curAddr);
        if (curInSeg && curAddr < floorSp) {
            // Do not read or write `*cur` when `stackRootShadow` tracks it:
            // `[curSp, floorSp)` may already be clobbered by a C++ catch,
            // longjmp, or sanitizer prologue, or overlap the active C frame.
            HelixStackRootFrame *next = NULL;
            if (HelixMutator_RecoverStackRootFromShadow(
                    self, cur, floorSp, false, lastInSeg, &next)) {
                *link = next;
                continue;
            }
            *link = helixStackRootFrameHeaderValid(cur) ? cur->prev : NULL;
            continue;
        }
        if (!helixStackRootFrameHeaderValid(cur)) {
            HelixStackRootFrame *next = NULL;
            if (HelixMutator_RecoverStackRootFromShadow(
                    self, cur, floorSp, false, lastInSeg, &next)) {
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
                        self, cur, floorSp, false, lastInSeg, &next)) {
                    *link = next;
                    continue;
                }
                *link = NULL;
                break;
            }
            lastInSeg = curAddr;
        }
        link = &cur->prev;
    }
}

void *scalanative_helix_swap_stack_roots(void *newHead) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL) {
        return NULL;
    }
    HelixStackRootFrame *prev = self->stackRootFrames;
    self->stackRootFrames = (HelixStackRootFrame *)newHead;
    helixRebuildShadowFromChain(self, self->stackRootFrames);
    return (void *)prev;
}

NO_SANITIZE void scalanative_helix_scan_suspended_stack_roots(
    void *head, void (*scan)(void *ctx, void *low, void *high), void *ctx) {
    if (head == NULL || scan == NULL) {
        return;
    }
    const HelixStackRootFrame *tortoise = (const HelixStackRootFrame *)head;
    const HelixStackRootFrame *prev1 = NULL;
    size_t steps = 0U;
    for (const HelixStackRootFrame *cur = (const HelixStackRootFrame *)head;
         cur != NULL;) {
        if (++steps > HELIX_STACK_ROOT_FRAME_MAX_CHAIN ||
            !helixStackRootFrameHeaderValid(cur)) {
            break;
        }
        if (cur->slots != NULL) {
            for (uint64_t i = 0; i < cur->count; i++) {
                void **slot = (void **)cur->slots[i];
                if (slot != NULL &&
                    (((uintptr_t)slot & (sizeof(void *) - 1U)) == 0U)) {
                    scan(ctx, (void *)slot, (void *)(slot + 1));
                }
            }
        }
        const HelixStackRootFrame *next = cur->prev;
        if (next == cur || next == prev1) {
            break;
        }
        if ((steps & 1U) == 0U && tortoise != NULL) {
            tortoise = tortoise->prev;
            if (next != NULL && next == tortoise) {
                break;
            }
        }
        prev1 = cur;
        cur = next;
    }
}

void HelixMutatorThreads_AfterForkChild(void) {
    rwlock_init(&mutatorThreadsLock);
    MutatorThread *self = currentMutatorThread;
    // Keep `afterForkChild()` strictly malloc/free-free (async-signal-safe
    // even if a vanished parent thread held libc's allocator lock at fork()):
    // chain any vanished siblings that still hold buffered `specialBuf` entries
    // onto `helixHeap.forkPendingSpecialThreads` (reusing `t->next`), and keep
    // `self->specialBuf` intact for in-place fork healing + first-STW flush.
    if (helixHeap.initialized) {
        MutatorThread *pendingHead = helixHeap.forkPendingSpecialThreads;
        MutatorThread *cur = helixMutatorThreads;
        while (cur != NULL) {
            MutatorThread *next = cur->next;
            if (cur != self) {
                uint32_t cnt = cur->specialBufCount;
                if (cnt > HELIX_MUTATOR_SPECIAL_BUF_CAP) {
                    cnt = HELIX_MUTATOR_SPECIAL_BUF_CAP;
                    cur->specialBufCount = cnt;
                }
                if (cnt > 0U) {
                    cur->next = pendingHead;
                    pendingHead = cur;
                }
            }
            cur = next;
        }
        helixHeap.forkPendingSpecialThreads = pendingHead;
    }
    if (self != NULL) {
        self->next = NULL;
        self->satb.count = 0;
        self->stackRootFrames = NULL;
        self->stackRootShadowDepth = 0U;
        atomic_store_explicit(&self->satbHasPending, 0U, memory_order_relaxed);
        atomic_store_explicit(&self->satbAckEpoch, 0U, memory_order_relaxed);
        self->oldLvbBuf.count = 0;
        self->youngLvbBuf.count = 0;
        self->lvbPendingMask = 0U;
        self->specialSpareChunk = NULL;
        self->tlabSampleEnd = 0U;
        self->tlabSampleLastCursor = 0U;
        self->activeSlowAllocDeadlineNs = 0ULL;
        uint32_t savedSpecCount = self->specialBufCount;
        if (savedSpecCount > HELIX_MUTATOR_SPECIAL_BUF_CAP) {
            savedSpecCount = HELIX_MUTATOR_SPECIAL_BUF_CAP;
        }
        self->specialBufCount = 0U;
        HelixMutatorThread_RetireBuffers(self);
        self->specialBufCount = savedSpecCount;
        atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_relaxed);
#if defined(HELIX_WM_SUPPORTED)
        HelixWm_AfterForkChild(self);
#endif
#ifdef HELIX_WAKEUP_CONDVAR
        self->wakeupPending = false;
        pthread_mutex_init(&self->wakeupLock, NULL);
        pthread_cond_init(&self->wakeupCond, NULL);
        self->wakeupInitialized = true;
#endif
        helixMutatorThreads = self;
    } else {
        helixMutatorThreads = NULL;
    }
    atomic_store_explicit(&g_helixFootprintCur[HELIX_FOOTPRINT_MUTATOR_NODES],
                          self != NULL ? (uint64_t)sizeof(MutatorThread) : 0ULL,
                          memory_order_release);
    atomic_store_explicit(&g_helixFootprintThreadStackBytes,
                          self != NULL ? (uint64_t)self->stackReservedBytes
                                       : 0ULL,
                          memory_order_release);
    helix_resetWorkerPlabs(&helixHeap);
}

#ifdef HELIX_WAKEUP_CONDVAR
static bool HelixMutatorThread_InitWakeup(MutatorThread *self) {
    self->wakeupPending = false;
    self->wakeupInitialized = false;
    if (pthread_mutex_init(&self->wakeupLock, NULL) != 0)
        return false;
    if (pthread_cond_init(&self->wakeupCond, NULL) != 0) {
        pthread_mutex_destroy(&self->wakeupLock);
        return false;
    }
    self->wakeupInitialized = true;
    return true;
}
#endif

static size_t helixProbeCurrentThreadStackBytes(void) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    return 0U;
#elif defined(__APPLE__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    return pthread_get_stacksize_np(pthread_self());
#elif defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
#if !defined(__GLIBC__)
    // On musl libc, calling `pthread_getattr_np` on the main thread probes the
    // stack downward page-by-page with `mremap()`, which stalls under user-mode
    // emulation or unlimited `RLIMIT_STACK`. Read `RLIMIT_STACK` on the main
    // thread and reserve `pthread_getattr_np` for non-main threads (where musl
    // returns the thread's recorded stack size in O(1)).
#ifdef __NR_gettid
    bool isMainThread = ((pid_t)syscall(__NR_gettid) == getpid());
#else
    bool isMainThread = true;
#endif
    if (isMainThread) {
        struct rlimit rl;
        if (getrlimit(RLIMIT_STACK, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY &&
            rl.rlim_cur > 0) {
            uint64_t cur = (uint64_t)rl.rlim_cur;
            const uint64_t maxReasonableStack = (uint64_t)64U << 20;
            if (cur > maxReasonableStack) {
                cur = maxReasonableStack;
            }
            return (size_t)cur;
        }
        return (size_t)8U << 20;
    }
#endif
    size_t sz = 0U;
    pthread_attr_t attr;
    if (pthread_getattr_np(pthread_self(), &attr) == 0) {
        if (pthread_attr_getstacksize(&attr, &sz) != 0) {
            sz = 0U;
        }
        pthread_attr_destroy(&attr);
    }
    const size_t maxReasonableStack = (size_t)64U << 20;
    if (sz > maxReasonableStack) {
        // Under `ulimit -s unlimited`, glibc `pthread_getattr_np` on the main
        // thread reports the entire virtual address gap below `[stack]` (tens
        // of TiB on 64-bit Linux). Clamp consistently with the musl path above.
        struct rlimit rl;
        if (getrlimit(RLIMIT_STACK, &rl) == 0 && rl.rlim_cur == RLIM_INFINITY) {
            sz = (size_t)8U << 20;
        } else {
            sz = maxReasonableStack;
        }
    }
    return sz;
#elif defined(_WIN32)
    volatile char stackProbe = 0;
    MEMORY_BASIC_INFORMATION mbi;
    memset(&mbi, 0, sizeof(mbi));
    if (VirtualQuery((LPCVOID)&stackProbe, &mbi, sizeof(mbi)) == sizeof(mbi) &&
        mbi.AllocationBase != NULL) {
        PVOID allocBase = mbi.AllocationBase;
        uintptr_t curAddr = (uintptr_t)allocBase;
        size_t totalReserved = 0U;
        for (int step = 0; step < 64; step++) {
            MEMORY_BASIC_INFORMATION seg;
            memset(&seg, 0, sizeof(seg));
            if (VirtualQuery((LPCVOID)curAddr, &seg, sizeof(seg)) !=
                    sizeof(seg) ||
                seg.AllocationBase != allocBase || seg.RegionSize == 0U) {
                break;
            }
            if ((size_t)seg.RegionSize > (SIZE_MAX - totalReserved)) {
                totalReserved = SIZE_MAX;
                break;
            }
            totalReserved += (size_t)seg.RegionSize;
            if ((uintptr_t)seg.RegionSize > (UINTPTR_MAX - curAddr)) {
                break;
            }
            curAddr += (uintptr_t)seg.RegionSize;
        }
        return totalReserved;
    }
    return 0U;
#else
    return 0U;
#endif
}

static void HelixMutatorThread_Dispose(MutatorThread *self) {
#ifdef _WIN32
    if (self->threadHandle != NULL)
        CloseHandle(self->threadHandle);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (self->wakeupEvent != NULL)
        CloseHandle(self->wakeupEvent);
#endif
#endif
#ifdef HELIX_WAKEUP_CONDVAR
    if (self->wakeupInitialized) {
        pthread_cond_destroy(&self->wakeupCond);
        pthread_mutex_destroy(&self->wakeupLock);
    }
#endif
    HelixFootprint_SubThreadStackBytes(self->stackReservedBytes);
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_Destroy(self);
#endif
    HelixFootprint_AlignedFree(HELIX_FOOTPRINT_MUTATOR_NODES, self,
                               sizeof(MutatorThread));
}

void HelixMutatorThread_FlushTlabMetrics(MutatorThread *thread) {
    if (thread == NULL)
        return;
    uintptr_t start =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    if (UNLIKELY(HelixAllocProfile_IsEnabled())) {
        HelixAllocProfile_AccountTlabProgress(thread, cur);
    }
    uint64_t delta =
        (start != 0 && cur > start) ? (uint64_t)(cur - start) : 0ULL;
    // Clear spanStart before updating cursor & allocatedBytes so concurrent
    // racy metric readers never double-count or observe negative deltas.
    __atomic_store_n(&thread->tlab.spanStart, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->tlab.cursor, 0, __ATOMIC_RELAXED);
    thread->tlab.limit = 0;
    thread->tlabSampleEnd = 0U;
    thread->tlabSampleLastCursor = 0U;
#if GC_METRICS_ENABLED
    if (delta > 0ULL) {
        uint64_t prev =
            atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
        atomic_store_explicit(&thread->allocatedBytes, prev + delta,
                              memory_order_relaxed);
    }
#else
    (void)delta;
#endif
}

void HelixMutatorThread_FlushRawPtrLabMetrics(MutatorThread *thread) {
    if (thread == NULL)
        return;
    uintptr_t start =
        __atomic_load_n(&thread->rawPtrLab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur =
        __atomic_load_n(&thread->rawPtrLab.cursor, __ATOMIC_RELAXED);
    uint64_t delta =
        (start != 0 && cur > start) ? (uint64_t)(cur - start) : 0ULL;
    // Clear spanStart before updating cursor & allocatedBytes so concurrent
    // racy metric readers never double-count or observe negative deltas.
    __atomic_store_n(&thread->rawPtrLab.spanStart, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->rawPtrLab.cursor, 0, __ATOMIC_RELAXED);
    thread->rawPtrLab.limit = 0;
#if GC_METRICS_ENABLED
    if (delta > 0ULL) {
        uint64_t prev =
            atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
        atomic_store_explicit(&thread->allocatedBytes, prev + delta,
                              memory_order_relaxed);
    }
#else
    (void)delta;
#endif
}

void HelixMutatorThread_RetireRawPtrLab(MutatorThread *thread) {
    if (thread == NULL)
        return;
    uintptr_t cur =
        __atomic_load_n(&thread->rawPtrLab.cursor, __ATOMIC_RELAXED);
    uintptr_t lim = thread->rawPtrLab.limit;
    uint32_t rId = thread->rawPtrLab.regionId;
    HelixMutatorThread_FlushRawPtrLabMetrics(thread);
    thread->rawPtrLab.regionId = UINT32_MAX;
    thread->rawPtrLab.nextPlabSize = 0;
    // Pass a stack-local snapshot to `HelixHeap_RetirePlab` so we never write
    // `thread->rawPtrLab.{cursor,spanStart}` non-atomically while concurrent
    // metric queries (`HelixMutatorThread_AllocatedBytesRacy`) read them.
    if (helixHeap.initialized && rId != UINT32_MAX && cur != 0U && cur < lim) {
        HelixAllocBuffer tmp = {cur, lim, 0U, rId, 0U};
        HelixHeap_RetirePlab(&helixHeap, &tmp);
    }
}

void HelixMutatorThread_FlushLeafTlabMetrics(MutatorThread *thread) {
    if (thread == NULL)
        return;
    uintptr_t start =
        __atomic_load_n(&thread->leafTlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->leafTlab.cursor, __ATOMIC_RELAXED);
    uint64_t delta =
        (start != 0 && cur > start) ? (uint64_t)(cur - start) : 0ULL;
    // Clear spanStart before updating cursor & allocatedBytes so concurrent
    // racy metric readers never double-count or observe negative deltas.
    __atomic_store_n(&thread->leafTlab.spanStart, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->leafTlab.cursor, 0, __ATOMIC_RELAXED);
    thread->leafTlab.limit = 0;
#if GC_METRICS_ENABLED
    if (delta > 0ULL) {
        uint64_t prev =
            atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
        atomic_store_explicit(&thread->allocatedBytes, prev + delta,
                              memory_order_relaxed);
    }
#else
    (void)delta;
#endif
}

void HelixMutatorThread_RetireLeafTlab(MutatorThread *thread) {
    if (thread == NULL)
        return;
    uintptr_t start =
        __atomic_load_n(&thread->leafTlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->leafTlab.cursor, __ATOMIC_RELAXED);
    uintptr_t lim = thread->leafTlab.limit;
    uint32_t rId = thread->leafTlab.regionId;
    HelixMutatorThread_FlushLeafTlabMetrics(thread);
    thread->leafTlab.regionId = UINT32_MAX;
    // Return only strictly-used slice tails (`cur > start`) so the 512B-aligned
    // `allocBitmap` anchor bit at `start` stays strictly below `r->top` on
    // `HELIX_BM_ANCHORS_ONLY` Young `LEAF` regions, using a stack-local buffer
    // to stay TSan-clean with `HelixMutatorThread_AllocatedBytesRacy`.
    if (helixHeap.initialized && rId != UINT32_MAX && start != 0U &&
        cur > start && cur < lim) {
        HelixAllocBuffer tmp = {cur, lim, 0U, rId, 0U};
        HelixHeap_RetirePlab(&helixHeap, &tmp);
    }
}

// Advance an active TLAB cursor to the next `alignment`-byte (512B card &
// allocBitmap-word) boundary inside STW without retiring the TLAB slice or
// abandoning its Young region. Flushes exact pre-padding bytes into
// allocatedBytes so alignment padding is never charged to allocation metrics.
uintptr_t HelixMutatorThread_AlignTlabForSnapshot(MutatorThread *thread,
                                                  size_t alignment) {
    if (thread == NULL || thread->tlab.regionId == UINT32_MAX)
        return 0;
    if (UNLIKELY(thread->tlabSampleEnd > thread->tlab.limit)) {
        thread->tlab.limit = thread->tlabSampleEnd;
        thread->tlabSampleEnd = 0U;
    }
    uintptr_t start =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    if (UNLIKELY(HelixAllocProfile_IsEnabled())) {
        HelixAllocProfile_AccountTlabProgress(thread, cur);
    }
    uintptr_t limit = thread->tlab.limit;
    uint64_t delta =
        (start != 0 && cur > start) ? (uint64_t)(cur - start) : 0ULL;
    uintptr_t aligned = cur != 0 ? Helix_AlignUp(cur, alignment) : 0;
    if (aligned > limit)
        aligned = limit;
    __atomic_store_n(&thread->tlab.spanStart, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->tlab.cursor, aligned, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->tlab.spanStart, aligned, __ATOMIC_RELAXED);
    thread->tlabSampleLastCursor = aligned;
    if (aligned != 0 && aligned < limit) {
        // Record a fresh 512B-aligned TLAB slice anchor after the zeroed
        // alignment gap so Young-region linear walks resume cleanly here.
        HelixBitmap_SetExclusiveRelaxed(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, aligned));
        if (UNLIKELY(HelixAllocProfile_IsEnabled())) {
            HelixAllocProfile_ClampFreshTlab(thread);
        }
        if (UNLIKELY(atomic_load_explicit(&helixHeap.nocacheEnabled,
                                          memory_order_relaxed)) &&
            thread->tlab.limit > thread->tlab.cursor) {
            if (thread->tlabSampleEnd < thread->tlab.limit) {
                thread->tlabSampleEnd = thread->tlab.limit;
            }
            thread->tlab.limit = thread->tlab.cursor;
        }
    }
#if GC_METRICS_ENABLED
    if (delta > 0ULL) {
        uint64_t prev =
            atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
        atomic_store_explicit(&thread->allocatedBytes, prev + delta,
                              memory_order_relaxed);
    }
#else
    (void)delta;
#endif
    return aligned;
}

uint64_t HelixMutatorThread_AllocatedBytesExact(const MutatorThread *thread) {
    if (thread == NULL)
        return 0ULL;
    uintptr_t start = thread->tlab.spanStart;
    uintptr_t cur = thread->tlab.cursor;
    uintptr_t rawStart = thread->rawPtrLab.spanStart;
    uintptr_t rawCur = thread->rawPtrLab.cursor;
    uintptr_t leafStart = thread->leafTlab.spanStart;
    uintptr_t leafCur = thread->leafTlab.cursor;
    uint64_t counted =
        atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
    if (start != 0 && cur > start) {
        counted += (uint64_t)(cur - start);
    }
    if (rawStart != 0 && rawCur > rawStart) {
        counted += (uint64_t)(rawCur - rawStart);
    }
    if (leafStart != 0 && leafCur > leafStart) {
        counted += (uint64_t)(leafCur - leafStart);
    }
    return counted;
}

uint64_t HelixMutatorThread_AllocatedBytesRacy(const MutatorThread *thread) {
    if (thread == NULL)
        return 0ULL;
    uintptr_t start =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    uintptr_t rawStart =
        __atomic_load_n(&thread->rawPtrLab.spanStart, __ATOMIC_RELAXED);
    uintptr_t rawCur =
        __atomic_load_n(&thread->rawPtrLab.cursor, __ATOMIC_RELAXED);
    uintptr_t leafStart =
        __atomic_load_n(&thread->leafTlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t leafCur =
        __atomic_load_n(&thread->leafTlab.cursor, __ATOMIC_RELAXED);
    uint64_t counted =
        atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
    if (start != 0 && cur >= start &&
        (size_t)(cur - start) <= helixHeap.regionSize) {
        counted += (uint64_t)(cur - start);
    }
    if (rawStart != 0 && rawCur >= rawStart &&
        (size_t)(rawCur - rawStart) <= helixHeap.regionSize) {
        counted += (uint64_t)(rawCur - rawStart);
    }
    if (leafStart != 0 && leafCur >= leafStart &&
        (size_t)(leafCur - leafStart) <= helixHeap.regionSize) {
        counted += (uint64_t)(leafCur - leafStart);
    }
    return counted;
}

void HelixMutatorThread_RetireBuffersEx(MutatorThread *thread,
                                        bool clearActiveYoungPool) {
    if (thread == NULL)
        return;
    uint32_t oldRegionId = thread->tlab.regionId;
    uintptr_t spanStart =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    uintptr_t lim = UNLIKELY(thread->tlabSampleEnd > thread->tlab.limit)
                        ? thread->tlabSampleEnd
                        : thread->tlab.limit;
    if (oldRegionId != UINT32_MAX && lim > spanStart) {
        size_t cap = (size_t)(lim - spanStart);
        size_t used = cur > spanStart ? (size_t)(cur - spanStart) : 0U;
        // Halve adaptive TLAB size for idle/cooling threads (<50% TLAB
        // utilization in this cycle) while preserving hot TLAB sizing for
        // active carrier threads.
        if (used * 2U < cap) {
            thread->tlab.nextPlabSize >>= 1;
        }
    } else if (oldRegionId == UINT32_MAX) {
        thread->tlab.nextPlabSize >>= 1;
    }
    uint32_t oldRawRegionId = thread->rawPtrLab.regionId;
    uint32_t oldLeafRegionId = thread->leafTlab.regionId;
    uintptr_t leafSpanStart =
        __atomic_load_n(&thread->leafTlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t leafCur =
        __atomic_load_n(&thread->leafTlab.cursor, __ATOMIC_RELAXED);
    uintptr_t leafLim = thread->leafTlab.limit;
    if (oldLeafRegionId != UINT32_MAX && leafLim > leafSpanStart) {
        size_t lCap = (size_t)(leafLim - leafSpanStart);
        size_t lUsed =
            leafCur > leafSpanStart ? (size_t)(leafCur - leafSpanStart) : 0U;
        if (lUsed * 2U < lCap) {
            thread->leafTlab.nextPlabSize >>= 1;
        }
    } else if (oldLeafRegionId == UINT32_MAX) {
        thread->leafTlab.nextPlabSize >>= 1;
    }
    HelixMutatorThread_FlushTlabMetrics(thread);
    thread->tlab.regionId = UINT32_MAX;
    HelixMutatorThread_RetireRawPtrLab(thread);
    HelixMutatorThread_RetireLeafTlab(thread);
    if (clearActiveYoungPool) {
        if (oldRegionId != UINT32_MAX) {
            HelixActivePool_ClearRegion(&helixHeap.activeYoungPool,
                                        oldRegionId);
        }
        if (oldRawRegionId != UINT32_MAX) {
            HelixActivePool_ClearRegion(&helixHeap.activeRawPtrPool,
                                        oldRawRegionId);
        }
        if (oldLeafRegionId != UINT32_MAX) {
            HelixActivePool_ClearRegion(&helixHeap.activeYoungLeafPool,
                                        oldLeafRegionId);
        }
    }
    if (helixHeap.initialized) {
        for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
            HelixHeap_RetirePlab(&helixHeap, &thread->youngCopyPlabs.byAge[a]);
        }
        HelixHeap_RetirePlab(&helixHeap, &thread->oldCopyPlab);
        HelixHeap_RetirePlab(&helixHeap, &thread->oldLeafCopyPlab);
        if (thread->specialBufCount > 0U) {
            if (!HelixHeap_RegisterSpecialObjectBatch(
                    &helixHeap, thread->specialBuf, thread->specialBufCount,
                    true)) {
                GC_LOG_ERROR(
                    "Helix GC: fatal OOM flushing specialBuf on retire");
                abort();
            }
            thread->specialBufCount = 0U;
        }
    } else {
        // !helixHeap.initialized: heap not yet initialized or already shut
        // down.
        thread->specialBufCount = 0U;
        for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
            thread->youngCopyPlabs.byAge[a].cursor = 0;
            thread->youngCopyPlabs.byAge[a].limit = 0;
            thread->youngCopyPlabs.byAge[a].spanStart = 0;
            thread->youngCopyPlabs.byAge[a].regionId = UINT32_MAX;
            thread->youngCopyPlabs.byAge[a].nextPlabSize = 0;
        }
        thread->oldCopyPlab.cursor = 0;
        thread->oldCopyPlab.limit = 0;
        thread->oldCopyPlab.spanStart = 0;
        thread->oldCopyPlab.regionId = UINT32_MAX;
        thread->oldCopyPlab.nextPlabSize = 0;
        thread->oldLeafCopyPlab.cursor = 0;
        thread->oldLeafCopyPlab.limit = 0;
        thread->oldLeafCopyPlab.spanStart = 0;
        thread->oldLeafCopyPlab.regionId = UINT32_MAX;
        thread->oldLeafCopyPlab.nextPlabSize = 0;
        __atomic_store_n(&thread->rawPtrLab.cursor, 0, __ATOMIC_RELAXED);
        thread->rawPtrLab.limit = 0;
        __atomic_store_n(&thread->rawPtrLab.spanStart, 0, __ATOMIC_RELAXED);
        thread->rawPtrLab.regionId = UINT32_MAX;
        thread->rawPtrLab.nextPlabSize = 0;
        __atomic_store_n(&thread->leafTlab.cursor, 0, __ATOMIC_RELAXED);
        thread->leafTlab.limit = 0;
        __atomic_store_n(&thread->leafTlab.spanStart, 0, __ATOMIC_RELAXED);
        thread->leafTlab.regionId = UINT32_MAX;
        thread->leafTlab.nextPlabSize = 0;
    }
}

void HelixMutatorThread_RetireBuffers(MutatorThread *thread) {
    HelixMutatorThread_RetireBuffersEx(thread, true);
}

static void HelixMutatorThread_AddToList(MutatorThread *self) {
    HelixMutatorThreads_LockWrite();
    self->next = helixMutatorThreads;
    helixMutatorThreads = self;
    HelixMutatorThreads_UnlockWrite();
}

static void HelixMutatorThread_RemoveFromList(MutatorThread *self) {
    HelixMutatorThreads_LockWrite();
    // Flush any remaining thread-local `specialBuf` entries under
    // `mutatorThreadsLock` write exclusivity BEFORE unlinking `self` so STW
    // (`mutatorThreadsLock` read -> `specialObjectsLock`) cannot race with
    // thread exit even if `self` entered `HelixMutatorThread_Delete` already
    // `Unmanaged` (identical lock order: `mutatorThreadsLock ->
    // specialObjectsLock`).
    if (helixHeap.initialized && self->specialBufCount > 0U) {
        if (!HelixHeap_RegisterSpecialObjectBatch(
                &helixHeap, self->specialBuf, self->specialBufCount, false)) {
            GC_LOG_ERROR(
                "Helix GC: fatal OOM flushing specialBuf on thread delete");
            abort();
        }
        self->specialBufCount = 0U;
    }
    if (self->specialSpareChunk != NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                            self->specialSpareChunk, sizeof(HelixSpecialChunk));
        self->specialSpareChunk = NULL;
    }
    MutatorThread **link = &helixMutatorThreads;
    while (*link != NULL) {
        if (*link == self) {
            *link = self->next;
            self->next = NULL;
            break;
        }
        link = &(*link)->next;
    }
    uint64_t bytes =
        atomic_load_explicit(&self->allocatedBytes, memory_order_relaxed);
    atomic_fetch_add_explicit(&helixExitedAllocatedBytes, bytes,
                              memory_order_relaxed);
    HelixMutatorThreads_UnlockWrite();
}

NOINLINE bool HelixMutatorThread_Register(word_t **stackBottom) {
    if (helixIsInternalGCThread) {
        assert(false &&
               "Internal Helix GC thread must never register as MutatorThread");
        return false;
    }
    if (currentMutatorThread != NULL)
        return false;
    MutatorThread *self = (MutatorThread *)HelixFootprint_AlignedCalloc(
        HELIX_FOOTPRINT_MUTATOR_NODES, HelixFootprint_RuntimeCacheLineSize(),
        sizeof(MutatorThread));
    if (self == NULL)
        return false;
    self->stackReservedBytes = helixProbeCurrentThreadStackBytes();
    HelixFootprint_AddThreadStackBytes(self->stackReservedBytes);
    self->allocDeadlineContext = helixUnattachedAllocDeadlineCtx;
    helixUnattachedAllocDeadlineCtx = 0ULL;
    HelixMutator_SetCurrent(self);
    self->threadInfo = &currentThreadInfo;
    scalanative_tls_gc_slots(self->tlsSlots);
    stackBottom = (word_t **)AsanFakeStack_onRealStack((void *)stackBottom);
    self->stackBottom = stackBottom;
    HelixMutatorThread_RetireBuffers(self);

#ifdef _WIN32
    HANDLE cur = GetCurrentThread();
    HANDLE proc = GetCurrentProcess();
    if (!DuplicateHandle(proc, cur, proc, &self->threadHandle, 0, FALSE,
                         DUPLICATE_SAME_ACCESS)) {
        goto failure;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    self->wakeupEvent = CreateEvent(NULL, false, false, NULL);
    if (self->wakeupEvent == NULL)
        goto failure;
    atomic_store_explicit(&self->parkedCpu, -1, memory_order_relaxed);
#endif
#elif defined(SCALANATIVE_MULTITHREADING_ENABLED)
    self->thread = pthread_self();
#ifdef __linux__
    self->kernelThreadId = (pid_t)syscall(SYS_gettid);
#endif
#endif

#ifdef HELIX_WAKEUP_CONDVAR
    if (!HelixMutatorThread_InitWakeup(self))
        goto failure;
#endif

    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_relaxed);
    HelixMutatorThread_CaptureAsanFakeStack(self);
    atomic_store_explicit(&self->stackTop, (intptr_t)stackBottom,
                          memory_order_relaxed);
    atomic_store_explicit(&self->gcEntryStackTop, 0, memory_order_relaxed);
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_Init(self);
#endif
    atomic_store_explicit(&self->isWaiting, false, memory_order_relaxed);
    atomic_store_explicit(&self->inHost, false, memory_order_relaxed);
    self->lvbPendingMask = 0U;
    atomic_store_explicit(&self->allocatedBytes, 0, memory_order_relaxed);
    uint32_t initSatbEpoch =
        helixHeap.initialized
            ? atomic_load_explicit(&helixHeap.satbHandshakeEpoch,
                                   memory_order_relaxed)
            : 0U;
    atomic_store_explicit(&self->satbAckEpoch, initSatbEpoch,
                          memory_order_relaxed);
    atomic_store_explicit(&self->satbHasPending, 0U, memory_order_relaxed);

    HelixMutatorThread_AddToList(self);
    return true;

#if defined(_WIN32) || defined(HELIX_WAKEUP_CONDVAR)
failure:
    HelixMutator_SetCurrent(NULL);
    HelixMutatorThread_Dispose(self);
    return false;
#endif
}

bool HelixMutatorThread_Init(word_t **stackBottom) {
    if (!HelixMutatorThread_Register(stackBottom))
        return false;
    HelixMutatorThread_Admit(currentMutatorThread);
    return true;
}

static void helixMutatorThreadAdmitImpl(MutatorThread *self) {
    if (self == NULL)
        return;
    bool inHost = atomic_load_explicit(&self->inHost, memory_order_acquire);
    if (!inHost && atomic_load_explicit(&self->state, memory_order_acquire) ==
                       GC_MutatorThreadState_Managed) {
        return;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Lock-free admission fast path (PR #5766): avoid mutatorThreadsLock
    // contention on every @blocking I/O return when no STW is stopping threads.
    // HelixSynchronizer_AsymmetricFastBarrier() (Linux atomic_signal_fence
    // paired with MEMBARRIER_CMD_PRIVATE_EXPEDITED in acquireCommonLocked, or
    // symmetric seq_cst fence fallback) enforces Dekker ordering: either the
    // collector observes `tagged`/`0` (!IsAtSafepoint) and waits, or we observe
    // `HelixSynchronizer_stopThreads == true` and fall back to the lifecycle
    // write lock while keeping our published `stackTop` intact. Threads with
    // `inHost == true` bypass this fast path and always take LockWrite().
    if (!inHost) {
        // Signal-reentrant lock-free Admit (#5834) paired with Helix's
        // AsymmetricFastBarrier (Linux membarrier):
        // - CAS(seen -> tagged) avoids clobbering a deeper stack snapshot left
        //   by an async signal handler that arrived before we wrote the tag.
        // - Publishing `state = Managed` BEFORE CAS(tagged -> 0) guarantees
        //   that a signal handler arriving in between runs as Managed code and
        //   replaces `tagged` with its own snapshot at a safepoint; if that
        //   happens, CAS(tagged -> 0) fails with `expected != 0`, we restore
        //   `state = Unmanaged` ONLY if `stackTop` is still non-zero (never
        //   clobbering a second signal's Managed/stackTop==0 commit), and fall
        //   back to mutatorThreadsLock.
        // - CRITICAL AB-BA DEADLOCK INVARIANT: never enter LockWrite() while
        //   `!IsAtSafepoint(self)` (a coordinator holding LockRead() would wait
        //   forever for IsAtSafepoint(self)). If a nested signal handler
        //   already committed `state == Managed && stackTop == 0`, return
        //   immediately without locking; if `!IsAtSafepoint(self)` while still
        //   Unmanaged, publish an untagged safepoint snapshot BEFORE locking.
        // Bounded lock-free STW-wait retry cap before falling back to
        // `HelixMutatorThreads_LockWrite()` under extreme rapid STW churn.
        enum { HELIX_ADMIT_FAST_MAX_RETRIES = 8U };
        for (uint32_t admitAttempt = 0U;
             admitAttempt < HELIX_ADMIT_FAST_MAX_RETRIES; admitAttempt++) {
            bool rolledBackForStw = false;
            intptr_t seen =
                atomic_load_explicit(&self->stackTop, memory_order_relaxed);
            intptr_t top = seen & ~HELIX_MUTATOR_ADMITTING_TAG;
            intptr_t tagged = top | HELIX_MUTATOR_ADMITTING_TAG;
#if HELIX_ADMIT_CAS_IMPLIES_SEQ_CST
            if (top != 0 && atomic_compare_exchange_strong_explicit(
                                &self->stackTop, &seen, tagged,
                                memory_order_seq_cst, memory_order_relaxed)) {
                if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                          memory_order_seq_cst)) {
#else
            if (top != 0 && atomic_compare_exchange_strong_explicit(
                                &self->stackTop, &seen, tagged,
                                memory_order_relaxed, memory_order_relaxed)) {
                HelixSynchronizer_AsymmetricFastBarrier();
                if (!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                          memory_order_acquire)) {
#endif
                    atomic_store_explicit(&self->state,
                                          GC_MutatorThreadState_Managed,
                                          memory_order_release);
                    intptr_t expected = tagged;
                    // expected == 0: a signal handler passed a safepoint and
                    // re-admitted cleanly to Managed.
                    if (atomic_compare_exchange_strong_explicit(
                            &self->stackTop, &expected, 0, memory_order_relaxed,
                            memory_order_relaxed) ||
                        expected == 0) {
                        return;
                    }
                    // A signal handler replaced `tagged` with its own untagged
                    // Unmanaged snapshot (`expected != 0`): only restore
                    // `state = Unmanaged` if a subsequent signal has not
                    // already committed `stackTop == 0` (Managed).
                    if (atomic_load_explicit(&self->stackTop,
                                             memory_order_acquire) == 0 &&
                        atomic_load_explicit(&self->state,
                                             memory_order_acquire) ==
                            GC_MutatorThreadState_Managed) {
                        return;
                    }
                    GC_MutatorThreadState managedState =
                        GC_MutatorThreadState_Managed;
                    if (atomic_compare_exchange_strong_explicit(
                            &self->state, &managedState,
                            GC_MutatorThreadState_Unmanaged,
                            memory_order_release, memory_order_acquire)) {
                        atomic_thread_fence(memory_order_seq_cst);
                        if (HelixMutatorThread_IsAtSafepoint(self) &&
                            UNLIKELY(atomic_load_explicit(
                                &HelixSynchronizer_ttspActive,
                                memory_order_relaxed))) {
                            HelixSynchronizer_NotifyMutatorSafepoint(self);
                        }
                    }
                } else {
                    intptr_t rollbackExpected = tagged;
                    if (!atomic_compare_exchange_strong_explicit(
                            &self->stackTop, &rollbackExpected, top,
                            memory_order_release, memory_order_acquire)) {
                        // Rollback CAS failed: if a signal handler already
                        // committed `stackTop == 0 && state == Managed`, return
                        // immediately (must NEVER enter LockWrite() while
                        // !IsAtSafepoint!).
                        if (rollbackExpected == 0 &&
                            atomic_load_explicit(&self->state,
                                                 memory_order_acquire) ==
                                GC_MutatorThreadState_Managed) {
                            return;
                        }
                    } else {
                        rolledBackForStw = true;
                        // Full Fsc Dekker pair with `acquireCommonLocked`'s
                        // `store(g_helixTtspTarget) + fence(seq_cst) ->
                        // IsAtSafepoint` check (verified under RC11 & ARMv8 by
                        // `ttsp_target_wake_dpor.c`).
                        atomic_thread_fence(memory_order_seq_cst);
                        if (HelixMutatorThread_IsAtSafepoint(self) &&
                            UNLIKELY(atomic_load_explicit(
                                &HelixSynchronizer_ttspActive,
                                memory_order_relaxed))) {
                            HelixSynchronizer_NotifyMutatorSafepoint(self);
                        }
                    }
                }
            }
            // Final pre-lock deadlock guard: if a nested signal handler
            // admitted this thread (`state == Managed && stackTop == 0`),
            // return without taking LockWrite(); otherwise ensure a valid
            // untagged safepoint snapshot is published before waiting.
            if (atomic_load_explicit(&self->stackTop, memory_order_acquire) ==
                    0 &&
                atomic_load_explicit(&self->state, memory_order_acquire) ==
                    GC_MutatorThreadState_Managed) {
                return;
            }
            if (!HelixMutatorThread_IsAtSafepoint(self)) {
                HelixMutatorThread_SwitchState(self,
                                               GC_MutatorThreadState_Unmanaged);
            }
            if (!rolledBackForStw ||
                admitAttempt + 1U >= HELIX_ADMIT_FAST_MAX_RETRIES) {
                break;
            }
            // Wait for STW completion on the lock-free futex/os_sync/condvar
            // resumption path instead of queueing exclusive writers on
            // `mutatorThreadsLock`, then retry the lock-free Admit fast path.
            HelixSynchronizer_WaitWhileStopped(self);
        }
    }

    HelixMutatorThreads_LockWrite();
    while (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_acquire)) {
        HelixMutatorThreads_UnlockWrite();
        Helix_MicroYield();
        HelixMutatorThreads_LockWrite();
    }
    atomic_store_explicit(&self->inHost, false, memory_order_release);
    HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
    HelixMutatorThreads_UnlockWrite();
#else
    atomic_store_explicit(&self->inHost, false, memory_order_release);
    HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
#endif
}

void HelixMutatorThread_Admit(MutatorThread *self) {
    if (self == NULL)
        return;
    helixMutatorThreadAdmitImpl(self);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    atomic_store_explicit(&self->unmanagedEntrySlot, 0, memory_order_release);
#endif
}

#ifndef SCALANATIVE_MULTITHREADING_ENABLED
bool HelixMutatorThread_Rebind(word_t **stackBottom, ThreadInfo *info) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL) {
        if (helixMutatorThreads != NULL) {
            self = helixMutatorThreads;
            HelixMutator_SetCurrent(self);
        } else {
            return HelixMutatorThread_Register(stackBottom);
        }
    }
    stackBottom = (word_t **)AsanFakeStack_onRealStack((void *)stackBottom);
    self->stackBottom = stackBottom;
    self->threadInfo = info;
    atomic_store_explicit(&self->inHost, false, memory_order_release);
    HelixMutatorThread_CaptureAsanFakeStack(self);
    atomic_store_explicit(&self->stackTop, (intptr_t)stackBottom,
                          memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    return true;
}

void HelixMutatorThread_SuspendContext(MutatorThread *self) {
    if (self == NULL)
        return;
    atomic_store_explicit(&self->inHost, true, memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    self->threadInfo = NULL;
    HelixMutator_SetCurrent(NULL);
}
#endif

void HelixMutatorThread_Delete(MutatorThread *self) {
    if (self == NULL)
        return;
    HelixMutatorThread_FlushTlabMetrics(self);
    HelixMutatorThread_RetireRawPtrLab(self);
    HelixMutatorThread_RetireLeafTlab(self);
    HelixBarrier_FlushMutatorSatb(&helixHeap, self);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, self);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, self);
#if defined(HELIX_WM_SUPPORTED)
    HelixWm_Forget(self); // no frame is left
#endif
    HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    HelixMutatorThread_RemoveFromList(self);
    if (currentMutatorThread == self) {
        HelixMutator_SetCurrent(NULL);
    }
    HelixMutatorThread_Dispose(self);
    HelixLockdep_AssertNoLocksHeld("HelixMutatorThread_Delete");
}

// Must stay NOINLINE so LTO never hoists `&sp` above caller register spill
// slots in inlined allocation / safepoint frames (matches
// MutatorThread_approximateStackTop in immix_commix/MutatorThread.c).
NOINLINE static intptr_t helixApproximateStackTop(void) {
#ifdef _MSC_VER
    uintptr_t sp = (uintptr_t)_AddressOfReturnAddress();
#else
    uintptr_t sp = (uintptr_t)__builtin_frame_address(0);
#endif
    assert(((intptr_t)sp & HELIX_MUTATOR_ADMITTING_TAG) == 0);
    return (intptr_t)sp;
}

NOINLINE void HelixMutatorThread_SwitchState(MutatorThread *self,
                                             GC_MutatorThreadState newState) {
    if (self == NULL)
        return;
    if (newState == GC_MutatorThreadState_Unmanaged) {
        SpillCalleeSavedRegisters();
        RegistersCapture(self->registersBuffer);
        intptr_t top = helixApproximateStackTop();
        HelixMutatorThread_CaptureAsanFakeStack(self);
        atomic_store_explicit(&self->stackTop, top, memory_order_release);
        atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                              memory_order_release);
        // Full Fsc Dekker fence ordering BOTH `stackTop` and `state` stores
        // ahead of `HelixSynchronizer_ttspActive` load (paired with
        // coordinator's `store(ttspActive/g_helixTtspTarget) + fence(seq_cst)
        // -> IsAtSafepoint`, verified under RC11 & ARMv8 by
        // `ttsp_target_wake_dpor.c`).
        atomic_thread_fence(memory_order_seq_cst);
        if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                          memory_order_relaxed))) {
            HelixSynchronizer_NotifyMutatorSafepoint(self);
        }
    } else {
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
        atomic_store_explicit(&self->unmanagedEntrySlot, 0,
                              memory_order_release);
#endif
        atomic_store_explicit(&self->stackTop, 0, memory_order_relaxed);
        atomic_store_explicit(&self->state, GC_MutatorThreadState_Managed,
                              memory_order_release);
    }
}

NOINLINE MutatorThread *HelixMutatorThread_Current(void) {
    return currentMutatorThread;
}

NOINLINE void HelixMutatorThread_PreFlushSatbSlow(MutatorThread *self) {
    // Unmanaged pre-flush invariant: flush any buffered SATB items BEFORE
    // publishing `Unmanaged` so ragged SATB handshakes observe
    // `satbHasPending == 0` instead of aborting to a global fallback STW.
    if (UNLIKELY(self != NULL && self->satb.count > 0U &&
                 helixHeap.initialized &&
                 atomic_load_explicit(&self->state, memory_order_relaxed) ==
                     GC_MutatorThreadState_Managed &&
                 !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                       memory_order_relaxed))) {
        uint32_t req = atomic_load_explicit(&helixHeap.satbHandshakeEpoch,
                                            memory_order_acquire);
        HelixBarrier_FlushSatbHandshakeSlow(&helixHeap, self, req);
    }
}

NOINLINE void HelixMutatorThread_PreFlushYoungLvbSlow(MutatorThread *self) {
    if (UNLIKELY(helixHeap.initialized &&
                 HelixMutatorThread_CanUseThreadLocalGcBuffers(self))) {
        if (self->youngLvbBuf.count > 0U) {
            HelixBarrier_FlushMutatorYoungLvb(&helixHeap, self);
        } else {
            self->lvbPendingMask &= (uint8_t)~HELIX_MUTATOR_PENDING_YOUNG_LVB;
        }
    }
}

NOINLINE void HelixMutatorThread_PreFlushOldLvbSlow(MutatorThread *self) {
    if (UNLIKELY(helixHeap.initialized &&
                 HelixMutatorThread_CanUseThreadLocalGcBuffers(self))) {
        if (self->oldLvbBuf.count > 0U) {
            HelixBarrier_FlushMutatorOldLvb(&helixHeap, self);
        } else {
            self->lvbPendingMask &= (uint8_t)~HELIX_MUTATOR_PENDING_OLD_LVB;
        }
    }
}

NOINLINE void
HelixMutatorThread_PreFlushBeforeUnmanagedSlow(MutatorThread *self) {
    if (UNLIKELY(!helixHeap.initialized ||
                 !HelixMutatorThread_CanUseThreadLocalGcBuffers(self))) {
        return;
    }
    if (UNLIKELY(self->satb.count > 0U)) {
        uint32_t req = atomic_load_explicit(&helixHeap.satbHandshakeEpoch,
                                            memory_order_acquire);
        HelixBarrier_FlushSatbHandshakeSlow(&helixHeap, self, req);
    }
    uint8_t lvbMask = self->lvbPendingMask;
    if (UNLIKELY(lvbMask != 0U)) {
        if ((lvbMask & HELIX_MUTATOR_PENDING_YOUNG_LVB) != 0U) {
            if (self->youngLvbBuf.count > 0U) {
                HelixBarrier_FlushMutatorYoungLvb(&helixHeap, self);
            } else {
                self->lvbPendingMask &=
                    (uint8_t)~HELIX_MUTATOR_PENDING_YOUNG_LVB;
            }
        }
        if ((lvbMask & HELIX_MUTATOR_PENDING_OLD_LVB) != 0U) {
            if (self->oldLvbBuf.count > 0U) {
                HelixBarrier_FlushMutatorOldLvb(&helixHeap, self);
            } else {
                self->lvbPendingMask &= (uint8_t)~HELIX_MUTATOR_PENDING_OLD_LVB;
            }
        }
    }
}

NOINLINE void HelixMutatorThread_EnterUnmanaged(MutatorThread *self) {
    if (self == NULL)
        return;
    // Fast-gate on thread-local `self->satb.count > 0U` and hot-line
    // `self->lvbPendingMask != 0U` so >99% of `@blocking` syscalls touch zero
    // shared or cold-tail LVB cache lines while strictly preserving Unmanaged
    // pre-flush visibility whenever buffered SATB/Young-LVB/Old-LVB items
    // exist.
    HelixMutatorThread_PreFlushBeforeUnmanaged(self);
    intptr_t top = helixApproximateStackTop();
    HelixMutatorThread_CaptureAsanFakeStack(self);
    atomic_store_explicit(&self->stackTop, top, memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_relaxed))) {
        HelixSynchronizer_NotifyMutatorSafepoint(self);
    }
}

void HelixMutatorThread_ReturnToHost(MutatorThread *self) {
    if (self == NULL)
        return;
    HelixBarrier_FlushMutatorSatb(&helixHeap, self);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, self);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, self);
    if (helixHeap.initialized && self->specialBufCount > 0U) {
        if (!HelixHeap_RegisterSpecialObjectBatch(
                &helixHeap, self->specialBuf, self->specialBufCount, false)) {
            GC_LOG_ERROR(
                "Helix GC: fatal OOM flushing specialBuf on return to host");
            abort();
        }
        self->specialBufCount = 0U;
    }
    if (self->specialSpareChunk != NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                            self->specialSpareChunk, sizeof(HelixSpecialChunk));
        self->specialSpareChunk = NULL;
    }
    atomic_store_explicit(&self->inHost, true, memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_relaxed))) {
        HelixSynchronizer_NotifyMutatorSafepoint(self);
    }
}

void HelixMutatorThread_SetThreadInfo(MutatorThread *self, ThreadInfo *info) {
    HelixMutatorThreads_LockWrite();
    if (self != NULL)
        self->threadInfo = info;
    HelixMutatorThreads_UnlockWrite();
}

word_t **HelixMutatorThread_GetStackTop(MutatorThread *thread,
                                        bool allowEstimated) {
    intptr_t top =
        atomic_load_explicit(&thread->stackTop, memory_order_acquire) &
        ~HELIX_MUTATOR_ADMITTING_TAG;
    if (top != 0)
        return (word_t **)top;
    if (allowEstimated && thread->threadInfo != NULL)
        return (word_t **)thread->threadInfo->stackTop;
    return NULL;
}

bool HelixMutatorThread_IsAtSafepoint(MutatorThread *thread) {
    // Both ReturnToHost and SwitchState(Unmanaged) publish their guard
    // (`inHost = true` / `stackTop = top`, release) BEFORE storing
    // `state = Unmanaged` (release). Meanwhile, `inHost == true` threads NEVER
    // use the lock-free Admit fast path (they always serialize on
    // mutatorThreadsLock write lock before clearing `inHost`), and non-inHost
    // Admit invalidates `stackTop` (pre-barrier) BEFORE storing
    // `state = Managed`. Reading `inHost` / `stackTop` (acquire) FIRST and
    // `state` (acquire) SECOND guarantees Read-After-Acquire coherence: any
    // thread observed at safepoint has already completed `state = Unmanaged`
    // (proven by GenMC membarrier_handshake_dpor).
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire)) {
        return atomic_load_explicit(&thread->state, memory_order_acquire) ==
               GC_MutatorThreadState_Unmanaged;
    }
    intptr_t sp = atomic_load_explicit(&thread->stackTop, memory_order_acquire);
    if (sp == 0 || (sp & HELIX_MUTATOR_ADMITTING_TAG)) {
        return false;
    }
    return atomic_load_explicit(&thread->state, memory_order_acquire) ==
           GC_MutatorThreadState_Unmanaged;
}

bool HelixMutatorThread_HasTerminated(MutatorThread *thread) {
#ifdef _WIN32
    DWORD code = 0;
    if (thread->threadHandle != NULL &&
        GetExitCodeThread(thread->threadHandle, &code)) {
        return code != STILL_ACTIVE;
    }
    return false;
#elif defined(SCALANATIVE_MULTITHREADING_ENABLED)
    return pthread_kill(thread->thread, 0) == ESRCH;
#else
    (void)thread;
    return false;
#endif
}

bool HelixMutatorThread_IsAlive(MutatorThread *thread) {
    return !HelixMutatorThread_HasTerminated(thread);
}

HELIX_CALLS_CHECKED void HelixMutatorThread_Reap(MutatorThread *thread) {
    if (thread == NULL)
        return;
    HelixMutatorThread_FlushTlabMetrics(thread);
    HelixMutatorThread_RetireRawPtrLab(thread);
    HelixMutatorThread_RetireLeafTlab(thread);
    HelixBarrier_FlushMutatorSatb(&helixHeap, thread);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, thread);
    HelixBarrier_FlushMutatorYoungLvb(&helixHeap, thread);
    if (helixHeap.initialized && thread->specialBufCount > 0U) {
        // Reaping may run before all live mutators pause at safepoints, so
        // keep `dropResumed = false` and let STW prune resumed entries safely.
        if (!HelixHeap_RegisterSpecialObjectBatch(
                &helixHeap, thread->specialBuf, thread->specialBufCount,
                false)) {
            GC_LOG_ERROR("Helix GC: fatal OOM flushing reaped thread "
                         "specialBuf");
            abort();
        }
        thread->specialBufCount = 0U;
    }
    HelixMutatorThread_RemoveFromList(thread);
    HelixMutatorThread_Dispose(thread);
}

uint64_t HelixMutatorThreads_TotalAllocatedBytes(void) {
    uint64_t total =
        atomic_load_explicit(&helixExitedAllocatedBytes, memory_order_relaxed);
    HelixMutatorThreads_ForEach(node) {
        total += HelixMutatorThread_AllocatedBytesRacy(node);
    }
    return total;
}

static inline uint64_t *helixCurrentAllocDeadlineCtxPtr(void) {
    MutatorThread *self = currentMutatorThread;
    return (self != NULL) ? &self->allocDeadlineContext
                          : &helixUnattachedAllocDeadlineCtx;
}

void HelixMutator_SetAllocDeadlineNs(uint64_t deadlineMonoNs) {
    uint64_t *slot = helixCurrentAllocDeadlineCtxPtr();
    uint64_t clamped = deadlineMonoNs & HELIX_ALLOC_CTX_DEADLINE_MASK;
    *slot = (*slot & HELIX_ALLOC_CTX_EXEMPT_BIT) | clamped;
}

uint64_t HelixMutator_GetAllocDeadlineNs(void) {
    return (*helixCurrentAllocDeadlineCtxPtr()) & HELIX_ALLOC_CTX_DEADLINE_MASK;
}

void HelixMutator_SetAllocStallExempt(bool exempt) {
    uint64_t *slot = helixCurrentAllocDeadlineCtxPtr();
    if (exempt) {
        *slot |= HELIX_ALLOC_CTX_EXEMPT_BIT;
    } else {
        *slot &= HELIX_ALLOC_CTX_DEADLINE_MASK;
    }
}

bool HelixMutator_IsAllocStallExempt(void) {
    return ((*helixCurrentAllocDeadlineCtxPtr()) &
            HELIX_ALLOC_CTX_EXEMPT_BIT) != 0ULL;
}

uint64_t HelixMutator_SwapAllocDeadlineContext(uint64_t packedCtx) {
    uint64_t *slot = helixCurrentAllocDeadlineCtxPtr();
    uint64_t prev = *slot;
    *slot = packedCtx;
    return prev;
}

void HelixMutator_SetModuleInitActive(bool active) {
    helixThreadModuleInitActive = active;
}

bool HelixMutator_IsModuleInitActive(void) {
    return helixThreadModuleInitActive;
}

// =============================================================================
// External thread support (externalThreadGC.h)
// =============================================================================
bool scalanative_externalGC_isRegistered(void) {
    return currentMutatorThread != NULL;
}

bool scalanative_externalGC_register(void) {
    return HelixMutatorThread_Register(currentThreadInfo.stackBottom);
}

bool scalanative_externalGC_rebind(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    return currentMutatorThread != NULL;
#else
    return HelixMutatorThread_Rebind(currentThreadInfo.stackBottom,
                                     &currentThreadInfo);
#endif
}

void scalanative_externalGC_unregister(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    HelixMutatorThread_Delete(currentMutatorThread);
#else
    HelixMutatorThread_SuspendContext(currentMutatorThread);
#endif
}

void scalanative_externalGC_returnToHost(void) {
    HelixMutatorThread_ReturnToHost(currentMutatorThread);
}

void scalanative_externalGC_admit(void) {
    HelixMutatorThread_Admit(currentMutatorThread);
}

GC_MutatorThreadState scalanative_externalGC_state(void) {
    return atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire);
}

bool scalanative_externalGC_addRoots(void *low, void *high) {
    return HelixHeap_AddCustomRoots(&helixHeap, low, high);
}

void *scalanative_externalGC_saveContext(ThreadInfo *info) {
    assert(scalanative_externalGC_state() == GC_MutatorThreadState_Unmanaged);
    HelixMutatorThread_SetThreadInfo(currentMutatorThread, info);
    return currentMutatorThread;
}

bool scalanative_externalGC_restoreContext(void *context) {
    HelixMutator_SetCurrent((MutatorThread *)context);
    return context != NULL;
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
void HelixMutator_SetCurrentException(void *obj, void *wrapper) {
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        self->currentException = obj;
        self->currentExceptionWrapper = wrapper;
    }
}

void *HelixMutator_TakeCurrentException(void **outWrapper) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL) {
        if (outWrapper != NULL) {
            *outWrapper = NULL;
        }
        return NULL;
    }
    void *obj = self->currentException;
    void *wrapper = self->currentExceptionWrapper;
    self->currentException = NULL;
    self->currentExceptionWrapper = NULL;
    if (outWrapper != NULL) {
        *outWrapper = wrapper;
    }
    return obj;
}
#endif

#endif // SCALANATIVE_GC_HELIX

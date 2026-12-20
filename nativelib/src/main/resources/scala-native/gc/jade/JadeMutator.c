#if defined(SCALANATIVE_GC_JADE)

#include "JadeMutator.h"
#include "JadeHeap.h"
#include "JadeBarrier.h"
#include "JadeSynchronizer.h"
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
#include <sys/syscall.h>
#endif
#endif

SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, , MutatorThread *, currentMutatorThread,
                       NULL);
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, bool, jadeIsInternalGCThread,
                       false);
#define jadeIsInternalGCThread SN_THREAD_LOCAL(jadeIsInternalGCThread)

MutatorThread *jadeMutatorThreads = NULL;
atomic_uint_least64_t jadeExitedAllocatedBytes = 0;

static rwlock_t mutatorThreadsLock;

void JadeMutatorThreads_Init(void) { rwlock_init(&mutatorThreadsLock); }

void JadeMutator_MarkInternalGCThread(void) { jadeIsInternalGCThread = true; }

void JadeMutatorThreads_LockRead(void) { rwlock_lockRead(&mutatorThreadsLock); }

void JadeMutatorThreads_UnlockRead(void) {
    rwlock_unlockRead(&mutatorThreadsLock);
}

void JadeMutatorThreads_LockWrite(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_fetch_add_explicit(&JadeSynchronizer_lifecycleWaiters, 1,
                              memory_order_relaxed);
#endif
    rwlock_lockWrite(&mutatorThreadsLock);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_fetch_sub_explicit(&JadeSynchronizer_lifecycleWaiters, 1,
                              memory_order_release);
#endif
}

void JadeMutatorThreads_UnlockWrite(void) {
    rwlock_unlockWrite(&mutatorThreadsLock);
}

void JadeMutatorThreads_AfterForkChild(void) {
    rwlock_init(&mutatorThreadsLock);
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        self->next = NULL;
#ifdef JADE_WAKEUP_CONDVAR
        self->wakeupPending = false;
        pthread_mutex_init(&self->wakeupLock, NULL);
        pthread_cond_init(&self->wakeupCond, NULL);
        self->wakeupInitialized = true;
#endif
        jadeMutatorThreads = self;
    } else {
        jadeMutatorThreads = NULL;
    }
}

#ifdef JADE_WAKEUP_CONDVAR
static bool JadeMutatorThread_InitWakeup(MutatorThread *self) {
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

static void JadeMutatorThread_Dispose(MutatorThread *self) {
#ifdef _WIN32
    if (self->threadHandle != NULL)
        CloseHandle(self->threadHandle);
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    if (self->wakeupEvent != NULL)
        CloseHandle(self->wakeupEvent);
#endif
#endif
#ifdef JADE_WAKEUP_CONDVAR
    if (self->wakeupInitialized) {
        pthread_cond_destroy(&self->wakeupCond);
        pthread_mutex_destroy(&self->wakeupLock);
    }
#endif
    free(self);
}

void JadeMutatorThread_FlushTlabMetrics(MutatorThread *thread) {
    if (thread == NULL)
        return;
    uintptr_t start =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    uint64_t delta =
        (start != 0 && cur > start) ? (uint64_t)(cur - start) : 0ULL;
    // Clear spanStart before updating cursor & allocatedBytes so concurrent
    // racy metric readers never double-count or observe negative deltas.
    __atomic_store_n(&thread->tlab.spanStart, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->tlab.cursor, 0, __ATOMIC_RELAXED);
    thread->tlab.limit = 0;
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

// Advance an active TLAB cursor to the next `alignment`-byte (512B card &
// allocBitmap-word) boundary inside STW without retiring the TLAB slice or
// abandoning its Young region. Flushes exact pre-padding bytes into
// allocatedBytes so alignment padding is never charged to allocation metrics.
uintptr_t JadeMutatorThread_AlignTlabForSnapshot(MutatorThread *thread,
                                                 size_t alignment) {
    if (thread == NULL || thread->tlab.regionId == UINT32_MAX)
        return 0;
    uintptr_t start =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    uintptr_t limit = thread->tlab.limit;
    uint64_t delta =
        (start != 0 && cur > start) ? (uint64_t)(cur - start) : 0ULL;
    uintptr_t aligned = cur != 0 ? Jade_AlignUp(cur, alignment) : 0;
    if (aligned > limit)
        aligned = limit;
    __atomic_store_n(&thread->tlab.spanStart, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->tlab.cursor, aligned, __ATOMIC_RELAXED);
    __atomic_store_n(&thread->tlab.spanStart, aligned, __ATOMIC_RELAXED);
    if (aligned != 0 && aligned < limit) {
        // Record a fresh 512B-aligned TLAB slice anchor after the zeroed
        // alignment gap so Young-region linear walks resume cleanly here.
        JadeBitmap_SetExclusiveRelaxed(
            &jadeHeap.allocBitmap, JadeHeap_GranuleIndex(&jadeHeap, aligned));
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

uint64_t JadeMutatorThread_AllocatedBytesExact(const MutatorThread *thread) {
    if (thread == NULL)
        return 0ULL;
    uintptr_t start = thread->tlab.spanStart;
    uintptr_t cur = thread->tlab.cursor;
    uint64_t counted =
        atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
    if (start != 0 && cur > start) {
        counted += (uint64_t)(cur - start);
    }
    return counted;
}

uint64_t JadeMutatorThread_AllocatedBytesRacy(const MutatorThread *thread) {
    if (thread == NULL)
        return 0ULL;
    uintptr_t start =
        __atomic_load_n(&thread->tlab.spanStart, __ATOMIC_RELAXED);
    uintptr_t cur = __atomic_load_n(&thread->tlab.cursor, __ATOMIC_RELAXED);
    uint64_t counted =
        atomic_load_explicit(&thread->allocatedBytes, memory_order_relaxed);
    if (start != 0 && cur >= start &&
        (size_t)(cur - start) <= jadeHeap.regionSize) {
        counted += (uint64_t)(cur - start);
    }
    return counted;
}

void JadeMutatorThread_RetireBuffers(MutatorThread *thread) {
    if (thread == NULL)
        return;
    JadeMutatorThread_FlushTlabMetrics(thread);
    thread->tlab.regionId = UINT32_MAX;
    thread->tlab.nextPlabSize = 0;
    thread->youngCopyPlab.cursor = 0;
    thread->youngCopyPlab.limit = 0;
    thread->youngCopyPlab.spanStart = 0;
    thread->youngCopyPlab.regionId = UINT32_MAX;
    thread->youngCopyPlab.nextPlabSize = 0;
    thread->oldCopyPlab.cursor = 0;
    thread->oldCopyPlab.limit = 0;
    thread->oldCopyPlab.spanStart = 0;
    thread->oldCopyPlab.regionId = UINT32_MAX;
    thread->oldCopyPlab.nextPlabSize = 0;
}

static void JadeMutatorThread_AddToList(MutatorThread *self) {
    JadeMutatorThreads_LockWrite();
    self->next = jadeMutatorThreads;
    jadeMutatorThreads = self;
    JadeMutatorThreads_UnlockWrite();
}

static void JadeMutatorThread_RemoveFromList(MutatorThread *self) {
    JadeMutatorThreads_LockWrite();
    MutatorThread **link = &jadeMutatorThreads;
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
    atomic_fetch_add_explicit(&jadeExitedAllocatedBytes, bytes,
                              memory_order_relaxed);
    JadeMutatorThreads_UnlockWrite();
}

NOINLINE bool JadeMutatorThread_Register(word_t **stackBottom) {
    if (jadeIsInternalGCThread) {
        assert(false &&
               "Internal Jade GC thread must never register as MutatorThread");
        return false;
    }
    if (currentMutatorThread != NULL)
        return false;
    MutatorThread *self = (MutatorThread *)calloc(1, sizeof(MutatorThread));
    if (self == NULL)
        return false;
    currentMutatorThread = self;
    self->threadInfo = &currentThreadInfo;
    scalanative_tls_gc_slots(self->tlsSlots);
    self->stackBottom = stackBottom;
    JadeMutatorThread_RetireBuffers(self);

#ifdef _WIN32
    HANDLE cur = GetCurrentThread();
    HANDLE proc = GetCurrentProcess();
    if (!DuplicateHandle(proc, cur, proc, &self->threadHandle, 0, FALSE,
                         DUPLICATE_SAME_ACCESS)) {
        goto failure;
    }
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    self->wakeupEvent = CreateEvent(NULL, false, false, NULL);
    if (self->wakeupEvent == NULL)
        goto failure;
#endif
#else
    self->thread = pthread_self();
#ifdef __linux__
    self->kernelThreadId = (pid_t)syscall(SYS_gettid);
#endif
#endif

#ifdef JADE_WAKEUP_CONDVAR
    if (!JadeMutatorThread_InitWakeup(self))
        goto failure;
#endif

    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_relaxed);
    atomic_store_explicit(&self->stackTop, (intptr_t)stackBottom,
                          memory_order_relaxed);
    atomic_store_explicit(&self->isWaiting, false, memory_order_relaxed);
    atomic_store_explicit(&self->inHost, false, memory_order_relaxed);
    atomic_store_explicit(&self->allocatedBytes, 0, memory_order_relaxed);

    JadeMutatorThread_AddToList(self);
    return true;

#if defined(_WIN32) || defined(JADE_WAKEUP_CONDVAR)
failure:
    currentMutatorThread = NULL;
    JadeMutatorThread_Dispose(self);
    return false;
#endif
}

bool JadeMutatorThread_Init(word_t **stackBottom) {
    if (!JadeMutatorThread_Register(stackBottom))
        return false;
    JadeMutatorThread_Admit(currentMutatorThread);
    return true;
}

void JadeMutatorThread_Admit(MutatorThread *self) {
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
    // The seq_cst fence pairs with acquireCommonLocked in JadeSynchronizer.c:
    // either the collector observes `tagged`/`0` (!IsAtSafepoint) and waits,
    // or we observe `JadeSynchronizer_stopThreads == true` and fall back to
    // the lifecycle write lock while keeping our published `stackTop` intact.
    if (!inHost) {
        intptr_t top =
            atomic_load_explicit(&self->stackTop, memory_order_relaxed) &
            ~JADE_MUTATOR_ADMITTING_TAG;
        if (top == 0) {
            // A signal handler interrupted an admission that already committed
            // stackTop = 0 right before setting state = Managed.
            JadeMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
            return;
        }
        intptr_t tagged = top | JADE_MUTATOR_ADMITTING_TAG;
        atomic_store_explicit(&self->stackTop, tagged, memory_order_relaxed);
        atomic_thread_fence(memory_order_seq_cst);
        if (!atomic_load_explicit(&JadeSynchronizer_stopThreads,
                                  memory_order_acquire) &&
            atomic_compare_exchange_strong(&self->stackTop, &tagged, 0)) {
            JadeMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
            return;
        }
        // Use a fresh expected value: a failed CAS above overwrites `tagged`
        // with the observed `stackTop` (e.g. 0 if a nested signal handler
        // already committed admission), so reusing `tagged` would clobber 0
        // back to `top` while `state == Managed`.
        intptr_t rollbackExpected = top | JADE_MUTATOR_ADMITTING_TAG;
        if (!atomic_compare_exchange_strong(&self->stackTop, &rollbackExpected,
                                            top) &&
            atomic_load_explicit(&self->state, memory_order_acquire) ==
                GC_MutatorThreadState_Managed) {
            return;
        }
    }

    JadeMutatorThreads_LockWrite();
    while (atomic_load_explicit(&JadeSynchronizer_stopThreads,
                                memory_order_acquire)) {
        JadeMutatorThreads_UnlockWrite();
        thread_yield();
        JadeMutatorThreads_LockWrite();
    }
    atomic_store_explicit(&self->inHost, false, memory_order_release);
    JadeMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
    JadeMutatorThreads_UnlockWrite();
#else
    atomic_store_explicit(&self->inHost, false, memory_order_release);
    JadeMutatorThread_SwitchState(self, GC_MutatorThreadState_Managed);
#endif
}

#ifndef SCALANATIVE_MULTITHREADING_ENABLED
bool JadeMutatorThread_Rebind(word_t **stackBottom, ThreadInfo *info) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL) {
        if (jadeMutatorThreads != NULL) {
            self = jadeMutatorThreads;
            currentMutatorThread = self;
        } else {
            return JadeMutatorThread_Register(stackBottom);
        }
    }
    self->stackBottom = stackBottom;
    self->threadInfo = info;
    atomic_store_explicit(&self->inHost, false, memory_order_release);
    atomic_store_explicit(&self->stackTop, (intptr_t)stackBottom,
                          memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    return true;
}

void JadeMutatorThread_SuspendContext(MutatorThread *self) {
    if (self == NULL)
        return;
    atomic_store_explicit(&self->inHost, true, memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    self->threadInfo = NULL;
    currentMutatorThread = NULL;
}
#endif

void JadeMutatorThread_Delete(MutatorThread *self) {
    if (self == NULL)
        return;
    JadeMutatorThread_FlushTlabMetrics(self);
    JadeBarrier_FlushMutatorSatb(&jadeHeap, self);
    JadeMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    JadeMutatorThread_RemoveFromList(self);
    if (currentMutatorThread == self) {
        currentMutatorThread = NULL;
    }
    JadeMutatorThread_Dispose(self);
}

// Must stay NOINLINE so LTO never hoists `&sp` above caller register spill
// slots in inlined allocation / safepoint frames (matches
// MutatorThread_approximateStackTop in immix_commix/MutatorThread.c).
NOINLINE static intptr_t jadeApproximateStackTop(void) {
    volatile word_t sp = 0;
    sp = (word_t)&sp;
    assert(((intptr_t)sp & JADE_MUTATOR_ADMITTING_TAG) == 0);
    return (intptr_t)sp;
}

NOINLINE void JadeMutatorThread_SwitchState(MutatorThread *self,
                                            GC_MutatorThreadState newState) {
    if (self == NULL)
        return;
    if (newState == GC_MutatorThreadState_Unmanaged) {
        SpillCalleeSavedRegisters();
        RegistersCapture(self->registersBuffer);
        intptr_t top = jadeApproximateStackTop();
        atomic_store_explicit(&self->stackTop, top, memory_order_release);
        atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                              memory_order_release);
    } else {
        atomic_store_explicit(&self->stackTop, 0, memory_order_relaxed);
        atomic_store_explicit(&self->state, GC_MutatorThreadState_Managed,
                              memory_order_release);
    }
}

NOINLINE MutatorThread *JadeMutatorThread_Current(void) {
    return currentMutatorThread;
}

NOINLINE void JadeMutatorThread_EnterUnmanaged(MutatorThread *self) {
    if (self == NULL)
        return;
    intptr_t top = jadeApproximateStackTop();
    atomic_store_explicit(&self->stackTop, top, memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
}

void JadeMutatorThread_ReturnToHost(MutatorThread *self) {
    if (self == NULL)
        return;
    JadeBarrier_FlushMutatorSatb(&jadeHeap, self);
    atomic_store_explicit(&self->inHost, true, memory_order_release);
    atomic_store_explicit(&self->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
}

void JadeMutatorThread_SetThreadInfo(MutatorThread *self, ThreadInfo *info) {
    JadeMutatorThreads_LockWrite();
    if (self != NULL)
        self->threadInfo = info;
    JadeMutatorThreads_UnlockWrite();
}

word_t **JadeMutatorThread_GetStackTop(MutatorThread *thread,
                                       bool allowEstimated) {
    intptr_t top =
        atomic_load_explicit(&thread->stackTop, memory_order_acquire) &
        ~JADE_MUTATOR_ADMITTING_TAG;
    if (top != 0)
        return (word_t **)top;
    if (allowEstimated && thread->threadInfo != NULL)
        return (word_t **)thread->threadInfo->stackTop;
    return NULL;
}

bool JadeMutatorThread_IsAtSafepoint(MutatorThread *thread) {
    GC_MutatorThreadState st =
        atomic_load_explicit(&thread->state, memory_order_acquire);
    if (st != GC_MutatorThreadState_Unmanaged)
        return false;
    if (atomic_load_explicit(&thread->inHost, memory_order_acquire))
        return true;
    intptr_t sp = atomic_load_explicit(&thread->stackTop, memory_order_acquire);
    return sp != 0 && !(sp & JADE_MUTATOR_ADMITTING_TAG);
}

bool JadeMutatorThread_HasTerminated(MutatorThread *thread) {
#ifdef _WIN32
    DWORD code = 0;
    if (thread->threadHandle != NULL &&
        GetExitCodeThread(thread->threadHandle, &code)) {
        return code != STILL_ACTIVE;
    }
    return false;
#else
    return pthread_kill(thread->thread, 0) == ESRCH;
#endif
}

bool JadeMutatorThread_IsAlive(MutatorThread *thread) {
    return !JadeMutatorThread_HasTerminated(thread);
}

void JadeMutatorThread_Reap(MutatorThread *thread) {
    if (thread == NULL)
        return;
    JadeMutatorThread_FlushTlabMetrics(thread);
    JadeBarrier_FlushMutatorSatb(&jadeHeap, thread);
    JadeMutatorThread_RemoveFromList(thread);
    JadeMutatorThread_Dispose(thread);
}

uint64_t JadeMutatorThreads_TotalAllocatedBytes(void) {
    uint64_t total =
        atomic_load_explicit(&jadeExitedAllocatedBytes, memory_order_relaxed);
    JadeMutatorThreads_ForEach(node) {
        total += JadeMutatorThread_AllocatedBytesRacy(node);
    }
    return total;
}

// =============================================================================
// External thread support (externalThreadGC.h)
// =============================================================================
bool scalanative_externalGC_isRegistered(void) {
    return currentMutatorThread != NULL;
}

bool scalanative_externalGC_register(void) {
    return JadeMutatorThread_Register(currentThreadInfo.stackBottom);
}

bool scalanative_externalGC_rebind(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    return currentMutatorThread != NULL;
#else
    return JadeMutatorThread_Rebind(currentThreadInfo.stackBottom,
                                    &currentThreadInfo);
#endif
}

void scalanative_externalGC_unregister(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    JadeMutatorThread_Delete(currentMutatorThread);
#else
    JadeMutatorThread_SuspendContext(currentMutatorThread);
#endif
}

void scalanative_externalGC_returnToHost(void) {
    JadeMutatorThread_ReturnToHost(currentMutatorThread);
}

void scalanative_externalGC_admit(void) {
    JadeMutatorThread_Admit(currentMutatorThread);
}

GC_MutatorThreadState scalanative_externalGC_state(void) {
    return atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire);
}

bool scalanative_externalGC_addRoots(void *low, void *high) {
    return JadeHeap_AddCustomRoots(&jadeHeap, low, high);
}

void *scalanative_externalGC_saveContext(ThreadInfo *info) {
    assert(scalanative_externalGC_state() == GC_MutatorThreadState_Unmanaged);
    JadeMutatorThread_SetThreadInfo(currentMutatorThread, info);
    return currentMutatorThread;
}

bool scalanative_externalGC_restoreContext(void *context) {
    currentMutatorThread = (MutatorThread *)context;
    return context != NULL;
}

#endif // SCALANATIVE_GC_JADE

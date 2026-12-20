#ifndef JADE_MUTATOR_H
#define JADE_MUTATOR_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/ScalaNativeGC.h"
#include "shared/GCTypes.h"
#include "shared/ThreadUtil.h"
#include "immix_commix/RegistersCapture.h"
#include "nativeThreadTLS.h"
#include "JadeConstants.h"
#include "JadeRegion.h"

#if defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS) && !defined(_WIN32)
#define JADE_WAKEUP_CONDVAR
#endif

// Bit 0 set in `stackTop` while a mutator transitions from Unmanaged -> Managed
// without taking `mutatorThreadsLock` when no GC stop is active (PR #5766).
#define JADE_MUTATOR_ADMITTING_TAG ((intptr_t)1)

// Thread-local bump allocator buffer (used for both Young TLAB and Copy PLAB).
// Kept at exactly 32 bytes so `tlab` + cached fast-path pointers fit inside
// the first 64-byte L1 cache line of `JadeMutatorThread`.
typedef struct JadeAllocBuffer {
    uintptr_t cursor;
    uintptr_t limit;
    uintptr_t spanStart;   // base of current TLAB span for zero-cost metrics
    uint32_t regionId;     // UINT32_MAX when none
    uint32_t nextPlabSize; // adaptive PLAB chunk size (0 => JADE_PLAB_MIN_SIZE)
} JadeAllocBuffer;

// Thread-local SATB pre-write buffer flushed into global Old mark queue.
typedef struct JadeSatbBuffer {
    void *items[JADE_SATB_BUFFER_CAPACITY];
    size_t count;
} JadeSatbBuffer;

typedef struct JadeMutatorThread {
    // Hot allocation cache line (bytes 0..63):
    // Young generation TLAB at offset 0 (cursor/limit load in one ldp),
    // followed by pre-biased allocBitmap pointer (`words - (heapBase >> 6)`)
    // so fast-path scalanative_GC_alloc_small needs zero global `adrp` and
    // zero `cur - heapBase` subtraction.
    JadeAllocBuffer tlab;
    uintptr_t allocBitmapBias;
    // Per-thread flushed allocated bytes metric (TLAB deltas flushed on
    // refill/retire; exact queries add `tlab.cursor - tlab.spanStart`).
    atomic_uint_least64_t allocatedBytes;
    ThreadInfo *threadInfo;

    _Atomic(GC_MutatorThreadState) state;
    atomic_intptr_t stackTop;
    atomic_bool isWaiting;
    atomic_bool inHost;
    RegistersBuffer registersBuffer;
    word_t **stackBottom;

    // Copy PLABs for mutator LVB slow-path evacuation (young survivor & old
    // copy).
    JadeAllocBuffer youngCopyPlab;
    JadeAllocBuffer oldCopyPlab;

    // Thread-local SATB buffer for concurrent old marking.
    JadeSatbBuffer satb;

#ifdef _WIN32
    HANDLE threadHandle;
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    HANDLE wakeupEvent;
#endif
#else
    thread_t thread;
#ifdef __linux__
    pid_t kernelThreadId;
#endif
#ifdef JADE_WAKEUP_CONDVAR
    pthread_mutex_t wakeupLock;
    pthread_cond_t wakeupCond;
    bool wakeupPending;
    bool wakeupInitialized;
#endif
#endif
    // Addresses of this OS thread's managed TLS slots (currentThread,
    // currentNativeThread, currentLockStack) for virtual-thread-safe scanning.
    void **tlsSlots[3];
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    uintptr_t safepointResumePc;
#endif
    struct JadeMutatorThread *next;
} JadeMutatorThread;

// Alias expected by shared/SafepointPollTrampoline.c
typedef JadeMutatorThread MutatorThread;

SN_THREAD_LOCAL_DECLARE(MutatorThread *, currentMutatorThread);
#define currentMutatorThread SN_THREAD_LOCAL(currentMutatorThread)
extern MutatorThread *jadeMutatorThreads;
extern atomic_uint_least64_t jadeExitedAllocatedBytes;

void JadeMutatorThreads_Init(void);
void JadeMutator_MarkInternalGCThread(void);
void JadeMutatorThreads_LockRead(void);
void JadeMutatorThreads_UnlockRead(void);
void JadeMutatorThreads_LockWrite(void);
void JadeMutatorThreads_UnlockWrite(void);
void JadeMutatorThreads_AfterForkChild(void);

bool JadeMutatorThread_Init(word_t **stackBottom);
NOINLINE bool JadeMutatorThread_Register(word_t **stackBottom);
void JadeMutatorThread_Admit(MutatorThread *self);
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
bool JadeMutatorThread_Rebind(word_t **stackBottom, ThreadInfo *info);
void JadeMutatorThread_SuspendContext(MutatorThread *self);
#endif
void JadeMutatorThread_Delete(MutatorThread *self);
NOINLINE void JadeMutatorThread_SwitchState(MutatorThread *self,
                                            GC_MutatorThreadState newState);
NOINLINE MutatorThread *JadeMutatorThread_Current(void);
NOINLINE void JadeMutatorThread_EnterUnmanaged(MutatorThread *self);
void JadeMutatorThread_ReturnToHost(MutatorThread *self);
void JadeMutatorThread_SetThreadInfo(MutatorThread *self, ThreadInfo *info);

word_t **JadeMutatorThread_GetStackTop(MutatorThread *thread,
                                       bool allowEstimated);
bool JadeMutatorThread_IsAtSafepoint(MutatorThread *thread);
bool JadeMutatorThread_HasTerminated(MutatorThread *thread);
bool JadeMutatorThread_IsAlive(MutatorThread *thread);
void JadeMutatorThread_Reap(MutatorThread *thread);
void JadeMutatorThread_FlushTlabMetrics(MutatorThread *thread);
uintptr_t JadeMutatorThread_AlignTlabForSnapshot(MutatorThread *thread,
                                                 size_t alignment);
void JadeMutatorThread_RetireBuffers(MutatorThread *thread);
uint64_t JadeMutatorThread_AllocatedBytesExact(const MutatorThread *thread);
uint64_t JadeMutatorThread_AllocatedBytesRacy(const MutatorThread *thread);
uint64_t JadeMutatorThreads_TotalAllocatedBytes(void);

#define JadeMutatorThreads_ForEach(node)                                       \
    for (MutatorThread *node = jadeMutatorThreads; node != NULL;               \
         node = node->next)

#endif // JADE_MUTATOR_H

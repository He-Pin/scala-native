#include <stdint.h>
// Return barriers of deep stacks, see HelixStackWatermark.c.
#if defined(SCALANATIVE_GC_HELIX) &&                                           \
    (UINTPTR_MAX == UINT64_MAX || defined(SCALANATIVE_HELIX_STATEPOINT))
#define HELIX_ONESHOT_RETURN_BARRIERS 1
extern void scalanative_helix_on_stack_switch(void);
#endif
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
extern void *scalanative_helix_swap_stack_roots(void *newHead);
extern void scalanative_helix_scan_suspended_stack_roots(
    void *head, void (*scan)(void *ctx, void *low, void *high), void *ctx);
/* A parked stack ends in the frame of the runtime entry that switched away
 * from it. The return address of that frame is the exact start of the managed
 * frames above it, so the collector can read their references from the stack
 * maps. In a coroutine those frames go up to the one that
 * scalanative_continuation_main called. Everything that the walk does not
 * cover is scanned word by word. Slot tracking of SCALANATIVE_HELIX_STACKFRAME
 * keeps its own record of the parked slots and falls back to a word by word
 * scan. */
typedef struct ManagedFrames {
    void *retSlot;  // of the runtime entry, NULL if unknown
    void *callerSp; // stack pointer of the managed caller of that entry
    void *end;      // top of the last managed frame of a coroutine
} ManagedFrames;
#if defined(SCALANATIVE_HELIX_STATEPOINT) && !defined(_WIN32) &&               \
    !defined(SCALANATIVE_HELIX_STACKFRAME)
#if defined(__x86_64__)
#define HELIX_ONESHOT_MANAGED_FRAMES 1
// The part of SWITCH_FRAME below that lies above the saved stack pointer.
#define SWITCH_SAVED_REGISTERS 24
// Clang and GCC push the callee-saved registers of the ABI right below the
// return address, at every optimization level. The area starts above that
// address, which is a word of its own.
#define ENTRY_SAVED_REGISTERS ((6 + 1) * sizeof(void *))
#define ENTRY_RET_SLOT() ((char *)__builtin_dwarf_cfa() - sizeof(void *))
#define ENTRY_CALLER_SP() __builtin_dwarf_cfa()
#elif defined(__aarch64__) && !defined(__ARM_FEATURE_SVE) &&                   \
    defined(__has_builtin)
// As for HELIX_MANAGED_ENTRY in gc/helix/HelixMutator.h.
#if __has_builtin(__builtin_sponentry)
#define HELIX_ONESHOT_MANAGED_FRAMES 1
// The switch saves the frame pointer and no register that holds a reference.
#define SWITCH_SAVED_REGISTERS 0
// At the top of its frame Clang saves x19 to x28 with the frame record.
#define ENTRY_SAVED_REGISTERS (12 * sizeof(void *))
#define ENTRY_RET_SLOT() ((char *)__builtin_frame_address(0) + sizeof(void *))
#define ENTRY_CALLER_SP() __builtin_sponentry()
#endif
#endif
#endif
#if defined(HELIX_ONESHOT_MANAGED_FRAMES)
extern void *scalanative_helix_scan_parked_frames(
    void *retSlot, void *callerSp, void *end, void *top, void *bottom,
    uint32_t *pausedIn, void (*scan)(void *ctx, void *low, void *high),
    void *ctx);
#endif
#if defined(SCALANATIVE_HELIX_STACKFRAME) && !defined(_WIN32) && \
    (defined(__x86_64__) || defined(__aarch64__))
#define HELIX_ONESHOT_SF 1
#include <stdbool.h>
#include <stddef.h>
extern void scalanative_helix_oneshot_register_chain_visitor(
    bool (*fn)(void *suspendedStackHandle,
               bool (*visitFn)(void *sfs, void *ctx), void *ctx));
extern void scalanative_helix_oneshot_register_waiting_visitor(
    bool (*fn)(bool (*visitFn)(void *sfs, void *ctx), void *ctx));
extern void *scalanative_helix_oneshot_sfs_create(void);
extern void scalanative_helix_oneshot_sfs_destroy(void *sfs);
extern bool scalanative_helix_oneshot_sfs_park(void *sfs, void *rawSp,
                                               size_t switchFrameBytes,
                                               void *stackBottom,
                                               void *returnIP, void *guardPage,
                                               size_t guardPageSize);
extern bool scalanative_helix_oneshot_sfs_park_ex(
    void *sfs, void *rawSp, size_t switchFrameBytes, void *stackBottom,
    void *returnIP, void *guardPage, size_t guardPageSize,
    uint16_t *outCsrAddrMask, uintptr_t *outCsrSaveAddrs,
    uintptr_t *outOrigCsrVals);
extern void scalanative_helix_oneshot_sfs_resume(void *sfs);
extern void scalanative_helix_oneshot_sfs_resume_ex(
    void *sfs, uint16_t csrAddrMask, const uintptr_t *csrSaveAddrs,
    const uintptr_t *origCsrVals);
extern bool scalanative_helix_oneshot_sfs_scan(
    void *sfs, void *top, void *bottom, void *guardPage, size_t guardPageSize,
    void (*scan)(void *ctx, void *low, void *high), void *ctx);
#endif
#endif
#if (!defined(_WIN32) &&                                                       \
     (defined(__x86_64__) || defined(__aarch64__) || defined(__i386__) ||      \
      (defined(__arm__) && (!defined(__thumb__) || defined(__thumb2__))) ||    \
      (defined(__riscv) && __riscv_xlen == 64))) ||                            \
    (defined(_WIN64) && (defined(__x86_64__) || defined(__aarch64__)))
#define DELIMCC_ONESHOT_SUPPORTED
#endif

#if defined(DELIMCC_ONESHOT_SUPPORTED) &&                                      \
    (defined(SCALANATIVE_COMPILE_ALWAYS) ||                                    \
     defined(__SCALANATIVE_DELIMCC_ONESHOT))

/*
 * One-shot delimited continuations.
 *
 * Every `boundary` runs its body on its own stack (a coroutine); suspend and
 * resume switch stacks. Frames never move, so frame pointers and addresses
 * of stack memory stay valid across a suspension, also when the continuation
 * is resumed on another thread.
 *
 * `returnTo` links a coroutine to the context that receives control when it
 * finishes or suspends to its own label: the boundary caller first, then
 * each resumer. Following it from a running coroutine gives its enclosing
 * boundaries.
 *
 * The suspend callback runs in the receiving context, after the suspending
 * coroutine has switched out. Another thread may then resume it right away.
 *
 * GC (gc/shared/GCHooks.h): ThreadInfo describes the stack that runs. A
 * stack that waits for a coroutine it started or resumed is a dynamic root.
 * The stacks of a suspended continuation are traced through its
 * SuspendedStacks object; one that a completed mark cycle did not trace is
 * unreachable, and its stacks are reclaimed.
 *
 * A collector that stops threads anywhere needs collections paused from
 * before a switch until the receiving side has taken over, and around every
 * change of what the callbacks read. None of this code has a safepoint, so
 * the pauses are no-ops for the other collectors.
 *
 * Windows: stacks grow on demand below a PAGE_GUARD region, like thread
 * stacks; the TEB stack fields are switched with the stack.
 */

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif
#include "delimcc_oneshot.h"
#include "nativeThreadTLS.h"
#include "stackOverflowGuards.h"
#include "gc/shared/GCHooks.h"
#if (defined(SCALANATIVE_GC_COMMIX) || defined(SCALANATIVE_GC_IMMIX)) && \
    defined(SCALANATIVE_PRECISE_STACK) && !defined(_WIN32) && \
    (UINTPTR_MAX == UINT64_MAX) && \
    (defined(__x86_64__) || defined(__aarch64__))
#define PRECISE_STACK_ONESHOT 1
#include "gc/shared/stackslice/StackSliceDelimccOneshot.h"
#if defined(SCALANATIVE_GC_COMMIX)
#include "gc/commix/CommixPreciseStack.h"
#else
#include "gc/immix/ImmixPreciseStack.h"
#endif
#endif
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifndef _WIN32
#include <pthread.h>
#include <sys/mman.h>
#include <unistd.h>
#endif

#ifdef _WIN32
typedef SRWLOCK Lock;
#define LOCK_INITIALIZER SRWLOCK_INIT
#define lock(l) AcquireSRWLockExclusive(l)
#define unlock(l) ReleaseSRWLockExclusive(l)
#else
typedef pthread_mutex_t Lock;
#define LOCK_INITIALIZER PTHREAD_MUTEX_INITIALIZER
#define lock(l) pthread_mutex_lock(l)
#define unlock(l) pthread_mutex_unlock(l)
#endif

extern void scalanative_GC_collect(void);
extern size_t scalanative_StackOverflowGuards_size(void);

// delimcc/switch.S
extern void scalanative_continuation_entry(void);

// Smaller on 32-bit platforms, where address space is scarce.
#if UINTPTR_MAX > 0xffffffffu
#define STACK_SIZE ((size_t)1024 * 1024)
#define SCALE 4
#else
#define STACK_SIZE ((size_t)256 * 1024)
#define SCALE 1
#endif
// Free stacks kept per thread, and by all threads together.
#define LOCAL_POOL_CAPACITY 16
#define SHARED_POOL_CAPACITY (256 * SCALE)
// Continuations waiting to be resumed before a collection is requested to
// find the unreachable ones. Their stacks are invisible to the GC heap.
#define MIN_CAPTURED_LIMIT (256 * SCALE)

#define pauseCollections scalanative_GC_pause_collections
#define resumeCollections scalanative_GC_resume_collections

#define FATAL(...)                                                             \
    do {                                                                       \
        fprintf(stderr, "[ScalaNative Continuations | Error] " __VA_ARGS__);   \
        fputc('\n', stderr);                                                   \
        abort();                                                               \
    } while (0)

// The stack fields of ThreadInfo.
typedef struct StackBounds {
    void *top;    // lowest usable address
    void *bottom; // highest address
    void *guardPage;
    void *guardLow;
    size_t size;
    size_t maxSize;
} StackBounds;

typedef enum {
    THREAD, // the stack of a thread, never finishes
    CREATED,
    RUNNING,
    SUSPENDED,
    LEFT, // broke out to `label`, never resumed
    FINISHED
} CoroutineState;

typedef struct SuspendRequest {
    SuspendFn *fn;
    void *arg;
} SuspendRequest;

/* What the collector callbacks read about a stack. Slots live in a table of
 * blocks that changes only while no collection runs.
 *
 * - Waiting for a coroutine: `waitingTop` is set and [waitingTop, bottom) is
 *   a root.
 * - Captured by a suspended continuation: tracing its owner scans the list
 *   of stacks and records the mark cycle in the slot of the first one.
 */
typedef struct StackSlot {
    _Atomic(void *) waitingTop;
    void *bottom;
    void *guardPage; // inaccessible, may lie inside [waitingTop, bottom)
    atomic_uint_fast64_t markedIn;
    atomic_uint_fast64_t capturedIn;
    atomic_uint_fast64_t capture; // 0 while no continuation holds the stack
    void *captured;
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
    void *helixStackRoots;
    ManagedFrames managed;
#if defined(HELIX_ONESHOT_SF)
    void *sfs;
#endif
#endif
} StackSlot;

#define STACK_SLOTS_PER_BLOCK 80

typedef struct StackSlotBlock {
    struct StackSlotBlock *next;
    size_t used;
    StackSlot slots[STACK_SLOTS_PER_BLOCK];
} StackSlotBlock;

static StackSlotBlock *stackSlots;

#define FOREACH_STACK_SLOT(slot)                                               \
    for (StackSlotBlock *slot##Block = stackSlots; slot##Block != NULL;        \
         slot##Block = slot##Block->next)                                      \
        for (StackSlot *slot = slot##Block->slots,                             \
                       *slot##End = slot + slot##Block->used;                  \
             slot < slot##End; slot++)

typedef struct SuspendedStack {
    void *top;       // lowest address in use, NULL while not handed over
    void *bottom;    // highest address
    void *guardPage; // inaccessible, may lie inside [top, bottom)
    struct SuspendedStack *next;
    StackSlot *slot;
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
    void *helixStackRoots;
    ManagedFrames managed;
    // The last young pause that scanned this stack since it was captured.
    uint32_t pausedIn;
#if defined(HELIX_ONESHOT_SF)
    void *sfs;
#endif
#endif
} SuspendedStack;

#ifdef _WIN32
// TEB stack fields, checked by exception dispatch and stack growth.
typedef struct TebStack {
    void *base;         // NT_TIB.StackBase
    void *limit;        // NT_TIB.StackLimit
    void *deallocation; // TEB.DeallocationStack
} TebStack;
#define TEB_DEALLOCATION_STACK 0x1478 // also in switchStacks
#endif

typedef struct Coroutine Coroutine;
struct Coroutine {
    SuspendedStack captured; // first: a SuspendedStacks object points here
    StackSlot *slot;         // what the collector reads about this stack
    void *sp;                // saved by the switch while parked
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
    void *helixStackRoots;
    ManagedFrames managed;
#if defined(HELIX_ONESHOT_SF)
    void *sfs;
    uint16_t sfsCsrAddrMask;
    uintptr_t sfsCsrSaveAddrs[16];
    uintptr_t sfsOrigCsrVals[16];
#endif
#endif
    Coroutine *returnTo;
    Coroutine *from; // the coroutine that last switched to this one
    CoroutineState state;
    ThreadInfo *thread; // owner of a THREAD coroutine
    void *threadBottom; // of a THREAD coroutine, as the collector knows it
    void *mapping;      // start of the stack mapping this struct lives in
    StackBounds bounds;
    // ThreadInfo.pendingStackOverflowException while this stack does not run.
    bool pendingOverflow;
    // ThreadInfo.stackGuardOpen while this stack does not run.
    bool guardOpen;
#ifdef _WIN32
    TebStack teb;
    // ThreadInfo.lastResortGuard while this stack does not run.
    void *lastResortGuard;
#endif

    // Values handed over by a switch. No safepoint runs between the store
    // and the read on the other side.
    ContinuationBody *body;
    void *bodyArg;
    void *result;
    void *resumeArg;
    SuspendRequest request;

    // Set on the coroutine that suspended or broke out. With suspend it
    // stands for the whole continuation: the coroutines from it up to `label`.
    Coroutine *label;
    Coroutine *nextUnreachable;
};

typedef struct ThreadState {
    Coroutine *current;
    Coroutine *pool; // free coroutines, linked through `returnTo`
    int poolSize;
    ThreadInfo *info;
} ThreadState;

// On the heap: it has to outlive the thread-local block for the cleanup
// that runs when the thread exits.
static SN_ThreadLocal ThreadState *threadState;

#ifdef _WIN32
static void WINAPI releaseThreadState(void *state);
static DWORD threadStateKey = FLS_OUT_OF_INDEXES;
static INIT_ONCE threadStateKeyOnce = INIT_ONCE_STATIC_INIT;

static BOOL CALLBACK createThreadStateKey(PINIT_ONCE once, PVOID param,
                                          PVOID *context) {
    (void)once, (void)param, (void)context;
    threadStateKey = FlsAlloc(releaseThreadState);
    return threadStateKey != FLS_OUT_OF_INDEXES;
}

static void registerThreadState(ThreadState *thread) {
    if (!InitOnceExecuteOnce(&threadStateKeyOnce, createThreadStateKey, NULL,
                             NULL))
        FATAL("cannot register the thread exit handler");
    FlsSetValue(threadStateKey, thread);
}
#else
static void releaseThreadState(void *state);
static pthread_key_t threadStateKey;
static pthread_once_t threadStateKeyOnce = PTHREAD_ONCE_INIT;

static void createThreadStateKey(void) {
    pthread_key_create(&threadStateKey, releaseThreadState);
}

static void registerThreadState(ThreadState *thread) {
    pthread_once(&threadStateKeyOnce, createThreadStateKey);
    pthread_setspecific(threadStateKey, thread);
}
#endif

// Not inlined: a coroutine can continue on another thread, so the result
// must not be used across a switch.
__attribute__((noinline)) static ThreadState *currentThread(void) {
    ThreadState *thread = threadState;
    if (thread == NULL) {
        thread = calloc(1, sizeof(ThreadState));
        if (thread == NULL)
            FATAL("out of memory");
        thread->info = scalanative_currentThreadInfo();
        threadState = thread;
        registerThreadState(thread);
    }
    return thread;
}

// =============================
// Stacks

/* A coroutine lives at the high end of its own stack mapping; the lowest
 * page is an inaccessible guard. Free coroutines keep their mapping and are
 * linked through `returnTo`. */
static Coroutine *sharedPool;
static int sharedPoolSize;
static Lock sharedPoolLock = LOCK_INITIALIZER;

// Slots are never returned to the system; free ones are linked through
// `bottom`, which is not read while `waitingTop` is unset.
static StackSlot *freeSlots;
static Lock slotsLock = LOCK_INITIALIZER;

// Skips the guard page: a frame larger than the room below the guard can
// leave the stack pointer under it.
static void scanStack(GC_ScanRangeFn *scan, void *ctx, void *top, void *bottom,
                      void *guardPage) {
    ThreadInfo guard = {.stackGuardPage = guardPage};
    StackScanRange ranges[2];
    int count = threadStackScanableRanges(top, bottom, &guard, ranges);
    for (int i = 0; i < count; i++) {
        scan(ctx, ranges[i].from, ranges[i].to);
    }
}

#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
static void scanParkedStack(GC_ScanRangeFn *scan, void *ctx, void *top,
                            void *bottom, void *guardPage,
                            const ManagedFrames *managed, uint32_t *pausedIn) {
#if defined(HELIX_ONESHOT_MANAGED_FRAMES)
    // After a near overflow a frame can extend across the guard page, which the
    // exact walk does not avoid.
    const bool isClear =
        guardPage == NULL || guardPage < top || guardPage >= bottom;
    void *end = isClear ? scalanative_helix_scan_parked_frames(
                              managed->retSlot, managed->callerSp, managed->end,
                              top, bottom, pausedIn, scan, ctx)
                        : NULL;
    if (end != NULL) {
        // Below the managed frames lies one runtime frame. It keeps no
        // reference across the switch, so of its words only the registers
        // that it and the switch saved for the managed callers matter; the
        // rest is left over from calls that returned.
        char *saved = (char *)managed->callerSp - ENTRY_SAVED_REGISTERS;
        char *switched = (char *)top + SWITCH_SAVED_REGISTERS;
        if (switched < saved) {
            if (switched != top)
                scan(ctx, top, switched);
            scan(ctx, saved, managed->callerSp);
        } else {
            scan(ctx, top, managed->callerSp);
        }
        // Above the managed frames of a coroutine lies only the frame of
        // scalanative_continuation_main, which holds no reference.
        if (end != managed->end)
            scanStack(scan, ctx, end, bottom, guardPage);
        return;
    }
#else
    (void)managed, (void)pausedIn;
#endif
    scanStack(scan, ctx, top, bottom, guardPage);
}
#else
#define scanParkedStack(scan, ctx, top, bottom, guardPage, managed, pausedIn)  \
    scanStack(scan, ctx, top, bottom, guardPage)
#endif

#if defined(PRECISE_STACK_ONESHOT)
/* Side table keeping Coroutine, SuspendedStack, and StackSlot layouts
 * completely untouched when SCALANATIVE_PRECISE_STACK is enabled for Commix
 * or Immix. Uses dual 1024-bucket chained hash tables for O(1) lookup by
 * coro or slot. Mutator operations serialize on psOneshotLock; STW GC
 * lookups use pthread_mutex_trylock so they never deadlock if a mutator is
 * stopped mid-mutation (falling back safely to conservative scanStack). */
#define PS_ONESHOT_BUCKETS 1024U
#define PS_ONESHOT_BUCKET_MASK (PS_ONESHOT_BUCKETS - 1U)

typedef struct PsOneshotEntry {
    const void *coro;
    const void *slot;
    StackFrameSlice *sfs;
    bool parked;
    struct PsOneshotEntry *nextCoro;
    struct PsOneshotEntry *nextSlot;
} PsOneshotEntry;

static pthread_mutex_t psOneshotLock = PTHREAD_MUTEX_INITIALIZER;
static PsOneshotEntry *psCoroBuckets[PS_ONESHOT_BUCKETS];
static PsOneshotEntry *psSlotBuckets[PS_ONESHOT_BUCKETS];

static inline size_t ps_oneshot_hash_ptr(const void *p) {
    uintptr_t v = (uintptr_t)p;
    v ^= v >> 16;
    v *= (uintptr_t)0x9E3779B97F4A7C15ULL;
    v ^= v >> 32;
    return (size_t)v & PS_ONESHOT_BUCKET_MASK;
}

static void ps_oneshot_unlink_slot_locked(PsOneshotEntry *target) {
    if (target->slot == NULL) {
        return;
    }
    size_t sb = ps_oneshot_hash_ptr(target->slot);
    PsOneshotEntry **link = &psSlotBuckets[sb];
    while (*link != NULL) {
        if (*link == target) {
            *link = target->nextSlot;
            target->nextSlot = NULL;
            return;
        }
        link = &(*link)->nextSlot;
    }
}

static void ps_oneshot_destroy_sfs(StackFrameSlice *sfs) {
    if (sfs == NULL) {
        return;
    }
    uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&sfs->flags);
    if ((flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED) {
        (void)StackSliceDelimccOneshot_Resume(sfs, NULL, 0U, NULL);
    }
    StackSliceDelimccOneshot_Destroy(sfs);
}

static bool ps_oneshot_set(const void *coro, const void *slot,
                           StackFrameSlice *sfs) {
    if (coro == NULL || sfs == NULL) {
        ps_oneshot_destroy_sfs(sfs);
        return false;
    }
    PsOneshotEntry *fresh = (PsOneshotEntry *)calloc(1, sizeof(PsOneshotEntry));
    if (fresh == NULL) {
        ps_oneshot_destroy_sfs(sfs);
        return false;
    }
    StackFrameSlice *staleSfs = NULL;
    pthread_mutex_lock(&psOneshotLock);
    /* Clear any stale mapping claiming the same slot (e.g., recycled slot). */
    if (slot != NULL) {
        size_t sb = ps_oneshot_hash_ptr(slot);
        PsOneshotEntry **slink = &psSlotBuckets[sb];
        while (*slink != NULL) {
            PsOneshotEntry *cur = *slink;
            if (cur->slot == slot && cur->coro != coro) {
                *slink = cur->nextSlot;
                cur->nextSlot = NULL;
                cur->slot = NULL;
                cur->parked = false;
            } else {
                slink = &cur->nextSlot;
            }
        }
    }
    size_t cb = ps_oneshot_hash_ptr(coro);
    for (PsOneshotEntry *it = psCoroBuckets[cb]; it != NULL; it = it->nextCoro) {
        if (it->coro == coro) {
            staleSfs = it->sfs;
            ps_oneshot_unlink_slot_locked(it);
            it->slot = slot;
            it->sfs = sfs;
            it->parked = false;
            if (slot != NULL) {
                size_t sb = ps_oneshot_hash_ptr(slot);
                it->nextSlot = psSlotBuckets[sb];
                psSlotBuckets[sb] = it;
            }
            pthread_mutex_unlock(&psOneshotLock);
            free(fresh);
            ps_oneshot_destroy_sfs(staleSfs);
            return true;
        }
    }
    fresh->coro = coro;
    fresh->slot = slot;
    fresh->sfs = sfs;
    fresh->parked = false;
    fresh->nextCoro = psCoroBuckets[cb];
    psCoroBuckets[cb] = fresh;
    if (slot != NULL) {
        size_t sb = ps_oneshot_hash_ptr(slot);
        fresh->nextSlot = psSlotBuckets[sb];
        psSlotBuckets[sb] = fresh;
    }
    pthread_mutex_unlock(&psOneshotLock);
    return true;
}

static StackFrameSlice *ps_oneshot_remove(const void *coro) {
    if (coro == NULL) {
        return NULL;
    }
    StackFrameSlice *sfs = NULL;
    pthread_mutex_lock(&psOneshotLock);
    size_t cb = ps_oneshot_hash_ptr(coro);
    PsOneshotEntry **link = &psCoroBuckets[cb];
    while (*link != NULL) {
        PsOneshotEntry *cur = *link;
        if (cur->coro == coro) {
            *link = cur->nextCoro;
            ps_oneshot_unlink_slot_locked(cur);
            sfs = cur->sfs;
            free(cur);
            break;
        }
        link = &cur->nextCoro;
    }
    pthread_mutex_unlock(&psOneshotLock);
    return sfs;
}

static void ps_oneshot_set_parked(const void *coro, bool parked) {
    if (coro == NULL) {
        return;
    }
    pthread_mutex_lock(&psOneshotLock);
    size_t cb = ps_oneshot_hash_ptr(coro);
    for (PsOneshotEntry *it = psCoroBuckets[cb]; it != NULL; it = it->nextCoro) {
        if (it->coro == coro) {
            it->parked = parked;
            break;
        }
    }
    pthread_mutex_unlock(&psOneshotLock);
}

static StackFrameSlice *ps_oneshot_get_by_coro(const void *coro,
                                                bool requireParked,
                                                bool isStw) {
    if (coro == NULL) {
        return NULL;
    }
    if (isStw) {
        if (pthread_mutex_trylock(&psOneshotLock) != 0) {
            return NULL;
        }
    } else {
        pthread_mutex_lock(&psOneshotLock);
    }
    StackFrameSlice *sfs = NULL;
    size_t cb = ps_oneshot_hash_ptr(coro);
    for (PsOneshotEntry *it = psCoroBuckets[cb]; it != NULL; it = it->nextCoro) {
        if (it->coro == coro) {
            if (!requireParked || it->parked) {
                sfs = it->sfs;
            }
            break;
        }
    }
    pthread_mutex_unlock(&psOneshotLock);
    return sfs;
}

static StackFrameSlice *ps_oneshot_get_by_slot_stw(const void *slot) {
    if (slot == NULL) {
        return NULL;
    }
    if (pthread_mutex_trylock(&psOneshotLock) != 0) {
        return NULL;
    }
    StackFrameSlice *sfs = NULL;
    size_t sb = ps_oneshot_hash_ptr(slot);
    for (PsOneshotEntry *it = psSlotBuckets[sb]; it != NULL; it = it->nextSlot) {
        if (it->slot == slot) {
            if (it->parked) {
                sfs = it->sfs;
            }
            break;
        }
    }
    pthread_mutex_unlock(&psOneshotLock);
    return sfs;
}

typedef struct PsOneshotScanCtx {
    GC_ScanRangeFn *scan;
    void *ctx;
} PsOneshotScanCtx;

static void ps_oneshot_mark_slot(void **slot, void *ctx) {
    PsOneshotScanCtx *sctx = (PsOneshotScanCtx *)ctx;
    if (sctx != NULL && sctx->scan != NULL && slot != NULL) {
        sctx->scan(sctx->ctx, slot, slot + 1);
    }
}

static int ps_oneshot_fallback(uintptr_t curSp, uint32_t remainingBytes,
                               uintptr_t curIP, void *ctx) {
    (void)curIP;
    PsOneshotScanCtx *sctx = (PsOneshotScanCtx *)ctx;
    if (sctx != NULL && sctx->scan != NULL && remainingBytes != 0U) {
        uintptr_t end = curSp + (uintptr_t)remainingBytes;
        if (end > curSp) {
            sctx->scan(sctx->ctx, (void *)curSp, (void *)end);
        }
    }
    return 0;
}

static bool ps_oneshot_scan(StackFrameSlice *sfs, void *guardPage,
                            GC_ScanRangeFn *scan, void *ctx) {
    if (sfs == NULL || scan == NULL) {
        return false;
    }
    PsOneshotScanCtx sctx = {.scan = scan, .ctx = ctx};
    uintptr_t guardAddr = (uintptr_t)guardPage;
    size_t guardSize = (guardPage != NULL) ? resolvePageSize() : 0U;
#if defined(SCALANATIVE_GC_COMMIX)
    const CommixPreciseStackState *st = CommixPreciseStack_GetGlobal();
    if (st == NULL) {
        return false;
    }
    return CommixPreciseStack_ScanOneshotSliceSTW(
        st, sfs, guardAddr, guardSize, ps_oneshot_mark_slot,
        ps_oneshot_fallback, &sctx, NULL);
#else
    const ImmixPreciseStackState *st = ImmixPreciseStack_GetGlobal();
    if (st == NULL) {
        return false;
    }
    return ImmixPreciseStack_ScanOneshotSliceSTW(
        st, sfs, guardAddr, guardSize, ps_oneshot_mark_slot,
        ps_oneshot_fallback, &sctx, NULL);
#endif
}
#endif

#if defined(HELIX_ONESHOT_SF)
static bool helixVisitSuspendedStackChain(void *handle,
                                          bool (*visitFn)(void *sfs, void *ctx),
                                          void *ctx) {
    SuspendedStack *ss = (SuspendedStack *)handle;
    if (ss == NULL || visitFn == NULL) {
        return false;
    }
    bool anyDirty = false;
    size_t visited = 0;
    for (SuspendedStack *it = ss; it != NULL; it = it->next) {
        if (++visited > 65536U) {
            return true;
        }
        if (it->sfs == NULL) {
            anyDirty = true;
        } else if (visitFn(it->sfs, ctx)) {
            anyDirty = true;
        }
    }
    return anyDirty;
}

static bool helixVisitWaitingStacks(bool (*visitFn)(void *sfs, void *ctx),
                                    void *ctx) {
    if (visitFn == NULL) {
        return false;
    }
    bool anyDirty = false;
    FOREACH_STACK_SLOT(slot) {
        void *top =
            atomic_load_explicit(&slot->waitingTop, memory_order_relaxed);
        if (top != NULL && slot->sfs != NULL) {
            if (visitFn(slot->sfs, ctx)) {
                anyDirty = true;
            }
        }
    }
    return anyDirty;
}
#endif

// GC_RootProviderFn: the stacks that wait for a coroutine.
static void scanWaitingStacks(void *data, GC_ScanRangeFn *scan, void *ctx) {
    (void)data;
    FOREACH_STACK_SLOT(slot) {
        void *top =
            atomic_load_explicit(&slot->waitingTop, memory_order_relaxed);
        if (top != NULL) {
#if defined(HELIX_ONESHOT_SF)
            if (!(slot->sfs != NULL && scan != NULL && ctx != NULL &&
                  scalanative_helix_oneshot_sfs_scan(
                      slot->sfs, top, slot->bottom, slot->guardPage,
                      resolvePageSize(), scan, ctx))) {
                scanParkedStack(scan, ctx, top, slot->bottom, slot->guardPage,
                                &slot->managed, NULL);
            }
#elif defined(PRECISE_STACK_ONESHOT)
            if (!ps_oneshot_scan(ps_oneshot_get_by_slot_stw(slot),
                                 slot->guardPage, scan, ctx)) {
                scanParkedStack(scan, ctx, top, slot->bottom, slot->guardPage,
                                &slot->managed, NULL);
            }
#else
            scanParkedStack(scan, ctx, top, slot->bottom, slot->guardPage,
                            &slot->managed, NULL);
#endif
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
            scalanative_helix_scan_suspended_stack_roots(slot->helixStackRoots,
                                                         scan, ctx);
#endif
        }
    }
}

// GC_ObjectTracerFn: the stacks of the continuation that a SuspendedStacks
// object points to with its first field.
static void scanCapturedStacks(void **fields, GC_ScanRangeFn *scan, void *ctx) {
    SuspendedStack *stacks = fields[0];
    // Empty until the continuation is handed over to its object.
    if (stacks == NULL || stacks->top == NULL)
        return;
    // PITFALL: Do not use default `memory_order_seq_cst` here: on x86_64 every
    // `seq_cst` store emits `LOCK XCHG`, adding 20k serializing atomic locks
    // inside Final-Mark STW. `scanCapturedStacks` runs inside STW (whose exit
    // barrier executes a full `seq_cst` fence before `sweepStackSlots` reads
    // `markedIn`), so `memory_order_release` is strictly sufficient.
    atomic_store_explicit(&stacks->slot->markedIn, scalanative_GC_mark_cycle(),
                          memory_order_release);
    for (SuspendedStack *it = stacks; it != NULL; it = it->next) {
#if defined(HELIX_ONESHOT_SF)
        if (!(it->sfs != NULL && scan != NULL && ctx != NULL &&
              scalanative_helix_oneshot_sfs_scan(
                  it->sfs, it->top, it->bottom, it->guardPage,
                  resolvePageSize(), scan, ctx))) {
            scanParkedStack(scan, ctx, it->top, it->bottom, it->guardPage,
                            &it->managed, &it->pausedIn);
        }
#elif defined(PRECISE_STACK_ONESHOT)
        if (!ps_oneshot_scan(ps_oneshot_get_by_coro(it, true, true),
                             it->guardPage, scan, ctx)) {
            scanParkedStack(scan, ctx, it->top, it->bottom, it->guardPage,
                            &it->managed, &it->pausedIn);
        }
#else
        scanParkedStack(scan, ctx, it->top, it->bottom, it->guardPage,
                        &it->managed, &it->pausedIn);
#endif
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
        scalanative_helix_scan_suspended_stack_roots(it->helixStackRoots, scan,
                                                     ctx);
#endif
    }
}

// GC_ObjectTracerFn of an anchor: {slot, capture number}. An anchor that died
// earlier can still be marked, so the stacks are read through the slot,
// which is never freed, and only while it holds that capture.
static void scanAnchoredStacks(void **fields, GC_ScanRangeFn *scan, void *ctx) {
    StackSlot *slot = fields[0];
    if ((uintptr_t)atomic_load(&slot->capture) != (uintptr_t)fields[1])
        return;
    atomic_store_explicit(&slot->markedIn, scalanative_GC_mark_cycle(),
                          memory_order_release);
    // The first stack; a SuspendedStack is the start of its coroutine.
    for (SuspendedStack *it = slot->captured; it != NULL; it = it->next) {
#if defined(HELIX_ONESHOT_SF)
        if (!(it->sfs != NULL && scan != NULL && ctx != NULL &&
              scalanative_helix_oneshot_sfs_scan(
                  it->sfs, it->top, it->bottom, it->guardPage,
                  resolvePageSize(), scan, ctx))) {
            scanParkedStack(scan, ctx, it->top, it->bottom, it->guardPage,
                            &it->managed, &it->pausedIn);
        }
#elif defined(PRECISE_STACK_ONESHOT)
        if (!ps_oneshot_scan(ps_oneshot_get_by_coro(it, true, true),
                             it->guardPage, scan, ctx)) {
            scanParkedStack(scan, ctx, it->top, it->bottom, it->guardPage,
                            &it->managed, &it->pausedIn);
        }
#else
        scanParkedStack(scan, ctx, it->top, it->bottom, it->guardPage,
                        &it->managed, &it->pausedIn);
#endif
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
        scalanative_helix_scan_suspended_stack_roots(it->helixStackRoots, scan,
                                                     ctx);
#endif
    }
}

#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
extern void scalanative_helix_set_handle_prefetcher(
    void (*prefetch)(void *const *handles, size_t count));
extern void scalanative_helix_set_slot_prefetcher(
    void (*prefetch)(void *const *handles, size_t count));

// Loads what scanCapturedStacks touches first: the slot that it marks and the
// innermost frames, which lie at the low end of the stack.
static void prefetchCapturedStacks(void *const *handles, size_t count) {
    enum { LINES = 4, LINE_BYTES = 64 };
    for (size_t i = 0; i < count; i++) {
        const SuspendedStack *stacks = handles[i];
        if (stacks->top == NULL)
            continue;
        __builtin_prefetch(stacks->slot, 1);
        for (int line = 0; line < LINES; line++)
            __builtin_prefetch((const char *)stacks->top + line * LINE_BYTES);
    }
}

// Slot-only write prefetcher for Final-Mark STW dormant-VT `markedIn` stamping
// (`helix_noopScanRange`): prefetches `stacks->slot` for write without pulling
// cold stack frames into L1/L2.
static void prefetchCapturedSlots(void *const *handles, size_t count) {
    for (size_t i = 0; i < count; i++) {
        const SuspendedStack *stacks = handles[i];
        if (stacks->top == NULL)
            continue;
        __builtin_prefetch(stacks->slot, 1);
    }
}
#endif

static StackSlot *acquireSlot(void) {
    lock(&slotsLock);
    StackSlot *slot = freeSlots;
    if (slot != NULL) {
        freeSlots = slot->bottom;
    } else {
        StackSlotBlock *block = stackSlots;
        if (block == NULL &&
            !scalanative_GC_add_root_provider(scanWaitingStacks, NULL))
            FATAL("cannot register the stacks with the GC");
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
        if (block == NULL) {
            scalanative_helix_set_handle_prefetcher(prefetchCapturedStacks);
            scalanative_helix_set_slot_prefetcher(prefetchCapturedSlots);
        }
#endif
        if (block == NULL || block->used == STACK_SLOTS_PER_BLOCK) {
            block = calloc(1, sizeof(StackSlotBlock));
            if (block == NULL)
                FATAL("out of memory");
            block->next = stackSlots;
            stackSlots = block;
        }
        slot = &block->slots[block->used++];
    }
    unlock(&slotsLock);
    return slot;
}

static void releaseSlot(StackSlot *slot) {
    lock(&slotsLock);
#if defined(HELIX_ONESHOT_SF)
    slot->sfs = NULL;
#endif
    slot->bottom = freeSlots;
    freeSlots = slot;
    unlock(&slotsLock);
}

#ifdef _WIN32
// Pages kept committed in a free stack.
#define INITIAL_PAGES 2

// Decommits all but the initial pages and re-arms the guard region. It is
// as large as a thread's stack guarantee: with large processor state (AMX)
// an exception frame spans several pages and must not skip the guard.
static bool resetStack(Coroutine *coroutine) {
    size_t page = resolvePageSize();
    size_t guardSize = scalanative_StackOverflowGuards_size();
    char *low = coroutine->teb.deallocation;
    char *limit = (char *)coroutine->teb.base - INITIAL_PAGES * page;
    char *guard = limit - guardSize;
    if (coroutine->teb.limit == limit)
        return true; // never grew: the guard region is still armed
    if (!VirtualFree(low, (size_t)(limit - low), MEM_DECOMMIT) ||
        VirtualAlloc(guard, guardSize, MEM_COMMIT,
                     PAGE_READWRITE | PAGE_GUARD) == NULL)
        return false;
    coroutine->teb.limit = limit;
    return true;
}

// Reserved, then committed on demand like a thread stack; the coroutine
// lives at the high end.
static Coroutine *mapCoroutine(void) {
    size_t page = resolvePageSize();
    char *low = VirtualAlloc(NULL, STACK_SIZE, MEM_RESERVE, PAGE_READWRITE);
    if (low == NULL)
        return NULL;
    char *high = low + STACK_SIZE;
    Coroutine *coroutine =
        (Coroutine *)(((uintptr_t)high - sizeof(Coroutine)) & ~(uintptr_t)15);
    bool mapped =
        VirtualAlloc(high - INITIAL_PAGES * page, INITIAL_PAGES * page,
                     MEM_COMMIT, PAGE_READWRITE) != NULL;
    if (mapped) {
        coroutine->teb = (TebStack){.base = high, .deallocation = low};
        mapped = resetStack(coroutine);
    }
    if (!mapped) {
        VirtualFree(low, 0, MEM_RELEASE);
        return NULL;
    }
    size_t usable = (size_t)((char *)coroutine - low);
    coroutine->mapping = low;
    // As for thread stacks, see stackOverflowGuards.c.
    coroutine->bounds =
        (StackBounds){.top = low,
                      .bottom = coroutine,
                      .guardPage = low + scalanative_StackOverflowGuards_size(),
                      .guardLow = NULL,
                      .size = usable,
                      .maxSize = usable};
    coroutine->slot = acquireSlot();
    return coroutine;
}

static void unmapCoroutine(Coroutine *coroutine) {
    releaseSlot(coroutine->slot);
    VirtualFree(coroutine->mapping, 0, MEM_RELEASE);
}

// A stack that overflowed has no guard region left.
static bool overflowed(Coroutine *coroutine) {
    return (char *)coroutine->teb.limit <
           (char *)coroutine->bounds.guardPage +
               scalanative_StackOverflowGuards_size();
}

static bool releasePages(Coroutine *coroutine) { return resetStack(coroutine); }

static void reusePages(Coroutine *coroutine) { (void)coroutine; }
#else
// Low to high: an inaccessible page, room to handle a stack overflow, the
// guard page that detects one (stackOverflowGuards.c), then the stack and
// the coroutine itself. The room stays inaccessible until an overflow, so a
// stack is two mappings to the system: Linux limits their number. Returns
// NULL when the system refuses the mapping.
static Coroutine *mapCoroutine(void) {
    size_t page = resolvePageSize();
    size_t size = STACK_SIZE + page;
    int flags = MAP_PRIVATE | MAP_ANON;
#ifdef __OpenBSD__
    flags |= MAP_STACK; // required for stack memory there
#endif
    // Not elsewhere: on FreeBSD MAP_STACK maps a region the kernel grows on
    // demand, which does not keep the guard set below.
    char *low = mmap(NULL, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (low == MAP_FAILED)
        return NULL;
    char *top = low + page;
    char *guardPage = top + scalanative_StackOverflowGuards_size();
    if (mprotect(low, (size_t)(guardPage + page - low), PROT_NONE) != 0) {
        munmap(low, size);
        return NULL;
    }
    Coroutine *coroutine =
        (Coroutine *)(((uintptr_t)low + size - sizeof(Coroutine)) &
                      ~(uintptr_t)15);
    size_t usable = (size_t)((char *)coroutine - top);
    coroutine->mapping = low;
    coroutine->bounds = (StackBounds){.top = top,
                                      .bottom = coroutine,
                                      .guardPage = guardPage,
                                      .guardLow = top,
                                      .size = usable,
                                      .maxSize = usable};
    coroutine->slot = acquireSlot();
#if defined(HELIX_ONESHOT_SF)
    scalanative_helix_oneshot_register_chain_visitor(
        helixVisitSuspendedStackChain);
    scalanative_helix_oneshot_register_waiting_visitor(
        helixVisitWaitingStacks);
    coroutine->sfs = scalanative_helix_oneshot_sfs_create();
#elif defined(PRECISE_STACK_ONESHOT)
    (void)ps_oneshot_set(coroutine, coroutine->slot,
                         StackSliceDelimccOneshot_Create());
#endif
    return coroutine;
}

static void unmapCoroutine(Coroutine *coroutine) {
#if defined(HELIX_ONESHOT_SF)
    scalanative_helix_oneshot_sfs_destroy(coroutine->sfs);
    coroutine->sfs = NULL;
#elif defined(PRECISE_STACK_ONESHOT)
    ps_oneshot_destroy_sfs(ps_oneshot_remove(coroutine));
#endif
    releaseSlot(coroutine->slot);
    munmap(coroutine->mapping, STACK_SIZE + resolvePageSize());
}

// Advises the system about the memory of a free stack, except the page of
// the coroutine itself.
static void adviseStack(Coroutine *coroutine, int advice) {
    size_t page = resolvePageSize();
    char *low = (char *)coroutine->bounds.guardPage + page;
    char *high = (char *)((uintptr_t)coroutine & ~(uintptr_t)(page - 1));
    madvise(low, (size_t)(high - low), advice);
}

#if defined(__APPLE__)
#define RELEASE_PAGES MADV_FREE_REUSABLE
#elif defined(__linux__)
#define RELEASE_PAGES MADV_DONTNEED
#else
#define RELEASE_PAGES MADV_FREE
#endif

static bool releasePages(Coroutine *coroutine) {
    adviseStack(coroutine, RELEASE_PAGES);
    return true;
}

static void reusePages(Coroutine *coroutine) {
#if defined(__APPLE__)
    // Without it the pages used again are not accounted to the process.
    adviseStack(coroutine, MADV_FREE_REUSE);
#else
    (void)coroutine;
#endif
}
#endif // _WIN32

// Stacks in the shared pool hold no memory besides the coroutine.
static bool giveShared(Coroutine *coroutine) {
    lock(&sharedPoolLock);
    bool pooled = sharedPoolSize < SHARED_POOL_CAPACITY;
    if (pooled)
        sharedPoolSize++;
    unlock(&sharedPoolLock);
    if (!pooled)
        return false;
    bool released = releasePages(coroutine);
    lock(&sharedPoolLock);
    if (released) {
        coroutine->returnTo = sharedPool;
        sharedPool = coroutine;
    } else
        sharedPoolSize--;
    unlock(&sharedPoolLock);
    return released;
}

static Coroutine *takeShared(void) {
    lock(&sharedPoolLock);
    Coroutine *coroutine = sharedPool;
    if (coroutine != NULL) {
        sharedPool = coroutine->returnTo;
        sharedPoolSize--;
    }
    unlock(&sharedPoolLock);
    if (coroutine != NULL)
        reusePages(coroutine);
    return coroutine;
}

// Runs when a thread exits.
#ifdef _WIN32
static void WINAPI releaseThreadState(void *state) {
#else
static void releaseThreadState(void *state) {
#endif
    ThreadState *thread = state;
    while (thread->pool != NULL) {
        Coroutine *coroutine = thread->pool;
        thread->pool = coroutine->returnTo;
        if (!giveShared(coroutine))
            unmapCoroutine(coroutine);
    }
    if (thread->current != NULL && thread->current->state == THREAD) {
        releaseSlot(thread->current->slot);
        free(thread->current);
    }
    free(thread);
}

// A pooled coroutine keeps its mapping, bounds and guards; every other
// field is set again before it is read. Returns NULL when none is free and
// the system refuses a new mapping.
static Coroutine *acquire(ThreadState *thread) {
    Coroutine *coroutine = thread->pool;
    if (coroutine != NULL) {
        thread->pool = coroutine->returnTo;
        thread->poolSize--;
        return coroutine;
    }
    coroutine = takeShared();
    return coroutine != NULL ? coroutine : mapCoroutine();
}

static void destroy(ThreadState *thread, Coroutine *coroutine) {
#ifdef _WIN32
    if (overflowed(coroutine) && !resetStack(coroutine)) {
        unmapCoroutine(coroutine);
        return;
    }
    coroutine->lastResortGuard = NULL;
#else
    // An overflow opened the guard and nothing closed it again.
    if (coroutine->guardOpen) {
        char *guardLow = coroutine->bounds.guardLow;
        char *guardEnd =
            (char *)coroutine->bounds.guardPage + resolvePageSize();
        mprotect(guardLow, (size_t)(guardEnd - guardLow), PROT_NONE);
        coroutine->guardOpen = false;
    }
#endif
    coroutine->pendingOverflow = false;
    if (thread->poolSize < LOCAL_POOL_CAPACITY) {
        coroutine->returnTo = thread->pool;
        thread->pool = coroutine;
        thread->poolSize++;
    } else if (!giveShared(coroutine)) {
        unmapCoroutine(coroutine);
    }
}

/* Switches stacks: saves the frame pointer, a resume address and the
 * floating point control state below the stack pointer, stores the stack
 * pointer in `*saveSp`, and continues what was saved at `loadSp`, possibly on
 * another thread later.
 *
 * Every other register is declared clobbered, so the compiler keeps the
 * callee-saved ones of the callers, vector registers included, in the frame
 * of the enclosing function, where the collector finds them. Being inlined
 * gives each use its own indirect jump, which predicts well; a shared one
 * would alternate between targets.
 *
 * The control state (rounding mode, exception masks) is callee-saved by the
 * ABI and belongs to the computation, not to the thread it happens to run
 * on: without switching it, a mode set before a suspend would stay on the
 * carrier and be lost by the continuation.
 *
 * SWITCH_FRAME bytes are used below the stack pointer, past any red zone.
 * FRAME_PC is the word of the saved stack pointer that holds the resume
 * address and FRAME_FP the one that holds the frame pointer;
 * prepareControlState fills in the control state.
 */
#if defined(__aarch64__) && defined(_WIN32)
// As below, also switching the TEB stack fields (x18 is the TEB).
#define SWITCH_FRAME 32
#define FRAME_PC 1
#define FRAME_FP 0
static inline __attribute__((always_inline)) void
switchStacks(void **saveSp, void *loadSp, TebStack *saveTeb,
             TebStack *loadTeb) {
    register void **save __asm__("x0") = saveSp;
    register void *load __asm__("x1") = loadSp;
    register TebStack *saveStack __asm__("x2") = saveTeb;
    register TebStack *loadStack __asm__("x3") = loadTeb;
    __asm__ volatile(
        "adr x9, 1f\n"
        "mrs x10, fpcr\n"
        "stp x29, x9, [sp, #-32]!\n"
        "str x10, [sp, #16]\n"
        "ldr x11, [x18, #0x10]\n"
        "str x11, [x2, #8]\n"
        "mov x9, sp\n"
        "str x9, [x0]\n"
        "mov sp, x1\n"
        "ldr x11, [x3]\n"
        "str x11, [x18, #0x8]\n"
        "ldr x11, [x3, #8]\n"
        "str x11, [x18, #0x10]\n"
        "ldr x11, [x3, #16]\n"
        "str x11, [x18, #0x1478]\n"
        "ldr x10, [sp, #16]\n"
        "mrs x11, fpcr\n"
        "cmp x10, x11\n"
        "b.eq 2f\n"
        "msr fpcr, x10\n"
        "2: ldp x29, x9, [sp], #32\n"
        "br x9\n"
        "1: hint #36\n" // bti j
        : "+r"(save), "+r"(load), "+r"(saveStack), "+r"(loadStack)
        :
        : "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
          "x15", "x16", "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25",
          "x26", "x27", "x28", "x30", "v0", "v1", "v2", "v3", "v4", "v5", "v6",
          "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16",
          "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26",
          "v27", "v28", "v29", "v30", "v31", "cc", "memory");
}

static void prepareControlState(void **sp) {
    uint64_t fpcr;
    __asm__("mrs %0, fpcr" : "=r"(fpcr));
    sp[2] = (void *)fpcr;
}
#elif defined(__aarch64__)
#define SWITCH_FRAME 144
#define FRAME_PC 1
#define FRAME_FP 0
// x18 is reserved by the platform on Apple and Android (shadow call stack);
// elsewhere it is an ordinary register that the switch does not preserve.
#if defined(__APPLE__) || defined(__ANDROID__)
#define PLATFORM_REGISTER
#else
#define PLATFORM_REGISTER "x18",
#endif
static inline __attribute__((always_inline)) void switchStacks(void **saveSp,
                                                               void *loadSp) {
    register void **save __asm__("x0") = saveSp;
    register void *load __asm__("x1") = loadSp;
    __asm__ volatile("adr x9, 1f\n"
                     "mrs x10, fpcr\n"
                     "stp x29, x9, [sp, #-144]!\n"
                     "str x10, [sp, #16]\n"
                     "mov x9, sp\n"
                     "str x9, [x0]\n"
                     "mov sp, x1\n"
                     "ldr x10, [sp, #16]\n"
                     "mrs x11, fpcr\n"
                     "cmp x10, x11\n"
                     "b.eq 2f\n"
                     "msr fpcr, x10\n" // slow, and rarely needed
                     "2: ldp x29, x9, [sp], #144\n"
                     "br x9\n"
                     "1: hint #36\n" // bti j
                     : "+r"(save), "+r"(load)
                     :
                     : PLATFORM_REGISTER "x2", "x3", "x4", "x5", "x6", "x7",
                       "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
                       "x16", "x17", "x19", "x20", "x21", "x22", "x23", "x24",
                       "x25", "x26", "x27", "x28", "x30", "v0", "v1", "v2",
                       "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11",
                       "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19",
                       "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27",
                       "v28", "v29", "v30", "v31", "cc", "memory");
}

static void prepareControlState(void **sp) {
    uint64_t fpcr;
    __asm__("mrs %0, fpcr" : "=r"(fpcr));
    sp[2] = (void *)fpcr;
}
#elif defined(__x86_64__) && defined(_WIN32)
/* As below, also saving the TEB stack limit to `saveTeb` and loading the
 * TEB stack fields from `loadTeb`. No memory access between switching rsp
 * and the TEB: the system grows only the stack the TEB describes. */
#define SWITCH_FRAME 24
#define FRAME_PC 2
#define FRAME_FP 1
static inline __attribute__((always_inline)) void
switchStacks(void **saveSp, void *loadSp, TebStack *saveTeb,
             TebStack *loadTeb) {
    register void **save __asm__("rdi") = saveSp;
    register void *load __asm__("rsi") = loadSp;
    register TebStack *saveStack __asm__("rcx") = saveTeb;
    register TebStack *loadStack __asm__("rdx") = loadTeb;
    __asm__ volatile("leaq 1f(%%rip), %%rax\n"
                     "pushq %%rax\n"
                     "pushq %%rbp\n"
                     "subq $8, %%rsp\n"
                     "stmxcsr (%%rsp)\n"
                     "fnstcw 4(%%rsp)\n"
                     "movq %%gs:0x10, %%rax\n"
                     "movq %%rax, 8(%%rcx)\n"
                     "movq %%rsp, (%%rdi)\n"
                     "movq %%rsi, %%rsp\n"
                     "movq (%%rdx), %%rax\n"
                     "movq %%rax, %%gs:0x8\n"
                     "movq 8(%%rdx), %%rax\n"
                     "movq %%rax, %%gs:0x10\n"
                     "movq 16(%%rdx), %%rax\n"
                     "movq %%rax, %%gs:0x1478\n"
                     "ldmxcsr (%%rsp)\n"
                     "fldcw 4(%%rsp)\n"
                     "addq $8, %%rsp\n"
                     "popq %%rbp\n"
                     "popq %%rax\n"
                     "jmpq *%%rax\n"
                     "1:\n"
                     : "+r"(save), "+r"(load), "+r"(saveStack), "+r"(loadStack)
                     :
                     : "rax", "rbx", "r8", "r9", "r10", "r11", "r12", "r13",
                       "r14", "r15", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4",
                       "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11",
                       "xmm12", "xmm13", "xmm14", "xmm15", "cc", "memory");
}

static void prepareControlState(void **sp) {
    __asm__("stmxcsr (%0)\n"
            "fnstcw 4(%0)"
            :
            : "r"(sp)
            : "memory");
}

// A null return address above scalanative_continuation_entry ends walks.
#define ENTRY_FRAME 8
#elif defined(__x86_64__)
#define SWITCH_FRAME 152
#define FRAME_PC 2
#define FRAME_FP 1
static inline __attribute__((always_inline)) void switchStacks(void **saveSp,
                                                               void *loadSp) {
    register void **save __asm__("rdi") = saveSp;
    register void *load __asm__("rsi") = loadSp;
    __asm__ volatile("leaq -128(%%rsp), %%rsp\n"
                     "leaq 1f(%%rip), %%rax\n"
                     "pushq %%rax\n"
                     "pushq %%rbp\n"
                     "subq $8, %%rsp\n"
                     "stmxcsr (%%rsp)\n"
                     "fnstcw 4(%%rsp)\n"
                     "movq %%rsp, (%%rdi)\n"
                     "movq %%rsi, %%rsp\n"
                     "ldmxcsr (%%rsp)\n"
                     "fldcw 4(%%rsp)\n"
                     "addq $8, %%rsp\n"
                     "popq %%rbp\n"
                     "popq %%rax\n"
                     "leaq 128(%%rsp), %%rsp\n"
                     "jmpq *%%rax\n"
                     "1:\n"
                     : "+r"(save), "+r"(load)
                     :
                     : "rax", "rbx", "rcx", "rdx", "r8", "r9", "r10", "r11",
                       "r12", "r13", "r14", "r15", "xmm0", "xmm1", "xmm2",
                       "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
                       "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
                       "cc", "memory");
}

// The control words come first, then the frame pointer and the address.
static void prepareControlState(void **sp) {
    __asm__("stmxcsr (%0)\n"
            "fnstcw 4(%0)"
            :
            : "r"(sp)
            : "memory");
}
#elif defined(__i386__)
// No red zone. The x87 registers hold floating point values here, they are
// clobbered as well.
#define SWITCH_FRAME 16
#define FRAME_PC 3
#define FRAME_FP 2
#if defined(__SSE__)
#define SAVE_MXCSR "stmxcsr (%%esp)\n"
#define LOAD_MXCSR "ldmxcsr (%%esp)\n"
#define SSE_REGISTERS                                                          \
    "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
#else
#define SAVE_MXCSR
#define LOAD_MXCSR
#define SSE_REGISTERS
#endif
static inline __attribute__((always_inline)) void switchStacks(void **saveSp,
                                                               void *loadSp) {
    register void **save __asm__("ecx") = saveSp;
    register void *load __asm__("edx") = loadSp;
    __asm__ volatile("calll 0f\n"
                     "0: popl %%eax\n"
                     "addl $(1f - 0b), %%eax\n"
                     "pushl %%eax\n"
                     "pushl %%ebp\n"
                     "subl $8, %%esp\n" SAVE_MXCSR "fnstcw 4(%%esp)\n"
                     "movl %%esp, (%%ecx)\n"
                     "movl %%edx, %%esp\n" LOAD_MXCSR "fldcw 4(%%esp)\n"
                     "addl $8, %%esp\n"
                     "popl %%ebp\n"
                     "popl %%eax\n"
                     "jmpl *%%eax\n"
                     "1:\n"
                     : "+r"(save), "+r"(load)
                     :
                     : "eax", "ebx", "esi", "edi", SSE_REGISTERS "st", "st(1)",
                       "st(2)", "st(3)", "st(4)", "st(5)", "st(6)", "st(7)",
                       "cc", "memory");
}

static void prepareControlState(void **sp) {
#if defined(__SSE__)
    __asm__("stmxcsr (%0)" : : "r"(sp) : "memory");
#endif
    __asm__("fnstcw (%0)" : : "r"(sp + 1) : "memory");
}
#elif defined(__arm__)
// Both possible frame pointers, r7 (Thumb) and r11 (ARM), are saved by hand:
// the compiler does not allow clobbering the one it uses.
#define SWITCH_FRAME 16
#define FRAME_PC 0
// r7 is the frame pointer of Thumb code, r11 the one of ARM code
#if defined(__thumb__)
#define FRAME_FP 2
#else
#define FRAME_FP 3
#endif
#if defined(__thumb__)
#define RESUME_ADDRESS "adr r2, 1f\n orr r2, r2, #1\n"
#else
#define RESUME_ADDRESS "adr r2, 1f\n"
#endif
#if defined(__ARM_FP)
#define SAVE_FPSCR "vmrs r3, fpscr\n"
#define LOAD_FPSCR                                                             \
    "vmrs r12, fpscr\n"                                                        \
    "cmp r3, r12\n"                                                            \
    "beq 2f\n"                                                                 \
    "vmsr fpscr, r3\n"                                                         \
    "2:\n"
#if defined(__ARM_NEON) || defined(__ARM_FEATURE_FP_D32)
#define HIGH_FP_REGISTERS                                                      \
    "d16", "d17", "d18", "d19", "d20", "d21", "d22", "d23", "d24", "d25",      \
        "d26", "d27", "d28", "d29", "d30", "d31",
#else
#define HIGH_FP_REGISTERS
#endif
#define FP_REGISTERS                                                           \
    "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8", "d9", "d10", "d11",  \
        "d12", "d13", "d14", "d15", HIGH_FP_REGISTERS
#else
#define SAVE_FPSCR "mov r3, #0\n"
#define LOAD_FPSCR
#define FP_REGISTERS
#endif
static inline __attribute__((always_inline)) void switchStacks(void **saveSp,
                                                               void *loadSp) {
    register void **save __asm__("r0") = saveSp;
    register void *load __asm__("r1") = loadSp;
    __asm__ volatile(RESUME_ADDRESS SAVE_FPSCR
                     "push {r2, r3, r7, r11}\n"
                     "mov r12, sp\n"
                     "str r12, [r0]\n"
                     "mov sp, r1\n"
                     "pop {r2, r3, r7, r11}\n" LOAD_FPSCR "bx r2\n"
                     "1:\n"
                     : "+r"(save), "+r"(load)
                     :
                     : "r2", "r3", "r4", "r5", "r6", "r8", "r9", "r10", "r12",
                       "lr", FP_REGISTERS "cc", "memory");
}

static void prepareControlState(void **sp) {
#if defined(__ARM_FP)
    uint32_t fpscr;
    __asm__("vmrs %0, fpscr" : "=r"(fpscr));
    sp[1] = (void *)(uintptr_t)fpscr;
#else
    (void)sp;
#endif
}
#elif defined(__riscv) && __riscv_xlen == 64
// Only the rounding mode is control state; the accrued exception flags are
// not preserved across calls.
#define SWITCH_FRAME 32
#define FRAME_PC 1
#define FRAME_FP 0
#if defined(__riscv_flen)
#define SAVE_FRM "frrm t1\n"
#define LOAD_FRM                                                               \
    "frrm t2\n"                                                                \
    "beq t1, t2, 2f\n"                                                         \
    "fsrm t1\n"                                                                \
    "2:\n"
#define FP_REGISTERS                                                           \
    "f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11",  \
        "f12", "f13", "f14", "f15", "f16", "f17", "f18", "f19", "f20", "f21",  \
        "f22", "f23", "f24", "f25", "f26", "f27", "f28", "f29", "f30", "f31",
#else
#define SAVE_FRM "li t1, 0\n"
#define LOAD_FRM
#define FP_REGISTERS
#endif
#if defined(__riscv_vector)
#define VECTOR_REGISTERS                                                       \
    "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11",  \
        "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21",  \
        "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31",
#else
#define VECTOR_REGISTERS
#endif
static inline __attribute__((always_inline)) void switchStacks(void **saveSp,
                                                               void *loadSp) {
    register void **save __asm__("a0") = saveSp;
    register void *load __asm__("a1") = loadSp;
    __asm__ volatile("lla t0, 1f\n" SAVE_FRM "addi sp, sp, -32\n"
                     "sd s0, 0(sp)\n"
                     "sd t0, 8(sp)\n"
                     "sd t1, 16(sp)\n"
                     "sd sp, 0(a0)\n"
                     "mv sp, a1\n"
                     "ld t1, 16(sp)\n" LOAD_FRM "ld s0, 0(sp)\n"
                     "ld t0, 8(sp)\n"
                     "addi sp, sp, 32\n"
                     "jr t0\n"
                     "1:\n"
                     : "+r"(save), "+r"(load)
                     :
                     : "ra", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "a2",
                       "a3", "a4", "a5", "a6", "a7", "s1", "s2", "s3", "s4",
                       "s5", "s6", "s7", "s8", "s9", "s10", "s11",
                       FP_REGISTERS VECTOR_REGISTERS "memory");
}

static void prepareControlState(void **sp) {
#if defined(__riscv_flen)
    uintptr_t frm;
    __asm__("frrm %0" : "=r"(frm));
    sp[2] = (void *)frm;
#else
    (void)sp;
#endif
}
#endif

// Builds what the first switch to `coroutine` pops: null frame pointers,
// scalanative_continuation_entry, which finds the coroutine at the stack
// pointer and calls scalanative_continuation_main, and the control state of
// the creating context.
#ifndef ENTRY_FRAME
#define ENTRY_FRAME 0
#endif
static void prepareStack(Coroutine *coroutine) {
    void **sp = (void **)((char *)coroutine - ENTRY_FRAME - SWITCH_FRAME);
    memset(sp, 0, SWITCH_FRAME + ENTRY_FRAME);
    sp[FRAME_PC] = (void *)scalanative_continuation_entry;
    prepareControlState(sp);
    coroutine->sp = sp;
}

// =============================
// Debuggers

/* What a debugger needs to find the stacks of the suspended continuations
 * and to unwind them: ScalaNativeLLDBFormatter.py reads it from the memory of
 * the process and shows each of them as a thread. Described by offsets, so
 * that it does not take debug metadata of this file, and with a version to
 * increase whenever the meaning of anything described here changes. */
typedef struct ContinuationsDebugInfo {
    uint32_t version;
    uint32_t slotsPerBlock;
    StackSlotBlock **slots;
    // Offsets in StackSlotBlock
    uint32_t blockNext, blockUsed, blockSlots;
    uint32_t slotSize;
    // Offsets in StackSlot
    uint32_t slotCapture, slotCaptured;
    // Offsets in SuspendedStack, which a captured coroutine starts with
    uint32_t stackTop, stackBottom, stackNext;
    // A parked stack: bytes below its stack pointer once it resumes, and the
    // words at the saved one that hold the resume address and frame pointer
    uint32_t switchFrameSize, framePc, frameFp;
} ContinuationsDebugInfo;

__attribute__((used))
const ContinuationsDebugInfo scalanative_continuations_debug_info = {
    .version = 1,
    .slotsPerBlock = STACK_SLOTS_PER_BLOCK,
    .slots = &stackSlots,
    .blockNext = offsetof(StackSlotBlock, next),
    .blockUsed = offsetof(StackSlotBlock, used),
    .blockSlots = offsetof(StackSlotBlock, slots),
    .slotSize = sizeof(StackSlot),
    .slotCapture = offsetof(StackSlot, capture),
    .slotCaptured = offsetof(StackSlot, captured),
    .stackTop = offsetof(SuspendedStack, top),
    .stackBottom = offsetof(SuspendedStack, bottom),
    .stackNext = offsetof(SuspendedStack, next),
    .switchFrameSize = SWITCH_FRAME,
    .framePc = FRAME_PC,
    .frameFp = FRAME_FP,
};

// =============================
// Switching

static void captureBounds(ThreadState *thread, Coroutine *coroutine) {
    ThreadInfo *info = thread->info;
    coroutine->bounds = (StackBounds){.top = info->stackTop,
                                      .bottom = info->stackBottom,
                                      .guardPage = info->stackGuardPage,
                                      .guardLow = info->stackGuardLow,
                                      .size = info->stackSize,
                                      .maxSize = info->maxStackSize};
}

static void applyBounds(ThreadState *thread, Coroutine *coroutine) {
    ThreadInfo *info = thread->info;
    info->stackTop = coroutine->bounds.top;
    info->stackBottom = coroutine->bounds.bottom;
    info->stackGuardPage = coroutine->bounds.guardPage;
    info->stackGuardLow = coroutine->bounds.guardLow;
    info->stackSize = coroutine->bounds.size;
    info->maxStackSize = coroutine->bounds.maxSize;
}

// The page a scan of the parked stack has to skip. The guard region of a
// continuation stack opens as a whole, so a stack that reaches into it is
// readable there; on the stack of a thread a large frame can step over the
// guard page while it is still closed.
static void *closedGuardPage(Coroutine *coroutine) {
    return coroutine->bounds.guardLow != NULL ? NULL
                                              : coroutine->bounds.guardPage;
}

// Where the scan of a parked stack starts. A stack can be left while it runs
// a multi-shot continuation from its heap fragment: its stack pointer is
// then outside of it and the stack is scanned as a whole; the fragment is
// scanned with the continuation that owns it.
static void *scanTop(Coroutine *coroutine) {
    void *sp = coroutine->sp;
    if (coroutine->state == THREAD) {
        ThreadInfo stack = {.stackSize = coroutine->bounds.size,
                            .maxStackSize = coroutine->bounds.maxSize,
                            .stackTop = coroutine->bounds.top,
                            .stackBottom = coroutine->bounds.bottom,
                            .stackGuardPage = coroutine->bounds.guardPage};
        if (isOnThreadStack(&stack, sp))
            return sp;
        void *limit = threadStackScanableLimit(&stack);
        return limit != NULL ? limit : stack.stackTop;
    }
#ifdef _WIN32
    // Only [teb.limit, bottom) is committed.
    void *committed = coroutine->teb.limit;
    return isInRange(sp, committed, coroutine->bounds.bottom) ? sp : committed;
#else
    // The guard region, [guardLow, guardPage], is readable and can hold
    // frames only once an overflow opened it.
    void *low = coroutine->bounds.guardLow;
    if (isInRange(sp, low, coroutine->bounds.bottom))
        return sp;
    return coroutine->guardOpen ? low
                                : (void *)((char *)coroutine->bounds.guardPage +
                                           resolvePageSize());
#endif
}

// Read by the collector only while this thread is stopped at a safepoint.
static void addRoots(Coroutine *coroutine) {
    StackSlot *slot = coroutine->slot;
    void *top = scanTop(coroutine);
    void *guardPage = closedGuardPage(coroutine);
    slot->bottom = coroutine->bounds.bottom;
    slot->guardPage = guardPage;
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
    slot->helixStackRoots = coroutine->helixStackRoots;
    slot->managed = coroutine->managed;
#if defined(HELIX_ONESHOT_SF)
    void *parkedSfs = NULL;
    coroutine->sfsCsrAddrMask = 0U;
    if (coroutine->sfs != NULL && coroutine->state != THREAD &&
        coroutine->state != CREATED && top == coroutine->sp &&
        coroutine->sp != NULL) {
        void *returnIP = ((void **)coroutine->sp)[FRAME_PC];
        if (scalanative_helix_oneshot_sfs_park_ex(
                coroutine->sfs, coroutine->sp, SWITCH_FRAME,
                coroutine->bounds.bottom, returnIP, guardPage,
                guardPage != NULL ? resolvePageSize() : 0U,
                &coroutine->sfsCsrAddrMask, coroutine->sfsCsrSaveAddrs,
                coroutine->sfsOrigCsrVals)) {
            parkedSfs = coroutine->sfs;
        }
    }
    slot->sfs = parkedSfs;
#endif
#endif
#if defined(PRECISE_STACK_ONESHOT)
    {
        StackFrameSlice *psSfs = ps_oneshot_get_by_coro(coroutine, false, false);
        ps_oneshot_set_parked(coroutine, false);
        if (psSfs != NULL && coroutine->state != THREAD &&
            coroutine->state != CREATED && top == coroutine->sp &&
            coroutine->sp != NULL) {
            uintptr_t topSp = StackSliceDelimccOneshot_AdjustedTopSp(
                (uintptr_t)coroutine->sp, SWITCH_FRAME,
                (uintptr_t)coroutine->bounds.bottom);
            uintptr_t returnIP = (uintptr_t)((void **)coroutine->sp)[FRAME_PC];
            if (topSp != 0U && returnIP != 0U &&
                StackSliceDelimccOneshot_Park(
                    psSfs, topSp, (uintptr_t)coroutine->bounds.bottom, returnIP,
                    0U, NULL, (uintptr_t)guardPage,
                    guardPage != NULL ? resolvePageSize() : 0U, NULL, NULL,
                    NULL) == REFMAP_OK) {
                ps_oneshot_set_parked(coroutine, true);
            }
        }
    }
#endif
    atomic_store_explicit(&slot->waitingTop, top, memory_order_relaxed);
}

static void clearWaitingSlot(Coroutine *coroutine) {
    atomic_store_explicit(&coroutine->slot->waitingTop, NULL,
                          memory_order_relaxed);
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
    coroutine->slot->helixStackRoots = NULL;
    coroutine->slot->managed = (ManagedFrames){0};
#if defined(HELIX_ONESHOT_SF)
    coroutine->slot->sfs = NULL;
#endif
#endif
}

static void removeRoots(Coroutine *coroutine) {
    clearWaitingSlot(coroutine);
#if defined(HELIX_ONESHOT_SF)
    scalanative_helix_oneshot_sfs_resume_ex(
        coroutine->sfs, coroutine->sfsCsrAddrMask, coroutine->sfsCsrSaveAddrs,
        coroutine->sfsOrigCsrVals);
    coroutine->sfsCsrAddrMask = 0U;
#elif defined(PRECISE_STACK_ONESHOT)
    {
        StackFrameSlice *psSfs = ps_oneshot_get_by_coro(coroutine, false, false);
        ps_oneshot_set_parked(coroutine, false);
        if (psSfs != NULL) {
            (void)StackSliceDelimccOneshot_Resume(psSfs, NULL, 0U, NULL);
        }
    }
#endif
}

// First thing a coroutine does when it gets control. The switch stored the
// callee-saved registers of `from` on its stack, above its saved sp.
static ThreadState *arrive(Coroutine *self) {
    ThreadState *thread = currentThread();
    thread->current = self;
    applyBounds(thread, self);
    scalanative_StackOverflowGuards_setPending(thread->info,
                                               self->pendingOverflow);
    scalanative_StackOverflowGuards_setGuardOpen(thread->info, self->guardOpen);
#ifdef _WIN32
    thread->info->lastResortGuard = self->lastResortGuard;
#endif
    if (self->state == THREAD)
        scalanative_GC_set_running_stack(NULL, self->threadBottom);
    else
        scalanative_GC_set_running_stack(self->mapping, self->bounds.bottom);
    removeRoots(self);
    CoroutineState state = self->from->state;
    if (state != FINISHED && state != LEFT)
        addRoots(self->from);
    return thread;
}

// A function that `switchTo` is inlined into. It keeps its own frame, which is
// what a parked stack ends in, see HELIX_ONESHOT_MANAGED_FRAMES.
#define SWITCH_ENTRY __attribute__((noinline))

// Returns when another coroutine switches back, possibly on another thread.
static inline __attribute__((always_inline)) ThreadState *
switchTo(ThreadState *thread, Coroutine *self, Coroutine *target) {
    if (target->state == THREAD && target->thread != thread->info)
        FATAL("switch to the stack of another thread");
    // The stack of a thread can grow; the others have fixed bounds.
    if (self->state == THREAD)
        captureBounds(thread, self);
    self->pendingOverflow = thread->info->pendingStackOverflowException;
    self->guardOpen = thread->info->stackGuardOpen;
    target->from = self;
#if defined(HELIX_ONESHOT_RETURN_BARRIERS)
    scalanative_helix_on_stack_switch();
#endif
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
#if defined(HELIX_ONESHOT_MANAGED_FRAMES)
    // Inlined into the entry, so these describe its frame.
    self->managed.retSlot = ENTRY_RET_SLOT();
    self->managed.callerSp = ENTRY_CALLER_SP();
#endif
    self->helixStackRoots =
        scalanative_helix_swap_stack_roots(target->helixStackRoots);
#endif
#ifdef _WIN32
    self->lastResortGuard = thread->info->lastResortGuard;
    switchStacks(&self->sp, target->sp, &self->teb, &target->teb);
#else
    switchStacks(&self->sp, target->sp);
#endif
    return arrive(self);
}

static Coroutine *currentCoroutine(ThreadState *thread) {
    if (thread->current == NULL) {
        Coroutine *self = calloc(1, sizeof(Coroutine));
        if (self == NULL)
            FATAL("out of memory");
        self->state = THREAD;
        self->thread = thread->info;
        self->threadBottom = scalanative_GC_current_stack_bottom();
        self->slot = acquireSlot();
#ifdef _WIN32
        NT_TIB *tib = (NT_TIB *)NtCurrentTeb();
        self->teb = (TebStack){
            .base = tib->StackBase,
            .limit = tib->StackLimit,
            .deallocation = *(void **)((char *)tib + TEB_DEALLOCATION_STACK)};
#endif
        thread->current = self;
    }
    return thread->current;
}

#ifdef _WIN32
// Handler of scalanative_continuation_entry: like the outermost frame of a
// thread, passes unhandled exceptions (incl. GC safepoint traps) to the
// unhandled exception filter.
__attribute__((visibility("hidden"))) EXCEPTION_DISPOSITION
scalanative_continuation_entry_handler(EXCEPTION_RECORD *record, void *frame,
                                       CONTEXT *context, void *dispatcher) {
    (void)frame, (void)dispatcher;
    if (record->ExceptionFlags & EXCEPTION_UNWIND)
        return ExceptionContinueSearch;
    EXCEPTION_POINTERS pointers = {record, context};
    switch (UnhandledExceptionFilter(&pointers)) {
    case EXCEPTION_CONTINUE_EXECUTION:
        return ExceptionContinueExecution;
    case EXCEPTION_EXECUTE_HANDLER:
        TerminateProcess(GetCurrentProcess(), record->ExceptionCode);
        return ExceptionContinueSearch;
    default:
        return ExceptionContinueSearch;
    }
}
#endif

// Entered through scalanative_continuation_entry.
__attribute__((visibility("hidden"))) void
scalanative_continuation_main(Coroutine *self) {
    arrive(self);
    self->state = RUNNING;
    ContinuationBody *body = self->body;
    void *bodyArg = self->bodyArg;
#if defined(HELIX_ONESHOT_MANAGED_FRAMES)
    // The frame of the body ends at the stack pointer of its call below, on
    // x86-64 under the return address.
    char *callSp;
#if defined(__x86_64__)
    __asm__ volatile("movq %%rsp, %0" : "=r"(callSp));
    callSp -= sizeof(void *);
#else
    __asm__ volatile("mov %0, sp" : "=r"(callSp));
#endif
    self->managed.end = callSp;
#endif
    resumeCollections();
    // The body catches every Throwable, nothing unwinds past this frame.
    void *result = body((ContinuationBoundaryLabel)self, bodyArg);
    pauseCollections();
    self->result = result;
    self->state = FINISHED;
    switchTo(currentThread(), self, self->returnTo);
    FATAL("a finished coroutine was resumed");
}

// =============================
// Continuations

#define FOREACH_CAPTURED(it, top)                                              \
    for (Coroutine *it = (top), *it##Last = NULL; it##Last != (top)->label;    \
         it##Last = it, it = it->returnTo)

// Continuations waiting to be resumed.
static atomic_size_t capturedCount;
static atomic_size_t capturedLimit = MIN_CAPTURED_LIMIT;
static atomic_uint_fast64_t reclaimedIn;
static atomic_uint_fast64_t captures; // numbers them, starting at 1

// From `first` up to and including `label`.
static void destroyChain(ThreadState *thread, Coroutine *first,
                         Coroutine *label) {
    for (Coroutine *it = first, *next;; it = next) {
        next = it->returnTo;
        removeRoots(it);
        it->captured = (SuspendedStack){0};
        destroy(thread, it);
        if (it == label)
            break;
    }
}

static void checkEnclosing(Coroutine *self, Coroutine *target) {
    Coroutine *enclosing = self;
    while (enclosing != target && enclosing->state != THREAD)
        enclosing = enclosing->returnTo;
    if (enclosing != target || target->state == THREAD)
        FATAL("the boundary does not enclose the caller");
}

// Frees the continuations that the last completed mark cycle did not reach.
static void reclaimUnreachable(ThreadState *thread) {
    if (atomic_load_explicit(&reclaimedIn, memory_order_relaxed) ==
        scalanative_GC_completed_mark_cycle())
        return;
    // The marks must not change while they are compared with `cycle`.
    pauseCollections();
    uint_fast64_t cycle = scalanative_GC_completed_mark_cycle();
    if (atomic_exchange(&reclaimedIn, cycle) == cycle) {
        resumeCollections();
        return;
    }
    Coroutine *unreachable = NULL;
    size_t count = 0;
    lock(&slotsLock);
    FOREACH_STACK_SLOT(slot) {
        // Another thread may resume this continuation and capture the stack
        // again meanwhile. The exchange fails then, as the number changed,
        // and what was read in between is ignored.
        uint_fast64_t capture = atomic_load(&slot->capture);
        if (capture != 0 && atomic_load(&slot->capturedIn) < cycle &&
            atomic_load(&slot->markedIn) != cycle &&
            atomic_compare_exchange_strong(&slot->capture, &capture, 0)) {
            Coroutine *top = slot->captured;
            top->nextUnreachable = unreachable;
            unreachable = top;
            count++;
        }
    }
    unlock(&slotsLock);
    resumeCollections();
    size_t remaining = atomic_fetch_sub(&capturedCount, count) - count;
    atomic_store(&capturedLimit, remaining * 2 > MIN_CAPTURED_LIMIT
                                     ? remaining * 2
                                     : MIN_CAPTURED_LIMIT);
    while (unreachable != NULL) {
        Coroutine *top = unreachable;
        unreachable = top->nextUnreachable;
        destroyChain(thread, top, top->label);
    }
}

// Runs in the context that received control in `boundary` or `resume`, with
// collections still paused by the side that switched here.
static void *dispatch(ThreadState *thread, Coroutine *self) {
    Coroutine *from = self->from;
    if (from->state == FINISHED) {
        void *result = from->result;
        resumeCollections();
        destroy(thread, from);
        return result;
    }
    if (from->state == LEFT) {
        void *result = from->result;
        resumeCollections();
        destroyChain(thread, from, from->label);
        return result;
    }
    // Once the callback publishes the continuation, another thread can
    // resume `from` and change its fields.
    SuspendRequest request = from->request;
    resumeCollections();
    return request.fn((Continuation *)from, request.arg);
}

SWITCH_ENTRY void *
scalanative_continuation_oneshot_boundary(ContinuationBody *body, void *arg) {
    ThreadState *thread = currentThread();
    reclaimUnreachable(thread);
    Coroutine *self = currentCoroutine(thread);
    Coroutine *coroutine = acquire(thread);
    if (coroutine == NULL) {
        // Stacks of unreachable continuations may be all that is missing.
        scalanative_GC_collect();
        thread = currentThread();
        reclaimUnreachable(thread);
        coroutine = acquire(thread);
        if (coroutine == NULL)
            return NULL;
    }
    coroutine->pendingOverflow = false;
    pauseCollections();
    coroutine->state = CREATED;
    coroutine->body = body;
    coroutine->bodyArg = arg;
    coroutine->returnTo = self;
    prepareStack(coroutine);
    thread = switchTo(thread, self, coroutine);
    return dispatch(thread, self);
}

// From delimcc_multishot.c once multi-shot continuations are in use: tells
// whether a multi-shot boundary or resume of this thread is in progress on
// the stack [low, high].
static bool (*multiShotBoundaryIn)(void *low, void *high);

void scalanative_continuation_oneshot_watch_multishot(void *probe) {
    multiShotBoundaryIn = (bool (*)(void *, void *))probe;
}

// Whether suspending or leaving to `label` would take a multi-shot boundary
// off this thread while its handler stays registered here.
bool scalanative_continuation_oneshot_crosses_multishot(
    ContinuationBoundaryLabel label) {
    if (multiShotBoundaryIn == NULL)
        return false;
    Coroutine *target = (Coroutine *)label;
    Coroutine *it = currentCoroutine(currentThread());
    // A label that does not enclose the caller is reported by suspend.
    while (it != NULL && it->state != THREAD) {
        if (multiShotBoundaryIn(it->bounds.top, it->bounds.bottom))
            return true;
        if (it == target)
            return false;
        it = it->returnTo;
    }
    return false;
}

SWITCH_ENTRY void *
scalanative_continuation_oneshot_suspend(ContinuationBoundaryLabel label,
                                         SuspendFn *f, void *arg) {
    ThreadState *thread = currentThread();
    Coroutine *self = currentCoroutine(thread);
    Coroutine *target = (Coroutine *)label;
    checkEnclosing(self, target);

    pauseCollections();
    self->request = (SuspendRequest){f, arg};
    self->label = target;
    self->state = SUSPENDED;
    switchTo(thread, self, target->returnTo);

    self->state = RUNNING;
    void *resumeArg = self->resumeArg;
    resumeCollections();
    return resumeArg;
}

/* Returns `result` from the boundary of `label` and drops the computation
 * inside it, without running anything it left pending. */
SWITCH_ENTRY void
scalanative_continuation_oneshot_leave(ContinuationBoundaryLabel label,
                                       void *result) {
    ThreadState *thread = currentThread();
    Coroutine *self = currentCoroutine(thread);
    Coroutine *target = (Coroutine *)label;
    checkEnclosing(self, target);
    pauseCollections();
    self->result = result;
    self->label = target;
    self->state = LEFT;
    switchTo(thread, self, target->returnTo);
    FATAL("a coroutine that left its boundary was resumed");
}

/* Hands the stacks of a suspended continuation, roots until now, over to
 * `owner`, the SuspendedStacks object that points to it. Returns the anchor
 * to keep reachable from `owner`, or NULL when `owner` itself is traced. */
void *scalanative_continuation_oneshot_captured(Continuation *continuation,
                                                void *owner) {
    Coroutine *top = (Coroutine *)continuation;
    void **anchor = scalanative_GC_trace_owned(owner, scanCapturedStacks,
                                               scanAnchoredStacks);
    pauseCollections();
    FOREACH_CAPTURED(it, top) {
        it->captured.top = scanTop(it);
        it->captured.bottom = it->bounds.bottom;
        it->captured.guardPage = closedGuardPage(it);
        it->captured.next = it == top->label ? NULL : &it->returnTo->captured;
        it->captured.slot = top->slot;
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
        it->captured.helixStackRoots = it->helixStackRoots;
        it->captured.managed = it->managed;
        it->captured.pausedIn = 0;
#if defined(HELIX_ONESHOT_SF)
        it->captured.sfs = it->sfs;
#endif
#endif
        clearWaitingSlot(it);
    }
    atomic_store(&top->slot->markedIn, 0);
    top->slot->capturedIn = scalanative_GC_completed_mark_cycle();
    top->slot->captured = top;
    uint_fast64_t capture = atomic_fetch_add(&captures, 1) + 1;
    atomic_store(&top->slot->capture, capture);
    if (anchor != NULL) {
        anchor[0] = top->slot;
        anchor[1] = (void *)(uintptr_t)capture;
    }
    resumeCollections();
    if (atomic_fetch_add(&capturedCount, 1) >= atomic_load(&capturedLimit)) {
        scalanative_GC_collect();
        reclaimUnreachable(currentThread());
    }
    return anchor;
}

/* `stacks` is the field of a SuspendedStacks object that points to the
 * continuation; resumed at most once. Its stacks are roots again before the
 * field is cleared. */
SWITCH_ENTRY void *scalanative_continuation_oneshot_resume(void **stacks,
                                                           void *arg) {
    ThreadState *thread = currentThread();
    Coroutine *self = currentCoroutine(thread);
    pauseCollections();
    Coroutine *top = (Coroutine *)*stacks;
    atomic_store(&top->slot->capture, 0);
    atomic_fetch_sub(&capturedCount, 1);
    FOREACH_CAPTURED(it, top) {
#if defined(HELIX_ONESHOT_SF)
        scalanative_helix_oneshot_sfs_resume_ex(
            it->sfs, it->sfsCsrAddrMask, it->sfsCsrSaveAddrs,
            it->sfsOrigCsrVals);
        it->sfsCsrAddrMask = 0U;
#elif defined(PRECISE_STACK_ONESHOT)
        {
            StackFrameSlice *psSfs = ps_oneshot_get_by_coro(it, false, false);
            ps_oneshot_set_parked(it, false);
            if (psSfs != NULL) {
                (void)StackSliceDelimccOneshot_Resume(psSfs, NULL, 0U, NULL);
            }
        }
#endif
        addRoots(it);
        it->captured = (SuspendedStack){0};
    }
    atomic_store_explicit((_Atomic(uintptr_t) *)stacks, (uintptr_t)0,
                          memory_order_release);
    top->label->returnTo = self;
    top->resumeArg = arg;
    thread = switchTo(thread, self, top);
    return dispatch(thread, self);
}

/* Releases a suspended continuation that cannot be handed over to an owner,
 * dropping what it left pending. */
void scalanative_continuation_oneshot_discard(Continuation *continuation) {
    Coroutine *top = (Coroutine *)continuation;
    destroyChain(currentThread(), top, top->label);
}

// Entry points that `boundary` and `suspend` were inlined to in code
// compiled against 0.5.12 and older.
void *scalanative_continuation_boundary(ContinuationBody *body, void *arg) {
    return scalanative_continuation_oneshot_boundary(body, arg);
}

void *scalanative_continuation_suspend(ContinuationBoundaryLabel label,
                                       SuspendFn *f, void *arg,
                                       void *alloc_arg) {
    (void)alloc_arg;
    if (scalanative_continuation_oneshot_crosses_multishot(label))
        FATAL("suspension across a multi-shot boundary");
    return scalanative_continuation_oneshot_suspend(label, f, arg);
}

#elif defined(__SCALANATIVE_DELIMCC_ONESHOT)

// Not supported on this platform. Programs that only mention continuations
// still have to link; the Scala side reports the unsupported feature.
#include "delimcc_oneshot.h"
#include <stdio.h>
#include <stdlib.h>

#define UNSUPPORTED(signature)                                                 \
    signature {                                                                \
        fprintf(stderr, "[ScalaNative Continuations | Error] one-shot "        \
                        "continuations are not supported on this platform\n"); \
        abort();                                                               \
    }

UNSUPPORTED(void *scalanative_continuation_oneshot_boundary(
    ContinuationBody *body, void *arg))
UNSUPPORTED(void *scalanative_continuation_oneshot_suspend(
    ContinuationBoundaryLabel label, SuspendFn *f, void *arg))
UNSUPPORTED(void scalanative_continuation_oneshot_leave(
    ContinuationBoundaryLabel label, void *result))
UNSUPPORTED(void *scalanative_continuation_oneshot_captured(
    Continuation *continuation, void *owner))
UNSUPPORTED(
    void scalanative_continuation_oneshot_discard(Continuation *continuation))
UNSUPPORTED(void *scalanative_continuation_oneshot_resume(void **stacks,
                                                          void *arg))
UNSUPPORTED(void scalanative_continuation_oneshot_watch_multishot(void *probe))
UNSUPPORTED(bool scalanative_continuation_oneshot_crosses_multishot(
    ContinuationBoundaryLabel label))
UNSUPPORTED(void *scalanative_continuation_boundary(ContinuationBody *body,
                                                    void *arg))
UNSUPPORTED(void *scalanative_continuation_suspend(
    ContinuationBoundaryLabel label, SuspendFn *f, void *arg, void *alloc_arg))

#endif

#ifndef HELIX_MUTATOR_H
#define HELIX_MUTATOR_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/ScalaNativeGC.h"
#include "shared/GCTypes.h"
#include "shared/ThreadUtil.h"
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wattributes"
#endif
#include "immix_commix/RegistersCapture.h"
#include "shared/Asan.h"
#if defined(__clang__) || defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#ifdef _MSC_VER
#include <intrin.h>
#define HELIX_CURRENT_FRAME_ADDRESS() ((intptr_t)_AddressOfReturnAddress())
#else
#define HELIX_CURRENT_FRAME_ADDRESS() ((intptr_t)__builtin_frame_address(0))
#endif
#include "nativeThreadTLS.h"
#include "HelixConstants.h"
#include "HelixRegion.h"
#include "HelixSyncPrimitives.h"

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && !defined(_WIN32)
#define HELIX_WAKEUP_CONDVAR
#endif

// Bit 0 set in `stackTop` while a mutator transitions from Unmanaged -> Managed
// without taking `mutatorThreadsLock` when no GC stop is active (PR #5766).
#define HELIX_MUTATOR_ADMITTING_TAG ((intptr_t)1)

// Thread-local bump allocator buffer (used for both Young TLAB and Copy PLAB).
// Kept at exactly 32 bytes so `tlab` + cached fast-path pointers fit inside
// the first 64-byte L1 cache line of `HelixMutatorThread`.
typedef struct HelixAllocBuffer {
    uintptr_t cursor;
    uintptr_t limit;
    uintptr_t spanStart; // base of current TLAB span for zero-cost metrics
    uint32_t regionId;   // UINT32_MAX when none
    uint32_t
        nextPlabSize; // adaptive PLAB chunk size (0 => HELIX_PLAB_MIN_SIZE)
} HelixAllocBuffer;

// Per-age Young Survivor PLAB set (indexed by
// targetAge 1..HELIX_MAX_PROMOTION_AGE-1; slot 0 reserved as fallback).
// Eliminates cross-age PLAB eviction ping-pong when evacuating graphs that mix
// age-0 Eden and age-1+ Survivor edges.
typedef struct HelixYoungPlabSet {
    HelixAllocBuffer byAge[HELIX_MAX_PROMOTION_AGE];
} HelixYoungPlabSet;

// Thread-local SATB pre-write buffer flushed into global Old mark queue.
typedef struct HelixSatbBuffer {
    void *items[HELIX_SATB_BUFFER_CAPACITY];
    size_t count;
} HelixSatbBuffer;

// How a function finds the slot of its own return address, see
// HELIX_MANAGED_ENTRY below.
// A stack map gives the size of a frame without its scalable vector registers,
// so a build for a processor with SVE scans every thread conservatively.
#if defined(SCALANATIVE_HELIX_STATEPOINT) && !defined(_WIN32) &&               \
    defined(__aarch64__) && !defined(__ARM_FEATURE_SVE) &&                     \
    defined(__has_builtin)
#if __has_builtin(__builtin_sponentry)
#define HELIX_MANAGED_ANCHOR_AARCH64 1
#endif
#endif

// The compiler has this one for Windows only.
#if defined(_WIN32) && defined(__x86_64__) && defined(__has_builtin)
#if __has_builtin(_AddressOfReturnAddress)
#define HELIX_MANAGED_ANCHOR_WIN64 1
#endif
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT) && !defined(_WIN32) &&               \
    defined(__arm__) && defined(__has_builtin)
#if __has_builtin(__builtin_sponentry)
#define HELIX_MANAGED_ANCHOR_ARM 1
#endif
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT)
// Where a managed frame is, while it waits for a call to return.
typedef struct HelixFramePlace {
    uintptr_t retSlot; // the word with the return address into the frame
    uintptr_t sp;      // the stack pointer at the call
    uintptr_t fp;      // the frame pointer, or 0 if nothing told it
} HelixFramePlace;
#endif

// Not on Windows, which unwinds by the return addresses that the traps replace.
#if defined(SCALANATIVE_HELIX_STATEPOINT) && !defined(_WIN32) &&               \
    (defined(__x86_64__) || defined(__i386__) ||                               \
     defined(HELIX_MANAGED_ANCHOR_AARCH64) ||                                  \
     (defined(HELIX_MANAGED_ANCHOR_ARM) && __ARM_ARCH >= 6 &&                  \
      (!defined(__thumb__) || defined(__thumb2__))))
#define HELIX_WM_SUPPORTED 1
#define HELIX_WM_DROPPED_TRAPS 32

// A return address replaced by that of a handler (HelixStackWatermark.h).
typedef struct HelixWatermarkTrap {
    HelixFramePlace at;    // the frame that the return goes to
    uintptr_t origRetAddr; // as it was on the stack
} HelixWatermarkTrap;
#endif

// Upper bounds for defensive traversal of intrusive HelixStackRootFrame chains.
#define HELIX_STACK_ROOT_FRAME_MAX_SLOTS 65536ULL
#define HELIX_STACK_ROOT_FRAME_MAX_CHAIN 65536U
#define HELIX_STACK_ROOT_SHADOW_CAP 64U

// Intrusive stack-allocated root frame for exact in-place relocation of
// RefKind fields inside stack-allocated Op.Lambda closures.
typedef struct HelixStackRootFrame {
    struct HelixStackRootFrame *prev;
    uint64_t count;
    void **slots;
} HelixStackRootFrame;
// Cold-tail thread-local batch buffer for late Old Phase 4 LVB To-Space copies
// (cuts oldLvbCopyQueue mutex & chunk overhead 32x while keeping bytes 0..63
// hot allocation TLS cache line completely untouched).
typedef struct HelixOldLvbBuffer {
    void *items[HELIX_OLD_LVB_BUF_CAPACITY];
    size_t count;
} HelixOldLvbBuffer;

// Cold-tail thread-local batch buffer for concurrent Young LVB To-Space copies
// (doorbell-batches 32 items into a single lock-free MPSC stripe push,
// eliminating single-item `youngWorkQueue.pushLock` mutex contention across
// mutators while keeping hot allocation cache line 0..63 untouched).
typedef struct HelixYoungLvbBuffer {
    void *items[HELIX_YOUNG_LVB_BUF_CAPACITY];
    size_t count;
} HelixYoungLvbBuffer;

#define HELIX_MUTATOR_SPECIAL_BUF_CAP 128U

// Hot-line pending-buffer mask stored next to `state` / `inHost` so
// `EnterUnmanaged`, `SafeYieldBackoff`, and `helix_enterUnmanagedForGcWork`
// skip cold-tail `youngLvbBuf` / `oldLvbBuf` cache-line loads on >99.9% of
// `@blocking` syscalls while keeping PreFlush 100% lossless.
#define HELIX_MUTATOR_PENDING_YOUNG_LVB ((uint8_t)(1U << 0))
#define HELIX_MUTATOR_PENDING_OLD_LVB ((uint8_t)(1U << 1))

// Packed 64-bit mutator allocation-stall deadline & exemption word:
// - Bit 63 (`HELIX_ALLOC_CTX_EXEMPT_BIT`): thread exempt from stall timeouts.
// - Bits 0..62 (`HELIX_ALLOC_CTX_DEADLINE_MASK`): request monotonic deadline
//   in `Time_current_nanos()` nanoseconds (`0` = no request deadline).
#define HELIX_ALLOC_CTX_EXEMPT_BIT (1ULL << 63)
#define HELIX_ALLOC_CTX_DEADLINE_MASK (~HELIX_ALLOC_CTX_EXEMPT_BIT)

typedef struct HelixMutatorThread {
    // Hot allocation cache line (offset 0, isolated from remotely-polled
    // safepoint coordination fields below so STW TTSP polling never bounces
    // MESI lines against mutator `tlab.cursor` stores):
    // Young generation TLAB at offset 0 (cursor/limit load in one ldp).
    // Young regions use TLAB-slice anchor bits in allocBitmap so fast-path
    // scalanative_GC_alloc_small performs zero bitmap RMW instructions.
    _Alignas(HELIX_CACHE_LINE_SIZE) HelixAllocBuffer tlab;
    // Per-thread flushed allocated bytes metric (TLAB deltas flushed on
    // refill/retire; exact queries add `tlab.cursor - tlab.spanStart`).
    atomic_uint_least64_t allocatedBytes;
    ThreadInfo *threadInfo;

    // Remotely-polled safepoint / STW coordination cache line:
    // Isolated from `tlab` so STW TTSP loops reading `state`/`stackTop`/
    // `isWaiting` never false-share with active mutator allocations on 32B,
    // 64B, 128B, or 256B CPUs.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(GC_MutatorThreadState) state;
    atomic_intptr_t stackTop;
    atomic_bool isWaiting;
    atomic_bool inHost;
    uint8_t lvbPendingMask;
    RegistersBuffer registersBuffer;
    word_t **stackBottom;
    // Mutator-GC stack boundary captured when this mutator drives a GC cycle
    // itself: keeps stack scanning strictly above collector/retire/root-scan
    // frames so GC-internal pointers (e.g. retired TLAB cursors) never falsely
    // cycle-pin mutator Young regions.
    atomic_intptr_t gcEntryStackTop;
    RegistersBuffer gcEntryRegisters;
    // AddressSanitizer fake stack pointer captured alongside `stackTop` or
    // `gcEntryStackTop` (0 when ASan is disabled or no fake stack is active).
    atomic_uintptr_t asanFakeStack;

    // Precise stack roots (statepoint builds): the stack slot that holds the
    // return address into managed code for the runtime entry this thread is
    // inside, and that return address. Only the owning thread writes them,
    // before it can park; the collector reads them while the thread is
    // parked. 0 = none. See HELIX_MANAGED_ENTRY in HelixRoots.h.
    uintptr_t managedEntrySlot;
    uintptr_t managedEntryRet;
    // The managed caller's stack pointer at that call. Only AArch64 needs it:
    // on x86-64 the slot lies right below it.
    uintptr_t managedEntrySp;
    // Set by entries that hold no references of their own (see
    // HELIX_MANAGED_ENTRY_SET_FLOOR): the lowest word of that entry's saved
    // callee-saved registers. Everything below it is runtime C frames the
    // collector does not have to look at. 0 = scan them.
    uintptr_t managedEntryFloor;
    // The same slot for a thread that managed code switched to Unmanaged
    // around a blocking extern call. The frame that owns it may still be
    // moving references between its slots and registers, so the collector
    // scans that one frame conservatively and walks precisely from its
    // caller on.
    _Atomic(uintptr_t) unmanagedEntrySlot;
    // AArch64 only, written before the slot: the return address and the stack
    // and frame pointer of that managed frame. The frame record of the runtime
    // function is gone by the time a collector looks.
    uintptr_t unmanagedEntryRet;
    uintptr_t unmanagedEntrySp;
    uintptr_t unmanagedEntryFp;

    // Copy PLAB for mutator LVB slow-path Old evacuation (per-age Young
    // Survivor PLABs and Old-Leaf PLAB live at the cold tail below).
    HelixAllocBuffer oldCopyPlab;

    // Thread-local SATB buffer for concurrent old marking.
    HelixSatbBuffer satb;

#if defined(HELIX_WM_SUPPORTED)
    // The part of the stack that pauses don't scan, see HelixStackWatermark.h.
    // wmLock guards all of it.
    atomic_uint wmLock;
    atomic_bool wmArmed;   // wmTrap is on the stack
    atomic_bool wmPending; // the frames from wmHealAt on hold stale references
    bool wmSurveying;      // the frames from wmSurveyAt on are still to be read
    bool wmSurveyed;       // all frames from the trap to wmSpanEnd have been
    struct HelixMutatorThread *wmPendingPrev;
    struct HelixMutatorThread *wmPendingNext;
    HelixWatermarkTrap wmTrap;
    HelixFramePlace wmSurveyAt;
    HelixFramePlace wmHealAt;
    uintptr_t wmLimit;   // where the stack ends
    uintptr_t wmSpanEnd; // where the managed frames end, once surveyed
    uintptr_t wmSurveyEnd; // the frames from there on have been surveyed before
    uint32_t wmSurveyId;   // of the last round of surveys
    // The references of the frames from wmOldFrom on are all to old objects,
    // and those from wmOldSince to wmHealAt too, if it isn't 0.
    uintptr_t wmOldFrom;
    uintptr_t wmOldSince;
    uintptr_t *wmSpecials;
    uint32_t wmSpecialCount;
    uint32_t wmSpecialCapacity;
    // The last traps taken off the stack, for a return that was on its way
    uint32_t wmDroppedCount;
    HelixWatermarkTrap wmDropped[HELIX_WM_DROPPED_TRAPS];
#endif

#ifdef _WIN32
    HANDLE threadHandle;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    HANDLE wakeupEvent;
    _Atomic(int32_t) parkedCpu;
#endif
#else
    thread_t thread;
#ifdef __linux__
    pid_t kernelThreadId;
#endif
#ifdef HELIX_WAKEUP_CONDVAR
    pthread_mutex_t wakeupLock;
    pthread_cond_t wakeupCond;
    bool wakeupPending;
    bool wakeupInitialized;
#endif
#endif
    // Addresses of this OS thread's managed TLS slots (currentThread,
    // currentNativeThread, currentLockStack) for virtual-thread-safe scanning.
    void **tlsSlots[3];
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    void *currentException;
    void *currentExceptionWrapper;
#endif
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
    uintptr_t safepointResumePc;
#endif
    // Linked list of active stack-allocated closure root frames (LIFO,
    // pruned automatically against stackTop / frame address on unwind).
    HelixStackRootFrame *stackRootFrames;
    struct HelixMutatorThread *next;

    // Cold-tail per-mutator buffers (placed strictly beyond hot cache line
    // 0..63 to avoid TLS displacement inflation per MPLR '26 §4.5):
    HelixAllocBuffer oldLeafCopyPlab;
    HelixAllocBuffer rawPtrLab;
    HelixAllocBuffer leafTlab;
    HelixYoungPlabSet youngCopyPlabs;
    HelixOldLvbBuffer oldLvbBuf;
    HelixYoungLvbBuffer youngLvbBuf;
    // Thread-local staging buffer for virtual-thread SuspendedStacks owners
    // registered via `scalanative_GC_trace_owned`: active ping-pong VTs resume
    // and compact out locally in L1 with zero global mutex contention.
    Object *specialBuf[HELIX_MUTATOR_SPECIAL_BUF_CAP];
    uint32_t specialBufCount;
    // Caffeine StripedBuffer/Striped64 per-thread collision probe hash shared
    // across all active region pools (`activeYoungPool`, `activePinnedPool`,
    // `activeRawPtrPool`, copy pools): zero cost when `stripeCount == 1`;
    // xorshift32 rehashed on genuine CAS collision so colliding threads
    // immediately escape onto disjoint stripes.
    uint32_t poolProbe;
    // Reusable spare chunk for lock-free MPSC `specialBuf` overflow submission
    // (eliminates per-flush malloc/free churn on steady-state winner drains).
    struct HelixSpecialChunk *specialSpareChunk;
    // Cold-tail TLAB-boundary geometric allocation sampler state (0 fast-path
    // instructions; touched only on ~32 KiB TLAB slow paths or when sampling
    // is explicitly enabled):
    uintptr_t tlabSampleEnd;
    uintptr_t tlabSampleLastCursor;
    uint64_t allocSampleRemBytes;
    uint64_t allocSampleRng;
    // Cold-tail cached OS thread stack reservation size (for O(1) footprint).
    size_t stackReservedBytes;
    // Cold-tail shadow table of active HelixStackRootFrame pointers
    // ([0] = outermost/oldest, [stackRootShadowDepth - 1] = innermost/newest)
    // used to recover live outer frames >= floorSp when a C++ catch, longjmp,
    // or sanitizer prologue overwrites an unwound frame's `prev` link before
    // pruning or STW root scanning runs. When >64 frames are simultaneously
    // active, retains the 16 outermost + 48 innermost entries; callers
    // replacing `stackRootFrames` directly must use
    // `scalanative_helix_swap_stack_roots`.
    HelixStackRootFrame *stackRootShadow[HELIX_STACK_ROOT_SHADOW_CAP];
    uint32_t stackRootShadowDepth;

    // Cold-tail reactive allocation-stall deadline & exemption context
    // (0 fast-path instructions; swapped across VirtualThread.mount/unmount):
    uint64_t allocDeadlineContext;
    uint64_t activeSlowAllocDeadlineNs;
    // FUGC-inspired deterministic ragged-safepoint SATB soft-handshake state
    // isolated onto its own tail cache line so Old GC coordinator polling of
    // `satbHasPending`/`satbAckEpoch` never false-shares with mutator slow-path
    // `specialBufCount`/`poolProbe`/sampler writes.
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t) satbAckEpoch;
    _Atomic(uint8_t) satbHasPending;
} HelixMutatorThread;

// HelixAllocInline.h of the statepoint plugin takes small objects and arrays
// out of the buffer of the current thread in compiled code, as
// scalanative_GC_alloc_small and scalanative_GC_alloc_array do. Change them
// together.
_Static_assert(offsetof(HelixMutatorThread, tlab) == 0 &&
                   offsetof(HelixAllocBuffer, cursor) == 0 &&
                   offsetof(HelixAllocBuffer, limit) == sizeof(uintptr_t),
               "Compiled code reads the cursor and the limit of the "
               "allocation buffer at the start of the thread");
#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
_Static_assert(offsetof(ArrayHeader, length) == 8 &&
                   offsetof(ArrayHeader, stride) == 12 &&
                   sizeof(ArrayHeader) == 16,
               "Compiled code writes the header of an array");
#endif

_Static_assert(offsetof(HelixMutatorThread, tlab) == 0U,
               "HelixMutatorThread.tlab must stay at offset 0");
_Static_assert(
    (offsetof(HelixMutatorThread, state) % HELIX_CACHE_LINE_SIZE) == 0U &&
        (offsetof(HelixMutatorThread, state) / HELIX_CACHE_LINE_SIZE) >
            ((offsetof(HelixMutatorThread, tlab) +
              sizeof(((HelixMutatorThread *)0)->tlab) - 1U) /
             HELIX_CACHE_LINE_SIZE),
    "HelixMutatorThread.state must occupy a disjoint cache line from tlab");
_Static_assert((offsetof(HelixMutatorThread, satbAckEpoch) %
                HELIX_CACHE_LINE_SIZE) == 0U,
               "HelixMutatorThread.satbAckEpoch must be cache-line isolated");
_Static_assert(
    (sizeof(HelixMutatorThread) % HELIX_CACHE_LINE_SIZE) == 0U,
    "HelixMutatorThread must be padded to a hardware cache-line multiple");

// Alias expected by shared/SafepointPollTrampoline.c
typedef HelixMutatorThread MutatorThread;

extern HelixAllocBuffer helixEmptyTlabSentinel;
SN_THREAD_LOCAL_DECLARE(MutatorThread *, currentMutatorThread);
#define currentMutatorThread SN_THREAD_LOCAL(currentMutatorThread)

// Managed frame anchor.
//
// A parked thread's stack holds runtime C frames below its managed frames, and
// those C frames keep stale words: return addresses of calls that returned
// long ago. A stack walk that starts at the first word that looks like a
// statepoint return address can therefore start at a frame that no longer
// exists. The frame size recorded for that stale address then covers real
// frames, whose roots end up neither relocated nor pinned.
//
// HELIX_MANAGED_ENTRY(self) goes into a runtime function that managed code
// calls and that can reach a safepoint. It records the slot that holds the
// function's own return address, which is the exact boundary of the calling
// managed frame, and drops the record when the enclosing scope ends. The
// stack walk starts at that slot and nowhere else, after checking that the
// address in it is a statepoint; a thread without a usable record is scanned
// conservatively. A runtime function reached from another runtime entry
// keeps the outer record, so the macro is harmless on shared paths.
#if defined(SCALANATIVE_HELIX_STATEPOINT) &&                                   \
    (((defined(__x86_64__) || defined(__i386__) ||                             \
       (defined(__riscv) && __riscv_xlen == 32)) &&                            \
      (defined(__clang__) || defined(__GNUC__)) && !defined(_WIN32)) ||        \
     defined(HELIX_MANAGED_ANCHOR_WIN64) ||                                    \
     defined(HELIX_MANAGED_ANCHOR_AARCH64) ||                                  \
     defined(HELIX_MANAGED_ANCHOR_ARM))
#define HELIX_MANAGED_ANCHOR_SUPPORTED 1

typedef struct HelixManagedEntryScope {
    MutatorThread *self;
} HelixManagedEntryScope;

#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
// On AArch64 the function itself saves the return address, next to the caller's
// frame pointer in its frame record. Where the record lies in the frame differs
// between systems, so the caller's stack pointer is taken apart from it.
// (Clang's __builtin_dwarf_cfa is the frame pointer here, not that address.)
#define HELIX_MANAGED_RET_SLOT()                                               \
    ((uintptr_t)__builtin_frame_address(0) + sizeof(void *))
#define HELIX_MANAGED_CALLER_SP() ((uintptr_t)__builtin_sponentry())
#elif defined(HELIX_MANAGED_ANCHOR_WIN64)
// As below. The frame pointer may lie anywhere in a frame on Windows, and
// Clang's __builtin_dwarf_cfa goes by the frame pointer.
#include <intrin.h>
#define HELIX_MANAGED_RET_SLOT() ((uintptr_t)_AddressOfReturnAddress())
#define HELIX_MANAGED_CALLER_SP()                                              \
    ((uintptr_t)_AddressOfReturnAddress() + sizeof(void *))
#elif defined(HELIX_MANAGED_ANCHOR_ARM)
// The function saves the return address in the first word of its frame. It is
// next to the caller's frame pointer in ARM code only: Thumb code may save
// other registers in between.
#define HELIX_MANAGED_RET_SLOT()                                               \
    ((uintptr_t)__builtin_sponentry() - sizeof(void *))
#define HELIX_MANAGED_CALLER_SP() ((uintptr_t)__builtin_sponentry())
#elif defined(__riscv)
// The frame pointer is the caller's stack pointer, and the return address the
// first word below it.
#define HELIX_MANAGED_RET_SLOT()                                               \
    ((uintptr_t)__builtin_frame_address(0) - sizeof(void *))
#define HELIX_MANAGED_CALLER_SP() ((uintptr_t)__builtin_frame_address(0))
#else
// On x86 the caller pushed the return address right below the canonical
// frame address, and the caller's stack pointer at the call is that address.
#define HELIX_MANAGED_RET_SLOT()                                               \
    ((uintptr_t)__builtin_dwarf_cfa() - sizeof(void *))
#define HELIX_MANAGED_CALLER_SP() ((uintptr_t)__builtin_dwarf_cfa())
#endif

// Only the owner writes the record. The collector reads it once the thread has
// parked, tests also while it is blocked in an entry, hence the relaxed atomic.
static inline void helixSetManagedEntryWord(uintptr_t *word, uintptr_t value) {
    __atomic_store_n(word, value, __ATOMIC_RELAXED);
}

static inline void HelixManagedEntry_Enter(HelixManagedEntryScope *scope,
                                           MutatorThread *self,
                                           uintptr_t retSlot,
                                           uintptr_t callerSp) {
    scope->self = NULL;
    if (self == NULL)
        return;
    // Also for a nested entry: managed frames may now lie below the outer one.
    helixSetManagedEntryWord(&self->managedEntryFloor, 0);
    uintptr_t outer = self->managedEntrySlot;
    // An outer record is alive when it lies above this frame and its slot
    // still holds the address seen there. Anything else was left behind by an
    // unwind that skipped the scope exit.
    if (outer > retSlot && *(uintptr_t *)outer == self->managedEntryRet)
        return;
    self->managedEntryRet = *(uintptr_t *)retSlot;
    self->managedEntrySp = callerSp;
    helixSetManagedEntryWord(&self->managedEntrySlot, retSlot);
    scope->self = self;
}

static inline void HelixManagedEntry_Leave(HelixManagedEntryScope *scope) {
    if (scope->self != NULL) {
        helixSetManagedEntryWord(&scope->self->managedEntryFloor, 0);
        helixSetManagedEntryWord(&scope->self->managedEntrySlot, 0);
    }
}

// For paths that unwind past runtime entries without running scope exits.
static inline void HelixManagedEntry_Abandon(MutatorThread *self) {
    if (self != NULL)
        helixSetManagedEntryWord(&self->managedEntrySlot, 0);
}

#define HELIX_MANAGED_ENTRY(self)                                              \
    HelixManagedEntryScope helixManagedEntryScope_                             \
        __attribute__((cleanup(HelixManagedEntry_Leave)));                     \
    HelixManagedEntry_Enter(&helixManagedEntryScope_, (self),                  \
                            HELIX_MANAGED_RET_SLOT(),                          \
                            HELIX_MANAGED_CALLER_SP())

// For an entry that takes no reference and whose callees keep none in C
// frames. Its C frames hold leftovers of calls that returned long ago, and a
// conservative scan of those words keeps dead objects alive. The only live
// references down there are the managed callers' callee-saved registers, so
// this saves them all in the entry's frame (rbx and r12-r15 right below the
// frame pointer on x86-64 System V, x19-x28 right below or above it on AArch64,
// rbp, r12-r15, rsi, rdi and rbx right below the return address on Windows, and
// in the same way what there is of them on 32-bit targets) and
// tells the collector to start there. The frame that uses it has to stay
// live until the thread parks.
// HelixManagedEntry_KeepFrames undoes it before a call back into managed code.
#if defined(HELIX_MANAGED_ANCHOR_WIN64)
#define HELIX_MANAGED_ENTRY_SAVED_WORDS 8
#define HELIX_MANAGED_ENTRY_SAVED_TOP() HELIX_MANAGED_RET_SLOT()
#elif defined(HELIX_MANAGED_ANCHOR_AARCH64)
#define HELIX_MANAGED_ENTRY_SAVED_WORDS 10
#elif defined(__i386__)
#define HELIX_MANAGED_ENTRY_SAVED_WORDS 3 // ebx, esi, edi
#elif defined(HELIX_MANAGED_ANCHOR_ARM)
#define HELIX_MANAGED_ENTRY_SAVED_WORDS 7 // r4-r11 but for the frame pointer
#elif defined(__riscv)
#define HELIX_MANAGED_ENTRY_SAVED_WORDS 13 // ra, s0-s11
#else
#define HELIX_MANAGED_ENTRY_SAVED_WORDS 5
#endif
#if !defined(HELIX_MANAGED_ENTRY_SAVED_TOP)
#define HELIX_MANAGED_ENTRY_SAVED_TOP() ((uintptr_t)__builtin_frame_address(0))
#endif
#define HELIX_MANAGED_ENTRY_SET_FLOOR(owner)                                   \
    do {                                                                       \
        SpillCalleeSavedRegisters();                                           \
        if ((owner) != NULL)                                                   \
            helixSetManagedEntryWord(&(owner)->managedEntryFloor,              \
                                     HELIX_MANAGED_ENTRY_SAVED_TOP() -         \
                                         HELIX_MANAGED_ENTRY_SAVED_WORDS *     \
                                             sizeof(void *));                  \
    } while (0)
#define HELIX_MANAGED_ENTRY_OWNER() (helixManagedEntryScope_.self)

static inline void HelixManagedEntry_KeepFrames(MutatorThread *self) {
    helixSetManagedEntryWord(&self->managedEntryFloor, 0);
}
#else
#define HELIX_MANAGED_ENTRY(self) ((void)0)
#define HELIX_MANAGED_ENTRY_SET_FLOOR(owner)                                   \
    do {                                                                       \
        (void)(owner);                                                         \
        SpillCalleeSavedRegisters();                                           \
    } while (0)
#define HELIX_MANAGED_ENTRY_OWNER() ((MutatorThread *)NULL)
#define HelixManagedEntry_KeepFrames(self) ((void)(self))
#define HelixManagedEntry_Abandon(self) ((void)(self))
#endif

// For the allocation entries with an inline fast path. They tail-call their
// slow path, which records the frame itself, so the fast path needs no frame
// setup. HELIX_TAIL_CALL goes in front of that return and makes the compiler
// refuse anything but a tail call: behind a real call the slow path would
// record a return address in C code, and every collection that an allocation
// starts would scan the thread conservatively. A compiler without the
// attribute records in the entry.
#if !defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
#define HELIX_HAS_MUSTTAIL 0
#define HELIX_MANAGED_ENTRY_TAIL(self) ((void)0)
#define HELIX_MANAGED_ENTRY_NO_REFS_TAIL(self) ((void)0)
#define HELIX_TAIL_CALL
#elif defined(__clang__) && __has_attribute(musttail)
#define HELIX_HAS_MUSTTAIL 1
#define HELIX_MANAGED_ENTRY_TAIL(self) ((void)0)
#define HELIX_MANAGED_ENTRY_NO_REFS_TAIL(self) ((void)0)
#define HELIX_TAIL_CALL __attribute__((musttail))
#else
#define HELIX_HAS_MUSTTAIL 0
#define HELIX_MANAGED_ENTRY_TAIL(self) HELIX_MANAGED_ENTRY(self)
#define HELIX_MANAGED_ENTRY_NO_REFS_TAIL(self)                                 \
    HELIX_MANAGED_ENTRY(self);                                                 \
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER())
#define HELIX_TAIL_CALL
#endif

SN_THREAD_LOCAL_DECLARE_LINKAGE(HELIX_INTERNAL, HelixAllocBuffer *,
                                helixCurrentTlab);
#define helixCurrentTlab SN_THREAD_LOCAL(helixCurrentTlab)

static inline void HelixMutator_SetCurrent(MutatorThread *self) {
    currentMutatorThread = self;
    helixCurrentTlab = (self != NULL) ? &self->tlab : &helixEmptyTlabSentinel;
}

extern MutatorThread *helixMutatorThreads;
extern atomic_uint_least64_t helixExitedAllocatedBytes;
extern atomic_bool HelixSynchronizer_stopThreads;

// Thread-local GC buffer / copy-PLAB eligibility predicate:
// Only a registered mutator currently executing in `Managed` state outside any
// active STW pause (`!HelixSynchronizer_stopThreads`) has exclusive ownership
// of its non-atomic thread-local buffers (`satb`, `youngLvbBuf`, `oldLvbBuf`,
// `specialBuf`, `*CopyPlab*`). Registered threads in `Unmanaged` state (e.g.
// FFI `pin_raw_ptr` / `pin_scoped`, or a mutator coordinator after
// `helix_enterUnmanagedForGcWork`), foreign threads (`self == NULL`), and STW
// coordinator contexts (`HelixSynchronizer_stopThreads == true`, e.g.
// `HelixStableRef_EvacuateCSetRootsSTW`) MUST bypass thread-local buffers and
// publish directly to global work queues / shared copy pools.
static inline bool HelixMutatorThread_IsManagedFast(const MutatorThread *self) {
    return self != NULL &&
           atomic_load_explicit(&self->state, memory_order_relaxed) ==
               GC_MutatorThreadState_Managed;
}

static inline bool
HelixMutatorThread_CanUseThreadLocalGcBuffers(const MutatorThread *self) {
    return HelixMutatorThread_IsManagedFast(self) &&
           !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_relaxed);
}

void HelixMutatorThreads_Init(void);
void HelixMutator_MarkInternalGCThread(void);
void HelixMutatorThreads_LockRead(void);
void HelixMutatorThreads_UnlockRead(void);
void HelixMutatorThreads_LockWrite(void);
void HelixMutatorThreads_UnlockWrite(void);
void HelixMutatorThreads_AfterForkChild(void);
static inline bool HelixMutator_InActiveStackSegment(MutatorThread *thread,
                                                     uintptr_t addr) {
    if (thread == NULL || thread->stackBottom == NULL) {
        return false;
    }
    uintptr_t high = (uintptr_t)thread->stackBottom;
    if (addr >= high) {
        return false;
    }
    ThreadInfo *info = thread->threadInfo;
    if (info != NULL && info->stackTop != NULL &&
        (uintptr_t)info->stackTop < high) {
        return addr >= (uintptr_t)info->stackTop;
    }
    const uintptr_t maxWin = 8ULL * 1024ULL * 1024ULL;
    return (high - addr) <= maxWin;
}

NO_SANITIZE static inline bool
HelixMutator_IsStackRootFrameHeaderValid(const HelixStackRootFrame *frame) {
    if (frame == NULL || (((uintptr_t)frame & (sizeof(void *) - 1U)) != 0U)) {
        return false;
    }
    if (frame->count > HELIX_STACK_ROOT_FRAME_MAX_SLOTS) {
        return false;
    }
    if (frame->count > 0ULL &&
        (frame->slots == NULL ||
         (((uintptr_t)frame->slots & (sizeof(void *) - 1U)) != 0U))) {
        return false;
    }
    return true;
}

void scalanative_helix_push_stack_roots(HelixStackRootFrame *frame,
                                        void **slots, uint64_t count);
void scalanative_helix_pop_stack_roots(HelixStackRootFrame *frame);
void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp);
bool HelixMutator_RecoverStackRootFromShadow(
    MutatorThread *thread, const HelixStackRootFrame *brokenOrDead,
    uintptr_t floorSp, bool strictAbove, uintptr_t lastInSeg,
    HelixStackRootFrame **outNext);
void *scalanative_helix_swap_stack_roots(void *newHead);
void scalanative_helix_scan_suspended_stack_roots(
    void *head, void (*scan)(void *ctx, void *low, void *high), void *ctx);

bool HelixMutatorThread_Init(word_t **stackBottom);
NOINLINE bool HelixMutatorThread_Register(word_t **stackBottom);
void HelixMutatorThread_Admit(MutatorThread *self);
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
bool HelixMutatorThread_Rebind(word_t **stackBottom, ThreadInfo *info);
void HelixMutatorThread_SuspendContext(MutatorThread *self);
#endif
void HelixMutatorThread_Delete(MutatorThread *self);
static inline void
HelixMutatorThread_CaptureAsanFakeStack(MutatorThread *self) {
#ifdef SN_ASAN
    atomic_store_explicit(&self->asanFakeStack,
                          (uintptr_t)AsanFakeStack_current(),
                          memory_order_relaxed);
#else
    (void)self;
#endif
}

static inline void *
HelixMutatorThread_LoadAsanFakeStack(const MutatorThread *self) {
#ifdef SN_ASAN
    return (void *)atomic_load_explicit(&self->asanFakeStack,
                                        memory_order_acquire);
#else
    (void)self;
    return NULL;
#endif
}

NOINLINE void HelixMutatorThread_SwitchState(MutatorThread *self,
                                             GC_MutatorThreadState newState);
NOINLINE void HelixMutatorThread_PreFlushSatbSlow(MutatorThread *self);
NOINLINE void HelixMutatorThread_PreFlushYoungLvbSlow(MutatorThread *self);
NOINLINE void HelixMutatorThread_PreFlushOldLvbSlow(MutatorThread *self);
NOINLINE void
HelixMutatorThread_PreFlushBeforeUnmanagedSlow(MutatorThread *self);

// Zero-overhead thread-local fast-gate for flushing buffered SATB entries
// before transitioning a Managed mutator into Unmanaged runtime waits or bulk
// page zeroing/madvise (checks strictly thread-local `satb.count` BEFORE
// loading global `HelixSynchronizer_stopThreads` in the slow path so >99.9% of
// `@blocking` syscalls touch zero shared cache lines).
static inline void HelixMutatorThread_PreFlushSatb(MutatorThread *self) {
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 self->satb.count > 0U)) {
        HelixMutatorThread_PreFlushSatbSlow(self);
    }
}

// Hot-line fast-gate (`lvbPendingMask` shares `self->state`'s cache line) for
// flushing buffered Young LVB To-Space copies before entering Unmanaged waits
// so concurrent Young workers drain reachable subgraphs outside STW without
// touching cold-tail or shared global cache lines on empty `@blocking` calls.
static inline void HelixMutatorThread_PreFlushYoungLvb(MutatorThread *self) {
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 (self->lvbPendingMask & HELIX_MUTATOR_PENDING_YOUNG_LVB) !=
                     0U)) {
        HelixMutatorThread_PreFlushYoungLvbSlow(self);
    }
}

// Hot-line fast-gate (`lvbPendingMask` shares `self->state`'s cache line) for
// flushing buffered Old Phase 4 LVB copies before entering Unmanaged waits so
// Phase 4.3b drains them concurrently outside Finish-Group-g STW.
static inline void HelixMutatorThread_PreFlushOldLvb(MutatorThread *self) {
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 (self->lvbPendingMask & HELIX_MUTATOR_PENDING_OLD_LVB) !=
                     0U)) {
        HelixMutatorThread_PreFlushOldLvbSlow(self);
    }
}

static inline void
HelixMutatorThread_PreFlushBeforeUnmanaged(MutatorThread *self) {
    // Check strictly thread-local `state == Managed` and buffer indicators
    // BEFORE loading global `HelixSynchronizer_stopThreads` inside the
    // NOINLINE slow path so >99.9% of `@blocking` syscalls touch zero shared
    // cache lines, inline call sites stay compact, and already-Unmanaged
    // callers never read non-atomic buffer fields concurrently with STW flush.
    if (UNLIKELY(HelixMutatorThread_IsManagedFast(self) &&
                 (self->lvbPendingMask != 0U || self->satb.count > 0U))) {
        HelixMutatorThread_PreFlushBeforeUnmanagedSlow(self);
    }
}
NOINLINE MutatorThread *HelixMutatorThread_Current(void);
NOINLINE void HelixMutatorThread_EnterUnmanaged(MutatorThread *self);
void HelixMutatorThread_ReturnToHost(MutatorThread *self);
void HelixMutatorThread_SetThreadInfo(MutatorThread *self, ThreadInfo *info);

word_t **HelixMutatorThread_GetStackTop(MutatorThread *thread,
                                        bool allowEstimated);
bool HelixMutatorThread_IsAtSafepoint(MutatorThread *thread);
bool HelixMutatorThread_HasTerminated(MutatorThread *thread);
bool HelixMutatorThread_IsAlive(MutatorThread *thread);
void HelixMutatorThread_Reap(MutatorThread *thread);
void HelixMutatorThread_FlushTlabMetrics(MutatorThread *thread);
void HelixMutatorThread_FlushRawPtrLabMetrics(MutatorThread *thread);
void HelixMutatorThread_RetireRawPtrLab(MutatorThread *thread);
void HelixMutatorThread_FlushLeafTlabMetrics(MutatorThread *thread);
void HelixMutatorThread_RetireLeafTlab(MutatorThread *thread);
uintptr_t HelixMutatorThread_AlignTlabForSnapshot(MutatorThread *thread,
                                                  size_t alignment);
void HelixMutatorThread_RetireBuffersEx(MutatorThread *thread,
                                        bool clearActiveYoungPool);
void HelixMutatorThread_RetireBuffers(MutatorThread *thread);
uint64_t HelixMutatorThread_AllocatedBytesExact(const MutatorThread *thread);
uint64_t HelixMutatorThread_AllocatedBytesRacy(const MutatorThread *thread);
uint64_t HelixMutatorThreads_TotalAllocatedBytes(void);
void HelixMutator_SetAllocDeadlineNs(uint64_t deadlineMonoNs);
uint64_t HelixMutator_GetAllocDeadlineNs(void);
void HelixMutator_SetAllocStallExempt(bool exempt);
bool HelixMutator_IsAllocStallExempt(void);
uint64_t HelixMutator_SwapAllocDeadlineContext(uint64_t packedCtx);
void HelixMutator_SetModuleInitActive(bool active);
bool HelixMutator_IsModuleInitActive(void);

// HelixMutator_PollWithoutRefs is scalanative_GC_yield for runtime code that
// holds no reference in its C frames. It records no entry of its own, so the
// floor of the entry that managed code called stays in force.
void HelixMutator_PollWithoutRefs(void);

// Never gate the Managed -> Unmanaged safepoint transition on
// `currentThreadInfo.isInitialized`: any thread with `currentMutatorThread !=
// NULL` is already registered in `helixMutatorThreads`, so STW handshakes wait
// for it regardless of whether higher-level Scala ThreadInfo finished init.
static inline void HelixMutator_SafeYieldBackoff(bool callerIsMutator) {
    MutatorThread *self = callerIsMutator ? currentMutatorThread : NULL;
    bool switched = false;
    if (self != NULL &&
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
        switched = true;
    }
    Helix_MicroYield();
    if (switched) {
        HelixMutatorThread_Admit(self);
    }
}

#define HelixMutatorThreads_ForEach(node)                                      \
    for (MutatorThread *node = helixMutatorThreads; node != NULL;              \
         node = node->next)

#endif // HELIX_MUTATOR_H

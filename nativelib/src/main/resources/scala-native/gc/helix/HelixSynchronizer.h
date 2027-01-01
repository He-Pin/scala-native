#ifndef HELIX_SYNCHRONIZER_H
#define HELIX_SYNCHRONIZER_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/GCTypes.h"
#include "HelixConstants.h"

extern atomic_bool HelixSynchronizer_stopThreads;
extern atomic_bool HelixSynchronizer_ttspActive;

// Wave K4 / Round 8: Unified single-load safepoint action bitmask polled by
// inline branch-poll safepoints (`scalanative_GC_helix_safepoint_action`) and
// `scalanative_GC_yield` (eliminating mprotect/VirtualProtect TLB shootdowns
// and SIGSEGV/VEH round-trips across Linux, macOS, Windows, FreeBSD, OpenBSD,
// NetBSD, 32-bit, and No-MMU targets while multiplexing STW stop, FUGC ragged
// SATB handshake, and `unique_stack` stress mode).
#define HELIX_SP_ACTION_STOP (1U << 0)
#define HELIX_SP_ACTION_SATB (1U << 1)
#define HELIX_SP_ACTION_STRESS (1U << 2)
// Both symbols are referenced only by code linked into the same image; the
// compiler declares them `hidden` (`dso_local`) so each poll is a single
// PC-relative load with no GOT indirection. Keep them `HELIX_INTERNAL` here so
// the contract holds even if user compile options override `-fvisibility`.
extern HELIX_INTERNAL _Atomic(uint32_t) scalanative_GC_helix_safepoint_action;
#define HelixSynchronizer_safepointAction scalanative_GC_helix_safepoint_action
HELIX_INTERNAL HELIX_BARRIER_SLOW_PATH void
scalanative_GC_helix_yield_slow(void);

static inline void HelixSynchronizer_SetActionBit(uint32_t bit) {
    atomic_fetch_or_explicit(&HelixSynchronizer_safepointAction, bit,
                             memory_order_seq_cst);
}

static inline void HelixSynchronizer_ClearActionBit(uint32_t bit) {
    atomic_fetch_and_explicit(&HelixSynchronizer_safepointAction, ~bit,
                              memory_order_seq_cst);
}

// Wave K4: Zero-allocation always-on seqlock STW pause ring (64 entries x
// 10 uint64_t fields, C11/TSan data-race-free atomic payload words).
#define HELIX_PAUSE_INFO_RING_CAP 64U
#define HELIX_PAUSE_INFO_FIELD_COUNT 10U
size_t HelixSynchronizer_GetPauseInfoCount(void);
bool HelixSynchronizer_GetPauseInfo(size_t recentIndex, uint64_t *outFields,
                                    size_t fieldCount);
void HelixSynchronizer_ResetPauseInfo(void);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
extern atomic_int HelixSynchronizer_lifecycleWaiters;
#if defined(__linux__)
// Full cache-line padded container so linkers cannot pack mutable .bss scalars
// (e.g. STW telemetry or futex epoch counters) into bytes [+1..+lineSize-1] of
// this read-mostly flag's cache line.
typedef struct HelixMembarrierFlag {
    _Alignas(HELIX_CACHE_LINE_SIZE) atomic_bool enabled;
    uint8_t pad[HELIX_CACHE_LINE_SIZE - sizeof(atomic_bool)];
} HelixMembarrierFlag;
_Static_assert(sizeof(HelixMembarrierFlag) == HELIX_CACHE_LINE_SIZE,
               "HelixMembarrierFlag must occupy a full isolated cache line");
extern HelixMembarrierFlag HelixSynchronizer_membarrier;
#endif
#endif

// On x86 / x86_64, `HelixMutatorThread_Admit`'s lock-free fast path already
// executes a hardware `lock cmpxchg` on `self->stackTop`, which supplies a full
// StoreLoad (`seq_cst`) memory barrier with zero additional instructions. Using
// `memory_order_seq_cst` directly on that CAS and on the paired `stopThreads`
// load eliminates cross-CPU Linux `membarrier(PRIVATE_EXPEDITED)` IPIs on every
// STW pause at zero mutator fast-path cost. Weakly ordered Linux architectures
// (ARM64, RISC-V, ARM, PPC64) keep the asymmetric `membarrier` pair so their
// Admit CAS remains relaxed.
#if defined(__x86_64__) || defined(__i386__) || defined(_M_X64) ||             \
    defined(_M_AMD64) || defined(_M_IX86)
#define HELIX_ADMIT_CAS_IMPLIES_SEQ_CST 1
#else
#define HELIX_ADMIT_CAS_IMPLIES_SEQ_CST 0
#endif

// Asymmetric safepoint handshake barrier pair (Linux
// membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED)):
// - Fast side (HelixMutatorThread_Admit): on weak-memory Linux architectures
//   compiles to a compiler-only atomic_signal_fence(memory_order_seq_cst) when
//   Linux membarrier is registered, eliminating hardware dmb/fence on every
//   @blocking return.
// - Heavy side (acquireCommonLocked STW entry): issues
//   syscall(SYS_membarrier, MEMBARRIER_CMD_PRIVATE_EXPEDITED, 0) once per STW
//   after publishing stopThreads=true when enabled, or a local symmetric
//   seq_cst fence when unavailable, disabled, or subsumed by x86 lock cmpxchg.
static inline void HelixSynchronizer_AsymmetricFastBarrier(void) {
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    if (LIKELY(atomic_load_explicit(&HelixSynchronizer_membarrier.enabled,
                                    memory_order_relaxed))) {
        atomic_signal_fence(memory_order_seq_cst);
        return;
    }
#endif
    atomic_thread_fence(memory_order_seq_cst);
}

void HelixSynchronizer_AsymmetricHeavyBarrier(void);
bool HelixSynchronizer_IsMembarrierEnabled(void);

#if !defined(_WIN32)
// Exposed for signal-classification regression tests (PR #5082).
bool HelixSynchronizer_IsAccessPermissionFault(int sig, int si_code);
// Async-signal-safe bounded frame-pointer walker used by fatal signal
// diagnostics (zero malloc, zero locks, overflow-safe [stackLow, stackHigh)
// bounds, monotonic FP check, and AArch64 PAC stripping).
#define HELIX_CRASH_MAX_FRAMES 64U
NO_SANITIZE size_t HelixSynchronizer_WalkCrashFrames(uintptr_t pc, uintptr_t fp,
                                                     uintptr_t stackLow,
                                                     uintptr_t stackHigh,
                                                     uintptr_t *outIps,
                                                     size_t maxFrames);
#endif

void HelixSynchronizer_Init(void);
// Stop all mutators at a safepoint. Returns true if this thread became the
// STW owner; false if another STW was already in progress (caller yielded).
bool HelixSynchronizer_Acquire(void);
// Stop all mutators unconditionally (spins/yields until STW ownership is won).
// Used by GC background worker threads that are not registered as mutators.
void HelixSynchronizer_AcquireBlocking(bool callerIsMutator);
void HelixSynchronizer_Release(bool callerIsMutator);

// Open (or reopen) the STW pause telemetry CSV file and register the atexit
// flush handler once. If a previous stats file is active, buffered records are
// flushed to it before closing. Returns true if the file was opened and stats
// enabled.
bool HelixSynchronizer_OpenStatsFile(const char *path);
// True when `GC_STATS_FILE` is active and >= 1 buffered STW pause record has
// not yet been flushed to disk (lock-free 2-load check, 0 cost when disabled).
bool HelixSynchronizer_HasPendingStats(void);
// Flush buffered STW pause records if at least 250 ms have elapsed since the
// last flush without blocking on `synchronizerLock` (safe on background idle
// wakeups so low-pause large-heap stages & recovery windows never strand
// buffered records across phase boundaries).
void HelixSynchronizer_FlushStatsIfStale(uint64_t nowNs);
// Flush buffered STW pause telemetry and close GC_STATS_FILE safely at process
// exit without deadlocking against an active background GC safepoint pause.
//
// Contract: if called from a Managed mutator thread, this function transitions
// the caller to GC_MutatorThreadState_Unmanaged and intentionally leaves it
// Unmanaged without re-admitting (process exit will not re-enter managed code).
// Any non-exit caller (such as unit tests) continuing managed execution MUST
// call HelixMutatorThread_Admit(currentMutatorThread) after this returns.
// Under a pathological 3-way exit race, the bounded tryLock wait may skip
// draining up to HELIX_STW_STATS_BATCH - 1 buffered tail records rather than
// deadlocking process exit.
void HelixSynchronizer_FlushStatsOnExit(void);
uint64_t HelixSynchronizer_DiagSlowStwNs(void);
uint64_t HelixSynchronizer_DiagSlowStallNs(void);
void HelixSynchronizer_ReloadDiagEnv(void);

// Optional zero-overhead STW phase timing (GC_HELIX_STW_STATS=1).
enum {
    HELIX_STW_PHASE_PARK = 0,
    HELIX_STW_PHASE_ROOTS = 1,
    HELIX_STW_PHASE_RELOC = 2,
    HELIX_STW_PHASE_COUNT = 3
};
extern atomic_bool HelixSynchronizer_stwPhaseStatsEnabled;
void HelixSynchronizer_RecordStwPhase(int phase, uint64_t elapsedNs);
// Record a concurrent GC phase duration (e.g. `old_crdt`) into `GC_STATS_FILE`
// as a `concurrent_phase` CSV row (strictly outside STW; zero overhead when
// stats are disabled, never mixed into `stw_pause` rows).
void HelixSynchronizer_RecordConcurrentPhase(const char *phaseLabel,
                                             uint64_t startNs, uint64_t workNs,
                                             uint64_t totalNs);

// Record a mutator allocation stall into `GC_STATS_FILE` as an `alloc_stall`
// CSV row (`alloc_stall,<cause>,<start_ns>,<cpu_ns>,<assist_ns>,<wall_ns>`).
// Zero overhead when `GC_STATS_FILE` is disabled.
void HelixSynchronizer_RecordAllocStall(const char *causeLabel,
                                        uint64_t startNs, uint64_t cpuNs,
                                        uint64_t assistNs, uint64_t wallNs);

// Record a ragged SATB pre-drain handshake fallback into `GC_STATS_FILE` as a
// `satb_fallback` CSV row (strictly outside STW; zero overhead when
// `GC_STATS_FILE` is disabled).
void HelixSynchronizer_RecordSatbFallback(uint64_t startNs, uint64_t unacked,
                                          uint64_t unmgdPending,
                                          uint64_t waitNs);

// Record per-Old-GC Phase 3 CRDT card-bucket telemetry into `GC_STATS_FILE` as
// a 6-column `crdt_stats,old_build_rset,<start_ns>,<active>,<c1_2>,<overflow>`
// CSV row (strictly outside STW; zero overhead when `GC_STATS_FILE` is
// disabled).
void HelixSynchronizer_RecordCrdtStats(uint64_t startNs, uint64_t activeCards,
                                       uint64_t crdt12Cards,
                                       uint64_t overflowCards);

// Named Synchronizer_yield so shared/SafepointPollTrampoline.c binds directly.
void Synchronizer_yield(void);

// Park an already-Unmanaged mutator at a safepoint until `stopThreads` clears
// without acquiring exclusive `HelixMutatorThreads_LockWrite()` (eliminating
// rwlock writer-starvation convoys on high-frequency `@blocking` I/O returns).
void HelixSynchronizer_WaitWhileStopped(void *mutatorThread);

// Wake any STW coordinator parked in event-driven TTSP wait as soon as
// `mutatorThread` publishes its Unmanaged safepoint state (eliminates OS
// nanosleep timer-coalescing wake slop on macOS XNU / oversubscribed hosts).
// Pass the explicit transitioning `MutatorThread *` (NULL falls back to TLS).
void HelixSynchronizer_NotifyMutatorSafepoint(const void *mutatorThread);

// Called from concurrent GC worker loops (never inside STW tasks) when an STW
// safepoint handshake is armed so chasing background workers immediately step
// off CPU cores instead of starving Managed mutators trying to reach TTSP.
void HelixSynchronizer_YieldForPendingStw(void);

// Called strictly from non-STW background VM-advising paths (holding zero
// heap/synchronizer locks, e.g. background physical-page decay) so `madvise`
// waits briefly while an STW pause holds `stopThreads` instead of contending
// on the OS kernel VM lock against `YieldPointTrap_arm` /
// `YieldPointTrap_disarm`.
void HelixSynchronizer_YieldWhileStwActive(void);

static inline void HelixSynchronizer_YieldIfStopPending(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_relaxed))) {
        HelixSynchronizer_YieldForPendingStw();
    }
#endif
}

static inline void HelixSynchronizer_YieldIfStwActive(void) {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                      memory_order_relaxed))) {
        HelixSynchronizer_YieldWhileStwActive();
    }
#endif
}

#endif // HELIX_SYNCHRONIZER_H

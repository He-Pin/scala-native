// =============================================================================
// Helix GC Layer 6 (GenMC RC11 & ARMv8 DPOR): Linux Asymmetric membarrier
// Safepoint Handshake (`HelixMutatorThread_Admit` vs `acquireCommonLocked`)
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixMutator.c
//     - HelixMutatorThread_Admit()       (signal-reentrant #5834 fast-path:
//                                         CAS(seen -> tagged) -> asymmetric
//                                         fast barrier -> stopThreads acquire
//                                         -> state=Managed release ->
//                                         CAS(tagged -> 0) || expected==0;
//                                         rollback state=Unmanaged or
//                                         CAS(tagged -> top, release) +
//                                         mutatorThreadsLock slow path)
//     - HelixMutatorThread_SwitchState() (Unmanaged: registers + stackTop
//                                         release + state release)
//     - HelixMutatorThread_IsAtSafepoint()
//   nativelib/src/main/resources/scala-native/gc/helix/HelixSynchronizer.c
//     - acquireCommonLocked()            (LockRead + stopThreads=true release
//                                         + asymmetric heavy membarrier + poll)
//     - HelixSynchronizer_Release()      (stopThreads=false release + Unlock)
//
// Models Linux `MEMBARRIER_CMD_PRIVATE_EXPEDITED` paired with mutator
// `atomic_signal_fence(memory_order_seq_cst)`:
//   - Production: the kernel IPI delivered by
//   `MEMBARRIER_CMD_PRIVATE_EXPEDITED`
//     orders every running core's pre-signal-fence stores against coordinator
//     post-membarrier loads and vice versa (axiomatic asymmetric seq_cst fence
//     pair per Lahav/Alglave LKMM/RC11 membarrier formalization).
//   - Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): omits coordinator
//     `membarrier`, leaving the mutator with only compiler-level
//     `atomic_signal_fence(memory_order_seq_cst)`; GenMC RC11/ARMv8 MUST catch
//     concurrent Managed heap mutation during STW (`Non-atomic race!` or
//     `Safety violation!`).
//
// Proves under exhaustive RC11 & ARMv8 DPOR across 2 mutators + 1 STW
// coordinator:
//   1. Strict STW mutual exclusion: no mutator ever runs in Managed state while
//      the coordinator is inside STW (zero non-atomic races on `managedHeap`
//      and `registersCaptured`, zero violations of `state == UNMANAGED`).
//   2. Soundness of `memory_order_relaxed` CAS(`tagged -> 0`) on the fast path
//      and `memory_order_release` rollback CAS(`tagged -> top`) on STW bounce.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

enum { STATE_UNMANAGED = 0, STATE_MANAGED = 1 };

#define BASE_STACK_TOP ((intptr_t)0x1000)
#define ADMITTING_TAG ((intptr_t)1)

static inline void asymmetricFastBarrier(void) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken model: compiler-only signal fence with NO hardware cross-thread
    // barrier (omitted explicitly because GenMC's LLVM pass ignores
    // syncscope("singlethread") on `fence seq_cst`).
    (void)0;
#else
    // Production Linux membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED) axiomatic
    // contract: IPI-serialized full barrier paired with coordinator membarrier.
    atomic_thread_fence(memory_order_seq_cst);
#endif
}

static inline void asymmetricHeavyBarrier(void) {
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken model: omits SYS_membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED).
    (void)0;
#else
    // Production coordinator SYS_membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED)
    // (or symmetric atomic_thread_fence(seq_cst) fallback).
    atomic_thread_fence(memory_order_seq_cst);
#endif
}

typedef struct MutatorSlot {
    _Atomic(int) state;
    _Atomic(intptr_t) stackTop;
    _Atomic(bool) inHost;
    _Atomic(int) inManagedCS;
    // Deliberately NON-ATOMIC per-mutator captured registers and managed heap
    // slot mutated only while Managed and scanned by coordinator inside STW.
    uint64_t registersCaptured;
    uint64_t managedHeapWord;
} MutatorSlot;

static MutatorSlot mutators[2];
static _Atomic(bool) stopThreads = false;
// Models mutatorThreadsLock rwlock (coordinator holds during STW; mutator
// slow-path admission acquires exclusively after observing stopThreads==true
// or when returning from host with `inHost == true`).
static pthread_mutex_t mutatorThreadsLock = PTHREAD_MUTEX_INITIALIZER;

static bool isAtSafepoint(MutatorSlot *m) {
#ifdef HELIX_GENMC_BROKEN_ORDER_MODEL
    // Broken model (pre-fix bug): reading `state` before `stackTop` / `inHost`
    // can pair a stale pre-Admit `state == UNMANAGED` with a post-Managed
    // `stackTop` / `inHost` store before `SwitchState(Unmanaged)` /
    // `ReturnToHost` stores `state = UNMANAGED`.
    if (atomic_load_explicit(&m->state, memory_order_acquire) !=
        STATE_UNMANAGED) {
        return false;
    }
    if (atomic_load_explicit(&m->inHost, memory_order_acquire)) {
        return true;
    }
    intptr_t sp = atomic_load_explicit(&m->stackTop, memory_order_acquire);
    return sp != 0 && !(sp & ADMITTING_TAG);
#else
    // Production order: read `inHost` / `stackTop` (acquire) FIRST, then
    // `state` (acquire) SECOND, matching ReturnToHost (`inHost` then `state`)
    // and SwitchState(Unmanaged) (`stackTop` then `state`) so
    // Read-After-Acquire coherence forbids stale-state pairing.
    if (atomic_load_explicit(&m->inHost, memory_order_acquire)) {
        return atomic_load_explicit(&m->state, memory_order_acquire) ==
               STATE_UNMANAGED;
    }
    intptr_t sp = atomic_load_explicit(&m->stackTop, memory_order_acquire);
    if (sp == 0 || (sp & ADMITTING_TAG)) {
        return false;
    }
    return atomic_load_explicit(&m->state, memory_order_acquire) ==
           STATE_UNMANAGED;
#endif
}

static void switchToUnmanaged(MutatorSlot *m, uint64_t regSnapshot) {
    m->registersCaptured = regSnapshot;
    atomic_store_explicit(&m->stackTop, BASE_STACK_TOP, memory_order_release);
    atomic_store_explicit(&m->state, STATE_UNMANAGED, memory_order_release);
}

static void returnToHost(MutatorSlot *m, uint64_t regSnapshot) {
    m->registersCaptured = regSnapshot;
    atomic_store_explicit(&m->inHost, true, memory_order_release);
    atomic_store_explicit(&m->state, STATE_UNMANAGED, memory_order_release);
}

static void admitMutator(MutatorSlot *m) {
    bool inHost = atomic_load_explicit(&m->inHost, memory_order_acquire);
    if (!inHost) {
        intptr_t seen =
            atomic_load_explicit(&m->stackTop, memory_order_relaxed);
        intptr_t top = seen & ~ADMITTING_TAG;
        intptr_t tagged = top | ADMITTING_TAG;
        if (top != 0 && atomic_compare_exchange_strong_explicit(
                            &m->stackTop, &seen, tagged, memory_order_relaxed,
                            memory_order_relaxed)) {
            asymmetricFastBarrier();
            if (!atomic_load_explicit(&stopThreads, memory_order_acquire)) {
                atomic_store_explicit(&m->state, STATE_MANAGED,
                                      memory_order_release);
                intptr_t expected = tagged;
                if (atomic_compare_exchange_strong_explicit(
                        &m->stackTop, &expected, 0, memory_order_relaxed,
                        memory_order_relaxed) ||
                    expected == 0) {
                    return;
                }
                if (atomic_load_explicit(&m->stackTop, memory_order_acquire) ==
                        0 &&
                    atomic_load_explicit(&m->state, memory_order_acquire) ==
                        STATE_MANAGED) {
                    return;
                }
                int managedState = STATE_MANAGED;
                (void)atomic_compare_exchange_strong_explicit(
                    &m->state, &managedState, STATE_UNMANAGED,
                    memory_order_release, memory_order_acquire);
            } else {
                intptr_t rollbackExpected = tagged;
                if (!atomic_compare_exchange_strong_explicit(
                        &m->stackTop, &rollbackExpected, top,
                        memory_order_release, memory_order_acquire)) {
                    if (rollbackExpected == 0 &&
                        atomic_load_explicit(&m->state, memory_order_acquire) ==
                            STATE_MANAGED) {
                        return;
                    }
                }
            }
        }
        if (atomic_load_explicit(&m->stackTop, memory_order_acquire) == 0 &&
            atomic_load_explicit(&m->state, memory_order_acquire) ==
                STATE_MANAGED) {
            return;
        }
        if (!isAtSafepoint(m)) {
            switchToUnmanaged(m, m->registersCaptured);
        }
    }

    // Slow path (and unconditional path when `inHost == true`): synchronize on
    // mutatorThreadsLock until STW releases, then clear `inHost` and enter
    // Managed strictly under the exclusive lock.
    pthread_mutex_lock(&mutatorThreadsLock);
    assert(!atomic_load_explicit(&stopThreads, memory_order_acquire));
    atomic_store_explicit(&m->inHost, false, memory_order_release);
    atomic_store_explicit(&m->stackTop, 0, memory_order_relaxed);
    atomic_store_explicit(&m->state, STATE_MANAGED, memory_order_release);
    pthread_mutex_unlock(&mutatorThreadsLock);
}

static void *mutatorThread(void *arg) {
    int id = *(int *)arg;
    MutatorSlot *m = &mutators[id];

    // Thread 0 exercises the lock-free asymmetric membarrier Admit fast path
    // (`inHost == false`); Thread 1 exercises ReturnToHost / `inHost == true`
    // (unconditional LockWrite slow path) concurrently with STW.
    admitMutator(m);

    // Managed critical section: mutates non-atomic heap word, then yields at
    // next safepoint by transitioning back to Unmanaged / Host.
    atomic_store_explicit(&m->inManagedCS, 1, memory_order_relaxed);
    m->managedHeapWord = (uint64_t)(0x100U + id);
    atomic_store_explicit(&m->inManagedCS, 0, memory_order_relaxed);

    if (id == 0) {
        switchToUnmanaged(m, (uint64_t)(0xBEEF00U + id));
    } else {
        returnToHost(m, (uint64_t)(0xBEEF00U + id));
    }
    return NULL;
}

static void *coordinatorThread(void *arg) {
    (void)arg;
    pthread_mutex_lock(&mutatorThreadsLock);
    atomic_store_explicit(&stopThreads, true, memory_order_release);
    asymmetricHeavyBarrier();

    // Wait until both mutators are observed at a safepoint.
    for (;;) {
        if (isAtSafepoint(&mutators[0]) && isAtSafepoint(&mutators[1])) {
            break;
        }
    }

    // STW critical section: neither mutator may be in Managed state or racing
    // on registersCaptured / managedHeapWord.
    for (int i = 0; i < 2; i++) {
        assert(atomic_load_explicit(&mutators[i].inManagedCS,
                                    memory_order_relaxed) == 0);
        assert(atomic_load_explicit(&mutators[i].state, memory_order_acquire) ==
               STATE_UNMANAGED);
        uint64_t reg = mutators[i].registersCaptured;
        assert(reg == (uint64_t)(0xCAFE00U + i) ||
               reg == (uint64_t)(0xBEEF00U + i));
        uint64_t heapVal = mutators[i].managedHeapWord;
        assert(heapVal == 0ULL || heapVal == (uint64_t)(0x100U + i));
    }

    atomic_store_explicit(&stopThreads, false, memory_order_release);
    pthread_mutex_unlock(&mutatorThreadsLock);
    return NULL;
}

int main(void) {
    for (int i = 0; i < 2; i++) {
        atomic_init(&mutators[i].state, STATE_UNMANAGED);
        atomic_init(&mutators[i].stackTop, BASE_STACK_TOP);
        atomic_init(&mutators[i].inHost, i == 1);
        atomic_init(&mutators[i].inManagedCS, 0);
        mutators[i].registersCaptured = (uint64_t)(0xCAFE00U + i);
        mutators[i].managedHeapWord = 0ULL;
    }

    int id0 = 0, id1 = 1;
    pthread_t t0, t1, tCoord;
    pthread_create(&t0, NULL, mutatorThread, &id0);
    pthread_create(&t1, NULL, mutatorThread, &id1);
    pthread_create(&tCoord, NULL, coordinatorThread, NULL);

    pthread_join(t0, NULL);
    pthread_join(t1, NULL);
    pthread_join(tCoord, NULL);

    assert(mutators[0].managedHeapWord == 0x100U);
    assert(mutators[1].managedHeapWord == 0x101U);
    return 0;
}

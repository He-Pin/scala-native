// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): OWST Worker Spin-Park to Condvar
// Transition & Completion Join Barrier
// =============================================================================
// Mirrors exact C11 atomic & mutex ordering from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixWorkers.c
//     - helixWorkerLoop() (workerSignalEpoch/ttspActive/workersShutdown
//                                   spin-park -> workerLock + taskEpoch wait ->
//                                   runningWorkersForTask++/-- +
//                                   runningWorkersHint + workerDoneCond)
//     - helix_dispatchTaskLocked() (clear metrics -> lock workerLock -> publish
//                                   activeTask/taskEpoch/workerSignalEpoch ->
//                                   broadcast -> unlock -> join while
//                                   runningWorkersForTask > 0 ->
//                                   activeTask = NONE -> unlock)
//     - HelixHeap_Shutdown()       (lock workerLock -> workersShutdown=true ->
//                                   workerSignalEpoch++ -> broadcast -> unlock)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 consecutive
// dispatched tasks + shutdown:
//   1. Zero lost wakeups across the lock-free `workerSignalEpoch` spin-park ->
//      `workerLock` condvar park boundary (worker never stranded with
//      `workerParked == 1` after shutdown).
//   2. Zero use-after-finish races: once the coordinator finishes joining Task
//   1
//      (`runningWorkersForTask == 0` under `workerLock` + `activeTask = NONE`),
//      mutating non-atomic `taskPayload` for Task 2 NEVER races with a helper
//      still reading Task 1's payload.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): coordinator clears
//      `activeTask = NONE` and mutates `taskPayload` WITHOUT waiting for
//      `runningWorkersForTask == 0` -> GenMC catches the Non-atomic race /
//      payload corruption under BOTH RC11 & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define TASK_NONE 0
#define TASK_1 1
#define TASK_2 2

static pthread_mutex_t workerLock = PTHREAD_MUTEX_INITIALIZER;
static _Atomic(uint64_t) workerSignalEpoch = 0ULL;
static _Atomic(bool) ttspActive = false;
static _Atomic(bool) workersShutdown = false;
static _Atomic(int) runningWorkersHint = 0;

// Condvar sequence counters (incremented strictly under `workerLock` to model
// `helix_cond_broadcast(&workerWakeCond)` &
// `helix_cond_signal(&workerDoneCond)` cleanly without mutex spinloops).
static _Atomic(uint32_t) wakeSeq = 0U;
static _Atomic(uint32_t) workerParked = 0U;

// Protected by `workerLock`:
static int activeTask = TASK_NONE;
static uint64_t taskEpoch = 0ULL;
static int runningWorkersForTask = 0;
static int completedWorkersForTask = 0;

// Non-atomic task payload owned by coordinator before dispatch and after join,
// read-only by workers while executing the dispatched task.
static uint32_t taskPayload = 0U;
// Non-atomic per-worker metric slot cleared by coordinator before dispatch and
// read after join.
static uint32_t workerMetric = 0U;

static void *workerThread(void *arg) {
    (void)arg;
    uint64_t seenEpoch = 0ULL;
    // Bounded to at most 3 wake cycles (Task 1, Task 2, Shutdown).
    for (int step = 0; step < 3; step++) {
        // 1. Lock-free OWST spin-park window polling `workerSignalEpoch`,
        //    `ttspActive`, and `workersShutdown`.
        if (seenEpoch > 0ULL) {
            if (atomic_load_explicit(&workerSignalEpoch,
                                     memory_order_acquire) == seenEpoch &&
                !atomic_load_explicit(&ttspActive, memory_order_relaxed) &&
                !atomic_load_explicit(&workersShutdown, memory_order_acquire)) {
                // Spin check #2 before falling back to `workerLock`.
                (void)atomic_load_explicit(&workerSignalEpoch,
                                           memory_order_acquire);
            }
        }

        // 2. Acquire `workerLock` and check predicate or park on
        // `workerWakeCond`.
        pthread_mutex_lock(&workerLock);
        while (!atomic_load_explicit(&workersShutdown, memory_order_acquire) &&
               (activeTask == TASK_NONE || taskEpoch == seenEpoch)) {
            uint32_t seq = atomic_load_explicit(&wakeSeq, memory_order_relaxed);
            atomic_store_explicit(&workerParked, 1U, memory_order_release);
            pthread_mutex_unlock(&workerLock);
            while (atomic_load_explicit(&wakeSeq, memory_order_acquire) ==
                   seq) {
                // Parked in cond_wait until coordinator broadcasts under lock.
            }
            pthread_mutex_lock(&workerLock);
        }
        if (atomic_load_explicit(&workersShutdown, memory_order_acquire)) {
            atomic_store_explicit(&workerParked, 0U, memory_order_release);
            pthread_mutex_unlock(&workerLock);
            return NULL;
        }
        seenEpoch = taskEpoch;
        int task = activeTask;
        runningWorkersForTask++;
        atomic_store_explicit(&runningWorkersHint, runningWorkersForTask,
                              memory_order_release);
        pthread_mutex_unlock(&workerLock);

        // 3. Execute task outside `workerLock`: read non-atomic `taskPayload`
        //    and write private `workerMetric`.
        uint32_t expected = (task == TASK_1) ? 0x1111U : 0x2222U;
        uint32_t got = taskPayload;
        if (got != expected) {
            assert(0 && "Worker observed corrupted/racy taskPayload!");
            abort();
        }
        workerMetric = got;

        pthread_mutex_lock(&workerLock);
        runningWorkersForTask--;
        completedWorkersForTask++;
        atomic_store_explicit(&runningWorkersHint, runningWorkersForTask,
                              memory_order_release);
        pthread_mutex_unlock(&workerLock);
    }
    return NULL;
}

static void dispatchAndJoin(int task, uint32_t payload) {
    workerMetric = 0U;
    taskPayload = payload;

    pthread_mutex_lock(&workerLock);
    activeTask = task;
    runningWorkersForTask = 0;
    completedWorkersForTask = 0;
    atomic_store_explicit(&runningWorkersHint, 0, memory_order_relaxed);
    taskEpoch++;
    atomic_store_explicit(&workerSignalEpoch, taskEpoch, memory_order_release);
    atomic_store_explicit(&workerParked, 0U, memory_order_release);
    atomic_fetch_add_explicit(&wakeSeq, 1U, memory_order_release);
    pthread_mutex_unlock(&workerLock);

    // Join helpers under `workerLock` before clearing `activeTask`.
#ifdef HELIX_GENMC_BROKEN_MODEL
    // BUG: Do not wait for `runningWorkersForTask == 0` before clearing
    // `activeTask` and overwriting `taskPayload` for the next task!
    pthread_mutex_lock(&workerLock);
    activeTask = TASK_NONE;
    pthread_mutex_unlock(&workerLock);
#else
    pthread_mutex_lock(&workerLock);
    while (runningWorkersForTask > 0) {
        pthread_mutex_unlock(&workerLock);
        while (atomic_load_explicit(&runningWorkersHint, memory_order_acquire) >
               0) {
            // Wait for helper to decrement `runningWorkersForTask` -> 0.
        }
        pthread_mutex_lock(&workerLock);
    }
    int done = completedWorkersForTask;
    activeTask = TASK_NONE;
    completedWorkersForTask = 0;
    pthread_mutex_unlock(&workerLock);
    if (done > 0) {
        assert(workerMetric == payload);
    }
#endif
}

int main(void) {
    pthread_t tw;
    assert(pthread_create(&tw, NULL, workerThread, NULL) == 0);

    dispatchAndJoin(TASK_1, 0x1111U);
    // Simulate a brief TTSP pulse between Task 1 and Task 2 spin-park.
    atomic_store_explicit(&ttspActive, true, memory_order_relaxed);
    atomic_store_explicit(&ttspActive, false, memory_order_relaxed);
    dispatchAndJoin(TASK_2, 0x2222U);

    // Shutdown worker cleanly (`HelixHeap_Shutdown`).
    pthread_mutex_lock(&workerLock);
    atomic_store_explicit(&workersShutdown, true, memory_order_release);
    atomic_fetch_add_explicit(&workerSignalEpoch, 1ULL, memory_order_release);
    atomic_store_explicit(&workerParked, 0U, memory_order_release);
    atomic_fetch_add_explicit(&wakeSeq, 1U, memory_order_release);
    pthread_mutex_unlock(&workerLock);

    assert(pthread_join(tw, NULL) == 0);
    assert(atomic_load_explicit(&workerParked, memory_order_acquire) == 0U);
    return 0;
}

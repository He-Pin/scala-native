#ifndef HELIX_SYNC_PRIMITIVES_H
#define HELIX_SYNC_PRIMITIVES_H

#include "HelixLockdep.h"
#include "HelixSched.h"
#include "shared/ThreadUtil.h"
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

// Clang compile-time Thread-Safety Analysis (`-Wthread-safety`) annotations:
// zero runtime/ABI overhead on all compilers, active on Clang C11/C++ builds
// to mechanically reject missing locks, condvar calls without mutexes, lock
// leaks, and AB-BA lock-order violations at compile time.
#if defined(__clang__)
#define HELIX_CAPABILITY(x) __attribute__((capability(x)))
#define HELIX_GUARDED_BY(x) __attribute__((guarded_by(x)))
#define HELIX_REQUIRES(...) __attribute__((requires_capability(__VA_ARGS__)))
#define HELIX_EXCLUDES(...) __attribute__((locks_excluded(__VA_ARGS__)))
#define HELIX_ACQUIRE(...) __attribute__((acquire_capability(__VA_ARGS__)))
#define HELIX_RELEASE(...) __attribute__((release_capability(__VA_ARGS__)))
#define HELIX_TRY_ACQUIRE(...)                                                 \
    __attribute__((try_acquire_capability(__VA_ARGS__)))
#define HELIX_NO_THREAD_SAFETY_ANALYSIS                                        \
    __attribute__((no_thread_safety_analysis))
#else
#define HELIX_CAPABILITY(x)
#define HELIX_GUARDED_BY(x)
#define HELIX_REQUIRES(...)
#define HELIX_EXCLUDES(...)
#define HELIX_ACQUIRE(...)
#define HELIX_RELEASE(...)
#define HELIX_TRY_ACQUIRE(...)
#define HELIX_NO_THREAD_SAFETY_ANALYSIS
#endif

// Quantize `(nowNs + waitNs)` upward onto a power-of-2 monotonic clock grid
// (`1ULL << alignShift`) with strictly bounded `<= 25%` leeway (`waitNs >> 2`)
// so background coordinator idle timers across threads and containers coalesce
// onto shared OS hrtimer/tickless-idle wakeups without delaying urgent waits.
// Mirrors `HelixPolicy_AlignMonotonicDeadlineNs` without creating a link
// dependency on `HelixPolicy.c` for standalone thread-safety harnesses.
static inline uint64_t
helix_sync_align_monotonic_deadline_ns(uint64_t nowNs, uint64_t waitNs,
                                       uint32_t alignShift) {
    uint64_t rawDeadline =
        (waitNs > UINT64_MAX - nowNs) ? UINT64_MAX : (nowNs + waitNs);
    if (alignShift == 0U || waitNs < 10000000ULL || rawDeadline == UINT64_MAX) {
        return rawDeadline;
    }
    uint32_t effShift = alignShift;
    if (effShift < 20U) {
        effShift = 20U;
    } else if (effShift > 30U) {
        effShift = 30U;
    }
    uint64_t maxLeeway = waitNs >> 2;
    while (effShift > 20U && (1ULL << effShift) > maxLeeway) {
        effShift--;
    }
    if ((1ULL << effShift) > maxLeeway) {
        return rawDeadline;
    }
    uint64_t grid = 1ULL << effShift;
    uint64_t mask = grid - 1ULL;
    if (rawDeadline > UINT64_MAX - mask) {
        return rawDeadline;
    }
    return (rawDeadline + mask) & ~mask;
}

#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                            \
    (defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(__wasm__))

typedef struct HELIX_CAPABILITY("mutex") helix_mutex_s {
    uint8_t dummy;
} helix_mutex_t;
typedef uint8_t helix_cond_t;

static inline void
helix_mutex_init(helix_mutex_t *m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    m->dummy = 0U;
}
static inline void
helix_mutex_destroy(helix_mutex_t *m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)m;
}
static inline void helix_mutex_lock(helix_mutex_t *m)
    HELIX_ACQUIRE(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)m;
}
static inline bool helix_mutex_tryLock(helix_mutex_t *m)
    HELIX_TRY_ACQUIRE(true, m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)m;
    return true;
}
static inline void helix_mutex_unlock(helix_mutex_t *m)
    HELIX_RELEASE(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)m;
}
static inline void helix_cond_init(helix_cond_t *c) { *c = 0U; }
static inline void helix_cond_destroy(helix_cond_t *c) { (void)c; }
static inline void helix_cond_signal(helix_cond_t *c) { (void)c; }
static inline void helix_cond_broadcast(helix_cond_t *c) { (void)c; }
static inline void helix_cond_wait(helix_cond_t *c, helix_mutex_t *m)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)c;
    (void)m;
}
static inline void helix_cond_timedwait_ns(helix_cond_t *c, helix_mutex_t *m,
                                           uint64_t waitNs)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)c;
    (void)m;
    (void)waitNs;
}
static inline void
helix_cond_timedwait_aligned_ns(helix_cond_t *c, helix_mutex_t *m,
                                uint64_t waitNs, uint32_t alignShift)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    (void)c;
    (void)m;
    (void)waitNs;
    (void)alignShift;
}
static inline void helix_thread_join(thread_t t) { (void)t; }

#elif defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>

typedef struct HELIX_CAPABILITY("mutex") helix_mutex_s {
    CRITICAL_SECTION raw;
} helix_mutex_t;
typedef CONDITION_VARIABLE helix_cond_t;

static inline void
helix_mutex_init(helix_mutex_t *m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    InitializeCriticalSection(&m->raw);
}
static inline void
helix_mutex_destroy(helix_mutex_t *m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_RetireLock((const void *)m)) {
        DeleteCriticalSection(&m->raw);
    }
}
static inline void helix_mutex_lock(helix_mutex_t *m)
    HELIX_ACQUIRE(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_BeforeLock((const void *)m, false, false)) {
        HelixSched_Point(HELIX_SCHED_SITE_PRE_LOCK);
        EnterCriticalSection(&m->raw);
        HelixLockdep_AfterLock((const void *)m, false, false, false);
    }
}
static inline bool helix_mutex_tryLock(helix_mutex_t *m)
    HELIX_TRY_ACQUIRE(true, m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    // When `HELIX_LOCKDEP_ACTIVE` is enabled (`GC_HELIX_LOCKDEP != 0`), reject
    // recursive tryLock on Win32 `CRITICAL_SECTION` (matching POSIX
    // `pthread_mutex_trylock` `EBUSY`) without adding non-blocking tryLock
    // edges to the lock-order wait graph.
    if (HelixLockdep_IsHeld((const void *)m)) {
        return false;
    }
    bool ok = TryEnterCriticalSection(&m->raw) != 0;
    if (ok) {
        HelixLockdep_AfterLock((const void *)m, true, false, false);
    }
    return ok;
}
static inline void helix_mutex_unlock(helix_mutex_t *m)
    HELIX_RELEASE(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_BeforeUnlock((const void *)m)) {
        LeaveCriticalSection(&m->raw);
        HelixSched_Point(HELIX_SCHED_SITE_POST_UNLOCK);
    }
}
static inline void helix_cond_init(helix_cond_t *c) {
    InitializeConditionVariable(c);
}
static inline void helix_cond_destroy(helix_cond_t *c) { (void)c; }
static inline void helix_cond_signal(helix_cond_t *c) {
    HelixSched_Point(HELIX_SCHED_SITE_PRE_SIGNAL);
    WakeConditionVariable(c);
}
static inline void helix_cond_broadcast(helix_cond_t *c) {
    HelixSched_Point(HELIX_SCHED_SITE_PRE_SIGNAL);
    WakeAllConditionVariable(c);
}
static inline void helix_cond_wait(helix_cond_t *c, helix_mutex_t *m)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_BeforeCondWait((const void *)m)) {
        SleepConditionVariableCS(c, &m->raw, INFINITE);
        HelixLockdep_AfterCondWait((const void *)m);
        HelixSched_Point(HELIX_SCHED_SITE_POST_WAIT);
    }
}
static inline void helix_cond_timedwait_ns(helix_cond_t *c, helix_mutex_t *m,
                                           uint64_t waitNs)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    DWORD ms;
    if (waitNs == 0ULL) {
        ms = 1;
    } else {
        uint64_t ms64 = (waitNs / 1000000ULL) +
                        ((waitNs % 1000000ULL) != 0ULL ? 1ULL : 0ULL);
        ms = ms64 > 0xFFFFFFFEULL ? 0xFFFFFFFEU : (DWORD)ms64;
    }
    if (HelixLockdep_BeforeCondWait((const void *)m)) {
        SleepConditionVariableCS(c, &m->raw, ms);
        HelixLockdep_AfterCondWait((const void *)m);
        HelixSched_Point(HELIX_SCHED_SITE_POST_WAIT);
    }
}
static inline void
helix_cond_timedwait_aligned_ns(helix_cond_t *c, helix_mutex_t *m,
                                uint64_t waitNs, uint32_t alignShift)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (alignShift != 0U && waitNs >= 10000000ULL) {
        uint64_t nowNs = (uint64_t)GetTickCount64() * 1000000ULL;
        uint64_t alignedDeadline =
            helix_sync_align_monotonic_deadline_ns(nowNs, waitNs, alignShift);
        if (alignedDeadline > nowNs) {
            waitNs = alignedDeadline - nowNs;
        }
    }
    helix_cond_timedwait_ns(c, m, waitNs);
}
static inline void helix_thread_join(thread_t t) {
    if (t != NULL) {
        WaitForSingleObject(t, INFINITE);
        CloseHandle(t);
    }
}

#else // POSIX

#include <pthread.h>
#include <string.h>
#include <time.h>

typedef struct HELIX_CAPABILITY("mutex") helix_mutex_s {
    pthread_mutex_t raw;
} helix_mutex_t;
typedef struct helix_cond_s {
    pthread_cond_t raw;
#if !defined(__APPLE__) && defined(CLOCK_MONOTONIC)
    uint8_t useMonotonic;
#endif
} helix_cond_t;

static inline void
helix_mutex_init(helix_mutex_t *m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    memset(&m->raw, 0, sizeof(m->raw));
    pthread_mutex_init(&m->raw, NULL);
}
static inline void
helix_mutex_destroy(helix_mutex_t *m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_RetireLock((const void *)m)) {
        pthread_mutex_destroy(&m->raw);
    }
}
static inline void helix_mutex_lock(helix_mutex_t *m)
    HELIX_ACQUIRE(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_BeforeLock((const void *)m, false, false)) {
        HelixSched_Point(HELIX_SCHED_SITE_PRE_LOCK);
        pthread_mutex_lock(&m->raw);
        HelixLockdep_AfterLock((const void *)m, false, false, false);
    }
}
static inline bool helix_mutex_tryLock(helix_mutex_t *m)
    HELIX_TRY_ACQUIRE(true, m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    bool ok = pthread_mutex_trylock(&m->raw) == 0;
    if (ok) {
        HelixLockdep_AfterLock((const void *)m, true, false, false);
    }
    return ok;
}
static inline void helix_mutex_unlock(helix_mutex_t *m)
    HELIX_RELEASE(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_BeforeUnlock((const void *)m)) {
        pthread_mutex_unlock(&m->raw);
        HelixSched_Point(HELIX_SCHED_SITE_POST_UNLOCK);
    }
}
static inline void helix_cond_init(helix_cond_t *c) {
    memset(c, 0, sizeof(*c));
#if !defined(__APPLE__) && defined(CLOCK_MONOTONIC)
    pthread_condattr_t attr;
    if (pthread_condattr_init(&attr) == 0) {
        if (pthread_condattr_setclock(&attr, CLOCK_MONOTONIC) == 0 &&
            pthread_cond_init(&c->raw, &attr) == 0) {
            c->useMonotonic = 1U;
            pthread_condattr_destroy(&attr);
            return;
        }
        pthread_condattr_destroy(&attr);
    }
#endif
    pthread_cond_init(&c->raw, NULL);
}
static inline void helix_cond_destroy(helix_cond_t *c) {
    pthread_cond_destroy(&c->raw);
}
static inline void helix_cond_signal(helix_cond_t *c) {
    HelixSched_Point(HELIX_SCHED_SITE_PRE_SIGNAL);
    pthread_cond_signal(&c->raw);
}
static inline void helix_cond_broadcast(helix_cond_t *c) {
    HelixSched_Point(HELIX_SCHED_SITE_PRE_SIGNAL);
    pthread_cond_broadcast(&c->raw);
}
static inline void helix_cond_wait(helix_cond_t *c, helix_mutex_t *m)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (HelixLockdep_BeforeCondWait((const void *)m)) {
        pthread_cond_wait(&c->raw, &m->raw);
        HelixLockdep_AfterCondWait((const void *)m);
        HelixSched_Point(HELIX_SCHED_SITE_POST_WAIT);
    }
}
static inline void helix_cond_timedwait_ns(helix_cond_t *c, helix_mutex_t *m,
                                           uint64_t waitNs)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (waitNs == 0ULL) {
        waitNs =
            1000000ULL; // 1ms floor matching Windows SleepConditionVariable
    } else if (waitNs > 31536000000000000ULL) {
        waitNs = 31536000000000000ULL; // Cap at 1 year to prevent time_t wrap
    }
#if defined(__APPLE__)
    // macOS native monotonic relative condvar wait (immune to wall-clock jumps,
    // zero `clock_gettime` syscall).
    struct timespec relTs;
    relTs.tv_sec = (time_t)(waitNs / 1000000000ULL);
    relTs.tv_nsec = (long)(waitNs % 1000000000ULL);
    if (HelixLockdep_BeforeCondWait((const void *)m)) {
        pthread_cond_timedwait_relative_np(&c->raw, &m->raw, &relTs);
        HelixLockdep_AfterCondWait((const void *)m);
        HelixSched_Point(HELIX_SCHED_SITE_POST_WAIT);
    }
#else
    struct timespec ts;
#if defined(CLOCK_MONOTONIC)
    clock_gettime(c->useMonotonic ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts);
#else
    clock_gettime(CLOCK_REALTIME, &ts);
#endif
    ts.tv_sec += (time_t)(waitNs / 1000000000ULL);
    ts.tv_nsec += (long)(waitNs % 1000000000ULL);
    if (ts.tv_nsec >= 1000000000L) {
        ts.tv_sec += 1;
        ts.tv_nsec -= 1000000000L;
    }
    if (HelixLockdep_BeforeCondWait((const void *)m)) {
        pthread_cond_timedwait(&c->raw, &m->raw, &ts);
        HelixLockdep_AfterCondWait((const void *)m);
        HelixSched_Point(HELIX_SCHED_SITE_POST_WAIT);
    }
#endif
}
static inline void
helix_cond_timedwait_aligned_ns(helix_cond_t *c, helix_mutex_t *m,
                                uint64_t waitNs, uint32_t alignShift)
    HELIX_REQUIRES(m) HELIX_NO_THREAD_SAFETY_ANALYSIS {
    if (waitNs == 0ULL) {
        waitNs = 1000000ULL;
    } else if (waitNs > 31536000000000000ULL) {
        waitNs = 31536000000000000ULL;
    }
#if defined(__APPLE__)
#if defined(CLOCK_MONOTONIC)
    if (alignShift != 0U && waitNs >= 10000000ULL) {
        struct timespec nowTs;
        if (clock_gettime(CLOCK_MONOTONIC, &nowTs) == 0 && nowTs.tv_sec >= 0 &&
            nowTs.tv_nsec >= 0) {
            uint64_t nowNs = (uint64_t)nowTs.tv_sec * 1000000000ULL +
                             (uint64_t)nowTs.tv_nsec;
            uint64_t alignedDeadline = helix_sync_align_monotonic_deadline_ns(
                nowNs, waitNs, alignShift);
            if (alignedDeadline > nowNs) {
                waitNs = alignedDeadline - nowNs;
            }
        }
    }
#else
    (void)alignShift;
#endif
    helix_cond_timedwait_ns(c, m, waitNs);
#else
    struct timespec ts;
    uint64_t effWaitNs = waitNs;
#if defined(CLOCK_MONOTONIC)
    bool useMono = (c->useMonotonic != 0U);
    clock_gettime(useMono ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts);
    if (useMono && alignShift != 0U && waitNs >= 10000000ULL &&
        ts.tv_sec >= 0 && ts.tv_nsec >= 0) {
        uint64_t nowNs =
            (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
        uint64_t alignedDeadline =
            helix_sync_align_monotonic_deadline_ns(nowNs, waitNs, alignShift);
        if (alignedDeadline > nowNs) {
            effWaitNs = alignedDeadline - nowNs;
        }
    }
#else
    (void)alignShift;
    clock_gettime(CLOCK_REALTIME, &ts);
#endif
    ts.tv_sec += (time_t)(effWaitNs / 1000000000ULL);
    ts.tv_nsec += (long)(effWaitNs % 1000000000ULL);
    if (ts.tv_nsec >= 1000000000L) {
        ts.tv_sec += 1;
        ts.tv_nsec -= 1000000000L;
    }
    if (HelixLockdep_BeforeCondWait((const void *)m)) {
        pthread_cond_timedwait(&c->raw, &m->raw, &ts);
        HelixLockdep_AfterCondWait((const void *)m);
        HelixSched_Point(HELIX_SCHED_SITE_POST_WAIT);
    }
#endif
}
static inline void helix_thread_join(thread_t t) { pthread_join(t, NULL); }

#endif // _WIN32

// Short architecture-native spin-wait hint shared by lock-free bitmap waits,
// Green Tea termination loops, and STW safepoint/resumption bounded spins.
static inline void Helix_CpuPause(void) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                            \
    (defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(__wasm__))
    atomic_signal_fence(memory_order_seq_cst);
#elif defined(__aarch64__) || defined(__arm64__)
    __asm__ volatile("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ volatile("pause" ::: "memory");
#elif defined(_WIN32)
    YieldProcessor();
#else
    thread_yield();
#endif
}

// Short OS-friendly backoff yield: on macOS (__APPLE__), NEVER invoke
// `sched_yield()` (`swtch_pri(0)` depresses the calling thread for 10.0 ms,
// directly inducing 10 ms STW TTSP & worker straggler spikes); use a 10 us
// `nanosleep` instead.
static inline void Helix_MicroYield(void) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                            \
    (defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(__wasm__))
    atomic_signal_fence(memory_order_seq_cst);
#elif defined(__APPLE__)
    struct timespec ts = {0, 10000L};
    (void)nanosleep(&ts, NULL);
#else
    thread_yield();
#endif
}

#if HELIX_LOCKDEP_ACTIVE && !defined(HELIX_LOCKDEP_IMPLEMENTATION) &&          \
    !defined(HELIX_SCHED_IMPLEMENTATION)
// `ThreadUtil.h` `mutex_t` (`gcCycleLock`, `regionLock`, `customRootsLock`,
// `weakSlotsLock`) is explicitly initialized with `PTHREAD_MUTEX_RECURSIVE` /
// Win32 `CreateMutex`, so pass `allowRecursive = true`.
static inline bool helix_tracked_shared_mutex_lock(mutex_t *m) {
    if (!HelixLockdep_BeforeLock((const void *)m, false, true)) {
        return false;
    }
    HelixSched_Point(HELIX_SCHED_SITE_PRE_LOCK);
    bool ok = mutex_lock(m);
    if (ok) {
        HelixLockdep_AfterLock((const void *)m, false, false, true);
    }
    return ok;
}
static inline bool helix_tracked_shared_mutex_tryLock(mutex_t *m) {
    bool ok = mutex_tryLock(m);
    if (ok) {
        HelixLockdep_AfterLock((const void *)m, true, false, true);
    }
    return ok;
}
static inline bool helix_tracked_shared_mutex_unlock(mutex_t *m) {
    if (!HelixLockdep_BeforeUnlock((const void *)m)) {
        return false;
    }
    bool ok = mutex_unlock(m);
    if (ok) {
        HelixSched_Point(HELIX_SCHED_SITE_POST_UNLOCK);
    }
    return ok;
}
#define mutex_lock(m) helix_tracked_shared_mutex_lock(m)
#define mutex_tryLock(m) helix_tracked_shared_mutex_tryLock(m)
#define mutex_unlock(m) helix_tracked_shared_mutex_unlock(m)
#endif

#endif // HELIX_SYNC_PRIMITIVES_H

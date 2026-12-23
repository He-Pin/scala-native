#ifndef HELIX_SYNC_PRIMITIVES_H
#define HELIX_SYNC_PRIMITIVES_H

#include "shared/ThreadUtil.h"
#include <stdbool.h>
#include <stdint.h>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>

typedef CRITICAL_SECTION helix_mutex_t;
typedef CONDITION_VARIABLE helix_cond_t;

static inline void helix_mutex_init(helix_mutex_t *m) {
    InitializeCriticalSection(m);
}
static inline void helix_mutex_destroy(helix_mutex_t *m) {
    DeleteCriticalSection(m);
}
static inline void helix_mutex_lock(helix_mutex_t *m) {
    EnterCriticalSection(m);
}
static inline void helix_mutex_unlock(helix_mutex_t *m) {
    LeaveCriticalSection(m);
}
static inline void helix_cond_init(helix_cond_t *c) {
    InitializeConditionVariable(c);
}
static inline void helix_cond_destroy(helix_cond_t *c) { (void)c; }
static inline void helix_cond_signal(helix_cond_t *c) {
    WakeConditionVariable(c);
}
static inline void helix_cond_broadcast(helix_cond_t *c) {
    WakeAllConditionVariable(c);
}
static inline void helix_cond_wait(helix_cond_t *c, helix_mutex_t *m) {
    SleepConditionVariableCS(c, m, INFINITE);
}
static inline void helix_cond_timedwait_ns(helix_cond_t *c, helix_mutex_t *m,
                                           uint64_t waitNs) {
    DWORD ms;
    if (waitNs == 0ULL) {
        ms = 1;
    } else {
        uint64_t ms64 = (waitNs / 1000000ULL) +
                        ((waitNs % 1000000ULL) != 0ULL ? 1ULL : 0ULL);
        ms = ms64 > 0xFFFFFFFEULL ? 0xFFFFFFFEU : (DWORD)ms64;
    }
    SleepConditionVariableCS(c, m, ms);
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

typedef pthread_mutex_t helix_mutex_t;
typedef pthread_cond_t helix_cond_t;

static inline void helix_mutex_init(helix_mutex_t *m) {
    memset(m, 0, sizeof(*m));
    pthread_mutex_init(m, NULL);
}
static inline void helix_mutex_destroy(helix_mutex_t *m) {
    pthread_mutex_destroy(m);
}
static inline void helix_mutex_lock(helix_mutex_t *m) { pthread_mutex_lock(m); }
static inline void helix_mutex_unlock(helix_mutex_t *m) {
    pthread_mutex_unlock(m);
}
static inline void helix_cond_init(helix_cond_t *c) {
    memset(c, 0, sizeof(*c));
    pthread_cond_init(c, NULL);
}
static inline void helix_cond_destroy(helix_cond_t *c) {
    pthread_cond_destroy(c);
}
static inline void helix_cond_signal(helix_cond_t *c) {
    pthread_cond_signal(c);
}
static inline void helix_cond_broadcast(helix_cond_t *c) {
    pthread_cond_broadcast(c);
}
static inline void helix_cond_wait(helix_cond_t *c, helix_mutex_t *m) {
    pthread_cond_wait(c, m);
}
static inline void helix_cond_timedwait_ns(helix_cond_t *c, helix_mutex_t *m,
                                           uint64_t waitNs) {
    if (waitNs == 0ULL) {
        waitNs =
            1000000ULL; // 1ms floor matching Windows SleepConditionVariable
    } else if (waitNs > 31536000000000000ULL) {
        waitNs = 31536000000000000ULL; // Cap at 1 year to prevent time_t wrap
    }
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    ts.tv_sec += (time_t)(waitNs / 1000000000ULL);
    ts.tv_nsec += (long)(waitNs % 1000000000ULL);
    if (ts.tv_nsec >= 1000000000L) {
        ts.tv_sec += 1;
        ts.tv_nsec -= 1000000000L;
    }
    pthread_cond_timedwait(c, m, &ts);
}
static inline void helix_thread_join(thread_t t) { pthread_join(t, NULL); }

#endif // _WIN32

// Short architecture-native spin-wait hint shared by lock-free bitmap waits,
// Green Tea termination loops, and STW safepoint/resumption bounded spins.
static inline void Helix_CpuPause(void) {
#if defined(__aarch64__) || defined(__arm64__)
    __asm__ volatile("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ volatile("pause" ::: "memory");
#elif defined(_WIN32)
    YieldProcessor();
#else
    thread_yield();
#endif
}

#endif // HELIX_SYNC_PRIMITIVES_H

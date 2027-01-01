#if !defined(_WIN32)
#if defined(__APPLE__)
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE 1
#endif
#elif defined(__linux__)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE 1
#endif
#endif
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if !defined(SCALANATIVE_MULTITHREADING_ENABLED)

// Single-threaded / freestanding NO_MMU builds: zero OS-wait or pthread
// dependencies.
uint32_t scalanative_lazyval_prepare_wait(uint32_t stripe) {
    (void)stripe;
    return 0U;
}

void scalanative_lazyval_wait(uint32_t stripe, uint32_t expectedEpoch) {
    (void)stripe;
    (void)expectedEpoch;
}

void scalanative_lazyval_cancel_wait(uint32_t stripe) { (void)stripe; }

void scalanative_lazyval_vt_enter(uint32_t stripe) { (void)stripe; }

void scalanative_lazyval_vt_exit(uint32_t stripe) { (void)stripe; }

bool scalanative_lazyval_wake(uint32_t stripe) {
    (void)stripe;
    return false;
}

#else // SCALANATIVE_MULTITHREADING_ENABLED

#include <stdatomic.h>
#include "gc/shared/ScalaNativeGC.h"

_Static_assert(ATOMIC_INT_LOCK_FREE == 2,
               "LazyVals 32-bit epoch/waiter atomics must be lock-free");

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <unistd.h>
#if defined(__linux__)
#if defined(__has_include)
#if __has_include(<linux/futex.h>)
#include <linux/futex.h>
#endif
#else
#include <linux/futex.h>
#endif
#ifndef FUTEX_WAIT
#define FUTEX_WAIT 0
#endif
#ifndef FUTEX_WAKE
#define FUTEX_WAKE 1
#endif
#ifndef FUTEX_PRIVATE_FLAG
#define FUTEX_PRIVATE_FLAG 128
#endif
#ifndef FUTEX_WAIT_PRIVATE
#define FUTEX_WAIT_PRIVATE (FUTEX_WAIT | FUTEX_PRIVATE_FLAG)
#endif
#ifndef FUTEX_WAKE_PRIVATE
#define FUTEX_WAKE_PRIVATE (FUTEX_WAKE | FUTEX_PRIVATE_FLAG)
#endif
#include <sys/syscall.h>
#define SN_LAZYVAL_WAIT_ALWAYS_NATIVE 1
#elif defined(__FreeBSD__)
#include <sys/types.h>
#if defined(__has_include)
#if __has_include(<sys/umtx.h>)
#include <sys/umtx.h>
#if defined(UMTX_OP_WAIT_UINT_PRIVATE) && defined(UMTX_OP_WAKE_PRIVATE)
#define SN_LAZYVAL_FREEBSD_UMTX 1
#define SN_LAZYVAL_WAIT_ALWAYS_NATIVE 1
#endif
#endif
#endif
#elif defined(__OpenBSD__)
#include <sys/time.h>
#if defined(__has_include)
#if __has_include(<sys/futex.h>)
#include <sys/futex.h>
#if defined(FUTEX_WAIT) && defined(FUTEX_WAKE)
#define SN_LAZYVAL_OPENBSD_FUTEX 1
#define SN_LAZYVAL_WAIT_ALWAYS_NATIVE 1
#endif
#endif
#endif
#elif defined(__APPLE__) && defined(__has_include)
#if __has_include(<os/os_sync_wait_on_address.h>)
#include <os/os_sync_wait_on_address.h>
#define SN_LAZYVAL_APPLE_OS_SYNC 1
#endif
#endif
#endif // _WIN32

// Fixed-size, 64-byte cache-line-isolated wait stripe table (16 KiB static
// .bss, zero heap allocations, zero GC pointers, zero false sharing across
// 1..256+ vCPU cloud hosts).
#define SN_LAZYVAL_STRIPE_COUNT 256U
#define SN_LAZYVAL_STRIPE_MASK (SN_LAZYVAL_STRIPE_COUNT - 1U)

typedef struct {
    _Alignas(64) _Atomic(uint32_t) epoch;
    _Atomic(uint32_t) platWaiters;
    _Atomic(uint32_t) vtWaiters;
    uint8_t pad[64U - 3U * sizeof(_Atomic(uint32_t))];
} LazyValWaitBucket;

_Static_assert(sizeof(LazyValWaitBucket) == 64U,
               "LazyValWaitBucket must occupy exactly one 64B cache line");

static LazyValWaitBucket g_lazyValBuckets[SN_LAZYVAL_STRIPE_COUNT];

#if defined(_WIN32)

#define SN_LAZYVAL_FALLBACK_STRIPES 64U
#define SN_LAZYVAL_FALLBACK_MASK (SN_LAZYVAL_FALLBACK_STRIPES - 1U)

typedef BOOL(WINAPI *SnWaitOnAddressFn)(volatile VOID *, PVOID, SIZE_T, DWORD);
typedef VOID(WINAPI *SnWakeByAddressAllFn)(PVOID);

typedef struct {
    SRWLOCK lock;
    CONDITION_VARIABLE cond;
} LazyValWinFallback;

static INIT_ONCE g_winSyncOnce = INIT_ONCE_STATIC_INIT;
static SnWaitOnAddressFn g_winWaitOnAddress = NULL;
static SnWakeByAddressAllFn g_winWakeByAddressAll = NULL;
static LazyValWinFallback g_winFallback[SN_LAZYVAL_FALLBACK_STRIPES];

static BOOL CALLBACK lazyvalWinInitOnce(PINIT_ONCE once, PVOID param,
                                        PVOID *ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    for (uint32_t i = 0U; i < SN_LAZYVAL_FALLBACK_STRIPES; i++) {
        InitializeSRWLock(&g_winFallback[i].lock);
        InitializeConditionVariable(&g_winFallback[i].cond);
    }
    HMODULE mod = GetModuleHandleA("api-ms-win-core-synch-l1-2-0.dll");
    if (mod == NULL) {
        mod = LoadLibraryA("api-ms-win-core-synch-l1-2-0.dll");
    }
    if (mod != NULL) {
        SnWaitOnAddressFn waitFn =
            (SnWaitOnAddressFn)(void *)GetProcAddress(mod, "WaitOnAddress");
        SnWakeByAddressAllFn wakeFn =
            (SnWakeByAddressAllFn)(void *)GetProcAddress(mod,
                                                         "WakeByAddressAll");
        if (waitFn != NULL && wakeFn != NULL) {
            g_winWaitOnAddress = waitFn;
            g_winWakeByAddressAll = wakeFn;
        }
    }
    return TRUE;
}

static inline void lazyvalEnsureWinInit(void) {
    InitOnceExecuteOnce(&g_winSyncOnce, lazyvalWinInitOnce, NULL, NULL);
}

static void lazyvalOsWait(LazyValWaitBucket *b, uint32_t stripe,
                          uint32_t expectedEpoch) {
    DWORD savedErr = GetLastError();
    lazyvalEnsureWinInit();
    if (g_winWaitOnAddress != NULL) {
        uint32_t cmp = expectedEpoch;
        (void)g_winWaitOnAddress((volatile VOID *)&b->epoch, &cmp,
                                 sizeof(uint32_t), INFINITE);
    } else {
        LazyValWinFallback *fb =
            &g_winFallback[stripe & SN_LAZYVAL_FALLBACK_MASK];
        AcquireSRWLockExclusive(&fb->lock);
        if (atomic_load_explicit(&b->epoch, memory_order_acquire) ==
            expectedEpoch) {
            (void)SleepConditionVariableSRW(&fb->cond, &fb->lock, INFINITE, 0);
        }
        ReleaseSRWLockExclusive(&fb->lock);
    }
    SetLastError(savedErr);
}

static void lazyvalOsWakeAll(LazyValWaitBucket *b, uint32_t stripe) {
    DWORD savedErr = GetLastError();
    lazyvalEnsureWinInit();
    if (g_winWakeByAddressAll != NULL) {
        g_winWakeByAddressAll((PVOID)&b->epoch);
    } else {
        LazyValWinFallback *fb =
            &g_winFallback[stripe & SN_LAZYVAL_FALLBACK_MASK];
        AcquireSRWLockExclusive(&fb->lock);
        WakeAllConditionVariable(&fb->cond);
        ReleaseSRWLockExclusive(&fb->lock);
    }
    SetLastError(savedErr);
}

#elif defined(SN_LAZYVAL_WAIT_ALWAYS_NATIVE)

static void lazyvalOsWait(LazyValWaitBucket *b, uint32_t stripe,
                          uint32_t expectedEpoch) {
    (void)stripe;
    int savedErrno = errno;
#if defined(__linux__)
    (void)syscall(SYS_futex, &b->epoch, FUTEX_WAIT_PRIVATE, expectedEpoch, NULL,
                  NULL, 0);
#elif defined(SN_LAZYVAL_FREEBSD_UMTX)
    (void)_umtx_op((void *)&b->epoch, UMTX_OP_WAIT_UINT_PRIVATE,
                   (unsigned long)expectedEpoch, NULL, NULL);
#elif defined(SN_LAZYVAL_OPENBSD_FUTEX)
    (void)futex((volatile uint32_t *)(void *)&b->epoch, FUTEX_WAIT,
                (int)expectedEpoch, NULL, NULL);
#endif
    errno = savedErrno;
}

static void lazyvalOsWakeAll(LazyValWaitBucket *b, uint32_t stripe) {
    (void)stripe;
    int savedErrno = errno;
#if defined(__linux__)
    (void)syscall(SYS_futex, &b->epoch, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL,
                  0);
#elif defined(SN_LAZYVAL_FREEBSD_UMTX)
    (void)_umtx_op((void *)&b->epoch, UMTX_OP_WAKE_PRIVATE,
                   (unsigned long)INT_MAX, NULL, NULL);
#elif defined(SN_LAZYVAL_OPENBSD_FUTEX)
    (void)futex((volatile uint32_t *)(void *)&b->epoch, FUTEX_WAKE, INT_MAX,
                NULL, NULL);
#endif
    errno = savedErrno;
}

#else // Apple (< 14.4 fallback) / NetBSD / generic POSIX

#define SN_LAZYVAL_FALLBACK_STRIPES 64U
#define SN_LAZYVAL_FALLBACK_MASK (SN_LAZYVAL_FALLBACK_STRIPES - 1U)

typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv;
} LazyValPosixFallback;

static pthread_once_t g_posixFallbackOnce = PTHREAD_ONCE_INIT;
static LazyValPosixFallback g_posixFallback[SN_LAZYVAL_FALLBACK_STRIPES];

static void lazyvalPosixFallbackInit(void) {
    for (uint32_t i = 0U; i < SN_LAZYVAL_FALLBACK_STRIPES; i++) {
        (void)pthread_mutex_init(&g_posixFallback[i].mu, NULL);
        (void)pthread_cond_init(&g_posixFallback[i].cv, NULL);
    }
}

static void lazyvalOsWait(LazyValWaitBucket *b, uint32_t stripe,
                          uint32_t expectedEpoch) {
    int savedErrno = errno;
#if defined(SN_LAZYVAL_APPLE_OS_SYNC)
    if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4, watchOS 10.4, *)) {
        (void)os_sync_wait_on_address((void *)&b->epoch,
                                      (uint64_t)expectedEpoch, sizeof(uint32_t),
                                      OS_SYNC_WAIT_ON_ADDRESS_NONE);
        errno = savedErrno;
        return;
    }
#endif
    (void)pthread_once(&g_posixFallbackOnce, lazyvalPosixFallbackInit);
    LazyValPosixFallback *fb =
        &g_posixFallback[stripe & SN_LAZYVAL_FALLBACK_MASK];
    int oldCancelState = 0;
    (void)pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &oldCancelState);
    (void)pthread_mutex_lock(&fb->mu);
    if (atomic_load_explicit(&b->epoch, memory_order_acquire) ==
        expectedEpoch) {
        (void)pthread_cond_wait(&fb->cv, &fb->mu);
    }
    (void)pthread_mutex_unlock(&fb->mu);
    (void)pthread_setcancelstate(oldCancelState, NULL);
    errno = savedErrno;
}

static void lazyvalOsWakeAll(LazyValWaitBucket *b, uint32_t stripe) {
    int savedErrno = errno;
#if defined(SN_LAZYVAL_APPLE_OS_SYNC)
    if (__builtin_available(macOS 14.4, iOS 17.4, tvOS 17.4, watchOS 10.4, *)) {
        (void)os_sync_wake_by_address_all((void *)&b->epoch, sizeof(uint32_t),
                                          OS_SYNC_WAKE_BY_ADDRESS_NONE);
        errno = savedErrno;
        return;
    }
#endif
    (void)pthread_once(&g_posixFallbackOnce, lazyvalPosixFallbackInit);
    LazyValPosixFallback *fb =
        &g_posixFallback[stripe & SN_LAZYVAL_FALLBACK_MASK];
    (void)pthread_mutex_lock(&fb->mu);
    (void)pthread_cond_broadcast(&fb->cv);
    (void)pthread_mutex_unlock(&fb->mu);
    errno = savedErrno;
}

#endif // platform wait/wake backend

// Step W1+W2 of the formally verified Dekker wait protocol:
//   1. Announce platform waiter with `seq_cst` (`platWaiters += 1`).
//   2. Snapshot bucket `epoch` with `seq_cst`.
// Caller then performs `seq_cst` load of the lazy val bitmap; if still state 2,
// calls `scalanative_lazyval_wait(stripe, snap)`, else `cancel_wait(stripe)`.
uint32_t scalanative_lazyval_prepare_wait(uint32_t stripe) {
    LazyValWaitBucket *b = &g_lazyValBuckets[stripe & SN_LAZYVAL_STRIPE_MASK];
    atomic_fetch_add_explicit(&b->platWaiters, 1U, memory_order_seq_cst);
    return atomic_load_explicit(&b->epoch, memory_order_seq_cst);
}

// Parks a platform thread in `GC_MutatorThreadState_Unmanaged` (guaranteeing
// zero GC STW safepoint deadlocks while holding no managed references inside C)
// iff `b->epoch == expectedEpoch`, then restores `Managed` state.
void scalanative_lazyval_wait(uint32_t stripe, uint32_t expectedEpoch) {
    LazyValWaitBucket *b = &g_lazyValBuckets[stripe & SN_LAZYVAL_STRIPE_MASK];
    if (atomic_load_explicit(&b->epoch, memory_order_acquire) ==
        expectedEpoch) {
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        lazyvalOsWait(b, stripe, expectedEpoch);
        atomic_fetch_sub_explicit(&b->platWaiters, 1U, memory_order_release);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
        return;
    }
    atomic_fetch_sub_explicit(&b->platWaiters, 1U, memory_order_release);
}

void scalanative_lazyval_cancel_wait(uint32_t stripe) {
    LazyValWaitBucket *b = &g_lazyValBuckets[stripe & SN_LAZYVAL_STRIPE_MASK];
    atomic_fetch_sub_explicit(&b->platWaiters, 1U, memory_order_release);
}

void scalanative_lazyval_vt_enter(uint32_t stripe) {
    LazyValWaitBucket *b = &g_lazyValBuckets[stripe & SN_LAZYVAL_STRIPE_MASK];
    atomic_fetch_add_explicit(&b->vtWaiters, 1U, memory_order_seq_cst);
}

void scalanative_lazyval_vt_exit(uint32_t stripe) {
    LazyValWaitBucket *b = &g_lazyValBuckets[stripe & SN_LAZYVAL_STRIPE_MASK];
    atomic_fetch_sub_explicit(&b->vtWaiters, 1U, memory_order_release);
}

// Step S2+S3 of the formally verified Dekker wake protocol (called strictly
// after `CAS(bitmap: 2 -> {3|0}, seq_cst)` succeeds):
//   1. Increment `b->epoch` with `seq_cst` (prevents any waiter that
//   snapshotted
//      the prior epoch from entering sleep).
//   2. Observe `platWaiters` with `seq_cst`; wake OS waiters only when > 0.
//   3. Observe `vtWaiters` with `seq_cst`; return true iff any VirtualThread is
//      registered on this stripe so Scala drains its lock-free Treiber stack.
bool scalanative_lazyval_wake(uint32_t stripe) {
    LazyValWaitBucket *b = &g_lazyValBuckets[stripe & SN_LAZYVAL_STRIPE_MASK];
    atomic_fetch_add_explicit(&b->epoch, 1U, memory_order_seq_cst);
    if (atomic_load_explicit(&b->platWaiters, memory_order_seq_cst) != 0U) {
        lazyvalOsWakeAll(b, stripe);
    }
    return atomic_load_explicit(&b->vtWaiters, memory_order_seq_cst) != 0U;
}

#endif // SCALANATIVE_MULTITHREADING_ENABLED

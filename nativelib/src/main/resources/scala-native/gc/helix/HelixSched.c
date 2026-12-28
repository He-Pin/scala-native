#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

// Strictly lock-free translation unit: never acquire `helix_mutex_t`,
// `mutex_t`, or `rwlock_t` inside `HelixSched.c` so `HelixLockdep` lock-hold
// accounting and signal/fork safety remain recursion-free.
#define HELIX_SCHED_IMPLEMENTATION 1
#include "HelixSched.h"

#if HELIX_SCHED_ACTIVE

#include "HelixConstants.h"
#include "HelixLockdep.h"
#include "HelixSwar.h"
#include "HelixSyncPrimitives.h"
#include "HelixSynchronizer.h"
#include "shared/Time.h"
#include <errno.h>
#include <inttypes.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#include <io.h>
#include <windows.h>
#else
#include <unistd.h>
#endif

_Static_assert(ATOMIC_INT_LOCK_FREE == 2 && ATOMIC_CHAR_LOCK_FREE == 2,
               "HelixSched requires hardware lock-free 32-bit and 8-bit "
               "C11 atomics for async-signal-safe replay banners");

#define HELIX_SCHED_TEST_NAME_CAP 128U
#define HELIX_SCHED_EPOCH_RING 32U
#define HELIX_SCHED_EPOCH_MASK (HELIX_SCHED_EPOCH_RING - 1U)

typedef struct HelixSchedEpochSlot {
    _Atomic(uint32_t) slotEpoch;
    _Atomic(uint32_t) seedLo;
    _Atomic(uint32_t) seedHi;
    _Atomic(uint32_t) nextThreadOrd;
} HelixSchedEpochSlot;

typedef struct HelixSchedTls {
    uint32_t boundEpoch;
    uint32_t threadOrd;
    uint64_t rngState;
    uint64_t stepCount;
    bool inPerturb;
} HelixSchedTls;

_Atomic(uint32_t) g_helixSchedActive = 0U;
static _Atomic(uint32_t) g_helixSchedWriteSpin = 0U;
static _Atomic(uint32_t) g_helixSchedSeedLo = 0U;
static _Atomic(uint32_t) g_helixSchedSeedHi = 0U;
static _Atomic(uint32_t) g_helixSchedEpoch = 0U;
static HelixSchedEpochSlot g_helixSchedSlots[HELIX_SCHED_EPOCH_RING];
static _Atomic(uint64_t) g_helixSchedPerturbSteps = 0ULL;
static _Atomic(uint64_t) g_helixSchedYieldCount = 0ULL;
static _Atomic(uint32_t) g_helixSchedBannerSeq = 0U;
static _Atomic(uint8_t) g_helixSchedTestName[HELIX_SCHED_TEST_NAME_CAP];
static SN_ThreadLocal HelixSchedTls g_helixSchedTls;

static inline void helixSchedSpinAcquire(void) {
    while (atomic_exchange_explicit(&g_helixSchedWriteSpin, 1U,
                                    memory_order_acquire) != 0U) {
        Helix_CpuPause();
    }
}

static inline void helixSchedSpinRelease(void) {
    atomic_store_explicit(&g_helixSchedWriteSpin, 0U, memory_order_release);
}

static inline uint64_t helixSchedHashName(const char *name) {
    uint64_t h = 0xCBF29CE484222325ULL;
    if (name == NULL) {
        return h;
    }
    for (const unsigned char *p = (const unsigned char *)name; *p != '\0';
         p++) {
        h ^= (uint64_t)(*p);
        h *= 0x100000001B3ULL;
    }
    return h;
}

static inline uint64_t helixSchedDeriveEpochSeed(uint64_t baseSeed,
                                                 const char *testName) {
    if (baseSeed == 0ULL) {
        return 0ULL;
    }
    uint64_t mixed = HelixSwar_Mix64(baseSeed ^ helixSchedHashName(testName) ^
                                     0xD6E8FEB86659FD93ULL);
    return mixed != 0ULL ? mixed : 0x9E3779B97F4A7C15ULL;
}

static inline uint64_t helixSchedDeriveThreadState(uint64_t epochSeed,
                                                   uint32_t threadOrd) {
    uint64_t s = HelixSwar_Mix64(
        epochSeed ^ (((uint64_t)threadOrd + 1ULL) * 0x9E3779B97F4A7C15ULL));
    return s != 0ULL ? s : 0xBF58476D1CE4E5B9ULL;
}

static inline uint32_t helixSchedNextNonZeroEpoch(uint32_t prevEpoch) {
    uint32_t next = prevEpoch + 1U;
    return UNLIKELY(next == 0U) ? 1U : next;
}

// Must be called while holding `g_helixSchedWriteSpin` (single-writer C11
// seqlock; async-signal-safe readers in `HelixSched_WriteReplayBannerFd` are
// strictly lock-free).
static void helixSchedPublishBannerStateLocked(uint64_t baseSeed,
                                               const char *testName) {
    uint32_t seq0 =
        atomic_load_explicit(&g_helixSchedBannerSeq, memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedBannerSeq, seq0 + 1U,
                          memory_order_relaxed);
    // Prevent any relaxed payload store below from hoisting ahead of the odd
    // sequence store on weakly-ordered architectures (ARMv8 / Power).
    atomic_thread_fence(memory_order_seq_cst);

    atomic_store_explicit(&g_helixSchedSeedLo, (uint32_t)baseSeed,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSeedHi, (uint32_t)(baseSeed >> 32U),
                          memory_order_relaxed);

    size_t i = 0U;
    if (testName != NULL) {
        while (i + 1U < HELIX_SCHED_TEST_NAME_CAP && testName[i] != '\0') {
            atomic_store_explicit(&g_helixSchedTestName[i],
                                  (uint8_t)testName[i], memory_order_relaxed);
            i++;
        }
    }
    while (i < HELIX_SCHED_TEST_NAME_CAP) {
        atomic_store_explicit(&g_helixSchedTestName[i], 0U,
                              memory_order_relaxed);
        i++;
    }
    atomic_store_explicit(&g_helixSchedBannerSeq, seq0 + 2U,
                          memory_order_release);
}

static inline uint64_t helixSchedReadSeedUnderSpinLocked(void) {
    uint32_t lo =
        atomic_load_explicit(&g_helixSchedSeedLo, memory_order_relaxed);
    uint32_t hi =
        atomic_load_explicit(&g_helixSchedSeedHi, memory_order_relaxed);
    return ((uint64_t)hi << 32U) | (uint64_t)lo;
}

static void helixSchedBindCallerAndPublishEpochLocked(uint64_t baseSeed,
                                                      const char *testName) {

    uint32_t prevEpoch =
        atomic_load_explicit(&g_helixSchedEpoch, memory_order_relaxed);
    uint32_t targetEpoch = helixSchedNextNonZeroEpoch(prevEpoch);
    uint32_t slot = targetEpoch & HELIX_SCHED_EPOCH_MASK;

    if (baseSeed == 0ULL) {
        atomic_store_explicit(&g_helixSchedActive, 0U, memory_order_release);
        helixSchedPublishBannerStateLocked(0ULL, testName);
        atomic_store_explicit(&g_helixSchedSlots[slot].slotEpoch, 0U,
                              memory_order_release);
        atomic_thread_fence(memory_order_seq_cst);
        atomic_store_explicit(&g_helixSchedSlots[slot].seedLo, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&g_helixSchedSlots[slot].seedHi, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&g_helixSchedSlots[slot].nextThreadOrd, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&g_helixSchedSlots[slot].slotEpoch, targetEpoch,
                              memory_order_release);
        atomic_store_explicit(&g_helixSchedEpoch, targetEpoch,
                              memory_order_release);
        g_helixSchedTls.boundEpoch = targetEpoch;
        g_helixSchedTls.rngState = 0ULL;
        g_helixSchedTls.stepCount = 0ULL;
        g_helixSchedTls.threadOrd = 0U;
        return;
    }

    uint64_t epochSeed = helixSchedDeriveEpochSeed(baseSeed, testName);
    helixSchedPublishBannerStateLocked(baseSeed, testName);

    // Invalidate `slotEpoch` before writing the 32-slot ring entry and pre-bind
    // the calling driver thread to `threadOrd = 0` BEFORE publishing
    // `targetEpoch` so concurrent threads can never read a torn/wrapped slot or
    // steal stream 0.
    atomic_store_explicit(&g_helixSchedSlots[slot].slotEpoch, 0U,
                          memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    atomic_store_explicit(&g_helixSchedSlots[slot].seedLo, (uint32_t)epochSeed,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSlots[slot].seedHi,
                          (uint32_t)(epochSeed >> 32U), memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSlots[slot].nextThreadOrd, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSlots[slot].slotEpoch, targetEpoch,
                          memory_order_release);

    g_helixSchedTls.boundEpoch = targetEpoch;
    g_helixSchedTls.threadOrd = 0U;
    g_helixSchedTls.rngState = helixSchedDeriveThreadState(epochSeed, 0U);
    g_helixSchedTls.stepCount = 0ULL;

    atomic_store_explicit(&g_helixSchedEpoch, targetEpoch,
                          memory_order_release);
    atomic_store_explicit(&g_helixSchedActive, 1U, memory_order_release);
}

static void helixSchedBindCallerAndPublishEpoch(uint64_t baseSeed,
                                                const char *testName) {
    helixSchedSpinAcquire();
    helixSchedBindCallerAndPublishEpochLocked(baseSeed, testName);
    helixSchedSpinRelease();
}

static uint64_t helixSchedGenerateAutoSeed(void) {
    uint64_t nowNs = (uint64_t)Time_current_nanos();
#if defined(_WIN32)
    uint64_t pid = (uint64_t)GetCurrentProcessId();
#else
    uint64_t pid = (uint64_t)getpid();
#endif
    uint64_t addrEntropy = (uint64_t)(uintptr_t)&g_helixSchedTls;
    uint64_t s = HelixSwar_Mix64(nowNs ^ (pid << 32U) ^ addrEntropy ^
                                 0x9E3779B97F4A7C15ULL);
    return s != 0ULL ? s : 0x202612285EED0001ULL;
}

static bool helixSchedAsciiEqIgnoreCase(const char *s, const char *lowerLit) {
    size_t i = 0U;
    while (s[i] != '\0' && lowerLit[i] != '\0') {
        unsigned char c = (unsigned char)s[i];
        if (c >= (unsigned char)'A' && c <= (unsigned char)'Z') {
            c = (unsigned char)(c + ((unsigned char)'a' - (unsigned char)'A'));
        }
        if (c != (unsigned char)lowerLit[i]) {
            return false;
        }
        i++;
    }
    return s[i] == lowerLit[i];
}

static uint64_t helixSchedParseEnvSeed(void) {
    const char *env = getenv("GC_HELIX_SCHED_SEED");
    if (env == NULL || env[0] == '\0') {
        return 0ULL;
    }
    if (strcmp(env, "0") == 0 || helixSchedAsciiEqIgnoreCase(env, "off") ||
        helixSchedAsciiEqIgnoreCase(env, "false") ||
        helixSchedAsciiEqIgnoreCase(env, "none")) {
        return 0ULL;
    }
    if (helixSchedAsciiEqIgnoreCase(env, "auto") ||
        helixSchedAsciiEqIgnoreCase(env, "random")) {
        return helixSchedGenerateAutoSeed();
    }
    if (env[0] == '-' || env[0] == '+') {
        fprintf(
            stderr,
            "[HELIX_SCHED] WARNING: ignoring signed GC_HELIX_SCHED_SEED=%s\n",
            env);
        return 0ULL;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long parsed = strtoull(env, &end, 0);
    if (errno == ERANGE || end == env || end == NULL || *end != '\0') {
        fprintf(stderr,
                "[HELIX_SCHED] WARNING: ignoring malformed "
                "GC_HELIX_SCHED_SEED=%s\n",
                env);
        return 0ULL;
    }
    return (uint64_t)parsed;
}

static inline uint64_t helixSchedStepTls(HelixSchedTls *tls,
                                         HelixSchedSite site) {
    if (!HelixSched_IsEnabled()) {
        return 0ULL;
    }
    uint32_t curEpoch =
        atomic_load_explicit(&g_helixSchedEpoch, memory_order_acquire);
    if (UNLIKELY(curEpoch == 0U)) {
        return 0ULL;
    }
    if (UNLIKELY(tls->boundEpoch != curEpoch)) {
        uint32_t slot = curEpoch & HELIX_SCHED_EPOCH_MASK;
        uint32_t sEpoch1 = atomic_load_explicit(
            &g_helixSchedSlots[slot].slotEpoch, memory_order_acquire);
        if (UNLIKELY(sEpoch1 != curEpoch)) {
            return 0ULL;
        }
        uint32_t lo = atomic_load_explicit(&g_helixSchedSlots[slot].seedLo,
                                           memory_order_relaxed);
        uint32_t hi = atomic_load_explicit(&g_helixSchedSlots[slot].seedHi,
                                           memory_order_relaxed);
        uint64_t epochSeed = ((uint64_t)hi << 32U) | (uint64_t)lo;
        if (UNLIKELY(epochSeed == 0ULL)) {
            return 0ULL;
        }
        uint32_t ord =
            atomic_fetch_add_explicit(&g_helixSchedSlots[slot].nextThreadOrd,
                                      1U, memory_order_relaxed) +
            1U;
        atomic_thread_fence(memory_order_seq_cst);
        uint32_t sEpoch2 = atomic_load_explicit(
            &g_helixSchedSlots[slot].slotEpoch, memory_order_relaxed);
        if (UNLIKELY(sEpoch2 != curEpoch || !HelixSched_IsEnabled())) {
            return 0ULL;
        }
        tls->boundEpoch = curEpoch;
        tls->threadOrd = ord;
        tls->rngState = helixSchedDeriveThreadState(epochSeed, ord);
        tls->stepCount = 0ULL;
    }
    if (UNLIKELY(tls->rngState == 0ULL || !HelixSched_IsEnabled())) {
        return 0ULL;
    }
    tls->rngState += 0x9E3779B97F4A7C15ULL;
    tls->stepCount++;
    uint64_t mixed = HelixSwar_Mix64(tls->rngState ^
                                     ((uint64_t)site * 0xBF58476D1CE4E5B9ULL));
    return LIKELY(mixed != 0ULL) ? mixed : 1ULL;
}

void HELIX_CALLS_CHECKED HelixSched_InitFromEnv(void) {
    uint64_t seed = helixSchedParseEnvSeed();
    atomic_store_explicit(&g_helixSchedPerturbSteps, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedYieldCount, 0ULL, memory_order_relaxed);
    helixSchedBindCallerAndPublishEpoch(seed, "boot");
}

void HELIX_CALLS_CHECKED HelixSched_AfterForkChild(void) {
    // Async-signal-safe post-fork reset using strictly hardware lock-free
    // 8-bit/32-bit C11 atomics (zero `libatomic` locks, zero `memset`).
    atomic_store_explicit(&g_helixSchedWriteSpin, 0U, memory_order_relaxed);
    uint32_t prevSeq =
        atomic_load_explicit(&g_helixSchedBannerSeq, memory_order_relaxed);
    uint64_t baseSeed = 0ULL;
    if ((prevSeq & 1U) != 0U) {
        atomic_store_explicit(&g_helixSchedSeedLo, 0U, memory_order_relaxed);
        atomic_store_explicit(&g_helixSchedSeedHi, 0U, memory_order_relaxed);
    } else {
        uint32_t bLo =
            atomic_load_explicit(&g_helixSchedSeedLo, memory_order_relaxed);
        uint32_t bHi =
            atomic_load_explicit(&g_helixSchedSeedHi, memory_order_relaxed);
        baseSeed = ((uint64_t)bHi << 32U) | (uint64_t)bLo;
    }

    uint32_t prevEpoch =
        atomic_load_explicit(&g_helixSchedEpoch, memory_order_relaxed);
    uint32_t prevSlot = prevEpoch & HELIX_SCHED_EPOCH_MASK;
    uint32_t prevSlotEpoch = atomic_load_explicit(
        &g_helixSchedSlots[prevSlot].slotEpoch, memory_order_relaxed);
    uint64_t epochSeed = 0ULL;
    if (prevEpoch != 0U && prevSlotEpoch == prevEpoch) {
        uint32_t eLo = atomic_load_explicit(&g_helixSchedSlots[prevSlot].seedLo,
                                            memory_order_relaxed);
        uint32_t eHi = atomic_load_explicit(&g_helixSchedSlots[prevSlot].seedHi,
                                            memory_order_relaxed);
        epochSeed = ((uint64_t)eHi << 32U) | (uint64_t)eLo;
    }
    if (baseSeed == 0ULL) {
        epochSeed = 0ULL;
    } else if (epochSeed == 0ULL) {
        epochSeed = helixSchedDeriveEpochSeed(baseSeed, "fork");
    }

    uint32_t curEpoch = helixSchedNextNonZeroEpoch(prevEpoch);
    uint32_t curSlot = curEpoch & HELIX_SCHED_EPOCH_MASK;
    atomic_store_explicit(&g_helixSchedSlots[curSlot].seedLo,
                          (uint32_t)epochSeed, memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSlots[curSlot].seedHi,
                          (uint32_t)(epochSeed >> 32U), memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSlots[curSlot].nextThreadOrd, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedSlots[curSlot].slotEpoch, curEpoch,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedEpoch, curEpoch, memory_order_relaxed);

    // If a vanished parent thread was mid-`helixSchedPublishBannerStateLocked`
    // (`g_helixSchedBannerSeq` odd), scrub potentially torn
    // `g_helixSchedTestName` before resetting `g_helixSchedBannerSeq` to an
    // even sequence number.
    if ((prevSeq & 1U) != 0U) {
        for (size_t i = 0U; i < HELIX_SCHED_TEST_NAME_CAP; i++) {
            atomic_store_explicit(&g_helixSchedTestName[i], 0U,
                                  memory_order_relaxed);
        }
    }
    atomic_store_explicit(&g_helixSchedBannerSeq, 0U, memory_order_relaxed);

    g_helixSchedTls.inPerturb = false;
    g_helixSchedTls.boundEpoch = curEpoch;
    g_helixSchedTls.threadOrd = 0U;
    g_helixSchedTls.stepCount = 0ULL;
    g_helixSchedTls.rngState =
        baseSeed != 0ULL ? helixSchedDeriveThreadState(epochSeed, 0U) : 0ULL;
    atomic_store_explicit(&g_helixSchedActive, baseSeed != 0ULL ? 1U : 0U,
                          memory_order_relaxed);
}

void HELIX_CALLS_CHECKED HelixSched_SetSeed(uint64_t seed) {
    atomic_store_explicit(&g_helixSchedPerturbSteps, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixSchedYieldCount, 0ULL, memory_order_relaxed);
    helixSchedBindCallerAndPublishEpoch(seed, "manual");
}

uint64_t HELIX_CALLS_CHECKED HelixSched_GetSeed(void) {
    helixSchedSpinAcquire();
    uint64_t seed = helixSchedReadSeedUnderSpinLocked();
    helixSchedSpinRelease();
    return seed;
}

void HELIX_CALLS_CHECKED HelixSched_BeginTest(const char *testName) {
    helixSchedSpinAcquire();
    uint64_t baseSeed = helixSchedReadSeedUnderSpinLocked();
    if (baseSeed != 0ULL) {
        helixSchedBindCallerAndPublishEpochLocked(baseSeed, testName);
    }
    helixSchedSpinRelease();
}

uint64_t HELIX_CALLS_CHECKED HelixSched_GetEpochSeed(void) {
    uint32_t curEpoch =
        atomic_load_explicit(&g_helixSchedEpoch, memory_order_acquire);
    if (curEpoch == 0U) {
        return 0ULL;
    }
    uint32_t slot = curEpoch & HELIX_SCHED_EPOCH_MASK;
    uint32_t sEpoch1 = atomic_load_explicit(&g_helixSchedSlots[slot].slotEpoch,
                                            memory_order_acquire);
    uint32_t lo = atomic_load_explicit(&g_helixSchedSlots[slot].seedLo,
                                       memory_order_relaxed);
    uint32_t hi = atomic_load_explicit(&g_helixSchedSlots[slot].seedHi,
                                       memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    uint32_t sEpoch2 = atomic_load_explicit(&g_helixSchedSlots[slot].slotEpoch,
                                            memory_order_relaxed);
    if (UNLIKELY(sEpoch1 != curEpoch || sEpoch2 != curEpoch)) {
        return 0ULL;
    }
    return ((uint64_t)hi << 32U) | (uint64_t)lo;
}

uint64_t HELIX_CALLS_CHECKED HelixSched_NextDraw(HelixSchedSite site) {
    if (!HelixSched_IsEnabled()) {
        return 0ULL;
    }
    return helixSchedStepTls(&g_helixSchedTls, site);
}

NOINLINE void HELIX_CALLS_CHECKED HelixSched_PerturbSlow(HelixSchedSite site) {
    if (!HelixSched_IsEnabled()) {
        return;
    }
    HelixSchedTls *tls = &g_helixSchedTls;
    if (UNLIKELY(tls->inPerturb) || HelixLockdep_IsExpectingViolation()) {
        return;
    }
    // Never perturb during Time-To-SafePoint convergence or inside an active
    // STW world-stopped pause so sub-millisecond STW latency budgets remain
    // uninflated.
    if (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                             memory_order_relaxed) ||
        atomic_load_explicit(&HelixSynchronizer_ttspActive,
                             memory_order_relaxed)) {
        return;
    }

    tls->inPerturb = true;
    uint64_t draw = helixSchedStepTls(tls, site);
    if (UNLIKELY(draw == 0ULL)) {
        tls->inPerturb = false;
        return;
    }
    atomic_fetch_add_explicit(&g_helixSchedPerturbSteps, 1ULL,
                              memory_order_relaxed);

    if (site == HELIX_SCHED_SITE_PRE_SIGNAL ||
        site == HELIX_SCHED_SITE_POST_WAIT) {
        // Condvar signal/wait sites execute while holding the associated mutex:
        // restrict perturbation strictly to bounded CPU pause instructions
        // (never OS scheduler sleep/yield while holding a mutex).
        if ((draw & 3ULL) == 0ULL) {
            uint32_t spins = 1U + (uint32_t)((draw >> 8U) & 7U);
            for (uint32_t s = 0U; s < spins; s++) {
                Helix_CpuPause();
            }
        }
    } else if (HelixLockdep_RawHeldCount() == 0U) {
        // Zero internal locks held on calling thread: safe to inject either a
        // full OS micro-yield (1/32) or bounded architecture pause spins
        // (7/32).
        uint64_t bucket = draw & 31ULL;
        if (bucket == 0ULL) {
            atomic_fetch_add_explicit(&g_helixSchedYieldCount, 1ULL,
                                      memory_order_relaxed);
            Helix_MicroYield();
        } else if (bucket <= 7ULL) {
            uint32_t spins = 1U + (uint32_t)((draw >> 8U) & 15U);
            for (uint32_t s = 0U; s < spins; s++) {
                Helix_CpuPause();
            }
        }
    } else if ((draw & 7ULL) == 0ULL) {
        // Nested lock acquisition / inner unlock while outer lock is still
        // held: bounded nanosecond-scale pause spins only.
        uint32_t spins = 1U + (uint32_t)((draw >> 8U) & 3U);
        for (uint32_t s = 0U; s < spins; s++) {
            Helix_CpuPause();
        }
    }

    tls->inPerturb = false;
}

uint64_t HELIX_CALLS_CHECKED HelixSched_GetPerturbSteps(void) {
    return atomic_load_explicit(&g_helixSchedPerturbSteps,
                                memory_order_acquire);
}

uint64_t HELIX_CALLS_CHECKED HelixSched_GetYieldCount(void) {
    return atomic_load_explicit(&g_helixSchedYieldCount, memory_order_acquire);
}

static bool helixSchedStrEqLit(const char *s, const char *lit) {
    size_t i = 0U;
    while (s[i] != '\0' && lit[i] != '\0') {
        if (s[i] != lit[i]) {
            return false;
        }
        i++;
    }
    return s[i] == lit[i];
}

static size_t helixSchedAppendLit(char *buf, size_t cap, size_t pos,
                                  const char *lit) {
    for (size_t i = 0U; lit[i] != '\0' && pos < cap; i++) {
        buf[pos++] = lit[i];
    }
    return pos;
}

static size_t helixSchedAppendHex64(char *buf, size_t cap, size_t pos,
                                    uint64_t val) {
    static const char kHex[16] = {'0', '1', '2', '3', '4', '5', '6', '7',
                                  '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
    pos = helixSchedAppendLit(buf, cap, pos, "0x");
    for (int shift = 60; shift >= 0 && pos < cap; shift -= 4) {
        buf[pos++] = kHex[(val >> (unsigned)shift) & 0xFU];
    }
    return pos;
}

void HELIX_CALLS_CHECKED HelixSched_WriteReplayBannerFd(int fd) {
    if (fd < 0) {
        return;
    }
    uint64_t seed = 0ULL;
    char nameSnap[HELIX_SCHED_TEST_NAME_CAP];
    size_t nLen = 0U;
    bool snapshotValid = false;

    // Bounded 4-attempt C11 seqlock read using strictly hardware lock-free
    // 8-bit and 32-bit atomics (`ATOMIC_INT_LOCK_FREE == 2`). Never emit a
    // potentially torn 64-bit seed if all 4 attempts collide with a writer.
    for (uint32_t attempt = 0U; attempt < 4U; attempt++) {
        uint32_t seq1 =
            atomic_load_explicit(&g_helixSchedBannerSeq, memory_order_acquire);
        if ((seq1 & 1U) == 0U) {
            uint32_t lo =
                atomic_load_explicit(&g_helixSchedSeedLo, memory_order_relaxed);
            uint32_t hi =
                atomic_load_explicit(&g_helixSchedSeedHi, memory_order_relaxed);
            uint64_t candSeed = ((uint64_t)hi << 32U) | (uint64_t)lo;
            nLen = 0U;
            while (nLen + 1U < HELIX_SCHED_TEST_NAME_CAP) {
                uint8_t ch = atomic_load_explicit(&g_helixSchedTestName[nLen],
                                                  memory_order_relaxed);
                if (ch == 0U) {
                    break;
                }
                nameSnap[nLen++] = (char)ch;
            }
            nameSnap[nLen] = '\0';
            atomic_thread_fence(memory_order_seq_cst);
            uint32_t seq2 = atomic_load_explicit(&g_helixSchedBannerSeq,
                                                 memory_order_relaxed);
            if (seq1 == seq2) {
                seed = candSeed;
                snapshotValid = true;
                break;
            }
        }
        Helix_CpuPause();
    }
    if (!snapshotValid || seed == 0ULL) {
        return;
    }

    char line[256];
    size_t pos = 0U;
    pos = helixSchedAppendLit(
        line, sizeof(line), pos,
        "\n[HELIX_SCHED] Reproduce failure: GC_HELIX_SCHED_SEED=");
    pos = helixSchedAppendHex64(line, sizeof(line), pos, seed);
    pos = helixSchedAppendLit(line, sizeof(line), pos,
                              " ./scripts/test-helix-c.sh");

    if (nLen > 0U && !helixSchedStrEqLit(nameSnap, "boot") &&
        !helixSchedStrEqLit(nameSnap, "manual")) {
        pos = helixSchedAppendLit(line, sizeof(line), pos, " --filter ");
        pos = helixSchedAppendLit(line, sizeof(line), pos, nameSnap);
    }
    pos = helixSchedAppendLit(line, sizeof(line), pos, "\n");
#if defined(_WIN32)
    int written = _write(fd, line, (unsigned int)pos);
    (void)written;
#else
    ssize_t written = write(fd, line, pos);
    (void)written;
#endif
}

#endif // HELIX_SCHED_ACTIVE

#endif // defined(SCALANATIVE_GC_HELIX)

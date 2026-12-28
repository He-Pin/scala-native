#ifndef HELIX_SCHED_H
#define HELIX_SCHED_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Seeded concurrency schedule perturbation & deterministic per-test PRNG tape
// (`GC_HELIX_SCHED_SEED=<hex|dec|auto>`).
// Compiled in ONLY when `GC_ASSERTIONS` is enabled on multithreaded MMU builds
// (excluding GenMC/bare-metal targets). Compiles down to zero bytes, zero
// instructions, and zero symbols in release and single-threaded builds.
#if defined(SCALANATIVE_GC_HELIX) && defined(GC_ASSERTIONS) &&                 \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(__HELIX_GENMC__) &&      \
    !defined(TARGET_PLAYDATE) && !defined(__wasm__)
#define HELIX_SCHED_ACTIVE 1
#else
#define HELIX_SCHED_ACTIVE 0
#endif

#if defined(__GNUC__) || defined(__clang__)
#define HELIX_SCHED_UNLIKELY(x) __builtin_expect(!!(x), 0)
#else
#define HELIX_SCHED_UNLIKELY(x) (x)
#endif

typedef enum HelixSchedSite {
    HELIX_SCHED_SITE_PRE_LOCK = 0U,
    HELIX_SCHED_SITE_POST_UNLOCK = 1U,
    HELIX_SCHED_SITE_PRE_SIGNAL = 2U,
    HELIX_SCHED_SITE_POST_WAIT = 3U,
    HELIX_SCHED_SITE_RACE_POINT = 4U
} HelixSchedSite;

#if HELIX_SCHED_ACTIVE

extern _Atomic(uint32_t) g_helixSchedActive;

void HelixSched_InitFromEnv(void);
void HelixSched_AfterForkChild(void);
void HelixSched_SetSeed(uint64_t seed);
uint64_t HelixSched_GetSeed(void);
void HelixSched_BeginTest(const char *testName);
uint64_t HelixSched_GetEpochSeed(void);
uint64_t HelixSched_NextDraw(HelixSchedSite site);
void HelixSched_PerturbSlow(HelixSchedSite site);
uint64_t HelixSched_GetPerturbSteps(void);
uint64_t HelixSched_GetYieldCount(void);
void HelixSched_WriteReplayBannerFd(int fd);

static inline bool HelixSched_IsEnabled(void) {
    return HELIX_SCHED_UNLIKELY(
        atomic_load_explicit(&g_helixSchedActive, memory_order_relaxed) != 0U);
}

static inline void HelixSched_Point(HelixSchedSite site) {
    if (HelixSched_IsEnabled()) {
        HelixSched_PerturbSlow(site);
    }
}

#else

static inline void HelixSched_InitFromEnv(void) {}
static inline void HelixSched_AfterForkChild(void) {}
static inline void HelixSched_SetSeed(uint64_t seed) { (void)seed; }
static inline uint64_t HelixSched_GetSeed(void) { return 0ULL; }
static inline void HelixSched_BeginTest(const char *testName) {
    (void)testName;
}
static inline uint64_t HelixSched_GetEpochSeed(void) { return 0ULL; }
static inline uint64_t HelixSched_NextDraw(HelixSchedSite site) {
    (void)site;
    return 0ULL;
}
static inline void HelixSched_PerturbSlow(HelixSchedSite site) { (void)site; }
static inline uint64_t HelixSched_GetPerturbSteps(void) { return 0ULL; }
static inline uint64_t HelixSched_GetYieldCount(void) { return 0ULL; }
static inline void HelixSched_WriteReplayBannerFd(int fd) { (void)fd; }
static inline bool HelixSched_IsEnabled(void) { return false; }
static inline void HelixSched_Point(HelixSchedSite site) { (void)site; }

#endif // HELIX_SCHED_ACTIVE

#endif // HELIX_SCHED_H

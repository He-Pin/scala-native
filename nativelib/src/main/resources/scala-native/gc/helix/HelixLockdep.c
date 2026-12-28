#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#define HELIX_LOCKDEP_IMPLEMENTATION 1
#include "HelixLockdep.h"

#if HELIX_LOCKDEP_ACTIVE

#include "HelixConstants.h"
#include "HelixSwar.h"
#include "HelixSyncPrimitives.h"
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Fixed zero-malloc BSS lock-order graph:
// - Slot 0 is reserved as unassigned; slots 1..255 track up to 255 live locks.
// - `g_lockdepPtrs[slot]` holds 0 (empty), 1 (retired tombstone), or lock addr.
// - `g_lockdepReach[u]` is a 256-bit transitive reachability mask (`4 x 64b`).
#define HELIX_LOCKDEP_SLOTS 256U
#define HELIX_LOCKDEP_WORDS 4U
#define HELIX_LOCKDEP_TOMBSTONE ((uintptr_t)1U)
#define HELIX_LOCKDEP_MAX_HELD 16U

enum {
    HELIX_LD_MODE_UNINIT = 0U,
    HELIX_LD_MODE_OFF = 1U,
    HELIX_LD_MODE_ON = 2U,
    HELIX_LD_MODE_STRICT = 3U
};

typedef struct HelixLockdepTls {
    const void *heldPtrs[HELIX_LOCKDEP_MAX_HELD];
    uint8_t heldIds[HELIX_LOCKDEP_MAX_HELD];
    uint8_t heldShared[HELIX_LOCKDEP_MAX_HELD];
    uint8_t heldRecur[HELIX_LOCKDEP_MAX_HELD];
    uint32_t rawHeldCount;
    uint8_t depth;
    bool expectViolation;
    HelixLockdepError lastError;
} HelixLockdepTls;

static _Atomic(uint32_t) g_lockdepMode = HELIX_LD_MODE_UNINIT;
static _Atomic(uint32_t) g_lockdepSpin = 0U;
static _Atomic(uint32_t) g_lockdepWarnedOverflow = 0U;
static _Atomic(uintptr_t) g_lockdepPtrs[HELIX_LOCKDEP_SLOTS];
static _Atomic(uint64_t) g_lockdepReach[HELIX_LOCKDEP_SLOTS]
                                       [HELIX_LOCKDEP_WORDS];
static SN_ThreadLocal HelixLockdepTls g_lockdepTls;

static inline void helixLockdepSpinAcquire(void) {
    while (atomic_exchange_explicit(&g_lockdepSpin, 1U, memory_order_acquire) !=
           0U) {
        while (atomic_load_explicit(&g_lockdepSpin, memory_order_relaxed) !=
               0U) {
            Helix_CpuPause();
        }
    }
}

static inline void helixLockdepSpinRelease(void) {
    atomic_store_explicit(&g_lockdepSpin, 0U, memory_order_release);
}

static uint32_t HELIX_CALLS_CHECKED helixLockdepResolveModeSlow(void) {
    const char *env = getenv("GC_HELIX_LOCKDEP");
    uint32_t target = HELIX_LD_MODE_ON;
    if (env != NULL && env[0] != '\0') {
        if (strcmp(env, "0") == 0 || strcmp(env, "false") == 0 ||
            strcmp(env, "FALSE") == 0 || strcmp(env, "off") == 0) {
            target = HELIX_LD_MODE_OFF;
        } else if (strcmp(env, "strict") == 0 || strcmp(env, "STRICT") == 0) {
            target = HELIX_LD_MODE_STRICT;
        }
    }
    uint32_t expected = HELIX_LD_MODE_UNINIT;
    if (atomic_compare_exchange_strong_explicit(&g_lockdepMode, &expected,
                                                target, memory_order_acq_rel,
                                                memory_order_acquire)) {
        return target;
    }
    return expected;
}

static inline uint32_t helixLockdepGetMode(void) {
    uint32_t m = atomic_load_explicit(&g_lockdepMode, memory_order_acquire);
    if (UNLIKELY(m == HELIX_LD_MODE_UNINIT)) {
        return helixLockdepResolveModeSlow();
    }
    return m;
}

NOINLINE static void HELIX_CALLS_CHECKED
helixLockdepFailCold(HelixLockdepError err, const char *msg, const void *lockA,
                     const void *lockB, const char *site) {
    HelixLockdepTls *tls = &g_lockdepTls;
    if (tls->expectViolation) {
        if (tls->lastError == HELIX_LOCKDEP_OK) {
            tls->lastError = err;
        }
        return;
    }
    fprintf(stderr,
            "[HELIX_LOCKDEP] FATAL violation kind=%u (%s) lockA=%p lockB=%p "
            "site=%s depth=%u\n",
            (unsigned)err, msg != NULL ? msg : "unknown", lockA, lockB,
            site != NULL ? site : "-", (unsigned)tls->depth);
    fflush(stderr);
    abort();
}

static inline uint32_t helixLockdepHashKey(uintptr_t key) {
    uint64_t x = HelixSwar_MixPtr((const void *)key);
    return (uint32_t)(x % (HELIX_LOCKDEP_SLOTS - 1U)) + 1U;
}

static uint8_t HELIX_CALLS_CHECKED helixLockdepEnsureId(const void *lockPtr,
                                                        uint32_t mode) {
    uintptr_t key = (uintptr_t)lockPtr;
    if (UNLIKELY(key <= HELIX_LOCKDEP_TOMBSTONE)) {
        return 0U;
    }
    uint32_t start = helixLockdepHashKey(key);
    // Fast lock-free probe when already registered.
    for (uint32_t step = 0U; step < HELIX_LOCKDEP_SLOTS - 1U; step++) {
        uint32_t slot = ((start - 1U + step) % (HELIX_LOCKDEP_SLOTS - 1U)) + 1U;
        uintptr_t cur =
            atomic_load_explicit(&g_lockdepPtrs[slot], memory_order_acquire);
        if (cur == key) {
            return (uint8_t)slot;
        }
        if (cur == 0U) {
            break;
        }
    }

    helixLockdepSpinAcquire();
    uint32_t freeSlot = 0U;
    for (uint32_t step = 0U; step < HELIX_LOCKDEP_SLOTS - 1U; step++) {
        uint32_t slot = ((start - 1U + step) % (HELIX_LOCKDEP_SLOTS - 1U)) + 1U;
        uintptr_t cur =
            atomic_load_explicit(&g_lockdepPtrs[slot], memory_order_relaxed);
        if (cur == key) {
            helixLockdepSpinRelease();
            return (uint8_t)slot;
        }
        if (cur == HELIX_LOCKDEP_TOMBSTONE) {
            if (freeSlot == 0U) {
                freeSlot = slot;
            }
        } else if (cur == 0U) {
            if (freeSlot == 0U) {
                freeSlot = slot;
            }
            break;
        }
    }
    if (freeSlot != 0U) {
        for (uint32_t w = 0U; w < HELIX_LOCKDEP_WORDS; w++) {
            atomic_store_explicit(&g_lockdepReach[freeSlot][w], 0ULL,
                                  memory_order_relaxed);
        }
        uint32_t colWord = freeSlot >> 6U;
        uint64_t colMask = ~(1ULL << (freeSlot & 63U));
        for (uint32_t u = 1U; u < HELIX_LOCKDEP_SLOTS; u++) {
            atomic_fetch_and_explicit(&g_lockdepReach[u][colWord], colMask,
                                      memory_order_relaxed);
        }
        atomic_store_explicit(&g_lockdepPtrs[freeSlot], key,
                              memory_order_release);
        helixLockdepSpinRelease();
        return (uint8_t)freeSlot;
    }
    helixLockdepSpinRelease();

    if (mode == HELIX_LD_MODE_STRICT) {
        helixLockdepFailCold(HELIX_LOCKDEP_ERR_OVERFLOW,
                             "lockdep graph table saturated in strict mode",
                             lockPtr, NULL, "ensureId");
    } else if (atomic_exchange_explicit(&g_lockdepWarnedOverflow, 1U,
                                        memory_order_relaxed) == 0U) {
        fprintf(stderr,
                "[HELIX_LOCKDEP] WARNING: 255-slot lock table saturated; "
                "skipping new lock instances\n");
    }
    return 0U;
}

static inline bool helixLockdepCanReenterSlot(const HelixLockdepTls *tls,
                                              uint8_t idx, bool isSharedRead,
                                              bool allowRecursive) {
    if (tls->heldShared[idx] != 0U) {
        // Shared reader lock (`rwlock_lockRead`): nested shared-read re-entry
        // is legal, whereas read->write upgrade deadlocks.
        return isSharedRead;
    }
    // Exclusive lock: only `PTHREAD_MUTEX_RECURSIVE` / Win32 `CreateMutex`
    // (`allowRecursive == true`, `!isSharedRead`) permits self-reentry.
    return allowRecursive && !isSharedRead;
}

void HELIX_CALLS_CHECKED HelixLockdep_InitFromEnv(void) {
    (void)helixLockdepResolveModeSlow();
}

void HELIX_CALLS_CHECKED HelixLockdep_AfterForkChild(void) {
    // Async-signal-safe post-fork reset using C11 atomic stores (no libc
    // `memset` on `_Atomic`-qualified globals): discard any potentially torn
    // parent spinlock or graph mutation left by vanished parent threads.
    atomic_store_explicit(&g_lockdepSpin, 0U, memory_order_relaxed);
    atomic_store_explicit(&g_lockdepWarnedOverflow, 0U, memory_order_relaxed);
    for (uint32_t s = 0U; s < HELIX_LOCKDEP_SLOTS; s++) {
        atomic_store_explicit(&g_lockdepPtrs[s], 0U, memory_order_relaxed);
        for (uint32_t w = 0U; w < HELIX_LOCKDEP_WORDS; w++) {
            atomic_store_explicit(&g_lockdepReach[s][w], 0ULL,
                                  memory_order_relaxed);
        }
    }
    g_lockdepTls.rawHeldCount = 0U;
    g_lockdepTls.depth = 0U;
    g_lockdepTls.expectViolation = false;
    g_lockdepTls.lastError = HELIX_LOCKDEP_OK;
}

bool HELIX_CALLS_CHECKED HelixLockdep_IsHeld(const void *lockPtr) {
    if (lockPtr == NULL) {
        return false;
    }
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF) {
        return false;
    }
    const HelixLockdepTls *tls = &g_lockdepTls;
    for (uint8_t i = 0U; i < tls->depth; i++) {
        if (tls->heldPtrs[i] == lockPtr) {
            return true;
        }
    }
    return false;
}

bool HELIX_CALLS_CHECKED HelixLockdep_BeforeLock(const void *lockPtr,
                                                 bool isSharedRead,
                                                 bool allowRecursive) {
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF || lockPtr == NULL) {
        return true;
    }
    HelixLockdepTls *tls = &g_lockdepTls;
    for (uint8_t i = 0U; i < tls->depth; i++) {
        if (tls->heldPtrs[i] == lockPtr) {
            if (!helixLockdepCanReenterSlot(tls, i, isSharedRead,
                                            allowRecursive)) {
                helixLockdepFailCold(
                    HELIX_LOCKDEP_ERR_SELF_DEADLOCK,
                    "recursive or upgrade acquisition on non-recursive lock",
                    lockPtr, lockPtr, "BeforeLock");
                return false;
            }
            // Legal recursive mutex or shared-read re-entry by the same thread
            // introduces no new cross-lock wait-for cycle edge.
            return true;
        }
    }
    if (tls->depth == 0U) {
        return true;
    }
    uint8_t idB = helixLockdepEnsureId(lockPtr, mode);
    if (idB == 0U) {
        return true;
    }
    uint32_t bWord = (uint32_t)idB >> 6U;
    uint64_t bBit = 1ULL << ((uint32_t)idB & 63U);
    bool allKnown = true;
    for (uint8_t i = 0U; i < tls->depth; i++) {
        uint8_t idA = tls->heldIds[i];
        if (idA == 0U) {
            continue;
        }
        uint64_t mask = atomic_load_explicit(&g_lockdepReach[idA][bWord],
                                             memory_order_acquire);
        if ((mask & bBit) == 0ULL) {
            allKnown = false;
            break;
        }
    }
    if (LIKELY(allKnown)) {
        return true;
    }

    helixLockdepSpinAcquire();
    for (uint8_t i = 0U; i < tls->depth; i++) {
        uint8_t idA = tls->heldIds[i];
        if (idA == 0U) {
            continue;
        }
        uint32_t aWord = (uint32_t)idA >> 6U;
        uint64_t aBit = 1ULL << ((uint32_t)idA & 63U);
        uint64_t rev = atomic_load_explicit(&g_lockdepReach[idB][aWord],
                                            memory_order_relaxed);
        if (UNLIKELY((rev & aBit) != 0ULL || idA == idB)) {
            const void *heldPtr = tls->heldPtrs[i];
            helixLockdepSpinRelease();
            helixLockdepFailCold(HELIX_LOCKDEP_ERR_CYCLE,
                                 "AB-BA lock-order inversion cycle", heldPtr,
                                 lockPtr, "BeforeLock");
            return false;
        }
    }
    uint64_t bClosure[HELIX_LOCKDEP_WORDS];
    for (uint32_t w = 0U; w < HELIX_LOCKDEP_WORDS; w++) {
        bClosure[w] =
            atomic_load_explicit(&g_lockdepReach[idB][w], memory_order_relaxed);
    }
    bClosure[bWord] |= bBit;

    for (uint8_t i = 0U; i < tls->depth; i++) {
        uint8_t idA = tls->heldIds[i];
        if (idA == 0U) {
            continue;
        }
        uint64_t curMask = atomic_load_explicit(&g_lockdepReach[idA][bWord],
                                                memory_order_relaxed);
        if ((curMask & bBit) != 0ULL) {
            continue;
        }
        uint32_t aWord = (uint32_t)idA >> 6U;
        uint64_t aBit = 1ULL << ((uint32_t)idA & 63U);
        for (uint32_t u = 1U; u < HELIX_LOCKDEP_SLOTS; u++) {
            if (u == (uint32_t)idA ||
                (atomic_load_explicit(&g_lockdepReach[u][aWord],
                                      memory_order_relaxed) &
                 aBit) != 0ULL) {
                for (uint32_t w = 0U; w < HELIX_LOCKDEP_WORDS; w++) {
                    if (bClosure[w] != 0ULL) {
                        atomic_fetch_or_explicit(&g_lockdepReach[u][w],
                                                 bClosure[w],
                                                 memory_order_release);
                    }
                }
            }
        }
    }
    helixLockdepSpinRelease();
    return true;
}

void HELIX_CALLS_CHECKED HelixLockdep_AfterLock(const void *lockPtr,
                                                bool isTryLock,
                                                bool isSharedRead,
                                                bool allowRecursive) {
    (void)isTryLock;
    if (lockPtr == NULL) {
        return;
    }
    HelixLockdepTls *tls = &g_lockdepTls;
    // Physical OS lock acquisition already succeeded before `AfterLock` was
    // entered; count it unconditionally so `rawHeldCount` never underflows or
    // reports 0 locks held even if `WARN` or `expectViolation` returns early.
    tls->rawHeldCount++;
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF) {
        return;
    }
    for (uint8_t i = 0U; i < tls->depth; i++) {
        if (tls->heldPtrs[i] == lockPtr) {
            if (!helixLockdepCanReenterSlot(tls, i, isSharedRead,
                                            allowRecursive)) {
                helixLockdepFailCold(
                    HELIX_LOCKDEP_ERR_SELF_DEADLOCK,
                    "lock acquired recursively on non-recursive primitive",
                    lockPtr, lockPtr, "AfterLock");
                return;
            }
            if (UNLIKELY(tls->heldRecur[i] == UINT8_MAX)) {
                helixLockdepFailCold(HELIX_LOCKDEP_ERR_OVERFLOW,
                                     "recursive lock count exceeded 255",
                                     lockPtr, NULL, "AfterLock");
                return;
            }
            tls->heldRecur[i]++;
            return;
        }
    }
    if (UNLIKELY(tls->depth >= HELIX_LOCKDEP_MAX_HELD)) {
        helixLockdepFailCold(HELIX_LOCKDEP_ERR_OVERFLOW,
                             "per-thread held-lock depth exceeded 16", lockPtr,
                             NULL, "AfterLock");
        return;
    }
    uint8_t id = helixLockdepEnsureId(lockPtr, mode);
    uint8_t idx = tls->depth++;
    tls->heldPtrs[idx] = lockPtr;
    tls->heldIds[idx] = id;
    tls->heldShared[idx] = isSharedRead ? 1U : 0U;
    tls->heldRecur[idx] = 1U;
}

bool HELIX_CALLS_CHECKED HelixLockdep_BeforeUnlock(const void *lockPtr) {
    if (lockPtr == NULL) {
        return true;
    }
    HelixLockdepTls *tls = &g_lockdepTls;
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF) {
        if (tls->rawHeldCount > 0U) {
            tls->rawHeldCount--;
        }
        return true;
    }
    for (int i = (int)tls->depth - 1; i >= 0; i--) {
        if (tls->heldPtrs[i] == lockPtr) {
            if (tls->heldRecur[i] > 1U) {
                tls->heldRecur[i]--;
                if (tls->rawHeldCount > 0U) {
                    tls->rawHeldCount--;
                }
                return true;
            }
            for (uint8_t j = (uint8_t)i; j + 1U < tls->depth; j++) {
                tls->heldPtrs[j] = tls->heldPtrs[j + 1U];
                tls->heldIds[j] = tls->heldIds[j + 1U];
                tls->heldShared[j] = tls->heldShared[j + 1U];
                tls->heldRecur[j] = tls->heldRecur[j + 1U];
            }
            tls->depth--;
            if (tls->rawHeldCount > 0U) {
                tls->rawHeldCount--;
            }
            return true;
        }
    }
    helixLockdepFailCold(HELIX_LOCKDEP_ERR_UNLOCK_UNHELD,
                         "unlock of mutex not held by current thread", lockPtr,
                         NULL, "BeforeUnlock");
    return false;
}

bool HELIX_CALLS_CHECKED HelixLockdep_BeforeCondWait(const void *lockPtr) {
    if (lockPtr == NULL) {
        return true;
    }
    HelixLockdepTls *tls = &g_lockdepTls;
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF) {
        if (tls->rawHeldCount > 0U) {
            tls->rawHeldCount--;
        }
        return true;
    }
    for (int i = (int)tls->depth - 1; i >= 0; i--) {
        if (tls->heldPtrs[i] == lockPtr) {
            if (UNLIKELY(tls->heldRecur[i] > 1U || tls->heldShared[i] != 0U)) {
                helixLockdepFailCold(
                    HELIX_LOCKDEP_ERR_SELF_DEADLOCK,
                    "cond_wait on recursively or shared-read held lock",
                    lockPtr, lockPtr, "BeforeCondWait");
                return false;
            }
            uint8_t savedId = tls->heldIds[i];
            uint8_t savedShared = tls->heldShared[i];
            uint8_t savedRecur = tls->heldRecur[i];
            for (uint8_t j = (uint8_t)i; j + 1U < tls->depth; j++) {
                tls->heldPtrs[j] = tls->heldPtrs[j + 1U];
                tls->heldIds[j] = tls->heldIds[j + 1U];
                tls->heldShared[j] = tls->heldShared[j + 1U];
                tls->heldRecur[j] = tls->heldRecur[j + 1U];
            }
            tls->depth--;
            // Pre-validate wake re-acquisition against any remaining locks held
            // across `cond_wait` BEFORE sleeping so an `A -> B` +
            // `cond_wait(A)` inversion fails fast instead of hanging on wake.
            if (!HelixLockdep_BeforeLock(lockPtr, false, false)) {
                // Restore popped slot at its exact original stack index `i`
                // because caller skips `pthread_cond_wait` on `false`.
                for (uint8_t j = tls->depth; j > (uint8_t)i; j--) {
                    tls->heldPtrs[j] = tls->heldPtrs[j - 1U];
                    tls->heldIds[j] = tls->heldIds[j - 1U];
                    tls->heldShared[j] = tls->heldShared[j - 1U];
                    tls->heldRecur[j] = tls->heldRecur[j - 1U];
                }
                tls->heldPtrs[i] = lockPtr;
                tls->heldIds[i] = savedId;
                tls->heldShared[i] = savedShared;
                tls->heldRecur[i] = savedRecur;
                tls->depth++;
                return false;
            }
            if (tls->rawHeldCount > 0U) {
                tls->rawHeldCount--;
            }
            return true;
        }
    }
    helixLockdepFailCold(HELIX_LOCKDEP_ERR_COND_UNHELD,
                         "cond_wait on mutex not held by current thread",
                         lockPtr, NULL, "BeforeCondWait");
    return false;
}

void HELIX_CALLS_CHECKED HelixLockdep_AfterCondWait(const void *lockPtr) {
    if (lockPtr == NULL) {
        return;
    }
    HelixLockdep_AfterLock(lockPtr, false, false, false);
}

bool HELIX_CALLS_CHECKED HelixLockdep_RetireLock(const void *lockPtr) {
    uint32_t mode = atomic_load_explicit(&g_lockdepMode, memory_order_acquire);
    if (mode == HELIX_LD_MODE_UNINIT || mode == HELIX_LD_MODE_OFF ||
        lockPtr == NULL) {
        return true;
    }
    HelixLockdepTls *tls = &g_lockdepTls;
    for (uint8_t i = 0U; i < tls->depth; i++) {
        if (tls->heldPtrs[i] == lockPtr) {
            helixLockdepFailCold(
                HELIX_LOCKDEP_ERR_BOUNDARY_HELD,
                "destroying mutex still held by current thread", lockPtr, NULL,
                "RetireLock");
            return false;
        }
    }
    uintptr_t key = (uintptr_t)lockPtr;
    if (UNLIKELY(key <= HELIX_LOCKDEP_TOMBSTONE)) {
        return true;
    }
    uint32_t start = helixLockdepHashKey(key);
    bool maybePresent = false;
    for (uint32_t step = 0U; step < HELIX_LOCKDEP_SLOTS - 1U; step++) {
        uint32_t slot = ((start - 1U + step) % (HELIX_LOCKDEP_SLOTS - 1U)) + 1U;
        uintptr_t cur =
            atomic_load_explicit(&g_lockdepPtrs[slot], memory_order_acquire);
        if (cur == key) {
            maybePresent = true;
            break;
        }
        if (cur == 0U) {
            break;
        }
    }
    if (!maybePresent) {
        return true;
    }
    helixLockdepSpinAcquire();
    for (uint32_t step = 0U; step < HELIX_LOCKDEP_SLOTS - 1U; step++) {
        uint32_t slot = ((start - 1U + step) % (HELIX_LOCKDEP_SLOTS - 1U)) + 1U;
        uintptr_t cur =
            atomic_load_explicit(&g_lockdepPtrs[slot], memory_order_relaxed);
        if (cur == key) {
            for (uint32_t w = 0U; w < HELIX_LOCKDEP_WORDS; w++) {
                atomic_store_explicit(&g_lockdepReach[slot][w], 0ULL,
                                      memory_order_relaxed);
            }
            uint32_t colWord = slot >> 6U;
            uint64_t colMask = ~(1ULL << (slot & 63U));
            for (uint32_t u = 1U; u < HELIX_LOCKDEP_SLOTS; u++) {
                atomic_fetch_and_explicit(&g_lockdepReach[u][colWord], colMask,
                                          memory_order_relaxed);
            }
            atomic_store_explicit(&g_lockdepPtrs[slot], HELIX_LOCKDEP_TOMBSTONE,
                                  memory_order_release);
            break;
        }
        if (cur == 0U) {
            break;
        }
    }
    helixLockdepSpinRelease();
    return true;
}

void HELIX_CALLS_CHECKED HelixLockdep_AssertNoLocksHeld(const char *site) {
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF) {
        return;
    }
    HelixLockdepTls *tls = &g_lockdepTls;
    if (UNLIKELY(tls->depth != 0U)) {
        helixLockdepFailCold(HELIX_LOCKDEP_ERR_BOUNDARY_HELD,
                             "internal Helix lock held across boundary",
                             tls->heldPtrs[tls->depth - 1U], NULL, site);
    }
}

uint32_t HELIX_CALLS_CHECKED HelixLockdep_HeldDepth(void) {
    return (uint32_t)g_lockdepTls.depth;
}

uint32_t HELIX_CALLS_CHECKED HelixLockdep_RawHeldCount(void) {
    return g_lockdepTls.rawHeldCount;
}

bool HELIX_CALLS_CHECKED HelixLockdep_IsExpectingViolation(void) {
    return g_lockdepTls.expectViolation;
}

bool HELIX_CALLS_CHECKED HelixLockdep_BeginExpectViolation(void) {
    uint32_t mode = helixLockdepGetMode();
    if (mode == HELIX_LD_MODE_OFF) {
        return false;
    }
    g_lockdepTls.expectViolation = true;
    g_lockdepTls.lastError = HELIX_LOCKDEP_OK;
    return true;
}

HelixLockdepError HELIX_CALLS_CHECKED HelixLockdep_EndExpectViolation(void) {
    HelixLockdepError err = g_lockdepTls.lastError;
    g_lockdepTls.expectViolation = false;
    g_lockdepTls.lastError = HELIX_LOCKDEP_OK;
    return err;
}

#endif // HELIX_LOCKDEP_ACTIVE

#endif // defined(SCALANATIVE_GC_HELIX)

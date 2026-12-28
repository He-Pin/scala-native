#ifndef HELIX_LOCKDEP_H
#define HELIX_LOCKDEP_H

#include <stdbool.h>
#include <stdint.h>

// Online transitive lock-order cycle & boundary lock-hold verifier.
// Compiled in ONLY when `GC_ASSERTIONS` is enabled on multithreaded MMU
// builds (excluding GenMC/bare-metal targets). Compiles down to zero bytes,
// zero instructions, and zero symbols in release and single-threaded builds.
#if defined(SCALANATIVE_GC_HELIX) && defined(GC_ASSERTIONS) &&                 \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(__HELIX_GENMC__) &&      \
    !defined(TARGET_PLAYDATE) && !defined(__wasm__)
#define HELIX_LOCKDEP_ACTIVE 1
#else
#define HELIX_LOCKDEP_ACTIVE 0
#endif

typedef enum HelixLockdepError {
    HELIX_LOCKDEP_OK = 0U,
    HELIX_LOCKDEP_ERR_CYCLE = 1U,
    HELIX_LOCKDEP_ERR_SELF_DEADLOCK = 2U,
    HELIX_LOCKDEP_ERR_UNLOCK_UNHELD = 3U,
    HELIX_LOCKDEP_ERR_BOUNDARY_HELD = 4U,
    HELIX_LOCKDEP_ERR_COND_UNHELD = 5U,
    HELIX_LOCKDEP_ERR_OVERFLOW = 6U
} HelixLockdepError;

#if HELIX_LOCKDEP_ACTIVE

void HelixLockdep_InitFromEnv(void);
void HelixLockdep_AfterForkChild(void);
bool HelixLockdep_IsHeld(const void *lockPtr);
bool HelixLockdep_BeforeLock(const void *lockPtr, bool isSharedRead,
                             bool allowRecursive);
void HelixLockdep_AfterLock(const void *lockPtr, bool isTryLock,
                            bool isSharedRead, bool allowRecursive);
bool HelixLockdep_BeforeUnlock(const void *lockPtr);
bool HelixLockdep_BeforeCondWait(const void *lockPtr);
void HelixLockdep_AfterCondWait(const void *lockPtr);
bool HelixLockdep_RetireLock(const void *lockPtr);
void HelixLockdep_AssertNoLocksHeld(const char *site);
uint32_t HelixLockdep_HeldDepth(void);
uint32_t HelixLockdep_RawHeldCount(void);
bool HelixLockdep_IsExpectingViolation(void);

// In-process negative self-test hooks (intercept expected violations on the
// calling thread without aborting or deadlocking the OS mutex).
bool HelixLockdep_BeginExpectViolation(void);
HelixLockdepError HelixLockdep_EndExpectViolation(void);

#else

static inline void HelixLockdep_InitFromEnv(void) {}
static inline void HelixLockdep_AfterForkChild(void) {}
static inline bool HelixLockdep_IsHeld(const void *lockPtr) {
    (void)lockPtr;
    return false;
}
static inline bool HelixLockdep_BeforeLock(const void *lockPtr,
                                           bool isSharedRead,
                                           bool allowRecursive) {
    (void)lockPtr;
    (void)isSharedRead;
    (void)allowRecursive;
    return true;
}
static inline void HelixLockdep_AfterLock(const void *lockPtr, bool isTryLock,
                                          bool isSharedRead,
                                          bool allowRecursive) {
    (void)lockPtr;
    (void)isTryLock;
    (void)isSharedRead;
    (void)allowRecursive;
}
static inline bool HelixLockdep_BeforeUnlock(const void *lockPtr) {
    (void)lockPtr;
    return true;
}
static inline bool HelixLockdep_BeforeCondWait(const void *lockPtr) {
    (void)lockPtr;
    return true;
}
static inline void HelixLockdep_AfterCondWait(const void *lockPtr) {
    (void)lockPtr;
}
static inline bool HelixLockdep_RetireLock(const void *lockPtr) {
    (void)lockPtr;
    return true;
}
static inline void HelixLockdep_AssertNoLocksHeld(const char *site) {
    (void)site;
}
static inline uint32_t HelixLockdep_HeldDepth(void) { return 0U; }
static inline uint32_t HelixLockdep_RawHeldCount(void) { return 0U; }
static inline bool HelixLockdep_IsExpectingViolation(void) { return false; }
static inline bool HelixLockdep_BeginExpectViolation(void) { return false; }
static inline HelixLockdepError HelixLockdep_EndExpectViolation(void) {
    return HELIX_LOCKDEP_OK;
}

#endif // HELIX_LOCKDEP_ACTIVE

#endif // HELIX_LOCKDEP_H

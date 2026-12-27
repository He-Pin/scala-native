// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Separate-LockWord Evacuation
// Handoff
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixObject.h
//     - HELIX_FORWARDING_TAG     (0x3U, From-Space sealed lockWord & fwd tag)
//     - HELIX_LOCKWORD_EVAC_SYNC (0x7U, To-Space evacuation-handoff sentinel)
//     - HelixObject_TryInstallForwarding() (acq_rel CAS on header word)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixCollector.c
//     - evacuateObjectCore() under USES_SEPARATE_LOCKWORD:
//         1) pre-arm `copy->header.lockWord = HELIX_LOCKWORD_EVAC_SYNC` (0x7U)
//            strictly BEFORE `TryInstallForwarding(obj -> copy)`
//         2) `finalLw = exchange(&obj->header.lockWord, 0x3U, seq_cst)`
//         3) `store(&copy->header.lockWord, finalLw, release)`
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - scalanative_GC_helix_identity_hash_code()
//   nativelib/src/main/scala/scala/scalanative/runtime/HelixRuntime.scala
//     - casLockStatePreservingHash() / resolveSeparateLockWordRefSlow()
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 3 threads
// (GC Evacuator + From-Space Mutator B + Resolving Mutator C):
//   1. Unique Identity Hash Agreement: `hashB == hashC` (zero split-brain hash
//      installation across From-Space `obj` and To-Space `copy`).
//   2. Monitor Mutual Exclusion: `!(lockedB && lockedC)` when both mutators
//      contend on `casLockStatePreservingHash(Unlocked -> Lightweight)` across
//      concurrent evacuation.
//   3. Exact State + Hash Conservation: final To-Space `copy->header.lockWord`
//      preserves BOTH the unique 29-bit identity hash AND the acquired lock bit
//      with zero non-atomic payload race (`copyPayload == 0xCAFEULL`).
//   4. Gate A Negative Self-Tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1`: models pre-fix `copiedLw` pre-copy +
//        post-forwarding `exchange` + merge CAS -> caught by GenMC with
//        split-brain `hashB != hashC` / dual-lock mutual exclusion violation!
//      - `-DHELIX_GENMC_BROKEN_RELAXED_HANDOFF=1`: weakens To-Space `finalLw`
//        handoff / header loads to `relaxed` -> caught under ARMv8/RC11!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define HDR_RTTI 0x100U
#define HDR_FWD_COPY 0x203U // (copyAddr=0x200 | HELIX_FORWARDING_TAG=0x3)

#define LW_TAG_UNLOCKED 0x0U
#define LW_TAG_LIGHTWEIGHT 0x1U
#define LW_TAG_FORWARDING 0x3U
#define LW_EVAC_SYNC 0x7U
#define LW_STATE_MASK 0x7U

#define HASH_B 0x111U
#define HASH_C 0x222U

#ifdef HELIX_GENMC_BROKEN_RELAXED_HANDOFF
#define HANDOFF_PUBLISH_ORDER memory_order_relaxed
#define HDR_LOAD_ORDER memory_order_relaxed
#else
#define HANDOFF_PUBLISH_ORDER memory_order_release
#define HDR_LOAD_ORDER memory_order_acquire
#endif

// Separate two-word non-compact object headers: word 0 = rtti/fwd, word 1 = lw.
static _Atomic(uint32_t) fromHeader = HDR_RTTI;
static _Atomic(uint32_t) fromLockWord = 0U;

static _Atomic(uint32_t) copyHeader = 0U;
static _Atomic(uint32_t) copyLockWord = 0U;
static uint64_t copyPayload = 0ULL;

static uint32_t outHashB = 0U;
static uint32_t outHashC = 0U;
static bool outLockedB = false;
static bool outLockedC = false;

static inline bool isForwardedHeader(uint32_t h) {
    return (h & LW_TAG_FORWARDING) == LW_TAG_FORWARDING;
}

static inline void waitCopyLockWordSettled(void) {
    while (atomic_load_explicit(&copyLockWord, memory_order_acquire) ==
           LW_EVAC_SYNC) {
        // GenMC spin-assume handles pure acquire-load spin loops unboundedly.
    }
}

static uint32_t identityHashSlow(bool startFromResolved,
                                 uint32_t candidateHash) {
    bool onCopy = false;
    if (startFromResolved) {
        uint32_t h0 = atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
        if (isForwardedHeader(h0)) {
            assert(copyPayload == 0xCAFEULL);
            onCopy = true;
        }
    }

    for (;;) {
        if (!onCopy) {
            uint32_t hdr = atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
            if (isForwardedHeader(hdr)) {
                assert(copyPayload == 0xCAFEULL);
                onCopy = true;
            }
        }

        if (!onCopy) {
            uint32_t lw =
                atomic_load_explicit(&fromLockWord, memory_order_acquire);
            if ((lw & LW_TAG_FORWARDING) == LW_TAG_FORWARDING) {
                uint32_t hdr =
                    atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
                assert(isForwardedHeader(hdr));
                assert(copyPayload == 0xCAFEULL);
                onCopy = true;
            } else {
                uint32_t existing = lw >> 3;
                if (existing != 0U) {
                    return existing;
                }
                uint32_t desired = (lw & LW_STATE_MASK) | (candidateHash << 3);
                if (atomic_compare_exchange_strong_explicit(
                        &fromLockWord, &lw, desired, memory_order_acq_rel,
                        memory_order_acquire)) {
                    return candidateHash;
                }
                if ((lw & LW_TAG_FORWARDING) == LW_TAG_FORWARDING) {
                    uint32_t hdr =
                        atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
                    assert(isForwardedHeader(hdr));
                    assert(copyPayload == 0xCAFEULL);
                    onCopy = true;
                } else if ((lw >> 3) != 0U) {
                    return lw >> 3;
                }
            }
        }

        if (onCopy) {
            waitCopyLockWordSettled();
            uint32_t lw =
                atomic_load_explicit(&copyLockWord, memory_order_acquire);
            assert((lw & LW_TAG_FORWARDING) != LW_TAG_FORWARDING);
            uint32_t existing = lw >> 3;
            if (existing != 0U) {
                return existing;
            }
            uint32_t desired = (lw & LW_STATE_MASK) | (candidateHash << 3);
            if (atomic_compare_exchange_strong_explicit(
                    &copyLockWord, &lw, desired, memory_order_acq_rel,
                    memory_order_acquire)) {
                return candidateHash;
            }
            assert((lw & LW_TAG_FORWARDING) != LW_TAG_FORWARDING);
            if ((lw >> 3) != 0U) {
                return lw >> 3;
            }
        }
    }
}

static bool tryEnterLightweightPreservingHash(bool startFromResolved) {
    bool onCopy = false;
    if (startFromResolved) {
        uint32_t h0 = atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
        if (isForwardedHeader(h0)) {
            assert(copyPayload == 0xCAFEULL);
            onCopy = true;
        }
    }

    for (;;) {
        if (!onCopy) {
            uint32_t cur =
                atomic_load_explicit(&fromLockWord, memory_order_acquire);
            if ((cur & LW_TAG_FORWARDING) == LW_TAG_FORWARDING) {
                uint32_t hdr =
                    atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
                assert(isForwardedHeader(hdr));
                assert(copyPayload == 0xCAFEULL);
                onCopy = true;
            } else if ((cur & LW_STATE_MASK) != LW_TAG_UNLOCKED) {
                return false;
            } else {
                uint32_t next = (cur & ~LW_STATE_MASK) | LW_TAG_LIGHTWEIGHT;
                if (atomic_compare_exchange_strong_explicit(
                        &fromLockWord, &cur, next, memory_order_acq_rel,
                        memory_order_acquire)) {
                    return true;
                }
                if ((cur & LW_TAG_FORWARDING) == LW_TAG_FORWARDING) {
                    uint32_t hdr =
                        atomic_load_explicit(&fromHeader, HDR_LOAD_ORDER);
                    assert(isForwardedHeader(hdr));
                    assert(copyPayload == 0xCAFEULL);
                    onCopy = true;
                } else if ((cur & LW_STATE_MASK) != LW_TAG_UNLOCKED) {
                    return false;
                }
            }
        }

        if (onCopy) {
            waitCopyLockWordSettled();
            uint32_t cur =
                atomic_load_explicit(&copyLockWord, memory_order_acquire);
            assert((cur & LW_TAG_FORWARDING) != LW_TAG_FORWARDING);
            if ((cur & LW_STATE_MASK) != LW_TAG_UNLOCKED) {
                return false;
            }
            uint32_t next = (cur & ~LW_STATE_MASK) | LW_TAG_LIGHTWEIGHT;
            if (atomic_compare_exchange_strong_explicit(
                    &copyLockWord, &cur, next, memory_order_acq_rel,
                    memory_order_acquire)) {
                return true;
            }
            if ((cur & LW_STATE_MASK) != LW_TAG_UNLOCKED) {
                return false;
            }
        }
    }
}

static void *gcEvacuatorThread(void *arg) {
    (void)arg;
    uint32_t origHeader =
        atomic_load_explicit(&fromHeader, memory_order_acquire);
    assert(!isForwardedHeader(origHeader));

    atomic_store_explicit(&copyHeader, origHeader, memory_order_relaxed);
    copyPayload = 0xCAFEULL;

#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken pre-fix protocol: snapshots `copiedLw` BEFORE forwarding CAS,
    // leaving `copyLockWord` open to concurrent To-Space mutation before
    // `fromLockWord` is sealed!
    uint32_t copiedLw =
        atomic_load_explicit(&fromLockWord, memory_order_acquire);
    atomic_store_explicit(&copyLockWord, copiedLw, memory_order_relaxed);
#else
    // Sound protocol: pre-arm To-Space `copyLockWord` with `LW_EVAC_SYNC (0x7)`
    // strictly BEFORE `TryInstallForwarding`.
    atomic_store_explicit(&copyLockWord, LW_EVAC_SYNC, memory_order_relaxed);
#endif

    bool installed = atomic_compare_exchange_strong_explicit(
        &fromHeader, &origHeader, HDR_FWD_COPY, memory_order_acq_rel,
        memory_order_acquire);
    assert(installed);

#ifdef HELIX_GENMC_BROKEN_MODEL
    uint32_t latestLw = atomic_exchange_explicit(
        &fromLockWord, LW_TAG_FORWARDING, memory_order_seq_cst);
    if (latestLw != copiedLw &&
        (latestLw & LW_TAG_FORWARDING) != LW_TAG_FORWARDING) {
        uint32_t exp = copiedLw;
        if (!atomic_compare_exchange_strong_explicit(
                &copyLockWord, &exp, latestLw, memory_order_acq_rel,
                memory_order_acquire) &&
            (latestLw >> 3) != 0U && (exp >> 3) == 0U &&
            (exp & LW_TAG_FORWARDING) != LW_TAG_FORWARDING) {
            uint32_t merged =
                (exp & LW_STATE_MASK) | (latestLw & ~LW_STATE_MASK);
            (void)atomic_compare_exchange_strong_explicit(
                &copyLockWord, &exp, merged, memory_order_acq_rel,
                memory_order_acquire);
        }
    }
#else
    uint32_t finalLw = atomic_exchange_explicit(
        &fromLockWord, LW_TAG_FORWARDING, memory_order_seq_cst);
    if ((finalLw & LW_TAG_FORWARDING) == LW_TAG_FORWARDING) {
        finalLw = 0U;
    }
    atomic_store_explicit(&copyLockWord, finalLw, HANDOFF_PUBLISH_ORDER);
#endif
    return NULL;
}

static void *mutatorFromSpaceB(void *arg) {
    (void)arg;
    outHashB = identityHashSlow(false, HASH_B);
    outLockedB = tryEnterLightweightPreservingHash(false);
    return NULL;
}

static void *mutatorResolvingC(void *arg) {
    (void)arg;
    outHashC = identityHashSlow(true, HASH_C);
    outLockedC = tryEnterLightweightPreservingHash(true);
    return NULL;
}

int main(void) {
    pthread_t tGc, tB, tC;
    assert(pthread_create(&tGc, NULL, gcEvacuatorThread, NULL) == 0);
    assert(pthread_create(&tB, NULL, mutatorFromSpaceB, NULL) == 0);
    assert(pthread_create(&tC, NULL, mutatorResolvingC, NULL) == 0);

    assert(pthread_join(tGc, NULL) == 0);
    assert(pthread_join(tB, NULL) == 0);
    assert(pthread_join(tC, NULL) == 0);

    // 1. Unique identity hash agreement across From-Space and To-Space.
    assert(outHashB == HASH_B || outHashB == HASH_C);
    assert(outHashB == outHashC);

    // 2. Strict lightweight lock mutual exclusion (never dual lock acquisition,
    //    and at least one contender acquires the initially unlocked monitor).
    assert(!(outLockedB && outLockedC));
    assert(outLockedB || outLockedC);

    // 3. Canonical To-Space copy preserves BOTH the agreed 29-bit hash AND the
    //    acquired lightweight lock state, while From-Space remains sealed.
    uint32_t sealedFrom =
        atomic_load_explicit(&fromLockWord, memory_order_acquire);
    assert(sealedFrom == LW_TAG_FORWARDING);

    uint32_t settledCopy =
        atomic_load_explicit(&copyLockWord, memory_order_acquire);
    assert((settledCopy >> 3) == outHashB);
    assert((settledCopy & LW_STATE_MASK) == LW_TAG_LIGHTWEIGHT);
    return 0;
}

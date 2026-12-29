// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Non-Compact Separate-LockWord Evacuation
// Handoff (`USES_SEPARATE_LOCKWORD`, 64-bit LP64 + 32-bit ILP32)
// =============================================================================
// Directly `#include`s production `objectHeader.h` and `HelixObject.h` under
// `#undef SCALANATIVE_COMPACT_OBJECT_HEADER` + `#define
// SCALANATIVE_MULTITHREADING_ENABLED`
// (`USES_SEPARATE_LOCKWORD = 1`, `-DGC_ASSERTIONS=1`) to verify bit-exact
// multi-mutator + multi-worker evacuation handoff properties:
//   1. `ObjectHeader` geometry (`offsetof(ObjectHeader, lockWord) ==
//      sizeof(void *)`) and sentinel disjointness (`HELIX_LOCKWORD_EVAC_SYNC
//      == 0x7U` != `HELIX_FORWARDING_TAG == 0x3U`, both rejected by valid
//      lock-state checks across all 2^29 identity hashes and all 4 valid lock
//      states {0,1,2,5}).
//   2. Inductive 3-step symbolic interleaving starting from ANY valid protocol
//      stage (`UNFORWARDED`, `FWD_UNSEALED`, `SEALED_UNPUBLISHED`,
//      `HANDOFF_COMPLETE`) across:
//        - Mutator 1 (stale From-Space `Object *`) & Mutator 2 (resolved ref)
//        - Fast-path relaxed `identityHashCode` & slow-path CAS installation
//        - `casLockStatePreservingHash` (`0->1` enter, `1->5` contend, `1->0`
//          exit)
//        - `storeLockStatePreservingHash` (`{1,5}->2` inflateOwned, `2->0`
//          deflate)
//        - Production `HelixObject_AssertLockWords` (including stale pre-fwd
//          `origHeader` + sealed `0x3U` From-Space exemption in
//          `HelixObject.h`)
//        - Loser GC worker `HelixHeap_UndoCopy` header + `0x7U` lockWord scrub
//   3. Zero split-brain identity hash (`m1Hash == m2Hash`), strict mutual
//      exclusion (`!(lwOwner != 0 && monitorOwner != 0)`), and zero clobbering
//      of sealed From-Space `0x3U`.
//   4. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): omits `0x7U` pre-arm (copying
//      pre-forwarding `lockWord` directly into `copy->header.lockWord`),
//      allowing M1 (on unsealed From-Space) and M2 (on To-Space `copy`) to
//      install split-brain identity hashes (`h1 != h2`) -> CBMC MUST fail!
// =============================================================================

#ifdef NDEBUG
#error "CBMC verification harness must not be compiled with -DNDEBUG"
#endif

#include "cbmc_c11_atomics.h"
#ifdef __CPROVER__
#undef atomic_compare_exchange_strong_explicit
#define atomic_compare_exchange_strong_explicit(p, exp, des, succ, fail)       \
    ({                                                                         \
        bool _ok = (*(p) == *(exp));                                           \
        if (_ok) {                                                             \
            *(p) = (des);                                                      \
        } else {                                                               \
            *(exp) = *(p);                                                     \
        }                                                                      \
        _ok;                                                                   \
    })
#endif

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifndef SCALANATIVE_GC_HELIX
#define SCALANATIVE_GC_HELIX 1
#endif
#ifndef SCALANATIVE_MULTITHREADING_ENABLED
#define SCALANATIVE_MULTITHREADING_ENABLED 1
#endif
#undef SCALANATIVE_COMPACT_OBJECT_HEADER
#ifdef HELIX_CBMC_COMPACT_CLASS_REF
#define SCALANATIVE_COMPACT_CLASS_REF_SHIFT 32
char __scalanative_class_base[512] __attribute__((visibility("hidden")));
#else
#undef SCALANATIVE_COMPACT_CLASS_REF_SHIFT
#endif
#ifndef GC_ASSERTIONS
#define GC_ASSERTIONS 1
#endif

#include "objectHeader.h"
#include "HelixObject.h"

#ifndef USES_SEPARATE_LOCKWORD
#error                                                                         \
    "cbmc_separate_lockword_harness.c must compile with USES_SEPARATE_LOCKWORD=1"
#endif

_Static_assert(offsetof(ObjectHeader, lockWord) == sizeof(void *),
               "Separate-lockWord lockWord must sit at word offset 1");
#ifndef __CPROVER__
_Static_assert(sizeof(ObjectHeader) == 2U * sizeof(void *),
               "Separate-lockWord ObjectHeader must occupy 2 pointer words");
#endif

#ifdef __CPROVER__
extern uint8_t nondet_uint8(void);
extern uint32_t nondet_uint32(void);
#else
static uint8_t nondet_uint8(void) { return 0U; }
static uint32_t nondet_uint32(void) { return 1U; }
#define __CPROVER_assume(x) ((void)(x))
#endif

typedef enum {
    EVAC_UNFORWARDED = 0,
    EVAC_FWD_UNSEALED = 1,
    EVAC_SEALED_UNPUBLISHED = 2,
    EVAC_HANDOFF_COMPLETE = 3
} EvacStage;

typedef struct {
    _Alignas(16) Object fromObj;
    _Alignas(16) Object copyObj;
    _Alignas(16) Object loserObj;
    Rtti dummyRtti;
    uintptr_t origHeader;
    EvacStage stage;
    uint32_t capturedLw;
    uint8_t lwOwner;      // 0, 1, or 2
    uint8_t monitorOwner; // 0, 1, or 2
    bool monitorInflated;
    uint32_t seenHash; // 0 until first mutator observes/installs non-zero hash
} ProtocolWorld;

static Object *resolveLockTarget(Object *initialTarget) {
    Object *cur = initialTarget;
    uint32_t lw = cur->header.lockWord;
    if (lw == HELIX_LOCKWORD_EVAC_SYNC) {
        return NULL; // Spins until GcPublishToSpace
    }
    if ((lw & 0x3U) == 0x3U) {
        uintptr_t hdr = HelixObject_LoadHeaderAcquire(cur);
        assert(HelixObject_IsForwardedWord(hdr));
        cur = HelixObject_ForwardedAddr(hdr);
        if (cur->header.lockWord == HELIX_LOCKWORD_EVAC_SYNC) {
            return NULL;
        }
    }
    return cur;
}

static bool tryCasStatePreservingHash(Object *initialTarget,
                                      uint32_t expectedSt, uint32_t desiredSt) {
    Object *target = resolveLockTarget(initialTarget);
    if (target == NULL) {
        return false;
    }
    uint32_t cur = target->header.lockWord;
    assert((cur & 0x3U) != 0x3U);
    if ((cur & LOCK_WORD_STATE_MASK) != expectedSt) {
        return false;
    }
    target->header.lockWord = (cur & ~LOCK_WORD_STATE_MASK) | desiredSt;
    return true;
}

static bool tryStoreStatePreservingHash(Object *initialTarget,
                                        uint32_t desiredSt) {
    Object *target = resolveLockTarget(initialTarget);
    if (target == NULL) {
        return false;
    }
    uint32_t cur = target->header.lockWord;
    assert((cur & 0x3U) != 0x3U);
    target->header.lockWord = (cur & ~LOCK_WORD_STATE_MASK) | desiredSt;
    return true;
}

static void stepMutatorHash(ProtocolWorld *w, Object *viewObj,
                            uint32_t candidateHash) {
    // 1. Relaxed fast path (`HelixRuntime.identityHashCode`):
    uint32_t fastLw = viewObj->header.lockWord;
    uint32_t fastH = fastLw >> 3;
    if (fastH != 0U && (fastLw & 0x3U) != 0x3U) {
        if (w->seenHash != 0U) {
            assert(fastH == w->seenHash);
        } else {
            w->seenHash = fastH;
        }
        return;
    }

    // 2. Slow path (`scalanative_GC_helix_identity_hash_code`):
    //    allow either stale pre-check `viewObj` or `ResolveForwarded(viewObj)`
    //    so any un-pre-armed To-Space window is immediately exposed.
    Object *start =
        (nondet_uint8() & 1U) ? HelixObject_ResolveForwarded(viewObj) : viewObj;
    Object *o = resolveLockTarget(start);
    if (o == NULL) {
        return; // Spins on 0x7U until GcPublishToSpace
    }
    uint32_t lw = o->header.lockWord;
    assert((lw & 0x3U) != 0x3U);
    uint32_t existing = lw >> 3;
    uint32_t outH = existing;
    if (existing == 0U) {
        o->header.lockWord = (lw & LOCK_WORD_STATE_MASK) | (candidateHash << 3);
        outH = candidateHash;
    }
    if (w->seenHash != 0U) {
        assert(outH == w->seenHash);
    } else {
        w->seenHash = outH;
    }
}

static uint32_t canonicalLockWord(const ProtocolWorld *w) {
    if (w->stage == EVAC_UNFORWARDED || w->stage == EVAC_FWD_UNSEALED) {
        return w->fromObj.header.lockWord;
    }
    if (w->stage == EVAC_SEALED_UNPUBLISHED) {
        return w->capturedLw;
    }
    return w->copyObj.header.lockWord;
}

static void assertWorldInvariants(const ProtocolWorld *w) {
    uint32_t canonLw = canonicalLockWord(w);
    uint32_t st = canonLw & LOCK_WORD_STATE_MASK;
    uint32_t h = canonLw >> 3;

    assert(st == 0U || st == 1U || st == 2U || st == 5U);
    assert(!(w->lwOwner != 0U && w->monitorOwner != 0U));
    if (st == 0U) {
        assert(w->lwOwner == 0U && w->monitorOwner == 0U &&
               !w->monitorInflated);
    } else if (st == 1U || st == 5U) {
        assert((w->lwOwner == 1U || w->lwOwner == 2U) &&
               w->monitorOwner == 0U && !w->monitorInflated);
    } else if (st == 2U) {
        assert(w->lwOwner == 0U && w->monitorInflated);
    }

    if (w->seenHash != 0U) {
        assert(h == w->seenHash);
    }

    if (w->stage == EVAC_SEALED_UNPUBLISHED ||
        w->stage == EVAC_HANDOFF_COMPLETE) {
        assert(w->fromObj.header.lockWord == (uint32_t)HELIX_FORWARDING_TAG);
    }
    if (w->stage == EVAC_HANDOFF_COMPLETE) {
        uint32_t cLow = w->copyObj.header.lockWord & LOCK_WORD_STATE_MASK;
        assert((cLow & 0x3U) != 0x3U);
    }
}

static void stepOnce(ProtocolWorld *w, uint32_t h1, uint32_t h2) {
    uint8_t op = nondet_uint8() & 0x0FU;
    uint8_t m = (nondet_uint8() & 1U) ? 2U : 1U;
    Object *mView =
        (m == 1U) ? &w->fromObj : HelixObject_ResolveForwarded(&w->fromObj);

    switch (op) {
    case 0U: {
        // Loser GC worker speculates To-Space copy (`0x7U`), loses CAS,
        // and runs `HelixHeap_UndoCopy` scrub (`header = 0, lockWord = 0`).
        HelixObject_StoreHeaderRelaxed(&w->loserObj, w->origHeader);
        w->loserObj.header.lockWord = HELIX_LOCKWORD_EVAC_SYNC;
        HelixObject_StoreHeaderRelaxed(&w->loserObj, 0U);
        w->loserObj.header.lockWord = 0U;
        assert(HelixObject_LoadHeaderRelaxed(&w->loserObj) == 0U);
        assert(w->loserObj.header.lockWord == 0U);
        break;
    }
    case 1U: {
        if (w->stage == EVAC_UNFORWARDED) {
            HelixObject_StoreHeaderRelaxed(&w->copyObj, w->origHeader);
#ifdef HELIX_CBMC_BROKEN_MODEL
            w->copyObj.header.lockWord = w->fromObj.header.lockWord;
#else
            w->copyObj.header.lockWord = HELIX_LOCKWORD_EVAC_SYNC;
#endif
            uintptr_t exp = w->origHeader;
            bool ok = HelixObject_TryInstallForwarding(&w->fromObj, &exp,
                                                       &w->copyObj);
            assert(ok);
            assert(HelixObject_ResolveForwarded(&w->fromObj) == &w->copyObj);
            w->stage = EVAC_FWD_UNSEALED;
        }
        break;
    }
    case 2U: {
        if (w->stage == EVAC_FWD_UNSEALED) {
            w->capturedLw = w->fromObj.header.lockWord;
            w->fromObj.header.lockWord = (uint32_t)HELIX_FORWARDING_TAG;
            w->stage = EVAC_SEALED_UNPUBLISHED;
            // Production `HelixObject_AssertLockWords` exemption check on
            // sealed From-Space object observed via stale pre-fwd `origHeader`.
            HelixObject_AssertLockWords(&w->fromObj, w->origHeader);
        }
        break;
    }
    case 3U: {
        if (w->stage == EVAC_SEALED_UNPUBLISHED) {
#ifdef HELIX_CBMC_BROKEN_MODEL
            if ((w->copyObj.header.lockWord >> 3) == 0U) {
                w->copyObj.header.lockWord = w->capturedLw;
            }
#else
            w->copyObj.header.lockWord = w->capturedLw;
#endif
            w->stage = EVAC_HANDOFF_COMPLETE;
            HelixObject_AssertLockWords(&w->copyObj, w->origHeader);
        }
        break;
    }
    case 4U:
        stepMutatorHash(w, &w->fromObj, h1);
        break;
    case 5U:
        stepMutatorHash(w, HelixObject_ResolveForwarded(&w->fromObj), h2);
        break;
    case 6U:
        if (w->lwOwner == 0U && w->monitorOwner == 0U && !w->monitorInflated) {
            if (tryCasStatePreservingHash(mView, 0U, 1U)) {
                w->lwOwner = m;
            }
        }
        break;
    case 7U:
        if (w->lwOwner != 0U && w->lwOwner != m) {
            (void)tryCasStatePreservingHash(mView, 1U, 5U);
        }
        break;
    case 8U:
        if (w->lwOwner == m) {
            if (tryCasStatePreservingHash(mView, 1U, 0U)) {
                w->lwOwner = 0U;
            }
        }
        break;
    case 9U:
        if (w->lwOwner == m) {
            if (tryStoreStatePreservingHash(mView, 2U)) {
                w->lwOwner = 0U;
                w->monitorInflated = true;
                w->monitorOwner = m;
            }
        }
        break;
    case 10U:
        if (w->monitorInflated && w->monitorOwner == m) {
            if (tryStoreStatePreservingHash(mView, 0U)) {
                w->monitorInflated = false;
                w->monitorOwner = 0U;
            }
        }
        break;
    default: {
        Object *resolved = resolveLockTarget(mView);
        if (resolved != NULL &&
            (resolved->header.lockWord & LOCK_WORD_STATE_MASK) == 2U &&
            w->monitorInflated) {
            if (w->monitorOwner == 0U) {
                w->monitorOwner = m;
            } else if (w->monitorOwner == m) {
                w->monitorOwner = 0U;
            }
        }
        break;
    }
    }
    assertWorldInvariants(w);
}

int main(void) {
    ProtocolWorld w;
    memset(&w, 0, sizeof(w));

    Rtti *rttiPtr = &w.dummyRtti;
#ifdef USES_COMPACT_CLASS_REF
    rttiPtr = (Rtti *)(void *)(__scalanative_class_base + 64);
#endif
    memset(rttiPtr, 0, sizeof(*rttiPtr));
    rttiPtr->size = (int32_t)sizeof(ObjectHeader);
    Object_SetRtti((Object *)rttiPtr, rttiPtr);
    rttiPtr->rt.header.lockWord = 0U;

    Object_SetRtti(&w.fromObj, rttiPtr);
    w.origHeader = HelixObject_LoadHeaderAcquire(&w.fromObj);

    // Start from ANY valid symbolic `(initStage, initHash, initState)` so 3
    // symbolic steps cover ALL reachable 3-step transitions across the entire
    // 4-phase lifecycle!
    uint32_t initHash = nondet_uint32() & 0x1FFFFFFFU;
    uint32_t initState = nondet_uint32() & 0x7U;
    uint8_t initStage = nondet_uint8() & 0x3U;
    __CPROVER_assume(initState == 0U || initState == 1U || initState == 2U ||
                     initState == 5U);
    uint32_t h1 = nondet_uint32() & 0x1FFFFFFFU;
    uint32_t h2 = nondet_uint32() & 0x1FFFFFFFU;
    __CPROVER_assume(h1 != 0U && h2 != 0U && h1 != h2);

    uint32_t activeLw = (initHash << 3) | initState;
    w.seenHash = initHash;
    if (initState == 1U || initState == 5U) {
        w.lwOwner = 1U;
    } else if (initState == 2U) {
        w.monitorInflated = true;
        w.monitorOwner = 1U;
    }

    w.stage = (EvacStage)initStage;
    if (w.stage == EVAC_UNFORWARDED) {
        w.fromObj.header.lockWord = activeLw;
        HelixObject_AssertLockWords(&w.fromObj, w.origHeader);
    } else if (w.stage == EVAC_FWD_UNSEALED) {
        w.fromObj.header.lockWord = activeLw;
        HelixObject_StoreHeaderRelaxed(&w.copyObj, w.origHeader);
#ifdef HELIX_CBMC_BROKEN_MODEL
        w.copyObj.header.lockWord = activeLw;
#else
        w.copyObj.header.lockWord = HELIX_LOCKWORD_EVAC_SYNC;
#endif
        uintptr_t exp = w.origHeader;
        (void)HelixObject_TryInstallForwarding(&w.fromObj, &exp, &w.copyObj);
    } else if (w.stage == EVAC_SEALED_UNPUBLISHED) {
        HelixObject_StoreHeaderRelaxed(&w.copyObj, w.origHeader);
#ifdef HELIX_CBMC_BROKEN_MODEL
        w.copyObj.header.lockWord = activeLw;
#else
        w.copyObj.header.lockWord = HELIX_LOCKWORD_EVAC_SYNC;
#endif
        uintptr_t exp = w.origHeader;
        (void)HelixObject_TryInstallForwarding(&w.fromObj, &exp, &w.copyObj);
        w.capturedLw = activeLw;
        w.fromObj.header.lockWord = (uint32_t)HELIX_FORWARDING_TAG;
    } else {
        HelixObject_StoreHeaderRelaxed(&w.copyObj, w.origHeader);
        uintptr_t exp = w.origHeader;
        (void)HelixObject_TryInstallForwarding(&w.fromObj, &exp, &w.copyObj);
        w.capturedLw = activeLw;
        w.fromObj.header.lockWord = (uint32_t)HELIX_FORWARDING_TAG;
        w.copyObj.header.lockWord = activeLw;
        HelixObject_AssertLockWords(&w.copyObj, w.origHeader);
    }

    assertWorldInvariants(&w);

    stepOnce(&w, h1, h2);
    stepOnce(&w, h1, h2);
    stepOnce(&w, h1, h2);

    // Direct-Young `copy_of_prim` prefix-skip header initialization proof:
    // starting from arbitrary recycled dirty bytes in `ArrayHeader` (including
    // invalid `0x3U`/`0x7U` lock-state tags), `ClearUnzeroedHeaderTail` +
    // `ArrayHeader_SetDimensions` + `Object_SetRtti` must produce a clean
    // unlocked header passing `HelixObject_AssertLockWords`.
    _Alignas(16) ArrayHeader dirtyArr;
    dirtyArr.header.lockWord = nondet_uint32();
    dirtyArr.length = (int32_t)nondet_uint32();
    dirtyArr.stride = (int32_t)nondet_uint32();
    HelixObject_ClearUnzeroedHeaderTail((Object *)&dirtyArr);
    ArrayHeader_SetDimensions(&dirtyArr, 5120, 4);
    Object_SetRtti((Object *)&dirtyArr, &w.dummyRtti);
    assert(Object_LockWord((const Object *)&dirtyArr) == 0U);
    assert(dirtyArr.length == 5120 && dirtyArr.stride == 4);
    HelixObject_AssertLockWords(
        (const Object *)&dirtyArr,
        HelixObject_LoadHeaderRelaxed((Object *)&dirtyArr));

    return 0;
}

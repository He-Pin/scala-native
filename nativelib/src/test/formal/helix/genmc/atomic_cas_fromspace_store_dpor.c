// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Symmetric CAS vs Concurrent
// From-Space Store & Off-Heap / Stale-Expected Canonicalization
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixBarrier.c
//     - HelixBarrier_ResolveCasMismatchCold()
//     - scalanative_GC_helix_atomic_cas_intptr()
//   nativelib/src/main/resources/scala-native/gc/helix/HelixCompressedRefs.c
//     - scalanative_GC_helix_atomic_cas_ref()
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across:
//   - Mutator 1 (CAS thread): executes strong CAS on in-heap `heapSlot[0]`
//     with `origExpected = OBJ_TO_A`, `desired = OBJ_DESIRED` while evacuation
//     has forwarded `OBJ_FROM_A -> OBJ_TO_A`.
//   - Mutator 2 (concurrent stale writer): writes `OBJ_FROM_A` back into
//     `heapSlot[0]` (modeling a racing `AtomicStore` or integer pointer carrier
//     re-publishing a From-Space address after an initial self-heal).
//   - Post-join deterministic verification of:
//     (a) asymmetric stale `origExpected = OBJ_FROM_A` against an
//     already-healed
//         slot holding `OBJ_TO_A`,
//     (b) off-heap/static slot holding `OBJ_FROM_A` (LVB does not self-heal
//         off-heap slots, so CAS targets `witness = OBJ_FROM_A` on retry), and
//     (c) genuine mismatch against `OBJ_OTHER_FROM` writing canonical To-Space
//         `OBJ_OTHER_TO` (never bare From-Space) to `*expectedPtr`.
//
// Invariants proved:
//   1. Strong CAS against logical object A (`OBJ_FROM_A` / `OBJ_TO_A`) never
//      falsely fails or exposes bare `OBJ_FROM_A` in `*expectedPtr`.
//   2. Retry loop strictly advances on forward progress with bounded retries.
//   3. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): pre-heals the slot once
//      before a single CAS without failure-side LRB canonicalization/retry ->
//      Mutator 2's concurrent `OBJ_FROM_A` write causes false CAS failure and
//      leaks raw `OBJ_FROM_A` witness; GenMC MUST catch the Safety violation
//      under BOTH RC11 & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define OBJ_FROM_A 1U
#define OBJ_TO_A 2U
#define OBJ_DESIRED 3U
#define OBJ_OTHER_FROM 4U
#define OBJ_OTHER_TO 5U

// Forwarding headers indexed by object ID (0 = not in active CSet).
static _Atomic(uint32_t) fwdHeader[6] = {0U, OBJ_TO_A,     0U,
                                         0U, OBJ_OTHER_TO, 0U};

// Shared in-heap slot (1-element array for unambiguous GenMC coherence output).
static _Atomic(uint32_t) heapSlot[1] = {OBJ_FROM_A};

static _Atomic(uint8_t) evacActive = 1U;

static uint32_t resolveLvb(uint32_t ref, _Atomic(uint32_t) *slot,
                           bool inHeapSlot) {
    uint32_t fwd = atomic_load_explicit(&fwdHeader[ref], memory_order_acquire);
    if (fwd == 0U) {
        return ref;
    }
    if (slot != NULL && inHeapSlot) {
        uint32_t exp = ref;
        (void)atomic_compare_exchange_strong_explicit(
            slot, &exp, fwd, memory_order_release, memory_order_relaxed);
    }
    return fwd;
}

static bool helixAtomicCasStrong(_Atomic(uint32_t) *slot, bool inHeapSlot,
                                 uint32_t *expectedPtr, uint32_t desired) {
    uint32_t origExpected = *expectedPtr;
#ifdef HELIX_GENMC_BROKEN_MODEL
    // Broken pre-heal design without failure-side LRB canonicalization/retry.
    if (atomic_load_explicit(&evacActive, memory_order_acquire) != 0U) {
        uint32_t cur = atomic_load_explicit(slot, memory_order_acquire);
        (void)resolveLvb(cur, slot, inHeapSlot);
    }
    uint32_t curExp = origExpected;
    if (atomic_compare_exchange_strong_explicit(slot, &curExp, desired,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        return true;
    }
    *expectedPtr = curExp;
    return false;
#else
    uint32_t curTargetExpected = origExpected;
    for (;;) {
        uint32_t curExpected = curTargetExpected;
        if (atomic_compare_exchange_strong_explicit(slot, &curExpected, desired,
                                                    memory_order_acq_rel,
                                                    memory_order_acquire)) {
            return true;
        }
        uint32_t witness = curExpected;
        uint32_t canonicalWitness = witness;
        bool shouldRetry = false;
        uint32_t nextTarget = curTargetExpected;
        if (atomic_load_explicit(&evacActive, memory_order_acquire) != 0U) {
            canonicalWitness = resolveLvb(witness, slot, inHeapSlot);
            uint32_t canonicalExpected = resolveLvb(origExpected, NULL, false);
            if (canonicalWitness == canonicalExpected) {
                nextTarget = inHeapSlot ? canonicalExpected : witness;
                if (nextTarget != curTargetExpected ||
                    (inHeapSlot && canonicalWitness != witness)) {
                    shouldRetry = true;
                }
            }
        }
        if (shouldRetry) {
            curTargetExpected = nextTarget;
            continue;
        }
        *expectedPtr = canonicalWitness;
        return false;
    }
#endif
}

static bool g_casOk = false;
static uint32_t g_casExp = OBJ_TO_A;

static void *mutatorCasThread(void *arg) {
    (void)arg;
    g_casExp = OBJ_TO_A;
    g_casOk = helixAtomicCasStrong(&heapSlot[0], true, &g_casExp, OBJ_DESIRED);
    return NULL;
}

static void *mutatorStaleStoreThread(void *arg) {
    (void)arg;
    atomic_store_explicit(&heapSlot[0], OBJ_FROM_A, memory_order_release);
    return NULL;
}

int main(void) {
    pthread_t tCas, tStore;
    assert(pthread_create(&tCas, NULL, mutatorCasThread, NULL) == 0);
    assert(pthread_create(&tStore, NULL, mutatorStaleStoreThread, NULL) == 0);

    assert(pthread_join(tCas, NULL) == 0);
    assert(pthread_join(tStore, NULL) == 0);

    // Since both the initial slot value and Mutator 2's write represent logical
    // object A (`OBJ_FROM_A`), strong CAS expecting `OBJ_TO_A` MUST succeed and
    // NEVER leak raw From-Space `OBJ_FROM_A` in `*expectedPtr`.
    if (!g_casOk || g_casExp == OBJ_FROM_A) {
        assert(0 && "Strong CAS falsely failed or leaked bare From-Space "
                    "witness under concurrent From-Space store!");
        abort();
    }

    // Asymmetric stale `origExpected = OBJ_FROM_A` against healed `OBJ_TO_A`.
    _Atomic(uint32_t) healedSlot = OBJ_TO_A;
    uint32_t staleExp = OBJ_FROM_A;
    if (!helixAtomicCasStrong(&healedSlot, true, &staleExp, OBJ_DESIRED) ||
        atomic_load_explicit(&healedSlot, memory_order_acquire) !=
            OBJ_DESIRED) {
        assert(0 && "Symmetric stale origExpected CAS failed on healed slot!");
        abort();
    }

    // Off-heap/static slot holding `OBJ_FROM_A` with `origExpected = OBJ_TO_A`.
    _Atomic(uint32_t) offHeapSlot = OBJ_FROM_A;
    uint32_t toExp = OBJ_TO_A;
    if (!helixAtomicCasStrong(&offHeapSlot, false, &toExp, OBJ_DESIRED) ||
        atomic_load_explicit(&offHeapSlot, memory_order_acquire) !=
            OBJ_DESIRED) {
        assert(0 && "Off-heap From-Space slot CAS failed!");
        abort();
    }

    // Genuine mismatch on off-heap slot holding `OBJ_OTHER_FROM` must expose
    // canonical `OBJ_OTHER_TO`, never raw `OBJ_OTHER_FROM`.
    _Atomic(uint32_t) otherSlot = OBJ_OTHER_FROM;
    uint32_t failExp = OBJ_TO_A;
    bool failOk =
        helixAtomicCasStrong(&otherSlot, false, &failExp, OBJ_DESIRED);
    if (failOk || failExp != OBJ_OTHER_TO) {
        assert(0 && "Failed CAS exposed unforwarded From-Space witness!");
        abort();
    }

    return 0;
}

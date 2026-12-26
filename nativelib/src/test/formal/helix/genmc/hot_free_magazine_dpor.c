// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): Lock-Free Hot Free-Region Magazine
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeap.c
//     - helixTryAllocRegionFromHotMag()
//         activePoppers++ (seq_cst) -> check draining==0 (seq_cst) ->
//         CAS magCount (c > 0 -> c - 1, acq_rel) ->
//         CAS freeRegionCount (cur > 0 -> cur - 1, acq_rel; refund magCount on
//         failure) -> exchange occupied slot -> publish r->state=YOUNG
//         (release) -> activePoppers-- (seq_cst)
//     - HelixHeap_DrainHotFreeMagLocked()
//         draining++ (seq_cst) -> spin activePoppers==0 (seq_cst) ->
//         exchange slots back to freeHotBitmap -> count=0 (release) ->
//         draining-- (release)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 concurrent
// Lock-Free Poppers + 1 `regionLock`-holding Drainer:
//   1. Exact region conservation & zero duplicate claims: every staged region
//      ends up in EITHER exactly one Popper (`YOUNG`) OR `freeHotBitmap`
//      (`FREE`), never both and never neither.
//   2. Snapshot consistency at drain quiescence: once Drainer observes
//      `activePoppers == 0` after setting `draining = 1`, `bitmapFreeCount ==
//      freeRegionCount` and `freeRegionCount + youngRegionCount == MAG_REGIONS`
//      with zero concurrent state mutation or transient `freeRegionCount` dip.
//   3. Self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1` weakens ONLY the Dekker cross-check
//        loads (`POP_CHECK_ORDER`, `DRAIN_WAIT_ORDER`) from `seq_cst` to
//        `relaxed` (keeping `release`/`acq_rel` on the writes); GenMC MUST
//        catch the Store-Buffering conservation / race violation under BOTH
//        `--rc11` and `--arm8`.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#if defined(HELIX_GENMC_BROKEN_MODEL)
#define POP_ENTER_ORDER memory_order_acq_rel
#define POP_CHECK_ORDER memory_order_relaxed
#define POP_EXIT_ORDER memory_order_release
#define DRAIN_SET_ORDER memory_order_release
#define DRAIN_WAIT_ORDER memory_order_relaxed
#else
#define POP_ENTER_ORDER memory_order_seq_cst
#define POP_CHECK_ORDER memory_order_seq_cst
#define POP_EXIT_ORDER memory_order_seq_cst
#define DRAIN_SET_ORDER memory_order_seq_cst
#define DRAIN_WAIT_ORDER memory_order_seq_cst
#endif

#define MAG_SLOTS 2U
#define MAG_EMPTY UINT32_MAX
#define STATE_FREE 0
#define STATE_YOUNG 1

static _Atomic(uint32_t) magSlots[MAG_SLOTS] = {0U, 1U};
static _Atomic(uint32_t) magCount = MAG_SLOTS;
static _Atomic(uint32_t) draining = 0U;
static _Atomic(uint32_t) activePoppers = 0U;
static _Atomic(uint32_t) freeRegionCount = MAG_SLOTS;
static _Atomic(uint32_t) youngRegionCount = 0U;
static _Atomic(int) regionState[MAG_SLOTS] = {STATE_FREE, STATE_FREE};
static _Atomic(uint32_t) claimCount[MAG_SLOTS] = {0U, 0U};

static uint32_t bitmapFreeMask = 0U;
static _Atomic(int) violation = 0;

static void *popperThread(void *arg) {
    uint32_t start = (uint32_t)(uintptr_t)arg;

    // Publish popper presence BEFORE checking `draining` (Dekker).
    atomic_fetch_add_explicit(&activePoppers, 1U, POP_ENTER_ORDER);
    if (atomic_load_explicit(&draining, POP_CHECK_ORDER) != 0U) {
        atomic_fetch_sub_explicit(&activePoppers, 1U, POP_EXIT_ORDER);
        return NULL;
    }

    // Acquire 1 exclusive `magCount` ticket BEFORE decrementing
    // `freeRegionCount` so concurrent poppers can never cause transient
    // `freeRegionCount` underflow.
    uint32_t curMag = atomic_load_explicit(&magCount, memory_order_acquire);
    bool gotTicket = false;
    while (curMag > 0U) {
        if (atomic_compare_exchange_strong_explicit(
                &magCount, &curMag, curMag - 1U, memory_order_acq_rel,
                memory_order_acquire)) {
            gotTicket = true;
            break;
        }
    }
    if (!gotTicket) {
        atomic_fetch_sub_explicit(&activePoppers, 1U, POP_EXIT_ORDER);
        return NULL;
    }

    // Reserve 1 free region atomically before claiming our guaranteed slot.
    uint32_t curFree =
        atomic_load_explicit(&freeRegionCount, memory_order_acquire);
    bool reserved = false;
    while (curFree > 0U) {
        if (atomic_compare_exchange_strong_explicit(
                &freeRegionCount, &curFree, curFree - 1U, memory_order_acq_rel,
                memory_order_acquire)) {
            reserved = true;
            break;
        }
    }
    if (!reserved) {
        atomic_fetch_add_explicit(&magCount, 1U, memory_order_release);
        atomic_fetch_sub_explicit(&activePoppers, 1U, POP_EXIT_ORDER);
        return NULL;
    }

    uint32_t claimed = MAG_EMPTY;
    for (uint32_t pass = 0U; pass < 2U && claimed == MAG_EMPTY; pass++) {
        for (uint32_t k = 0U; k < MAG_SLOTS; k++) {
            uint32_t idx = (start + k) & (MAG_SLOTS - 1U);
            if (atomic_load_explicit(&magSlots[idx], memory_order_acquire) !=
                MAG_EMPTY) {
                uint32_t id = atomic_exchange_explicit(
                    &magSlots[idx], MAG_EMPTY, memory_order_acq_rel);
                if (id != MAG_EMPTY) {
                    claimed = id;
                    break;
                }
            }
        }
    }

    if (claimed == MAG_EMPTY) {
        atomic_store_explicit(&violation, 1, memory_order_relaxed);
        atomic_fetch_add_explicit(&freeRegionCount, 1U, memory_order_release);
        atomic_fetch_add_explicit(&magCount, 1U, memory_order_release);
        atomic_fetch_sub_explicit(&activePoppers, 1U, POP_EXIT_ORDER);
        return NULL;
    }

    if (atomic_load_explicit(&regionState[claimed], memory_order_acquire) !=
        STATE_FREE) {
        atomic_store_explicit(&violation, 2, memory_order_relaxed);
    }
    atomic_store_explicit(&regionState[claimed], STATE_YOUNG,
                          memory_order_release);
    atomic_fetch_add_explicit(&youngRegionCount, 1U, memory_order_relaxed);
    atomic_fetch_add_explicit(&claimCount[claimed], 1U, memory_order_relaxed);

    atomic_fetch_sub_explicit(&activePoppers, 1U, POP_EXIT_ORDER);
    return NULL;
}

static void *drainerThread(void *arg) {
    (void)arg;
    // Publish `draining` BEFORE polling `activePoppers` (Dekker).
    atomic_fetch_add_explicit(&draining, 1U, DRAIN_SET_ORDER);
    while (atomic_load_explicit(&activePoppers, DRAIN_WAIT_ORDER) != 0U) {
        // Spin until all in-flight lock-free pops exit.
    }

    uint32_t drained = 0U;
    for (uint32_t i = 0U; i < MAG_SLOTS; i++) {
        uint32_t id = atomic_exchange_explicit(&magSlots[i], MAG_EMPTY,
                                               memory_order_acq_rel);
        if (id != MAG_EMPTY) {
            if (atomic_load_explicit(&regionState[id], memory_order_acquire) !=
                STATE_FREE) {
                atomic_store_explicit(&violation, 3, memory_order_relaxed);
            }
            bitmapFreeMask |= (1U << id);
            drained++;
        }
    }
    atomic_store_explicit(&magCount, 0U, memory_order_release);

    // Conservation snapshot while drained under `regionLock`: zero transient
    // `freeRegionCount` dips or unactivated regions may be visible here.
    uint32_t snapFree =
        atomic_load_explicit(&freeRegionCount, memory_order_acquire);
    uint32_t snapYoung =
        atomic_load_explicit(&youngRegionCount, memory_order_acquire);
    if (drained != snapFree || (snapFree + snapYoung) != MAG_SLOTS) {
        atomic_store_explicit(&violation, 4, memory_order_relaxed);
    }

    atomic_fetch_sub_explicit(&draining, 1U, memory_order_release);
    return NULL;
}

int main(void) {
    pthread_t tPop1, tPop2, tDrain;
    assert(pthread_create(&tPop1, NULL, popperThread, (void *)(uintptr_t)0U) ==
           0);
    assert(pthread_create(&tPop2, NULL, popperThread, (void *)(uintptr_t)1U) ==
           0);
    assert(pthread_create(&tDrain, NULL, drainerThread, NULL) == 0);

    assert(pthread_join(tPop1, NULL) == 0);
    assert(pthread_join(tPop2, NULL) == 0);
    assert(pthread_join(tDrain, NULL) == 0);

    if (atomic_load_explicit(&violation, memory_order_relaxed) != 0) {
        assert(0 && "hotFreeMag Dekker conservation/state violation");
        abort();
    }
    assert(atomic_load_explicit(&activePoppers, memory_order_relaxed) == 0U);
    assert(atomic_load_explicit(&draining, memory_order_relaxed) == 0U);
    assert(atomic_load_explicit(&magCount, memory_order_relaxed) == 0U);

    uint32_t bmCount = 0U;
    uint32_t yCount = 0U;
    for (uint32_t id = 0U; id < MAG_SLOTS; id++) {
        uint32_t claims =
            atomic_load_explicit(&claimCount[id], memory_order_relaxed);
        int st = atomic_load_explicit(&regionState[id], memory_order_relaxed);
        bool inBm = (bitmapFreeMask & (1U << id)) != 0U;
        if (inBm) {
            assert(claims == 0U && st == STATE_FREE);
            bmCount++;
        } else {
            assert(claims == 1U && st == STATE_YOUNG);
            yCount++;
        }
    }
    assert(bmCount ==
           atomic_load_explicit(&freeRegionCount, memory_order_relaxed));
    assert(yCount ==
           atomic_load_explicit(&youngRegionCount, memory_order_relaxed));
    assert(bmCount + yCount == MAG_SLOTS);
    return 0;
}

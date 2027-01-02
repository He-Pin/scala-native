// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): PBUF_RING Lock-Free Supply Ring
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeap.c
//     - HelixHeap_ReleaseFreeRegionsBatchLocked() /
//     helixHotFreeMagRefillLocked()
//         r->state = FREE (release) -> freeRegionCount += batch (release) ->
//         check slots[idx] == EMPTY (acquire) -> slots[idx] = id (release) ->
//         tail += staged (release) -> SINGLE batch doorbell count += staged
//         (release)
//     - helixTryAllocRegionFromHotMag() (single-NUMA wait-free O(1) pop)
//         activePoppers++ (seq_cst) -> check draining==0 (seq_cst) ->
//         CAS magCount (c > 0 -> c - 1, acq_rel) ->
//         CAS freeRegionCount (cur > 0 -> cur - 1, acq_rel; refund magCount on
//         failure) -> pos = fetch_add(&magHead, 1, acq_rel) & MASK ->
//         exchange(slots[pos], EMPTY, acq_rel) -> publish r->state=YOUNG
//         (release) -> activePoppers-- (seq_cst)
//     - HelixHeap_DrainHotFreeMagLocked()
//         draining++ (seq_cst) -> spin activePoppers==0 (seq_cst) ->
//         assert (tail - head) == magCount -> exchange slots back to
//         freeHotBitmap -> count=0 (release), head=0, tail=0 ->
//         draining-- (release)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR across 2 concurrent
// Lock-Free Poppers + 1 `regionLock`-serialized Producer/Drainer:
//   1. Wait-free O(1) `head` Pigeonhole transitivity: even when Popper A reads
//      `magCount` before the producer's batch doorbell and Popper B reads
//      `magCount` after the batch doorbell and swaps `magHead` order with A,
//      `acq_rel` on `magHead` transfers happens-before so `slots[pos]` is
//      NEVER observed empty and `regionState[claimed]` is ALWAYS `STATE_FREE`.
//   2. Exact region conservation & zero duplicate claims: every region ends up
//      in EITHER exactly one Popper (`YOUNG`) OR `freeHotBitmap` (`FREE`),
//      never both and never neither.
//   3. Exact ring & snapshot consistency at drain quiescence:
//      `(magTail - magHead) == magCount`, `drained == freeRegionCount`, and
//      `freeRegionCount + youngRegionCount == TOTAL_REGIONS`.
//   4. Self-tests:
//      - `-DHELIX_GENMC_BROKEN_MODEL=1` weakens ONLY the Dekker cross-check
//        loads (`POP_CHECK_ORDER`, `DRAIN_WAIT_ORDER`) -> GenMC MUST catch
//        the Store-Buffering conservation/race violation under RC11 & ARMv8.
//      - `-DHELIX_GENMC_BROKEN_DOORBELL_ORDER=1` weakens batch doorbell &
//        `slots[]` publish from `release`/`acq_rel` to `relaxed` -> GenMC MUST
//        catch the uninitialized-slot / stale-state violation under RC11.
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

#if defined(HELIX_GENMC_BROKEN_DOORBELL_ORDER)
#define SLOT_STORE_ORDER memory_order_relaxed
#define DOORBELL_ORDER memory_order_relaxed
#define HEAD_ORDER memory_order_relaxed
#define SLOT_XCHG_ORDER memory_order_relaxed
#else
#define SLOT_STORE_ORDER memory_order_release
#define DOORBELL_ORDER memory_order_release
#define HEAD_ORDER memory_order_acq_rel
#define SLOT_XCHG_ORDER memory_order_acq_rel
#endif

#define MAG_CAP 2U
#define MAG_MASK (MAG_CAP - 1U)
#define TOTAL_REGIONS 2U
#define MAG_EMPTY UINT32_MAX
#define STATE_RECLAIMING 0
#define STATE_FREE 1
#define STATE_YOUNG 2

// Region 0 begins pre-staged in ring slot 0 (`head=0, tail=1, count=1`);
// Region 1 begins in `STATE_RECLAIMING` and is supplied directly via the
// `PBUF_RING` batch doorbell by the `regionLock`-serialized producer before
// draining.
static _Atomic(uint32_t) magSlots[MAG_CAP] = {0U, MAG_EMPTY};
static _Atomic(uint32_t) magHead = 0U;
static _Atomic(uint32_t) magTail = 1U;
static _Atomic(uint32_t) magCount = 1U;
static _Atomic(uint32_t) draining = 0U;
static _Atomic(uint32_t) activePoppers = 0U;
static _Atomic(uint32_t) freeRegionCount = 1U;
static _Atomic(uint32_t) youngRegionCount = 0U;
static _Atomic(int) regionState[TOTAL_REGIONS] = {STATE_FREE, STATE_RECLAIMING};
static _Atomic(uint32_t) claimCount[TOTAL_REGIONS] = {0U, 0U};

static uint32_t bitmapFreeMask = 0U;
static _Atomic(int) violation = 0;

static void *popperThread(void *arg) {
    (void)arg;

    // Publish popper presence BEFORE checking `draining` (Dekker).
    atomic_fetch_add_explicit(&activePoppers, 1U, POP_ENTER_ORDER);
    if (atomic_load_explicit(&draining, POP_CHECK_ORDER) != 0U) {
        atomic_fetch_sub_explicit(&activePoppers, 1U, POP_EXIT_ORDER);
        return NULL;
    }

    // Acquire 1 exclusive `magCount` ticket BEFORE decrementing
    // `freeRegionCount` so concurrent poppers never underflow
    // `freeRegionCount`.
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

    // Reserve 1 free region atomically before claiming our guaranteed ring
    // slot.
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

    // Wait-free O(1) single-NUMA `PBUF_RING` consumer pop.
    uint32_t pos =
        atomic_fetch_add_explicit(&magHead, 1U, HEAD_ORDER) & MAG_MASK;
    uint32_t claimed =
        atomic_exchange_explicit(&magSlots[pos], MAG_EMPTY, SLOT_XCHG_ORDER);

    if (claimed == MAG_EMPTY || claimed >= TOTAL_REGIONS) {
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

static void *producerAndDrainerThread(void *arg) {
    (void)arg;

    // Phase 1 (`HelixHeap_ReleaseFreeRegionsBatchLocked` under `regionLock`):
    // Direct reclaim-to-ring `PBUF_RING` supply of region 1 with batch
    // doorbell `magCount += 1` strictly after publishing `regionState = FREE`,
    // `freeRegionCount += 1`, `magSlots[1] = 1`, and `magTail = 2`.
    atomic_store_explicit(&regionState[1], STATE_FREE, SLOT_STORE_ORDER);
    atomic_fetch_add_explicit(&freeRegionCount, 1U, SLOT_STORE_ORDER);

    uint32_t t = atomic_load_explicit(&magTail, memory_order_relaxed);
    uint32_t idx = t & MAG_MASK;
    if (atomic_load_explicit(&magSlots[idx], memory_order_acquire) ==
        MAG_EMPTY) {
        atomic_store_explicit(&magSlots[idx], 1U, SLOT_STORE_ORDER);
        atomic_store_explicit(&magTail, t + 1U, SLOT_STORE_ORDER);
        atomic_fetch_add_explicit(&magCount, 1U, DOORBELL_ORDER);
    } else {
        bitmapFreeMask |= (1U << 1U);
    }

    // Phase 2 (`HelixHeap_DrainHotFreeMagLocked` under `regionLock`):
    // Publish `draining` BEFORE polling `activePoppers` (Dekker).
    atomic_fetch_add_explicit(&draining, 1U, DRAIN_SET_ORDER);
    while (atomic_load_explicit(&activePoppers, DRAIN_WAIT_ORDER) != 0U) {
        // Spin until all in-flight lock-free pops exit.
    }

    uint32_t snapHead = atomic_load_explicit(&magHead, memory_order_acquire);
    uint32_t snapTail = atomic_load_explicit(&magTail, memory_order_acquire);
    uint32_t snapCount = atomic_load_explicit(&magCount, memory_order_acquire);
    if ((uint32_t)(snapTail - snapHead) != snapCount) {
        atomic_store_explicit(&violation, 5, memory_order_relaxed);
    }

    uint32_t drained = 0U;
    for (uint32_t i = 0U; i < MAG_CAP; i++) {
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
    if (drained != snapCount) {
        atomic_store_explicit(&violation, 6, memory_order_relaxed);
    }
    atomic_store_explicit(&magCount, 0U, memory_order_release);
    atomic_store_explicit(&magHead, 0U, memory_order_relaxed);
    atomic_store_explicit(&magTail, 0U, memory_order_relaxed);

    // Conservation snapshot while drained under `regionLock`: zero transient
    // `freeRegionCount` dips or unactivated regions may be visible here.
    uint32_t snapFree =
        atomic_load_explicit(&freeRegionCount, memory_order_acquire);
    uint32_t snapYoung =
        atomic_load_explicit(&youngRegionCount, memory_order_acquire);
    uint32_t bmPop = (uint32_t)__builtin_popcount(bitmapFreeMask);
    if (bmPop != snapFree || (snapFree + snapYoung) != TOTAL_REGIONS) {
        atomic_store_explicit(&violation, 4, memory_order_relaxed);
    }

    atomic_fetch_sub_explicit(&draining, 1U, memory_order_release);
    return NULL;
}

int main(void) {
    pthread_t tPop1, tPop2, tProdDrain;
    assert(pthread_create(&tPop1, NULL, popperThread, NULL) == 0);
    assert(pthread_create(&tPop2, NULL, popperThread, NULL) == 0);
    assert(pthread_create(&tProdDrain, NULL, producerAndDrainerThread, NULL) ==
           0);

    assert(pthread_join(tPop1, NULL) == 0);
    assert(pthread_join(tPop2, NULL) == 0);
    assert(pthread_join(tProdDrain, NULL) == 0);

    if (atomic_load_explicit(&violation, memory_order_relaxed) != 0) {
        assert(0 && "hotFreeMag PBUF_RING conservation/ordering violation");
        abort();
    }
    assert(atomic_load_explicit(&activePoppers, memory_order_relaxed) == 0U);
    assert(atomic_load_explicit(&draining, memory_order_relaxed) == 0U);
    assert(atomic_load_explicit(&magCount, memory_order_relaxed) == 0U);
    assert(atomic_load_explicit(&magHead, memory_order_relaxed) == 0U);
    assert(atomic_load_explicit(&magTail, memory_order_relaxed) == 0U);

    uint32_t bmCount = 0U;
    uint32_t yCount = 0U;
    for (uint32_t id = 0U; id < TOTAL_REGIONS; id++) {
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
    assert(bmCount + yCount == TOTAL_REGIONS);
    return 0;
}

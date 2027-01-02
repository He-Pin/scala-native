// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Symbolic Region Conservation &
// Zero-Orphan Proof (64-bit + 32-bit i386, with `--memory-leak-check`)
// =============================================================================
// Directly includes production `HelixConstants.h` and `HelixRegion.h` to verify
// 1-step preservation + Full-STW drain from a broad symbolic valid heap state
// (spanning FREE, YOUNG, SURVIVOR, OLD, 1x/2x HUMONGOUS, RESERVED, and
// deferred/transient/wrapped-FIFO-quarantined RECLAIMING regions, including
// non-zero pin/group metadata on active regions):
//   1. Exact Region state-count conservation:
//        free + young + old + humongous + reserved + reclaiming == committed
//   2. Exact RECLAIMING accounting decomposition:
//        reclaiming == reclaimingDeferredCount + reclaimingTransientCount +
//                      quarantineCount
//   3. Zero FREE/RECLAIMING orphans or metadata residue (`top == base`,
//      `liveBytes == 0`, `permanentPinCount == 0`, `cyclePinned == 0`,
//      `groupId == -1`, zero quarantine duplicates, and post-Full-STW
//      `reclaimingDeferredCount == 0 && quarantineCount == 0`)
//   4. Zero unsigned underflow, out-of-bounds access, or heap memory leaks
//      (`--memory-leak-check`).
//   5. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): omits `reclaimingDeferredCount`
//      decrement on release -> CBMC MUST reject with VERIFICATION FAILED.
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#include "HelixConstants.h"
#include "HelixRegion.h"

#ifndef HELIX_CBMC_CONSERVATION_MODE
#define HELIX_CBMC_CONSERVATION_MODE 1
#endif

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
extern uint8_t nondet_uint8(void);
extern bool nondet_bool(void);
#else
static uint32_t nondet_uint32(void) { return 1U; }
static uint8_t nondet_uint8(void) { return 0U; }
static bool nondet_bool(void) { return false; }
#endif

enum {
    CBMC_MAX_REGIONS = 5U,
    CBMC_MIN_COMMITTED = 3U,
    CBMC_QUARANTINE_CAP = 2U,
    CBMC_HOT_MAG_CAP = 2U,
    CBMC_STEPS = 1U,
    CBMC_REGION_SHIFT = 18U,
    CBMC_REC_NONE = 0U,
    CBMC_REC_DEFERRED = 1U,
    CBMC_REC_TRANSIENT = 2U,
    CBMC_REC_QUARANTINE = 3U
};

#define CBMC_HEAP_BASE ((uintptr_t)0x10000000U)

typedef struct CbmcRegionMachine {
    HelixRegion regions[CBMC_MAX_REGIONS];
    uint8_t recOwner[CBMC_MAX_REGIONS];
    uint8_t inHotMag[CBMC_MAX_REGIONS];
    uint32_t hotMagSlots[CBMC_HOT_MAG_CAP];
    uint32_t hotMagHead;
    uint32_t hotMagTail;
    uint32_t hotMagCount;
    uint32_t *quarantineRing;
    uint32_t quarantineHead;
    uint32_t quarantineCount;
    uint32_t committed;
    uint32_t freeCount;
    uint32_t youngCount;
    uint32_t oldCount;
    uint32_t humCount;
    uint32_t reservedCount;
    uint32_t deferredCount;
    uint32_t transientCount;
} CbmcRegionMachine;

static void checkConservationAndOrphans(const CbmcRegionMachine *m) {
    assert(m->committed >= CBMC_MIN_COMMITTED &&
           m->committed <= CBMC_MAX_REGIONS);
    assert(m->quarantineCount <= CBMC_QUARANTINE_CAP);
    assert(m->quarantineHead < CBMC_QUARANTINE_CAP);
    assert(m->hotMagCount <= CBMC_HOT_MAG_CAP);

    uint32_t nFree = 0U, nFreeMag = 0U, nYoung = 0U, nOld = 0U, nHum = 0U,
             nRes = 0U, nRec = 0U;
    uint32_t nDef = 0U, nTrans = 0U, nQuar = 0U;

    for (uint32_t i = 0U; i < CBMC_MAX_REGIONS; i++) {
        int st =
            atomic_load_explicit(&m->regions[i].state, memory_order_relaxed);
        uintptr_t base = HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, i);
        if (i >= m->committed) {
            assert(st == HELIX_REGION_FREE);
            assert(m->recOwner[i] == CBMC_REC_NONE);
            assert(m->inHotMag[i] == 0U);
            continue;
        }
        switch (st) {
        case HELIX_REGION_FREE:
            nFree++;
            if (m->inHotMag[i] != 0U) {
                nFreeMag++;
            }
            assert(m->recOwner[i] == CBMC_REC_NONE);
            assert(atomic_load_explicit(&m->regions[i].top,
                                        memory_order_relaxed) == base);
            assert(atomic_load_explicit(&m->regions[i].liveBytes,
                                        memory_order_relaxed) == 0U);
            assert(atomic_load_explicit(&m->regions[i].permanentPinCount,
                                        memory_order_relaxed) == 0U);
            assert(atomic_load_explicit(&m->regions[i].transientPinCount,
                                        memory_order_relaxed) == 0U);
            assert(atomic_load_explicit(&m->regions[i].cyclePinned,
                                        memory_order_relaxed) == 0U);
            assert(atomic_load_explicit(&m->regions[i].groupId,
                                        memory_order_relaxed) == (int8_t)-1);
            break;
        case HELIX_REGION_YOUNG:
        case HELIX_REGION_YOUNG_SURVIVOR:
            nYoung++;
            assert(m->recOwner[i] == CBMC_REC_NONE);
            assert(m->inHotMag[i] == 0U);
            break;
        case HELIX_REGION_OLD:
            nOld++;
            assert(m->recOwner[i] == CBMC_REC_NONE);
            assert(m->inHotMag[i] == 0U);
            break;
        case HELIX_REGION_HUMONGOUS_START:
        case HELIX_REGION_HUMONGOUS_CONT:
            nHum++;
            assert(m->recOwner[i] == CBMC_REC_NONE);
            assert(m->inHotMag[i] == 0U);
            break;
        case HELIX_REGION_RESERVED:
            nRes++;
            assert(m->recOwner[i] == CBMC_REC_NONE);
            assert(m->inHotMag[i] == 0U);
            break;
        case HELIX_REGION_RECLAIMING:
            nRec++;
            assert(m->inHotMag[i] == 0U);
            assert(m->recOwner[i] == CBMC_REC_DEFERRED ||
                   m->recOwner[i] == CBMC_REC_TRANSIENT ||
                   m->recOwner[i] == CBMC_REC_QUARANTINE);
            if (m->recOwner[i] == CBMC_REC_DEFERRED) {
                nDef++;
            } else if (m->recOwner[i] == CBMC_REC_TRANSIENT) {
                nTrans++;
            } else {
                nQuar++;
            }
            break;
        default:
            assert(0 && "Invalid committed HelixRegionState");
            break;
        }
    }

    // Exact state-count conservation + RECLAIMING & hotFreeMag sub-accounting.
    assert(nFree == m->freeCount);
    assert(nFreeMag == m->hotMagCount);
    assert(nYoung == m->youngCount);
    assert(nOld == m->oldCount);
    assert(nHum == m->humCount);
    assert(nRes == m->reservedCount);
    assert(nFree + nYoung + nOld + nHum + nRes + nRec == m->committed);
    assert(nDef == m->deferredCount);
    assert(nTrans == m->transientCount);
    assert(nQuar == m->quarantineCount);
    assert(nRec == m->deferredCount + m->transientCount + m->quarantineCount);

    // Every occupied hotFreeMag slot must reference a distinct FREE region
    // marked `inHotMag == 1` and strictly `< committed`.
#if HELIX_CBMC_CONSERVATION_MODE == 3
    assert((uint32_t)(m->hotMagTail - m->hotMagHead) == m->hotMagCount);
    uint32_t magSlotsSeen = 0U;
    for (uint32_t s = 0U; s < CBMC_HOT_MAG_CAP; s++) {
        uint32_t rid = m->hotMagSlots[s];
        if (rid == UINT32_MAX) {
            continue;
        }
        assert(rid < m->committed);
        assert(atomic_load_explicit(&m->regions[rid].state,
                                    memory_order_relaxed) == HELIX_REGION_FREE);
        assert(m->inHotMag[rid] == 1U);
        for (uint32_t s2 = s + 1U; s2 < CBMC_HOT_MAG_CAP; s2++) {
            assert(m->hotMagSlots[s2] != rid);
        }
        magSlotsSeen++;
    }
    assert(magSlotsSeen == m->hotMagCount);
    for (uint32_t k = 0U; k < m->hotMagCount; k++) {
        uint32_t s = (m->hotMagHead + k) & (CBMC_HOT_MAG_CAP - 1U);
        assert(m->hotMagSlots[s] != UINT32_MAX);
    }
#endif

    // Every quarantine ring entry must reference a distinct RECLAIMING region
    // owned by QUARANTINE.
    for (uint32_t q = 0U; q < m->quarantineCount; q++) {
        uint32_t idx = (m->quarantineHead + q) % CBMC_QUARANTINE_CAP;
        uint32_t rid = m->quarantineRing[idx];
        assert(rid < m->committed);
        assert(atomic_load_explicit(&m->regions[rid].state,
                                    memory_order_relaxed) ==
               HELIX_REGION_RECLAIMING);
        assert(m->recOwner[rid] == CBMC_REC_QUARANTINE);
        for (uint32_t q2 = q + 1U; q2 < m->quarantineCount; q2++) {
            uint32_t idx2 = (m->quarantineHead + q2) % CBMC_QUARANTINE_CAP;
            assert(m->quarantineRing[idx2] != rid);
        }
    }
}

static void resetToFreeLocked(CbmcRegionMachine *m, uint32_t rid) {
    uintptr_t base = HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, rid);
    atomic_store_explicit(&m->regions[rid].top, base, memory_order_relaxed);
    atomic_store_explicit(&m->regions[rid].liveBytes, 0U, memory_order_relaxed);
    atomic_store_explicit(&m->regions[rid].permanentPinCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&m->regions[rid].transientPinCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&m->regions[rid].cyclePinned, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&m->regions[rid].groupId, (int8_t)-1,
                          memory_order_relaxed);
    m->regions[rid].humongousSpan = 0U;
    atomic_store_explicit(&m->regions[rid].state, HELIX_REGION_FREE,
                          memory_order_relaxed);
    m->recOwner[rid] = CBMC_REC_NONE;
    m->inHotMag[rid] = 0U;
    m->freeCount++;
}

static void drainHotMagLocked(CbmcRegionMachine *m) {
    for (uint32_t s = 0U; s < CBMC_HOT_MAG_CAP; s++) {
        uint32_t rid = m->hotMagSlots[s];
        if (rid != UINT32_MAX) {
            m->hotMagSlots[s] = UINT32_MAX;
            m->inHotMag[rid] = 0U;
        }
    }
    m->hotMagHead = 0U;
    m->hotMagTail = 0U;
    m->hotMagCount = 0U;
}

int main(void) {
    CbmcRegionMachine m;
    m.quarantineRing =
        (uint32_t *)calloc(CBMC_QUARANTINE_CAP, sizeof(uint32_t));
    if (m.quarantineRing == NULL) {
        return 0;
    }
    uint32_t initHead = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(initHead < CBMC_QUARANTINE_CAP);
#else
    initHead = 0U;
#endif
    m.quarantineHead = initHead;
    m.quarantineCount = 0U;
    for (uint32_t q = 0U; q < CBMC_QUARANTINE_CAP; q++) {
        m.quarantineRing[q] = 0U;
    }
    for (uint32_t s = 0U; s < CBMC_HOT_MAG_CAP; s++) {
        m.hotMagSlots[s] = UINT32_MAX;
    }
    m.hotMagHead = 0U;
    m.hotMagTail = 0U;
    m.hotMagCount = 0U;

    uint32_t initComm = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(initComm >= CBMC_MIN_COMMITTED &&
                     initComm <= CBMC_MAX_REGIONS);
#else
    initComm = 4U;
#endif
    m.committed = initComm;
    m.freeCount = 0U;
    m.youngCount = 0U;
    m.oldCount = 0U;
    m.humCount = 0U;
    m.reservedCount = 0U;
    m.deferredCount = 0U;
    m.transientCount = 0U;

    // Symbolic Base State: construct a valid heap configuration across ALL
    // HelixRegionState values (FREE in bitmap or hotFreeMag, YOUNG, SURVIVOR,
    // OLD, HUMONGOUS 1x/2x, RESERVED, RECLAIMING
    // deferred/transient/wrapped-FIFO-quarantine) with nondet non-zero
    // pin/group metadata on active regions.
    bool nextIsHumCont = false;
    for (uint32_t i = 0U; i < CBMC_MAX_REGIONS; i++) {
        uintptr_t base = HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, i);
        m.regions[i].id = i;
        atomic_init(&m.regions[i].groupId, (int8_t)-1);
        m.regions[i].humongousSpan = 0U;
        atomic_init(&m.regions[i].top, base);
        atomic_init(&m.regions[i].liveBytes, 0U);
        atomic_init(&m.regions[i].permanentPinCount, 0U);
        atomic_init(&m.regions[i].transientPinCount, 0U);
        atomic_init(&m.regions[i].cyclePinned, 0U);
        m.recOwner[i] = CBMC_REC_NONE;
        m.inHotMag[i] = 0U;
        if (i >= m.committed) {
            atomic_init(&m.regions[i].state, HELIX_REGION_FREE);
            continue;
        }
        if (i == 0U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_RESERVED);
            m.reservedCount++;
            continue;
        }
        if (nextIsHumCont) {
            atomic_init(&m.regions[i].state, HELIX_REGION_HUMONGOUS_CONT);
            atomic_store_explicit(&m.regions[i].top, base + 64U,
                                  memory_order_relaxed);
            m.humCount++;
            nextIsHumCont = false;
            continue;
        }
        uint8_t kind = nondet_uint8();
#ifdef __CPROVER__
        __CPROVER_assume(kind < 8U);
#else
        kind = (uint8_t)(i % 8U);
#endif
        if (kind == 0U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_FREE);
            m.freeCount++;
#if HELIX_CBMC_CONSERVATION_MODE == 3
            if (m.hotMagCount < CBMC_HOT_MAG_CAP && nondet_bool()) {
                uint32_t idx = m.hotMagTail & (CBMC_HOT_MAG_CAP - 1U);
                m.hotMagSlots[idx] = i;
                m.hotMagTail++;
                m.hotMagCount++;
                m.inHotMag[i] = 1U;
            }
#endif
        } else if (kind == 1U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_YOUNG);
            atomic_store_explicit(&m.regions[i].top, base + 64U,
                                  memory_order_relaxed);
            if (nondet_bool()) {
                atomic_store_explicit(&m.regions[i].cyclePinned, 1U,
                                      memory_order_relaxed);
            }
            m.youngCount++;
        } else if (kind == 2U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_YOUNG_SURVIVOR);
            atomic_store_explicit(&m.regions[i].top, base + 64U,
                                  memory_order_relaxed);
            if (nondet_bool()) {
                atomic_store_explicit(&m.regions[i].permanentPinCount, 1U,
                                      memory_order_relaxed);
            }
            m.youngCount++;
        } else if (kind == 3U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_OLD);
            atomic_store_explicit(&m.regions[i].top, base + 128U,
                                  memory_order_relaxed);
            atomic_store_explicit(&m.regions[i].liveBytes, 128U,
                                  memory_order_relaxed);
            if (nondet_bool()) {
                atomic_store_explicit(&m.regions[i].groupId, (int8_t)0,
                                      memory_order_relaxed);
            }
            m.oldCount++;
        } else if (kind == 4U) {
            bool span2 = (i + 1U < m.committed) && nondet_bool();
            atomic_init(&m.regions[i].state, HELIX_REGION_HUMONGOUS_START);
            atomic_store_explicit(&m.regions[i].top, base + 128U,
                                  memory_order_relaxed);
            atomic_store_explicit(&m.regions[i].liveBytes, 128U,
                                  memory_order_relaxed);
            m.regions[i].humongousSpan = span2 ? 2U : 1U;
            m.humCount++;
            nextIsHumCont = span2;
        } else if (kind == 5U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_RECLAIMING);
            m.recOwner[i] = CBMC_REC_DEFERRED;
            m.deferredCount++;
        } else if (kind == 6U) {
            atomic_init(&m.regions[i].state, HELIX_REGION_RECLAIMING);
            m.recOwner[i] = CBMC_REC_TRANSIENT;
            m.transientCount++;
        } else if (m.quarantineCount < CBMC_QUARANTINE_CAP) {
            atomic_init(&m.regions[i].state, HELIX_REGION_RECLAIMING);
            m.recOwner[i] = CBMC_REC_QUARANTINE;
            uint32_t slot =
                (m.quarantineHead + m.quarantineCount) % CBMC_QUARANTINE_CAP;
            m.quarantineRing[slot] = i;
            m.quarantineCount++;
        } else {
            atomic_init(&m.regions[i].state, HELIX_REGION_FREE);
            m.freeCount++;
        }
    }
    if (m.quarantineCount == 2U && nondet_bool()) {
        uint32_t s0 = m.quarantineHead % CBMC_QUARANTINE_CAP;
        uint32_t s1 = (m.quarantineHead + 1U) % CBMC_QUARANTINE_CAP;
        uint32_t tmp = m.quarantineRing[s0];
        m.quarantineRing[s0] = m.quarantineRing[s1];
        m.quarantineRing[s1] = tmp;
    }

    checkConservationAndOrphans(&m);

    for (uint32_t step = 0U; step < CBMC_STEPS; step++) {
        uint8_t op = nondet_uint8();
        uint32_t r = nondet_uint32();
#if HELIX_CBMC_CONSERVATION_MODE == 1
        // Mode 1: Core allocation & lifecycle transitions (AllocYoung,
        // AllocOld, MoveSurvivor/Promote, DeferFreeSTW, TransientDecay).
#ifdef __CPROVER__
        __CPROVER_assume(op < 5U);
        __CPROVER_assume(r < CBMC_MAX_REGIONS);
#else
        op = (uint8_t)(step % 5U);
        r = 1U;
#endif
        if (op == 0U && r < m.committed) {
            // ALLOC_YOUNG from freeHotBitmap/freeColdBitmap
            if (atomic_load_explicit(&m.regions[r].state,
                                     memory_order_relaxed) ==
                HELIX_REGION_FREE) {
                uintptr_t base =
                    HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, r);
                atomic_store_explicit(&m.regions[r].state, HELIX_REGION_YOUNG,
                                      memory_order_relaxed);
                atomic_store_explicit(&m.regions[r].top, base + 64U,
                                      memory_order_relaxed);
                m.freeCount--;
                m.youngCount++;
            }
        } else if (op == 1U && r < m.committed) {
            // ALLOC_OLD
            if (atomic_load_explicit(&m.regions[r].state,
                                     memory_order_relaxed) ==
                HELIX_REGION_FREE) {
                uintptr_t base =
                    HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, r);
                atomic_store_explicit(&m.regions[r].state, HELIX_REGION_OLD,
                                      memory_order_relaxed);
                atomic_store_explicit(&m.regions[r].top, base + 128U,
                                      memory_order_relaxed);
                atomic_store_explicit(&m.regions[r].liveBytes, 128U,
                                      memory_order_relaxed);
                m.freeCount--;
                m.oldCount++;
            }
        } else if (op == 2U && r < m.committed) {
            // MOVE_SURVIVOR / PROMOTE_TO_OLD
            int st =
                atomic_load_explicit(&m.regions[r].state, memory_order_relaxed);
            if (st == HELIX_REGION_YOUNG) {
                atomic_store_explicit(&m.regions[r].state,
                                      HELIX_REGION_YOUNG_SURVIVOR,
                                      memory_order_relaxed);
            } else if (st == HELIX_REGION_YOUNG_SURVIVOR) {
                atomic_store_explicit(&m.regions[r].state, HELIX_REGION_OLD,
                                      memory_order_relaxed);
                m.youngCount--;
                m.oldCount++;
            }
        } else if (op == 3U && r < m.committed) {
            // DEFER_FREE_STW: YOUNG/SURV/OLD/HUM_START(+CONT) ->
            // RECLAIMING(deferred)
            int st =
                atomic_load_explicit(&m.regions[r].state, memory_order_relaxed);
            if (st == HELIX_REGION_YOUNG || st == HELIX_REGION_YOUNG_SURVIVOR ||
                st == HELIX_REGION_OLD || st == HELIX_REGION_HUMONGOUS_START) {
                uint32_t span = 1U;
                if (st == HELIX_REGION_HUMONGOUS_START &&
                    m.regions[r].humongousSpan == 2U && r + 1U < m.committed) {
                    span = 2U;
                }
                for (uint32_t k = 0U; k < span; k++) {
                    uint32_t rid = r + k;
                    if (st == HELIX_REGION_YOUNG ||
                        st == HELIX_REGION_YOUNG_SURVIVOR) {
                        m.youngCount--;
                    } else if (st == HELIX_REGION_OLD) {
                        m.oldCount--;
                    } else {
                        m.humCount--;
                    }
                    uintptr_t base = HelixRegion_Base(CBMC_HEAP_BASE,
                                                      CBMC_REGION_SHIFT, rid);
                    atomic_store_explicit(&m.regions[rid].top, base,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].liveBytes, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].permanentPinCount, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].transientPinCount, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].cyclePinned, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].groupId, (int8_t)-1,
                                          memory_order_relaxed);
                    m.regions[rid].humongousSpan = 0U;
                    atomic_store_explicit(&m.regions[rid].state,
                                          HELIX_REGION_RECLAIMING,
                                          memory_order_relaxed);
                    m.recOwner[rid] = CBMC_REC_DEFERRED;
#ifndef HELIX_CBMC_BROKEN_MODEL
                    m.deferredCount++;
#endif
                }
            }
        } else if (op == 4U && r < m.committed) {
            // TRANSIENT decay/zeroing window: FREE(bitmap) <->
            // RECLAIMING(transient)
            int st =
                atomic_load_explicit(&m.regions[r].state, memory_order_relaxed);
            if (st == HELIX_REGION_FREE) {
                atomic_store_explicit(&m.regions[r].state,
                                      HELIX_REGION_RECLAIMING,
                                      memory_order_relaxed);
                m.recOwner[r] = CBMC_REC_TRANSIENT;
                m.freeCount--;
                m.transientCount++;
            } else if (st == HELIX_REGION_RECLAIMING &&
                       m.recOwner[r] == CBMC_REC_TRANSIENT) {
                m.transientCount--;
                resetToFreeLocked(&m, r);
            }
        }
#elif HELIX_CBMC_CONSERVATION_MODE == 2
        // Mode 2: Deferred release/FIFO quarantine + flush + grow + on-demand
        // steal + Full STW flush.
#ifdef __CPROVER__
        __CPROVER_assume(op < 4U);
        __CPROVER_assume(r < CBMC_MAX_REGIONS);
#else
        op = (uint8_t)(step % 4U);
        r = 1U;
#endif
        if (op == 0U && r < m.committed) {
            // RELEASE_OR_QUARANTINE(deferred -> FREE or FIFO QUARANTINE)
            if (atomic_load_explicit(&m.regions[r].state,
                                     memory_order_relaxed) ==
                    HELIX_REGION_RECLAIMING &&
                m.recOwner[r] == CBMC_REC_DEFERRED) {
#ifndef HELIX_CBMC_BROKEN_MODEL
                m.deferredCount--;
#endif
                bool useQuarantine = nondet_bool();
                if (!useQuarantine) {
                    resetToFreeLocked(&m, r);
                } else {
                    if (m.quarantineCount == CBMC_QUARANTINE_CAP) {
                        uint32_t evictId = m.quarantineRing[m.quarantineHead];
                        m.quarantineHead =
                            (m.quarantineHead + 1U) % CBMC_QUARANTINE_CAP;
                        m.quarantineCount--;
                        resetToFreeLocked(&m, evictId);
                    }
                    uint32_t tail = (m.quarantineHead + m.quarantineCount) %
                                    CBMC_QUARANTINE_CAP;
                    m.quarantineRing[tail] = r;
                    m.quarantineCount++;
                    m.recOwner[r] = CBMC_REC_QUARANTINE;
                }
            }
        } else if (op == 1U) {
            // TRY_GROW (+1 region)
            if (m.committed < CBMC_MAX_REGIONS) {
                uint32_t nid = m.committed++;
                resetToFreeLocked(&m, nid);
            }
        } else if (op == 2U) {
            // FLUSH_QUARANTINE
            while (m.quarantineCount > 0U) {
                uint32_t evictId = m.quarantineRing[m.quarantineHead];
                m.quarantineHead =
                    (m.quarantineHead + 1U) % CBMC_QUARANTINE_CAP;
                m.quarantineCount--;
                resetToFreeLocked(&m, evictId);
            }
        } else if (op == 3U && r < m.committed) {
            // ON_DEMAND_RECLAIM_STEAL:
            // RECLAIMING(DEFERRED) -> RECLAIMING(TRANSIENT) -> YOUNG (or FREE
            // on anti-orphan peer-filled pool stripe), preserving conservation.
            if (atomic_load_explicit(&m.regions[r].state,
                                     memory_order_relaxed) ==
                    HELIX_REGION_RECLAIMING &&
                m.recOwner[r] == CBMC_REC_DEFERRED) {
                m.deferredCount--;
                m.recOwner[r] = CBMC_REC_TRANSIENT;
                m.transientCount++;
                checkConservationAndOrphans(&m);

                m.transientCount--;
                if (nondet_bool()) {
                    // Anti-orphan peer-filled stripe: publish to FREE.
                    resetToFreeLocked(&m, r);
                } else {
                    // Direct activation RECLAIMING -> YOUNG.
                    uintptr_t base =
                        HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, r);
                    m.recOwner[r] = CBMC_REC_NONE;
                    atomic_store_explicit(&m.regions[r].state,
                                          HELIX_REGION_YOUNG,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[r].top, base + 64U,
                                          memory_order_relaxed);
                    m.youngCount++;
                }
            }
        }
#elif HELIX_CBMC_CONSERVATION_MODE == 3
        // Mode 3: Lock-free `hotFreeMag` stage/pop/drain + Humongous drain +
        // `TryShrinkTail` drain + 2-slot batched Old defer-free + Full STW.
#ifdef __CPROVER__
        __CPROVER_assume(op < 6U);
        __CPROVER_assume(r < CBMC_MAX_REGIONS);
#else
        op = (uint8_t)(step % 6U);
        r = 1U;
#endif
        if (op == 0U && r < m.committed) {
            // ALLOC_HUMONGOUS (drains hotFreeMag before contiguous search).
            drainHotMagLocked(&m);
            if (atomic_load_explicit(&m.regions[r].state,
                                     memory_order_relaxed) ==
                    HELIX_REGION_FREE &&
                m.inHotMag[r] == 0U) {
                uintptr_t base =
                    HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, r);
                bool span2 = (r + 1U < m.committed) &&
                             (atomic_load_explicit(&m.regions[r + 1U].state,
                                                   memory_order_relaxed) ==
                              HELIX_REGION_FREE) &&
                             m.inHotMag[r + 1U] == 0U && nondet_bool();
                atomic_store_explicit(&m.regions[r].state,
                                      HELIX_REGION_HUMONGOUS_START,
                                      memory_order_relaxed);
                atomic_store_explicit(&m.regions[r].top, base + 128U,
                                      memory_order_relaxed);
                atomic_store_explicit(&m.regions[r].liveBytes, 128U,
                                      memory_order_relaxed);
                m.regions[r].humongousSpan = span2 ? 2U : 1U;
                m.freeCount--;
                m.humCount++;
                if (span2) {
                    uintptr_t base2 = HelixRegion_Base(
                        CBMC_HEAP_BASE, CBMC_REGION_SHIFT, r + 1U);
                    atomic_store_explicit(&m.regions[r + 1U].state,
                                          HELIX_REGION_HUMONGOUS_CONT,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[r + 1U].top, base2 + 64U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[r + 1U].liveBytes, 0U,
                                          memory_order_relaxed);
                    m.regions[r + 1U].humongousSpan = 0U;
                    m.freeCount--;
                    m.humCount++;
                }
            }
        } else if (op == 1U) {
            // TRY_SHRINK_TAIL: drains hotFreeMag under regionLock before
            // unlinking tail FREE regions. Gate A omits the drain to prove
            // CBMC catches a stranded hotFreeMag slot on tail shrink.
            if (m.committed > CBMC_MIN_COMMITTED) {
#ifndef HELIX_CBMC_BROKEN_MODEL
                drainHotMagLocked(&m);
#endif
                uint32_t tid = m.committed - 1U;
                if (atomic_load_explicit(&m.regions[tid].state,
                                         memory_order_relaxed) ==
                    HELIX_REGION_FREE) {
                    assert(m.inHotMag[tid] == 0U);
                    m.recOwner[tid] = CBMC_REC_NONE;
                    m.freeCount--;
                    m.committed--;
                }
            }
        } else if (op == 2U && r < m.committed) {
            // HOT_MAG_STAGE / DIRECT_RECLAIM_SUPPLY: move FREE region from
            // freeHotBitmap -> hotFreeMag ring OR directly supply a deferred
            // RECLAIMING region into the `PBUF_RING` ring on release.
            int st =
                atomic_load_explicit(&m.regions[r].state, memory_order_relaxed);
            uint32_t idx = m.hotMagTail & (CBMC_HOT_MAG_CAP - 1U);
            if (st == HELIX_REGION_FREE && m.inHotMag[r] == 0U &&
                m.hotMagCount < CBMC_HOT_MAG_CAP &&
                m.hotMagSlots[idx] == UINT32_MAX) {
                m.hotMagSlots[idx] = r;
                m.inHotMag[r] = 1U;
                m.hotMagTail++;
                m.hotMagCount++;
            } else if (st == HELIX_REGION_RECLAIMING &&
                       m.recOwner[r] == CBMC_REC_DEFERRED &&
                       m.hotMagCount < CBMC_HOT_MAG_CAP &&
                       m.hotMagSlots[idx] == UINT32_MAX) {
                m.deferredCount--;
                resetToFreeLocked(&m, r);
                m.hotMagSlots[idx] = r;
                m.inHotMag[r] = 1U;
                m.hotMagTail++;
                m.hotMagCount++;
            }
        } else if (op == 3U) {
            // HOT_MAG_LOCKFREE_POP: wait-free O(1) ring head pop -> YOUNG/OLD
            if (m.hotMagCount > 0U) {
                uint32_t slot = m.hotMagHead & (CBMC_HOT_MAG_CAP - 1U);
                uint32_t id = m.hotMagSlots[slot];
                assert(id != UINT32_MAX);
                m.hotMagSlots[slot] = UINT32_MAX;
                m.hotMagHead++;
                m.inHotMag[id] = 0U;
                m.hotMagCount--;
                m.freeCount--;
                uintptr_t base =
                    HelixRegion_Base(CBMC_HEAP_BASE, CBMC_REGION_SHIFT, id);
                if (nondet_bool()) {
                    atomic_store_explicit(&m.regions[id].state,
                                          HELIX_REGION_YOUNG,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[id].top, base + 64U,
                                          memory_order_relaxed);
                    m.youngCount++;
                } else {
                    atomic_store_explicit(&m.regions[id].state,
                                          HELIX_REGION_OLD,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[id].top, base + 128U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[id].liveBytes, 128U,
                                          memory_order_relaxed);
                    m.oldCount++;
                }
            }
        } else if (op == 4U) {
            // HOT_MAG_DRAIN
            drainHotMagLocked(&m);
        } else if (op == 5U) {
            // DEFER_FREE_OLD_BATCH_STW (2-slot batched Old transition acquiring
            // regionLock once).
            uint32_t r2 = nondet_uint32();
#ifdef __CPROVER__
            __CPROVER_assume(r2 < CBMC_MAX_REGIONS);
#else
            r2 = 2U;
#endif
            uint32_t pair[2] = {r, r2};
            uint32_t oldDec = 0U;
            uint32_t batchAdded = 0U;
            for (uint32_t p = 0U; p < 2U; p++) {
                uint32_t rid = pair[p];
                if (p == 1U && rid == pair[0]) {
                    continue;
                }
                if (rid < m.committed &&
                    atomic_load_explicit(&m.regions[rid].state,
                                         memory_order_relaxed) ==
                        HELIX_REGION_OLD) {
                    uintptr_t base = HelixRegion_Base(CBMC_HEAP_BASE,
                                                      CBMC_REGION_SHIFT, rid);
                    atomic_store_explicit(&m.regions[rid].top, base,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].liveBytes, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].permanentPinCount, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].transientPinCount, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].cyclePinned, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&m.regions[rid].groupId, (int8_t)-1,
                                          memory_order_relaxed);
                    m.regions[rid].humongousSpan = 0U;
                    atomic_store_explicit(&m.regions[rid].state,
                                          HELIX_REGION_RECLAIMING,
                                          memory_order_relaxed);
                    m.recOwner[rid] = CBMC_REC_DEFERRED;
                    oldDec++;
                    batchAdded++;
                }
            }
            m.oldCount -= oldDec;
            m.deferredCount += batchAdded;
        }
#else
#error "Unsupported HELIX_CBMC_CONSERVATION_MODE (expected 1, 2, or 3)"
#endif

        checkConservationAndOrphans(&m);
    }

    // Full STW flush: drain hotFreeMag + quarantine + deferred RECLAIMING
    // regions and verify zero deferred/quarantined/staged orphans remain.
    drainHotMagLocked(&m);
    while (m.quarantineCount > 0U) {
        uint32_t evictId = m.quarantineRing[m.quarantineHead];
        m.quarantineHead = (m.quarantineHead + 1U) % CBMC_QUARANTINE_CAP;
        m.quarantineCount--;
        resetToFreeLocked(&m, evictId);
    }
    for (uint32_t i = 0U; i < m.committed; i++) {
        if (atomic_load_explicit(&m.regions[i].state, memory_order_relaxed) ==
                HELIX_REGION_RECLAIMING &&
            m.recOwner[i] == CBMC_REC_DEFERRED) {
            m.deferredCount--;
            resetToFreeLocked(&m, i);
        }
    }
    assert(m.hotMagCount == 0U);
    assert(m.deferredCount == 0U);
    assert(m.quarantineCount == 0U);
    checkConservationAndOrphans(&m);

    free(m.quarantineRing);
    return 0;
}

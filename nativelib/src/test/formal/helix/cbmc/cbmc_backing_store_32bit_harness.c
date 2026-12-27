// =============================================================================
// Helix GC Zero-Drift CBMC Harness: Real `HelixBackingStore.c` & 32-bit
// Micro-Region Policy Proofs (Verified under BOTH `--32` ILP32 and `--64` LP64)
// =============================================================================
// Directly compiles and symbolically verifies PRODUCTION C11 code in:
//   - `HelixBackingStore.c` (`SCALANATIVE_GC_HELIX_NO_MMU=1`):
//     * `HelixBackingStore_RecommendedHeapBytesForArena`
//     * `HelixBackingStore_InitArena` / `helixArenaReserve` / `helixArenaUnmap`
//     * `HelixBackingStore_InitRealloc` / `helixReallocReserve` / `Unmap`
//   - `HelixPolicy.c`:
//     * `HelixPolicy_ChooseRegionShiftEx(..., allowMicroRegions=true)`
//
// Proves bit-precisely across symbolic arena sizes, region sizes, alignments,
// and heap bounds (on BOTH 32-bit and 64-bit data models):
//   1. Zero integer overflow/underflow, zero undefined shift, zero divide-by-0,
//      zero pointer UB across full symbolic `size_t` inputs.
//   2. `RecommendedHeapBytesForArena` rejects invalid/non-power-of-2/tiny/huge
//      `regionSize`, always returns `0` or a `regionSize`-aligned `>= 4*reg`
//      value whose worst-case heap + metadata + slack fits inside `arenaBytes`.
//   3. `helixArenaReserve` strictly preserves `usedBytes <= peakUsedBytes <=
//      capacityBytes`, power-of-2 alignment, non-overlapping slices, and
//      exact bump reset (`usedBytes == 0 && activeAllocCount == 0`) on unmap.
//   4. `ChooseRegionShiftEx(..., true)` maps `<= 2M -> 16K`, `(2M..8M] -> 32K`,
//      `(8M..16M] -> 64K`, `> 16M -> >= 256K` with zero 32-bit overflow.
//   5. Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): asserts `rec == 0U` after a
//      valid symbolic 12 MiB / 64 KiB Playdate arena check so CBMC MUST fail.
// =============================================================================

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef SCALANATIVE_GC_HELIX
#define SCALANATIVE_GC_HELIX 1
#endif
#ifndef SCALANATIVE_GC_HELIX_NO_MMU
#define SCALANATIVE_GC_HELIX_NO_MMU 1
#endif
#define HELIX_POLICY_NO_GROUPING 1

#include "HelixPolicy.c"
#include "HelixBackingStore.c"

#ifdef __CPROVER__
extern uint32_t nondet_uint32(void);
extern size_t nondet_size(void);
#else
static uint32_t nondet_uint32(void) { return 16U; }
static size_t nondet_size(void) { return (size_t)12U << 20; }
#endif

static uint8_t g_sramBuf[1024];

typedef struct MockReallocState {
    uint8_t pool[512];
    size_t used;
    uint32_t liveAllocs;
    uint32_t totalCalls;
    bool sawZeroAllocOnNull;
} MockReallocState;

static void *mockPlaydateRealloc(void *userCtx, void *ptr, size_t size) {
    MockReallocState *st = (MockReallocState *)userCtx;
    st->totalCalls++;
    if (ptr == NULL && size == 0U) {
        st->sawZeroAllocOnNull = true;
        return NULL;
    }
    if (size == 0U) {
        if (st->liveAllocs > 0U) {
            st->liveAllocs--;
        }
        return NULL;
    }
    if (ptr != NULL) {
        return NULL;
    }
    if (size > sizeof(st->pool) - st->used) {
        return NULL;
    }
    void *p = st->pool + st->used;
    st->used += size;
    st->liveAllocs++;
    return p;
}

int main(void) {
    // 1. RecommendedHeapBytesForArena: full symbolic `size_t` safety (must
    //    never overflow `regionSize * 2`, `regionSize * 4`, or `avail * 100`).
    size_t symArena = nondet_size();
    size_t symReg = nondet_size();
    size_t recAny =
        HelixBackingStore_RecommendedHeapBytesForArena(symArena, symReg);
    if (recAny > 0U) {
        assert(symReg >= ((size_t)1U << HELIX_MICRO_REGION_SHIFT));
        assert(symReg <= ((size_t)1U << HELIX_MAX_REGION_SHIFT));
        assert((symReg & (symReg - 1U)) == 0U);
        assert((recAny % symReg) == 0U);
        assert(recAny >= symReg * 4U);
        size_t slack = (symReg * 2U) + ((size_t)80U << 10);
        assert(symArena > slack);
        assert(recAny <= symArena - slack);
        // Worst-case metadata upper bound (~10% on 32-bit, ~7% on 64-bit) plus
        // slack MUST fit strictly inside `symArena` (overflow-free check).
        uint64_t rec64 = (uint64_t)recAny;
        uint64_t metaUpper =
            (rec64 / 100ULL) * 12ULL + ((rec64 % 100ULL) * 12ULL) / 100ULL;
        assert(metaUpper <= (uint64_t)symArena - (uint64_t)slack - rec64);
    }

    // Concrete bounded Playdate-class symbolic arena [1 MiB .. 32 MiB] with
    // micro-region shift in [14..18] (16 KiB .. 256 KiB).
    uint32_t regShift = nondet_uint32();
    size_t pdArena = nondet_size();
#ifdef __CPROVER__
    __CPROVER_assume(regShift >= 14U && regShift <= 18U);
    __CPROVER_assume(pdArena >= ((size_t)2U << 20) &&
                     pdArena <= ((size_t)32U << 20));
#else
    regShift = 16U;
    pdArena = (size_t)12U << 20;
#endif
    size_t pdReg = (size_t)1U << regShift;
    size_t pdRec =
        HelixBackingStore_RecommendedHeapBytesForArena(pdArena, pdReg);
    assert(pdRec >= pdReg * 4U);
    assert((pdRec % pdReg) == 0U);
    assert(pdRec < pdArena);

    // 2. Micro-region policy tiers (32-bit / No-MMU).
    size_t minH = nondet_size();
    size_t maxH = nondet_size();
#ifdef __CPROVER__
    __CPROVER_assume(minH >= ((size_t)1U << 20) &&
                     minH <= ((size_t)512U << 20));
    __CPROVER_assume(maxH >= minH && maxH <= ((size_t)1536U << 20));
#else
    minH = (size_t)4U << 20;
    maxH = (size_t)8U << 20;
#endif
    uint32_t mShift = HelixPolicy_ChooseRegionShiftEx(minH, maxH, 0U, true);
    assert(mShift >= HELIX_MICRO_REGION_SHIFT &&
           mShift <= HELIX_MAX_REGION_SHIFT);
    if (maxH <= ((size_t)2U << 20)) {
        assert(mShift == 14U);
    } else if (maxH <= ((size_t)8U << 20)) {
        assert(mShift == 15U);
    } else if (maxH <= ((size_t)16U << 20)) {
        assert(mShift == 16U);
    } else {
        assert(mShift >= 18U);
    }
    assert((maxH >> mShift) <= HELIX_CRDT_MAX_REGIONS);

    // 3. Built-in No-MMU Arena reserve/unmap alignment, bounds & zero-leak
    //    cursor reset proof over a real static buffer.
    HelixBackingStore store;
    HelixBackingArena arena;
    // Direct struct init for small bounded CBMC buffer (InitArena checks >=
    // 256 KiB; also verify InitArena rejects tiny buffers cleanly).
    assert(!HelixBackingStore_InitArena(&store, &arena, g_sramBuf,
                                        sizeof(g_sramBuf)));
    memset(&arena, 0, sizeof(arena));
    arena.base = g_sramBuf;
    arena.capacityBytes = sizeof(g_sramBuf);

    size_t sz1 = nondet_size();
    size_t sz2 = nondet_size();
    uint32_t alPow = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(sz1 >= 1U && sz1 <= 256U);
    __CPROVER_assume(sz2 >= 1U && sz2 <= 256U);
    __CPROVER_assume(alPow >= 3U && alPow <= 6U); // 8..64B align
#else
    sz1 = 128U;
    sz2 = 64U;
    alPow = 6U;
#endif
    size_t al = (size_t)1U << alPow;
    void *h1 = NULL;
    size_t rs1 = 0U;
    void *p1 = helixArenaReserve(&arena, sz1, al, true, false, "t1", &h1, &rs1);
    assert(p1 != NULL);
    assert(((uintptr_t)p1 & (al - 1U)) == 0U);
    assert((uintptr_t)p1 >= (uintptr_t)g_sramBuf &&
           (uintptr_t)p1 + sz1 <= (uintptr_t)g_sramBuf + sizeof(g_sramBuf));

    void *h2 = NULL;
    size_t rs2 = 0U;
    void *p2 =
        helixArenaReserve(&arena, sz2, al, false, false, "t2", &h2, &rs2);
    assert(p2 != NULL);
    assert(((uintptr_t)p2 & (al - 1U)) == 0U);
    assert((uintptr_t)p2 >= (uintptr_t)p1 + sz1);
    assert((uintptr_t)p2 + sz2 <= (uintptr_t)g_sramBuf + sizeof(g_sramBuf));
    assert(arena.activeAllocCount == 2U);
    assert(arena.peakUsedBytes <= arena.capacityBytes);

    // Oversized reserve must return NULL without mutating arena counters.
    size_t usedBeforeFail = arena.usedBytes;
    size_t peakBeforeFail = arena.peakUsedBytes;
    assert(helixArenaReserve(&arena, sizeof(g_sramBuf) + 1U, al, false, false,
                             "oom", NULL, NULL) == NULL);
    assert(arena.usedBytes == usedBeforeFail);
    assert(arena.peakUsedBytes == peakBeforeFail);
    assert(arena.activeAllocCount == 2U);

    helixArenaUnmap(&arena, p2, sz2, h2, rs2);
    assert(arena.activeAllocCount == 1U);
    helixArenaUnmap(&arena, p1, sz1, h1, rs1);
    assert(arena.activeAllocCount == 0U);
    assert(arena.usedBytes == 0U);

    // 4. Built-in Playdate / MCU universal `realloc(ptr, size)` adapter:
    //    alignment, budget cap enforcement, never calls `realloc(NULL, 0)`,
    //    and exact 0-byte active leak tracking across reserve/unmap.
    MockReallocState mrs;
    memset(&mrs, 0, sizeof(mrs));
    HelixBackingStore rStore;
    HelixBackingReallocCtx rCtx;
    assert(HelixBackingStore_InitRealloc(&rStore, &rCtx, mockPlaydateRealloc,
                                         &mrs, 384U));
    size_t rSz = nondet_size();
    uint32_t rAlPow = nondet_uint32();
#ifdef __CPROVER__
    __CPROVER_assume(rSz >= 1U && rSz <= 128U);
    __CPROVER_assume(rAlPow >= 3U && rAlPow <= 5U); // 8..32B align
#else
    rSz = 96U;
    rAlPow = 4U;
#endif
    size_t rAl = (size_t)1U << rAlPow;
    void *rh1 = NULL;
    size_t rrs1 = 0U;
    void *rp1 = rStore.reserve(rStore.ctx, rSz, rAl, HELIX_BACKING_HEAP, false,
                               "pd1", &rh1, &rrs1);
    assert(rp1 != NULL);
    assert(((uintptr_t)rp1 & (rAl - 1U)) == 0U);
    assert(rCtx.activeAllocCount == 1U);
    assert(rCtx.activeBytes == rrs1 && rCtx.activeBytes <= 384U);
    assert(!mrs.sawZeroAllocOnNull);
    // Budget violation must fail cleanly without touching live or mock state.
    uint32_t callsBeforeFail = mrs.totalCalls;
    assert(rStore.reserve(rStore.ctx, 384U, rAl, HELIX_BACKING_CORE_META, false,
                          "pdOom", NULL, NULL) == NULL);
    assert(rCtx.activeAllocCount == 1U);
    assert(rCtx.activeBytes == rrs1);
    assert(mrs.liveAllocs == 1U);
    assert(mrs.totalCalls == callsBeforeFail);
    rStore.unmap(rStore.ctx, rp1, rSz, rh1, rrs1);
    assert(rCtx.activeAllocCount == 0U);
    assert(rCtx.activeBytes == 0U);
    assert(mrs.liveAllocs == 0U);
    assert(!mrs.sawZeroAllocOnNull);

    // Also prove HELIX_BACKING_CONC_META (lazy Old concurrent metadata) honors
    // the exact same alignment, budget, and 0-leak release invariants.
    void *rh2 = NULL;
    size_t rrs2 = 0U;
    void *rp2 = rStore.reserve(rStore.ctx, rSz, rAl, HELIX_BACKING_CONC_META,
                               false, "pdConc", &rh2, &rrs2);
    assert(rp2 != NULL);
    assert(((uintptr_t)rp2 & (rAl - 1U)) == 0U);
    assert(rCtx.activeAllocCount == 1U);
    assert(rCtx.activeBytes == rrs2 && rCtx.activeBytes <= 384U);
    assert(rStore.reserve(rStore.ctx, 384U, rAl, HELIX_BACKING_CONC_META, false,
                          "pdConcOom", NULL, NULL) == NULL);
    assert(rCtx.activeAllocCount == 1U);
    assert(rCtx.activeBytes == rrs2);
    rStore.unmap(rStore.ctx, rp2, rSz, rh2, rrs2);
    assert(rCtx.activeAllocCount == 0U);
    assert(rCtx.activeBytes == 0U);
    assert(mrs.liveAllocs == 0U);
    assert(!mrs.sawZeroAllocOnNull);

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Gate A negative self-test: falsely assert Playdate 2..32 MiB arena cannot
    // fit a heap; CBMC MUST produce a concrete counterexample.
    assert(pdRec == 0U);
#endif

    return 0;
}

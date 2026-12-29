#ifndef HELIX_ROOTS_H
#define HELIX_ROOTS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"

// Isolated root-scanning abstraction layer.
// Currently implements conservative root scanning + cycle region pinning
// (stacks, registers, signal stacks, customRoots, dynamicRoots/continuations).
// When Scala Native gains LLVM gc.statepoint stackmaps, replacing this module
// switches Helix to exact root relocation without modifying the core engine.

typedef void (*HelixRootObjectCallback)(HelixHeap *heap, Object *obj,
                                        void *ctx);

typedef enum HelixRootFilter {
    HELIX_ROOT_FILTER_ALL = 0,
    // Init-Young STW: only Young/Survivor regions can enter Young CSet, and
    // Old/Humongous -> Young references are tracked by the card table; already
    // pinned Young/Survivor regions have all populated cards bulk-dirtied for
    // parallel helix_workerYoungEvac scanning.
    HELIX_ROOT_FILTER_YOUNG_ONLY = 1,
    // Init-Group-g STW: only unpinned HELIX_REGION_OLD regions belonging to
    // `filterGroupId` are candidates for Group g's CSet.
    HELIX_ROOT_FILTER_OLD_GROUP = 2,
    // Init-Old-Mark STW: capture raw pre-TAMS root words onto
    // `heap->oldMarkRawYoungRoots` for parallel resolution immediately after
    // STW release while `youngGcBlocked == true` keeps all pre-TAMS regions
    // fixed (and SATB pre-write barriers protect concurrent mutations). Under
    // shadow checkmark verification (`checkmarkEnabled`), BM_FULL Old/Humongous
    // roots continue resolving eagerly inside STW for the pre-release t=0
    // checkmark filter.
    HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG = 3,
} HelixRootFilter;

static inline uint8_t HelixRoots_CyclePinMaskForFilter(HelixRootFilter filter) {
    if (filter == HELIX_ROOT_FILTER_YOUNG_ONLY)
        return HELIX_CYCLE_PIN_YOUNG;
    if (filter == HELIX_ROOT_FILTER_OLD_GROUP)
        return HELIX_CYCLE_PIN_OLD_GROUP;
    return (uint8_t)(HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
}

// Scan all thread stacks, registers, customRoots, and dynamicRoots with all
// mutators stopped at a safepoint.
// - If `pinRegions` is true: marks the region containing every discovered root
//   object with `cyclePinned = true` so it is excluded from the active CSet.
// - `filter` / `filterGroupId` restrict root resolution to regions eligible for
//   the active STW phase so Init-Young and Init-Group-g stay O(relevant roots).
// - Calls `onRoot(heap, obj, ctx)` for every discovered valid heap object.
void HelixRoots_ScanAll(HelixHeap *heap, bool pinRegions,
                        HelixRootFilter filter, int32_t filterGroupId,
                        HelixRootObjectCallback onRoot, void *ctx);

// Scan ONLY exact live roots strictly inside STW (managed TLS GC slots of
// non-host mutator threads, wide+compressed `customRoots`, and `GCHooks`
// dynamic roots) without conservatively scanning OS thread stacks or saved
// registers. Used by Final-Mark Shadow Checkmark (`GC_HELIX_CHECKMARK=1`)
// alongside the Init-Old-Mark t=0 stack/register snapshot so uninitialized
// stack residue below Init-Old-Mark's SP cannot cause false positives.
void HelixRoots_ScanExactRootsSTW(HelixHeap *heap,
                                  HelixRootObjectCallback onRoot, void *ctx);

// Fused parallel STW root + specialObjects scan for `Init-Young STW` and
// `Init-Group-g STW` (`onRoot == NULL`): steals mutator stacks, custom roots,
// and specialObjects batches (with O(1) `youngCleanHandle` VT skipping) across
// already-spawned GC helper workers with zero malloc/pthread_create inside STW.
void HelixRoots_ScanAllAndSpecialsSTW(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId);

// Extended Init-Young entry passing `pinnedTenureAge > 0` when `!oldActive`
// so `youngCleanHandle` caching can classify a conservatively pinned Young
// region that is guaranteed to tenure in-place to OLD before STW release on
// the exact same cycle (zero extra rescan cycle).
void HelixRoots_ScanAllAndSpecialsSTWEx(HelixHeap *heap, bool pinRegions,
                                        HelixRootFilter filter,
                                        int32_t filterGroupId,
                                        uint8_t pinnedTenureAge);

// Parallel STW root scan for `Init-Old-Mark STW` and `Full STW`: steals
// mutator stacks, custom roots, and (when `scanSpecials` is true, e.g.
// Init-Old-Mark SATB t=0 snapshot) specialObjects across already-spawned GC
// helper workers, each with its own thread-local `OldMarkRootCtx` flushed once
// at worker exit.
void HelixRoots_ScanOldMarkRootsSTW(HelixHeap *heap, bool pinRegions,
                                    bool scanSpecials, HelixRootFilter filter,
                                    bool useChasingThreads);

typedef struct HelixThreadStackExtent {
    uintptr_t lo;
    uintptr_t hi;
} HelixThreadStackExtent;

HELIX_INTERNAL int HelixRoots_GetThreadScanRanges(
    MutatorThread *thread, HelixThreadStackExtent outRanges[2],
    const void **outRegs, size_t *outRegBytes, size_t *outRegStride,
    void **outAltStack, size_t *outAltStackBytes);

#endif // HELIX_ROOTS_H

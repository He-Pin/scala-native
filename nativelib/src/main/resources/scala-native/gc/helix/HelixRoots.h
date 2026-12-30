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
// Snapshot + atomic-cursor work-stealing descriptor for scanning
// MutatorThreads in parallel across STW root-scan workers.
#define HELIX_ROOT_CURSOR_INLINE_CAP 64u

typedef struct HelixRootScanCursor {
    MutatorThread **threads;
    size_t count;
    _Atomic(size_t) nextIdx;
    MutatorThread *inlineBuf[HELIX_ROOT_CURSOR_INLINE_CAP];
} HelixRootScanCursor;

void HelixRootScanCursor_Init(HelixRootScanCursor *cursor);
void HelixRootScanCursor_Destroy(HelixRootScanCursor *cursor);
MutatorThread *HelixRootScanCursor_Claim(HelixRootScanCursor *cursor);

// Worker entry point for parallel thread-stack stealing during STW when
// `onRoot == NULL`. Each worker claims threads atomically from `cursor` and
// appends any precise stack slots into its caller-owned `preciseOut`
// (optional).
void HelixRoots_ScanThreadsStealing(HelixHeap *heap, uint32_t committed,
                                    bool pinRegions, HelixRootFilter filter,
                                    int32_t filterGroupId,
                                    HelixRootScanCursor *cursor,
                                    void *preciseOutOpt);

void HelixRoots_ScanAll(HelixHeap *heap, bool pinRegions,
                        HelixRootFilter filter, int32_t filterGroupId,
                        HelixRootObjectCallback onRoot, void *ctx);

#if defined(SCALANATIVE_HELIX_STATEPOINT)
// Captured non-derived, aligned exact root slots from statepoint stackmaps
// so STW phases can relocate them in-place after CSet selection without
// cycle-pinning their source regions.
typedef struct HelixPreciseRootSlot {
    void **slot;
    uintptr_t origWord;
    Object *obj;
    bool isDerived;
    bool isAsleep; // on a stack that was parked in the previous pause too
    void **baseSlot;
    uintptr_t origBase;
} HelixPreciseRootSlot;

#define HELIX_PRECISE_ROOT_INLINE_CAP 128

typedef struct HelixPreciseRootList {
    HelixPreciseRootSlot *items;
    size_t count;
    size_t capacity;
    size_t parkedCount; // of them on parked stacks
    size_t
        parkedStacks;   // parked stacks walked by the worker that owns the list
    size_t parkedLimit; // parkedCount at which the current stack has its share
    HelixPreciseRootSlot inlineBuf[HELIX_PRECISE_ROOT_INLINE_CAP];
} HelixPreciseRootList;

void HelixPreciseRootList_Init(HelixPreciseRootList *list);
void HelixPreciseRootList_Destroy(HelixPreciseRootList *list);

void HelixRoots_ScanAllCollectPrecise(HelixHeap *heap, bool pinRegions,
                                      HelixRootFilter filter,
                                      int32_t filterGroupId,
                                      HelixRootObjectCallback onRoot, void *ctx,
                                      HelixPreciseRootList *preciseOut);

// Optional precise slot callback used when LLVM gc.statepoint stackmaps are
// active. Receives the exact stack slot address (`void **`) so the collector
// can relocate live stack roots in-place with zero cycle pinning.
typedef void (*HelixRootSlotCallback)(HelixHeap *heap, void **slot,
                                      bool isDerived, void **baseSlot,
                                      void *ctx);

// Lazy-load the stack maps of the running program. Returns true if
// precise statepoint records are available.
bool HelixRoots_InitStackMap(void);
// Load the stack map ahead of a pause that scans thread stacks. The load takes
// time in proportion to the size of the program, so no mutator may wait for it.
void HelixRoots_PrepareStackMap(bool callerIsMutator);
// The child of a fork may have to finish what another thread had begun.
void HelixRoots_AfterForkChild(void);
// True if the stack map was loaded while the mutators were stopped.
bool HelixRoots_StackMapLoadedInPause(void);
// The pause copies the objects that the exact slots point to, also when no
// other worker is free to help. Each scanning worker may take this many slots
// of parked stacks, with objects of up to the limit in bytes, and beyond them
// only small objects, on average so many for each stack that it has walked and
// never more than the budget from one stack: a stack whose objects are Old
// costs the next pauses almost nothing, but copying must not outlast the scan.
// Any other object stays where it is, as in a word-by-word scan.
#define HELIX_PARKED_SLOT_BUDGET 1024U
#define HELIX_PARKED_OBJECT_LIMIT 2048U
#define HELIX_PARKED_SLOTS_PER_STACK 2U
#define HELIX_PARKED_SMALL_OBJECT_LIMIT 256U
#if defined(GC_ASSERTIONS)
struct HelixStackMap;
// Exchanges the stack map with `*map`; returns whether one was in use.
bool HelixRoots_SwapStackMapForTest(struct HelixStackMap *map, bool available);
#endif
int HelixRoots_GetStatepointLogMode(void);
void HelixRoots_RecordYoungPins(size_t pinned, size_t youngRegions);
void HelixRoots_RecordRelocateStats(size_t slots, size_t forwarded,
                                    int oldPhase4);

// Walk a statepoint-compiled call chain starting at `(returnAddr, framePtr,
// stackPtr)` and invoke `onSlot` for every unique live stack root slot.
// Stops at the first frame without a stackmap record and returns the number
// of stackmap frames walked.
size_t HelixRoots_ScanStackPrecise(HelixHeap *heap, uintptr_t returnAddr,
                                   uintptr_t framePtr, uintptr_t stackPtr,
                                   HelixRootSlotCallback onSlot, void *ctx,
                                   size_t *outSlotsVisited);
#endif

#if defined(HELIX_WM_SUPPORTED)
// Disarm any active return-barrier traps on the calling mutator thread so
// DWARF/C++ exception unwinding always sees real return addresses.
void HelixRoots_DisarmWatermarkForCurrentThread(void);
#endif

// Release global stackmap and stackframe indexes when the last HelixHeap shuts
// down, and report surviving accounted bytes across fork() child resets.
void HelixRoots_ShutdownStackMap(void);
uint64_t HelixRoots_SurvivingStackMapBytes(void);

// Puts back the return addresses that traps of the current thread replace
// (HelixStackWatermark.h), before a stack switch and before anything else reads
// them. A no-op where there are no traps.
void scalanative_helix_on_stack_switch(void);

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
#if defined(SCALANATIVE_HELIX_STATEPOINT)
void HelixRoots_ScanAllAndSpecialsSTWCollectPrecise(
    HelixHeap *heap, bool pinRegions, HelixRootFilter filter,
    int32_t filterGroupId, uint8_t pinnedTenureAge,
    HelixPreciseRootList *preciseOut);
size_t HelixRoots_RelocatePreciseRootSlotsSTW(HelixHeap *heap,
                                              HelixPreciseRootList *roots,
                                              bool inOldPhase4EvacWorker);
#endif
#if defined(SCALANATIVE_HELIX_STACKFRAME)
struct HelixStackFrameState;
struct StackFrameSlice;
struct HelixSfWalkResult;

/* Relocate exact direct (and derived base+offset) slots in a parked
 * StackFrameSlice at STW using HelixStackFrame_RelocateSliceSTW and Helix's
 * forwarding header lookup for regions tagged with `csetTag` (or any CSet
 * region when `csetTag == HELIX_CSET_NONE`).
 *
 * Fail-closed contract:
 * - On SFS_ERR_BUSY: does NOT pin any region and does NOT mutate the slice.
 * - On SFS_ERR_PINNED or any permanent error: leaves the slice unmutated
 *   (SFS_FLAG_IMMUTABLE slices are never modified) and runs a read-only
 *   conservative fallback scan pinning referenced regions. */
bool HelixRoots_RelocateStackFrameSliceWithStateSTW(
    HelixHeap *heap, const struct HelixStackFrameState *st,
    struct StackFrameSlice *slice, uint8_t csetTag,
    struct HelixSfWalkResult *outResult, size_t *outForwarded);

bool HelixRoots_RelocateStackFrameSliceSTW(HelixHeap *heap,
                                           struct StackFrameSlice *slice,
                                           uint8_t csetTag,
                                           struct HelixSfWalkResult *outResult,
                                           size_t *outForwarded);

/* Read-only pre-CSet relocatability check for a parked StackFrameSlice.
 * Returns true ONLY if the slice is a valid, published, non-immutable,
 * non-pinned pure SFS_LOOKUP_EXACT chain whose slots can be relocated in
 * Finish-STW (so Init-STW may scan it with pinRegions = false).
 * Returns false otherwise and, when markPinnedOnFail is true and the error is
 * not transient (SFS_ERR_BUSY), marks SFS_FLAG_PINNED on non-immutable slices
 * so Init-STW scans with pinRegions = true. */
bool HelixRoots_ValidateSliceRelocatableWithStateSTW(
    const struct HelixStackFrameState *st, struct StackFrameSlice *slice,
    bool markPinnedOnFail, int *outStatus);

bool HelixRoots_ValidateSliceRelocatableSTW(struct StackFrameSlice *slice,
                                            bool markPinnedOnFail,
                                            int *outStatus);

/* Relocate all slices in a oneshot `suspendedStackHandle` chain at STW. */
void HelixRoots_RelocateOneshotChainSTW(HelixHeap *heap,
                                        void *suspendedStackHandle,
                                        uint8_t csetTag);

/* Relocate all parked parent coroutine `waitingStacks` slices at Finish-STW. */
void HelixRoots_RelocateWaitingStacksSTW(HelixHeap *heap, uint8_t csetTag);
void HelixRoots_SetSliceUnpinnedScan(struct StackFrameSlice *slice,
                                     bool enable);
void HelixRoots_ResetUnrelocatedBusyFlag(void);
bool HelixRoots_HasUnrelocatedBusySlice(void);

void HelixRoots_SwapStackFrameStateSTW(const struct HelixStackFrameState *next,
                                       bool nextEnabled, bool nextReady,
                                       struct HelixStackFrameState *outPrev,
                                       bool *outPrevEnabled,
                                       bool *outPrevReady);
#endif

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

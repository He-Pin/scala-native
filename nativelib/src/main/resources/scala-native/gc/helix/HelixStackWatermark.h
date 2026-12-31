#ifndef HELIX_STACK_WATERMARK_H
#define HELIX_STACK_WATERMARK_H

#include <stdbool.h>
#include <stdint.h>

#include "HelixRoots.h"

#if defined(SCALANATIVE_HELIX_STATEPOINT)

bool HelixPreciseRootList_Push(HelixPreciseRootList *list, void **slot,
                               uintptr_t origWord, Object *obj,
                               bool isDerived, void **baseSlot,
                               uintptr_t origBase);
// Adds all entries of `from`, or none when it returns false.
bool HelixPreciseRootList_Append(HelixPreciseRootList *list,
                                 const HelixPreciseRootList *from);

#if defined(HELIX_WM_SUPPORTED)

// Return barriers, opt-in with GC_HELIX_STACK_WATERMARK=1 (2 arms them on
// shallow stacks as well, for tests).
//
// A young collection looks for references to young objects. The deep part of a
// stack rarely holds any, and it cannot get one before a frame of it runs
// again. So a scan replaces some return addresses with that of a handler: as
// long as a trap is in place, no frame from the one it returns to on has run,
// and the next scan stops there if those frames held nothing young. The words
// whose address such a frame has passed on are the exception: a callee can
// write to them, so every scan reads them again.
//
// Whoever else reads return addresses has to disarm the traps first: throwing
// an exception, taking a stack trace and switching stacks do. Host code that
// throws an exception of its own through managed frames, or leaves them with
// longjmp, cannot be helped, which is why this is not the default.

typedef struct HelixWmScan {
    bool active;       // a scan that looks for young objects only
    bool skipped;      // the walk reached skipSp
    uint32_t frames;   // walked so far
    uint32_t nextTrap; // the frame, counted from the top, to trap next
    uintptr_t skipSp;  // the walk can stop at the frame that starts here
    uint32_t skipHeight;
    uintptr_t cleanSp; // the first frame after the last one with young objects
    uint32_t cleanIndex;
    uint32_t planned;
    HelixWatermarkTrap plan[HELIX_WM_MAX_TRAPS]; // height: from the top yet
    // The first rawKept are in the frames that the walk can skip, the others in
    // the frames since the last one with young objects
    uint32_t rawKept;
    uint32_t rawCount;
    void **rawWords[HELIX_WM_MAX_RAW_WORDS];
} HelixWmScan;

bool HelixWm_IsEnabled(void);
void HelixWm_BumpFullCycleGen(void);

// Drops what is known about the frames.
void HelixWm_Forget(HelixMutatorThread *thread);
// Puts all return addresses back.
void HelixWm_DisarmAll(HelixMutatorThread *thread);

// Puts the return address at `retSlot` back if the shallowest trap is there.
void HelixWm_RestoreAt(HelixMutatorThread *thread, uintptr_t retSlot);

// Whether a region holds objects that a young collection can take back, pinned
// or not.
static inline bool HelixWm_RegionIsYoung(HelixHeap *heap, uint32_t index) {
    const HelixRegion *const region = &heap->regions[index];
    const HelixRegionState state = (HelixRegionState)atomic_load_explicit(
        &region->state, memory_order_relaxed);
    return state == HELIX_REGION_YOUNG ||
           state == HELIX_REGION_YOUNG_SURVIVOR ||
           HelixRegion_HasFlagRelaxed(region, HELIX_REGION_FLAG_YOUNG_EAGER);
}

// Around the walk of a stopped thread, whose stack begins at `stackTop`.
// `spanEnd` is where the walk ended.
void HelixWm_BeginScan(HelixMutatorThread *thread, uintptr_t stackTop,
                       bool youngScan, HelixWmScan *scan);
void HelixWm_EndScan(HelixMutatorThread *thread, HelixWmScan *scan,
                     uintptr_t spanEnd);

// A callee can write to `word` of the frame being walked. If there is no room
// to remember it, the frame counts as dirty.
static inline bool HelixWm_NoteRawWord(HelixWmScan *scan, void **word) {
    if (scan->rawCount == HELIX_WM_MAX_RAW_WORDS) {
        return false;
    }
    scan->rawWords[scan->rawCount++] = word;
    return true;
}

// The frame at `sp` was walked. It is dirty if the next scan has to look at it
// again even if it has not run.
static inline void HelixWm_NoteFrame(HelixWmScan *scan, uintptr_t sp,
                                     bool dirty) {
    if (dirty) {
        scan->cleanSp = 0;
        scan->rawCount = scan->rawKept;
    } else if (scan->cleanSp == 0) {
        scan->cleanSp = sp;
        scan->cleanIndex = scan->frames;
    }
    scan->frames++;
}

// The walk goes on to the managed caller at `sp`, to which the return address
// in `retSlot` leads. Without the bit that selects the instruction set.
static inline void HelixWm_NoteCaller(HelixWmScan *scan, uintptr_t *retSlot,
                                      uintptr_t retAddr, uintptr_t sp) {
    const uintptr_t stored = *retSlot;
#if defined(__arm__)
    const bool plain = (stored & ~(uintptr_t)1u) == retAddr;
#else
    // Not one with a signature: it would fail the check of the return
    const bool plain = stored == retAddr;
#endif
    if (scan->frames != scan->nextTrap || !plain ||
        (scan->skipSp != 0 && sp >= scan->skipSp) ||
        scan->planned == HELIX_WM_MAX_TRAPS) {
        return;
    }
    scan->plan[scan->planned++] =
        (HelixWatermarkTrap){retSlot, stored, sp, scan->frames};
    scan->nextTrap *= 4U;
}

#endif // defined(HELIX_WM_SUPPORTED)
#endif // defined(SCALANATIVE_HELIX_STATEPOINT)

#endif // HELIX_STACK_WATERMARK_H

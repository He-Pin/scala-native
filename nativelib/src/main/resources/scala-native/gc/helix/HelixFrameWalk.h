#ifndef HELIX_FRAME_WALK_H
#define HELIX_FRAME_WALK_H

#include <stdbool.h>
#include <stdint.h>

#include "HelixMutator.h"
#include "HelixStackMap.h"

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)

// The walk over managed frames, one frame at a time.
//
// What the collector relies on, also to read the frames of a thread bit by bit:
// - The place of a frame is all it takes to read the frame and to find the next
//   one, its caller. A walk can stop between any two frames and go on later, in
//   another thread too, as long as the frames from there on have not run.
// - All references of a frame are in words of that frame, never in a register
//   or in another frame. The statepoint plugin sees to it. It cannot check a
//   location at the frame pointer, so HelixFrame_Slot does: such a location can
//   have no slot, and the walk ends there.
// - Only the callee of a frame can write to it while it waits for the call, and
//   only to a word whose address it was given: those are the derived locations
//   without a base.
// Whatever ends a walk, the frames from there on have to be scanned word by
// word: C code, or a frame whose size is not known when the code is compiled.
// That finds every reference, as a function that C code calls first saves all
// registers that its caller can keep one in, and its own references, to its
// frame (HelixNativeEntry.h in the plugin).

typedef struct HelixFrame {
    const HelixStackMapEntry *record; // of the call
    uintptr_t ret;                    // without a signature or mode bit
    uintptr_t sp;                     // the frame is [sp, end)
    uintptr_t end;
    uintptr_t fp; // 0 if not known: a location at it has no slot
    bool fpAtTop; // see HELIX_SM_ENTRY_FP_AT_TOP
} HelixFrame;

// Whether there can be a return address at `slot` of the stack [lo, hi).
static inline bool HelixFrame_IsSlotInRange(uintptr_t slot, uintptr_t lo,
                                            uintptr_t hi) {
    return (slot & (sizeof(void *) - 1u)) == 0 && slot >= lo && slot < hi &&
           hi - slot >= 2 * sizeof(void *);
}

#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
// Whether the frame [sp, sp + size) has its frame record at `fp`: the frame
// pointer of the caller, then the return address into it.
static inline bool HelixFrame_HasRecordAt(uintptr_t fp, uintptr_t sp,
                                          uintptr_t size) {
    return fp % sizeof(void *) == 0 && fp >= sp && size >= 2 * sizeof(void *) &&
           fp - sp <= size - 2 * sizeof(void *);
}
#endif

// Reads the frame at `at`, on a stack that ends at `limit`, into which the
// return address `retWord` leads. The code of the program is `slide` away from
// the addresses in `map`. Returns false if this is not a managed frame or
// nobody knows its size.
NO_SANITIZE
static inline bool HelixFrame_OpenWith(HelixFrame *frame,
                                       const HelixStackMap *map,
                                       uintptr_t slide, HelixFramePlace at,
                                       uintptr_t retWord, uintptr_t limit) {
    if (!HelixFrame_IsSlotInRange(at.retSlot, 0, limit) ||
        at.sp <= at.retSlot || at.sp > limit) {
        return false;
    }
    const uintptr_t ret = HelixStackMap_StripReturnAddr(retWord);
    if (ret < slide + map->minReturnAddr || ret > slide + map->maxReturnAddr) {
        return false;
    }
    const HelixStackMapEntry *record =
        HelixStackMap_FindRecord(map, ret - slide);
    if (record == NULL || record->stackSize == 0 ||
        record->stackSize % sizeof(void *) != 0 ||
        record->stackSize > limit - at.sp) {
        return false;
    }
    frame->record = record;
    frame->ret = ret;
    frame->sp = at.sp;
    frame->end = at.sp + (uintptr_t)record->stackSize;
    frame->fp = at.fp;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
    frame->fpAtTop = false;
    return HelixFrame_HasRecordAt(at.fp, at.sp, record->stackSize);
#else
    frame->fpAtTop = HelixStackMap_HasFpAtTop(map, record, ret - slide);
    if (frame->fpAtTop) {
        frame->fp = frame->end - sizeof(void *);
    }
    return true;
#endif
}

// The same with the return address that is on the stack.
NO_SANITIZE
static inline bool HelixFrame_Open(HelixFrame *frame, const HelixStackMap *map,
                                   uintptr_t slide, HelixFramePlace at,
                                   uintptr_t limit) {
    return HelixFrame_IsSlotInRange(at.retSlot, 0, limit) &&
           HelixFrame_OpenWith(frame, map, slide, at,
                               *(const uintptr_t *)at.retSlot, limit);
}

// The place of the caller.
NO_SANITIZE
static inline HelixFramePlace HelixFrame_Caller(const HelixFrame *frame,
                                                uintptr_t limit) {
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
    (void)limit;
    return (HelixFramePlace){.retSlot = frame->fp + sizeof(void *),
                             .sp = frame->end,
                             .fp = *(const uintptr_t *)frame->fp};
#else
    // The word above the recorded size is the return address, whether the call
    // pushed it or the function saved it.
    HelixFramePlace caller = {
        .retSlot = frame->end, .sp = frame->end + sizeof(void *), .fp = 0};
    if (frame->fpAtTop) {
        const uintptr_t saved = *(const uintptr_t *)frame->fp;
        if (saved % sizeof(void *) == 0 && saved >= caller.sp &&
            saved < limit && limit - saved >= sizeof(void *)) {
            caller.fp = saved;
        }
    }
    return caller;
#endif
}

// The word that a location of the frame stands for, or NULL if it is not a word
// of the frame.
static inline void **HelixFrame_Slot(const HelixFrame *frame,
                                     const HelixStackMapLocation *location) {
    uintptr_t base = frame->sp;
    if (UNLIKELY(location->dwarfRegNum != HELIX_SM_SP_REG)) {
        base = location->dwarfRegNum == HELIX_SM_FP_REG ? frame->fp : 0;
    }
    const uintptr_t slot = base + (uintptr_t)(intptr_t)location->offset;
    if (UNLIKELY(location->locType != HELIX_SM_LOC_INDIRECT || base == 0 ||
                 slot % sizeof(void *) != 0 || slot < frame->sp ||
                 slot >= frame->end)) {
        return NULL;
    }
    return (void **)slot;
}

// Whether every location of the frame is a word of it.
static inline bool HelixFrame_HasAllSlots(const HelixFrame *frame,
                                          const HelixStackMapLocation *locs) {
    for (uint32_t i = 0; i < frame->record->numLocations; i++) {
        if (HelixFrame_Slot(frame, &locs[i]) == NULL) {
            return false;
        }
    }
    return true;
}

// The word with the object that the pointer in location `i` was derived from.
// NULL if it isn't derived, or if nothing is known about the word.
static inline void **HelixFrame_BaseSlot(const HelixFrame *frame,
                                         const HelixStackMapLocation *locs,
                                         uint32_t i) {
    if (LIKELY(locs[i].isDerived == 0) ||
        locs[i].baseLocIndex == HELIX_SM_NO_BASE ||
        locs[i].baseLocIndex >= frame->record->numLocations) {
        return NULL;
    }
    return HelixFrame_Slot(frame, &locs[locs[i].baseLocIndex]);
}

#endif // defined(HELIX_MANAGED_ANCHOR_SUPPORTED)

#endif // HELIX_FRAME_WALK_H

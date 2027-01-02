#ifndef HELIX_STACK_WATERMARK_H
#define HELIX_STACK_WATERMARK_H

#include <signal.h>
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

// Concurrent stack scanning. GC_HELIX_STACK_WATERMARK=0 turns it off, 1 reports
// at exit what it did, and 2 does it for shallow stacks as well, for tests.
//
// A pause scans only the frames at the top of a deep stack. The return address
// into the first of the others is replaced by that of a handler, the trap. As
// long as the trap is in place none of those frames has run, so they can be
// read and written outside pauses:
// - Before the pause they are surveyed. Nearly all of their references need
//   nothing in the pause. The others are remembered as specials: the pause has
//   to read them, as it keeps the object there where it is.
// - After the pause they are healed: each reference to an object that the
//   collection moves gets the new address. When old marking begins they are
//   only read, as what they refer to is alive. The collector does it, or the
//   thread itself when it returns to such a frame. The next phase of the
//   collection can't begin before.
// When the trap is taken, the handler heals the next frames and puts a trap
// below them.
//
// Whoever else reads return addresses has to take the trap off first: throwing
// an exception, taking a stack trace and switching stacks do. Host code that
// throws an exception of its own through managed frames, or leaves them with
// longjmp, cannot be helped. Nor can debuggers and profilers, which find no
// frames below the trap. Both need it turned off.
//
// The lock of a thread's state is taken in pauses too, since a thread in
// foreign code goes on running. Its holder must not wait for a pause.

typedef struct HelixWmGuard {
    bool blocked;
    sigset_t saved;
} HelixWmGuard;

bool HelixWm_IsEnabled(void);

void HelixWm_Init(HelixMutatorThread *thread);
// The stack is gone.
void HelixWm_Forget(HelixMutatorThread *thread);
void HelixWm_Destroy(HelixMutatorThread *thread);

void HelixWm_Lock(HelixMutatorThread *thread, HelixWmGuard *guard);
void HelixWm_Unlock(HelixMutatorThread *thread, const HelixWmGuard *guard);

// For the holder of the lock.

static inline bool HelixWm_IsArmed(HelixMutatorThread *thread) {
    return atomic_load_explicit(&thread->wmArmed, memory_order_relaxed);
}
// The return address at `slot`, also if the trap is there.
NO_SANITIZE
static inline uintptr_t HelixWm_ReturnWord(HelixMutatorThread *thread,
                                           uintptr_t slot) {
    return HelixWm_IsArmed(thread) && slot == thread->wmTrap.at.retSlot
               ? thread->wmTrap.origRetAddr
               : *(const uintptr_t *)slot;
}
// Forgets a trap whose frames went away without a return, for a stopped thread
// whose stack begins at `stackTop`.
void HelixWm_Validate(HelixMutatorThread *thread, uintptr_t stackTop);
// Sets the trap some frames below the one at `from`, if there are as many. Only
// one frame if the thread waits.
bool HelixWm_ArmBelow(HelixMutatorThread *thread, HelixFramePlace from,
                      uintptr_t limit, bool waits);
// Tells that regions can have become young that were old.
void HelixWm_ForgetOldFrames(HelixMutatorThread *thread);
// Leaves the frames from the trap on for after the pause.
void HelixWm_Defer(HelixMutatorThread *thread);
// Heals what the last pause left, if anything.
void HelixWm_HealAll(HelixHeap *heap, HelixMutatorThread *thread);

// For a collection, in this order.

// Reads the frames below all traps, or only below those set since the last
// call. Not in a pause.
void HelixWm_SurveyAll(HelixHeap *heap, bool again);
// In the pause: whether there are stacks with so many new frames that it is
// worth to end the pause, survey these and stop again. Sets the traps for it.
bool HelixRoots_ArmDeepStacksSTW(HelixHeap *heap);
// For the numbers at exit: what that took, and whether it was a pause of its
// own.
void HelixWm_CountArming(bool pausesAgain, uint64_t nanos);
bool HelixWm_AnyPending(void);
// What is to do with the frames that a pause left.
typedef enum HelixWmWork {
    HELIX_WM_NOTHING,
    HELIX_WM_MOVE_YOUNG, // new addresses for what a young collection moves
    HELIX_WM_MOVE_OLD,   // new addresses for what moves with an old group
    HELIX_WM_MARK_OLD    // old marking begins with what they refer to
} HelixWmWork;
// At the end of the pause, or rather as soon as it is known what moves.
void HelixWm_StartHealingSTW(HelixWmWork work);
// Heals frames with the copy buffers of a worker of the young collection, until
// only other threads have any left in work.
void HelixWm_HealPending(HelixHeap *heap);
// Heals all that a pause of an old collection left.
void HelixWm_FinishPending(HelixHeap *heap);

// The thread that forks keeps its frames consistent.
void HelixWm_BeforeFork(void);
void HelixWm_AfterForkParent(void);
void HelixWm_AfterForkChild(HelixMutatorThread *self);
// Before the objects that were moved lose their forwarding addresses.
void HelixWm_RecoverAfterForkChild(HelixHeap *heap);

// How much stack makes it worth to set a trap, and how much of all stacks to
// stop twice. The top frames of a thread that waits cost less to skip.
#if defined(GC_ASSERTIONS)
// 0 off, 1 deep stacks, 2 every stack. Returns the old one.
int HelixWm_SetModeForTest(int mode);
// Keeps all but the threads themselves from such work, HELIX_WM_NOTHING ends
// it.
void HelixWm_HoldHealingForTest(HelixWmWork work);
HelixWmWork HelixWm_WorkForTest(void);
uint64_t HelixWm_DeferredForTest(void);
#endif
uintptr_t HelixWm_MinStackBytes(bool waits);
uintptr_t HelixWm_MinTotalBytes(void);

// The tag of a special: the word is a box with a raw pointer. What the box
// points into stays where it is, but not the box itself. Without the tag the
// word can point anywhere into an object, which stays where it is.
#define HELIX_WM_SPECIAL_BOX ((uintptr_t)1)

#endif // defined(HELIX_WM_SUPPORTED)
#endif // defined(SCALANATIVE_HELIX_STATEPOINT)

#endif // HELIX_STACK_WATERMARK_H

#ifndef HELIX_COLLECTOR_H
#define HELIX_COLLECTOR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"

// ---------------------------------------------------------------------------
// Helix Architecture & Lock Hierarchy Overview
// ---------------------------------------------------------------------------
// Helix is a concurrent, region-based copying collector with:
//   - Single-phase concurrent Young GC (evacuates young regions while mutators
//     run with SATB + load-value barriers).
//   - Group-wise concurrent Old GC: (1) SATB concurrent mark with CRDT
//     piggyback, (2) simulation-based hand-over-hand grouping, (3) CRDT-backed
//     per-group remembered-set build, (4) per-group concurrent evacuation and
//     immediate reclamation.
//   - Co-running Young GC permitted during Old GC Phase 1 (concurrent mark).
//   - Stop-the-world Full GC fallback using all available CPU cores.
//
// Lock acquisition order (outer -> inner):
//   1. `gcCycleLock` (serializes major collector phase transitions)
//   2. `taskDispatchLock` (protects worker-pool task queue & phase handoff)
//   3. `synchronizerLock` (protects safepoint/STW pause state)
//   4. Region / free-list / `metaLock` leaf locks (never call pause/wait)
//
// Deadlock invariant:
//   NEVER wait for a worker pause rendezvous while holding `taskDispatchLock`
//   or `synchronizerLock`. Always release those locks before entering a pause
//   or safepoint wait so GC workers can make forward progress to rendezvous.
// ---------------------------------------------------------------------------

// Evacuate a single object located in the active CSet (called by both GC worker
// threads and mutator LVB slow paths).
// Returns the To-Space address (or `obj` unchanged if not in CSet / pinned).
Object *HelixCollector_EvacuateObject(HelixHeap *heap, Object *obj,
                                      HelixAllocBuffer *youngPlab,
                                      HelixAllocBuffer *oldPlab);
// Fast path for callers that already hold a verified live object start (e.g.
// mutator LVB slow paths loading from live objects), bypassing slice-walk
// allocBitmap verification on HELIX_BM_ANCHORS_ONLY Young CSet regions.
Object *HelixCollector_EvacuateObjectVerified(HelixHeap *heap, Object *obj,
                                              HelixAllocBuffer *youngPlab,
                                              HelixAllocBuffer *oldPlab);
Object *HelixCollector_EvacuateObjectVerifiedEx(HelixHeap *heap, Object *obj,
                                                HelixYoungPlabSet *youngPlabs,
                                                HelixAllocBuffer *oldPlab,
                                                HelixAllocBuffer *oldLeafPlab);

// Mark an object inside a `HELIX_CSET_YOUNG_PINNED` region live in
// `youngPinLiveBitmap`; for non-`LEAF` exact-traced regions, enqueue the object
// on its first 0 -> 1 discovery onto `localStack` (or `&heap->youngWorkQueue`
// when `localStack == NULL`) so its outgoing references are traced
// transitively. Tags the queued item with `HELIX_YOUNG_ITEM_VERIFIED_TAG` ONLY
// when `verifiedSource` is true, preserving unverified-card quarantine whenever
// `oldReclaimedEver && !youngOldLiveValid`. Returns true iff
// `youngPinLiveBitmap` transitioned 0 -> 1.
HELIX_INTERNAL bool
HelixCollector_MarkYoungPinnedObject(HelixHeap *heap, Object *obj,
                                     uint32_t rIdx, HelixLocalStack *localStack,
                                     bool verifiedSource);

// Trigger a single-phase concurrent Young GC.
// Returns true if a cycle ran.
bool HelixCollector_CollectYoung(HelixHeap *heap, bool callerIsMutator);
// Same as HelixCollector_CollectYoung, but aborts cleanly without clearing
// recycledGaps if a Full STW GC completed since `expectedFullGcCount` and
// published usable pin-swept recycled gap headroom.
bool HelixCollector_CollectYoungIfNoFull(HelixHeap *heap, bool callerIsMutator,
                                         uint64_t expectedFullGcCount);

// Trigger a group-wise concurrent Old GC:
// Phase 1: Concurrent SATB Marking + CRDT piggyback
// Phase 2: Simulation-based Hand-over-Hand Grouping (free-space estimate +
// groups) Phase 3: Group-wise Remembered Set Build (using CRDT) Phase 4:
// Multi-round per-group concurrent evacuation + immediate reclamation
bool HelixCollector_CollectOld(HelixHeap *heap, bool callerIsMutator);
bool HelixCollector_CollectOldIfNoFull(HelixHeap *heap, bool callerIsMutator,
                                       uint64_t expectedFullGcCount);

// Fallback stop-the-world Full GC using all available CPU cores.
bool HelixCollector_CollectFullSTW(HelixHeap *heap, bool callerIsMutator,
                                   bool clearSoftRefs);

// Deduplicated OOM fallback Full STW GC: skips redundant back-to-back STW Full
// GCs when a sibling stalled mutator or concurrent Young/Old GC already freed
// enough regions (or published usable recycled gaps) for `minRegionsNeeded`.
bool HelixCollector_CollectFullSTWOnOOM(HelixHeap *heap,
                                        uint64_t expectedFullGcCount);
bool HelixCollector_CollectFullSTWOnOOMForSpan(HelixHeap *heap,
                                               uint64_t expectedFullGcCount,
                                               uint32_t minRegionsNeeded);

// Unified collection entry point (e.g. System.gc() or allocation pressure).
void HelixCollector_CollectExplicit(HelixHeap *heap);

// Worker thread dispatch body for a given HelixWorkerTask.
void HelixCollector_ExecuteWorkerTask(HelixHeap *heap, int workerId,
                                      HelixWorkerTask task);

// Decide whether Young GC or Old GC should be triggered after allocation.
void HelixCollector_CheckTriggers(HelixHeap *heap);

// Return true when an Old-dominated heap holds only sparse age-stratified
// Survivor regions and mutators have not filled one Eden region per active
// stripe since the previous Young GC (suppressing zero-yield Young GC storms).
bool HelixCollector_IsSparseSurvivorPingPong(const HelixHeap *heap,
                                             uint32_t committed,
                                             uint32_t youngR, uint32_t freeR);

// Return true when an Old-dominated heap with headroom above the reserve floor
// should suppress a proactive tiny-Young GC rather than scanning a full Old
// card table for only a handful of Young regions.
bool HelixCollector_ShouldSuppressProactiveTinyYoung(const HelixHeap *heap,
                                                     uint32_t committed,
                                                     uint32_t youngR,
                                                     uint32_t freeR);

// Compute dynamic Old GC trigger threshold (in regions) for `committed`.
uint32_t HelixCollector_ComputeBaseOldTriggerRegions(const HelixHeap *heap,
                                                     uint32_t committed);

// Compute how many deferred Finish-Group-g source regions to reclaim before
// `HELIX_TASK_OLD_MERGE_CARDS` when mutators are stalled or free headroom has
// dropped to or below the mutator reserve floor. Returns 0 when headroom is
// ample and no mutators are stalled, or when releasing all deferred regions
// still cannot strictly exceed `reserve + emergNeed` for the sampled snapshot
// (avoiding futile wakeups when emergency-reserve refill would consume the
// last gained region).
uint32_t HelixCollector_ComputeFinishGroupEarlyReclaim(
    uint32_t deferredCount, uint32_t freeNow, uint32_t reserve,
    uint32_t emergNeed, uint64_t stalledMutators, size_t regionSize);

// Check whether `obj` survived the most recent Old marking pass (allocate-black
// [tams, top) or marked in liveBitmap). Used by both concurrent weak processing
// workers and scalanative_GC_helix_weak_ref_get / refers_to barriers.
bool HelixCollector_IsObjectLiveAfterOldMark(HelixHeap *heap, Object *obj);

// Acquire/release a READY-gated user count protecting `weakRefWakeLock` and
// `weakRefWakeCond` against concurrent teardown in `HelixHeap_Shutdown`.
static inline bool HelixHeap_AcquireWeakWakeUser(HelixHeap *heap) {
    uint32_t cur =
        atomic_load_explicit(&heap->weakRefWakeUsers, memory_order_acquire);
    for (;;) {
        if ((cur & HELIX_WEAK_WAKE_READY_BIT) == 0U ||
            (cur & HELIX_WEAK_WAKE_USERS_MASK) == HELIX_WEAK_WAKE_USERS_MASK) {
            return false;
        }
        if (atomic_compare_exchange_weak_explicit(
                &heap->weakRefWakeUsers, &cur, cur + 1U, memory_order_acq_rel,
                memory_order_acquire)) {
            return true;
        }
    }
}

static inline void HelixHeap_ReleaseWeakWakeUser(HelixHeap *heap) {
    atomic_fetch_sub_explicit(&heap->weakRefWakeUsers, 1U,
                              memory_order_release);
}

// Signal any parked `@blocking` ReferenceRegistry daemon waiter in pure C
// (strictly outside STW; never runs managed Scala callbacks on GC threads).
NOINLINE void HelixCollector_SignalWeakRefsCollected(HelixHeap *heap);

// Invoke any pending weak-reference callback strictly on an initialized
// managed mutator thread (never on an internal C GC thread).
NOINLINE void HelixCollector_InvokePendingWeakRefCallback(HelixHeap *heap,
                                                          bool callerIsMutator);
bool HelixCollector_IsInWeakRefCallback(void);

// Single-threaded post-fork mid-GC recovery: self-heals live slots pointing
// to forwarded objects and scrubs 0b11 forwarding shells in former CSet
// regions.
HELIX_INTERNAL void helix_resetWorkerPlabs(HelixHeap *heap);

void HelixCollector_RecoverAfterForkChild(HelixHeap *heap, bool hadActiveGc,
                                          bool hadAnyCSet);

#endif // HELIX_COLLECTOR_H

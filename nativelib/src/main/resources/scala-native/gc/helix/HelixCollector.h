#ifndef HELIX_COLLECTOR_H
#define HELIX_COLLECTOR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"

// Evacuate a single object located in the active CSet (called by both GC worker
// threads and mutator LVB slow paths).
// Returns the To-Space address (or `obj` unchanged if not in CSet / pinned).
Object *HelixCollector_EvacuateObject(HelixHeap *heap, Object *obj,
                                      HelixAllocBuffer *youngPlab,
                                      HelixAllocBuffer *oldPlab);

// Trigger a single-phase concurrent Young GC (Paper Section 4.1).
// Returns true if a cycle ran.
bool HelixCollector_CollectYoung(HelixHeap *heap, bool callerIsMutator);

// Trigger a group-wise concurrent Old GC (Paper Section 3 & 4.2):
// Phase 1: Concurrent SATB Marking + CRDT piggyback
// Phase 2: Simulation-based Hand-over-Hand Grouping (Algorithm 1 & 2)
// Phase 3: Group-wise Remembered Set Build (using CRDT)
// Phase 4: Multi-round per-group concurrent evacuation + immediate reclamation
bool HelixCollector_CollectOld(HelixHeap *heap, bool callerIsMutator);

// Fallback stop-the-world Full GC using all available CPU cores (Paper
// Section 4.3).
bool HelixCollector_CollectFullSTW(HelixHeap *heap, bool callerIsMutator,
                                   bool clearSoftRefs);

// Deduplicated OOM fallback Full STW GC: skips redundant back-to-back STW Full
// GCs when a sibling stalled mutator already ran one and freed regions.
bool HelixCollector_CollectFullSTWOnOOM(HelixHeap *heap,
                                        uint64_t expectedFullGcCount);

// Unified collection entry point (e.g. System.gc() or allocation pressure).
void HelixCollector_CollectExplicit(HelixHeap *heap);

// Worker thread dispatch body for a given HelixWorkerTask.
void HelixCollector_ExecuteWorkerTask(HelixHeap *heap, int workerId,
                                      HelixWorkerTask task);

// Decide whether Young GC or Old GC should be triggered after allocation.
void HelixCollector_CheckTriggers(HelixHeap *heap);

// Compute dynamic Old GC trigger threshold (in regions) for `committed`.
uint32_t HelixCollector_ComputeBaseOldTriggerRegions(const HelixHeap *heap,
                                                     uint32_t committed);

// Check whether `obj` survived the most recent Old marking pass (allocate-black
// [tams, top) or marked in liveBitmap). Used by both concurrent weak processing
// workers and scalanative_GC_helix_weak_ref_get / refers_to barriers.
bool HelixCollector_IsObjectLiveAfterOldMark(HelixHeap *heap, Object *obj);

// Invoke any pending weak-reference callback strictly on an initialized
// managed mutator thread (never on an internal C GC thread).
NOINLINE void HelixCollector_InvokePendingWeakRefCallback(HelixHeap *heap,
                                                          bool callerIsMutator);

// Single-threaded post-fork mid-GC recovery: self-heals live slots pointing
// to forwarded objects and scrubs 0b11 forwarding shells in former CSet regions.
HELIX_INTERNAL void helix_resetWorkerPlabs(HelixHeap *heap);

void HelixCollector_RecoverAfterForkChild(HelixHeap *heap, bool hadActiveGc,
                                          bool hadAnyCSet);

#endif // HELIX_COLLECTOR_H

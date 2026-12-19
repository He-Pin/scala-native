#ifndef JADE_COLLECTOR_H
#define JADE_COLLECTOR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "JadeHeap.h"

// Evacuate a single object located in the active CSet (called by both GC worker
// threads and mutator LVB slow paths).
// Returns the To-Space address (or `obj` unchanged if not in CSet / pinned).
Object *JadeCollector_EvacuateObject(JadeHeap *heap, Object *obj,
                                     JadeAllocBuffer *youngPlab,
                                     JadeAllocBuffer *oldPlab);

// Trigger a single-phase concurrent Young GC (Paper Section 4.1).
// Returns true if a cycle ran.
bool JadeCollector_CollectYoung(JadeHeap *heap, bool callerIsMutator);

// Trigger a group-wise concurrent Old GC (Paper Section 3 & 4.2):
// Phase 1: Concurrent SATB Marking + CRDT piggyback
// Phase 2: Simulation-based Hand-over-Hand Grouping (Algorithm 1 & 2)
// Phase 3: Group-wise Remembered Set Build (using CRDT)
// Phase 4: Multi-round per-group concurrent evacuation + immediate reclamation
bool JadeCollector_CollectOld(JadeHeap *heap, bool callerIsMutator);

// Fallback stop-the-world Full GC using all available CPU cores (Paper
// Section 4.3).
bool JadeCollector_CollectFullSTW(JadeHeap *heap, bool callerIsMutator,
                                  bool clearSoftRefs);

// Deduplicated OOM fallback Full STW GC: skips redundant back-to-back STW Full
// GCs when a sibling stalled mutator already ran one and freed regions.
bool JadeCollector_CollectFullSTWOnOOM(JadeHeap *heap,
                                       uint64_t expectedFullGcCount);

// Unified collection entry point (e.g. System.gc() or allocation pressure).
void JadeCollector_CollectExplicit(JadeHeap *heap);

// Worker thread dispatch body for a given JadeWorkerTask.
void JadeCollector_ExecuteWorkerTask(JadeHeap *heap, int workerId,
                                     JadeWorkerTask task);

// Decide whether Young GC or Old GC should be triggered after allocation.
void JadeCollector_CheckTriggers(JadeHeap *heap);

// Check whether `obj` survived the most recent Old marking pass (allocate-black
// [tams, top) or marked in liveBitmap). Used by both concurrent weak processing
// workers and scalanative_GC_jade_weak_ref_get / refers_to barriers.
bool JadeCollector_IsObjectLiveAfterOldMark(JadeHeap *heap, Object *obj);

// Invoke any pending weak-reference callback strictly on an initialized
// managed mutator thread (never on an internal C GC thread).
NOINLINE void JadeCollector_InvokePendingWeakRefCallback(JadeHeap *heap,
                                                         bool callerIsMutator);

#endif // JADE_COLLECTOR_H

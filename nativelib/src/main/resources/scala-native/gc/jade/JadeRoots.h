#ifndef JADE_ROOTS_H
#define JADE_ROOTS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "JadeHeap.h"

// Isolated root-scanning abstraction layer.
// Currently implements conservative root scanning + cycle region pinning
// (stacks, registers, signal stacks, customRoots, dynamicRoots/continuations).
// When Scala Native gains LLVM gc.statepoint stackmaps, replacing this module
// switches Jade to exact root relocation without modifying the core engine.

typedef void (*JadeRootObjectCallback)(JadeHeap *heap, Object *obj, void *ctx);

// Scan all thread stacks, registers, customRoots, and dynamicRoots with all
// mutators stopped at a safepoint.
// - If `pinRegions` is true: marks the region containing every discovered root
//   object with `cyclePinned = true` so it is excluded from the active CSet.
// - If `skipPinnedYoungRoots` is true (Init-Young STW only, where every
//   populated card of every cycle-pinned Young/Survivor region is bulk-dirtied
//   for parallel workerYoungEvac scanning): skips redundant
//   FindObjectContaining walks for additional root words falling in an
//   already-pinned Young/Survivor region.
// - Calls `onRoot(heap, obj, ctx)` for every discovered valid heap object.
void JadeRoots_ScanAll(JadeHeap *heap, bool pinRegions,
                       bool skipPinnedYoungRoots, JadeRootObjectCallback onRoot,
                       void *ctx);

#endif // JADE_ROOTS_H

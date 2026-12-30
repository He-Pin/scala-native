#ifndef HELIX_DEFERRED_ROOTS_H
#define HELIX_DEFERRED_ROOTS_H

#include <stdbool.h>
#include <stdint.h>
#include "HelixHeap.h"
#include "HelixRoots.h"

// =============================================================================
// Deferred roots of special objects for the concurrent Old mark
// =============================================================================
// Raw memory reachable from a special object (a BlobArray, a boxed raw pointer
// or the stacks of a suspended continuation) is written without a barrier.
// Init-Old-Mark therefore reads all of it in its pause. Marking what it finds
// right away would keep every special object's referents alive, also those of
// special objects that nothing refers to any more: a dead continuation whose
// stack refers to the continuation itself would never be freed.
//
// The pause instead notes the Old referents of each special object in an Old
// region here. The marker marks them once it reaches the special object. What
// was reachable at the start of the mark stays alive, because the marker
// reaches every special object that was reachable then, and the memory of a
// special object that it never reaches is freed.
//
// Special objects and referents in Young regions stay plain roots: they may
// move while the mark runs. A later cycle finds them in Old regions.
//
// The tables are mapped before the pause and unmapped after the mark. A note
// that does not fit falls back to a plain root.
// =============================================================================

#define HELIX_DEFERRED_RECENT_COUNT 32U

// Per worker state of the Init-Old-Mark pause.
typedef struct HelixDeferredRootsWriter {
    // Marks an object as a plain root.
    HelixRootObjectCallback onRoot;
    void *rootCtx;
    size_t pos;
    size_t end;
    size_t run; // Index of the open run, 0 for none
    bool runIsRaw;
    uintptr_t owner;
    // Referents or raw pre-TAMS Old words noted for the current owner, to skip
    // repeated words in L1 without touching `liveBitmap` inside STW.
    uintptr_t recent[HELIX_DEFERRED_RECENT_COUNT];
} HelixDeferredRootsWriter;

// Maps the tables. Called without a pause, before Init-Old-Mark.
void HelixDeferredRoots_Prepare(HelixHeap *heap);
// Forgets all notes, for the end of the Final-Mark pause.
void HelixDeferredRoots_DisarmSTW(HelixHeap *heap);
// Unmaps the tables. Called without a pause, when no marker runs.
void HelixDeferredRoots_Release(HelixHeap *heap);

void HelixDeferredRootsWriter_Init(HelixDeferredRootsWriter *writer,
                                   HelixRootObjectCallback onRoot,
                                   void *rootCtx);
// Returns true if the referents of `owner` can be noted. The caller then scans
// `owner` with `HelixDeferredRoots_NoteCallback` or
// `HelixDeferredRoots_NoteRawOldWord` and calls `HelixDeferredRoots_EndOwner`.
bool HelixDeferredRoots_BeginOwner(HelixHeap *heap, Object *owner,
                                   HelixDeferredRootsWriter *writer);
void HelixDeferredRoots_NoteCallback(HelixHeap *heap, Object *obj,
                                     void *writer);
// Records an unresolved pre-TAMS Old/Humongous candidate word (`word <
// r->tams`) for the current deferred Old owner without calling
// `HelixHeap_FindObjectContaining` or probing `liveBitmap` inside Init-Old-Mark
// STW. Resolved concurrently by `HelixDeferredRoots_VisitSlow` during Phase 1
// Mark only if `owner` itself is reached (preserving dead-VT reclamation).
void HelixDeferredRoots_NoteRawOldWord(HelixHeap *heap, uintptr_t word,
                                       HelixDeferredRootsWriter *writer);
void HelixDeferredRoots_EndOwner(HelixHeap *heap,
                                 HelixDeferredRootsWriter *writer);

void HelixDeferredRoots_VisitSlow(HelixHeap *heap, Object *owner,
                                  HelixRootObjectCallback visit, void *ctx);

// Calls `visit` for each noted referent of `owner`.
static inline void HelixDeferredRoots_Visit(HelixHeap *heap, Object *owner,
                                            HelixRootObjectCallback visit,
                                            void *ctx) {
    if (heap->deferredRoots.owners != NULL) {
        HelixDeferredRoots_VisitSlow(heap, owner, visit, ctx);
    }
}

#endif // HELIX_DEFERRED_ROOTS_H
